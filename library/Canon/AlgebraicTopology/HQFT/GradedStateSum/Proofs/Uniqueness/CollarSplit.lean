/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Assembly.CollaredMatrix
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Uniqueness.CollarPush
import Canon.Lemmas.HQFT.StateSum.Cylinder.Holonomy
import Canon.Lemmas.HQFT.StateSum.Existence.Gluing

/-!
# Splitting a cobordism along a collar

A collar of a base splits an X-cobordism into the cylinder over the base and a copy of itself
pushed off the collar.  The tracks of the push and of the shrinking of the collar join the
characteristic map to those of the two halves, so a filling of the cylinder and a filling of the
cobordism that agree on the ends in between amalgamate to a filling of the cobordism, with the
product of their values.  The collar covers a neighbourhood of its base and the push fixes the
other base, at which it covers a neighbourhood.

## Main results

* `HQFT.StateSum.exists_amalgam_collar₀`, `HQFT.StateSum.exists_amalgam_collar₁`: the splittings
  at either base and the amalgamated fillings.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold ContDiff Topology
open Set Function Manifold InstantonFloer

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {X : Type v'} [TopologicalSpace X] {x : X} {W : XCobordism.{u} X x 2}

/-- A point of a collar is on the boundary only at height zero. -/
theorem halfLineCoord_eq_zero_of_mem_boundary {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    {c : EuclideanHalfSpace 1 × M → W.W}
    (hloc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) {q : EuclideanHalfSpace 1 × M}
    (hq : c q ∈ (𝓡∂ 3).boundary W.W) : halfLineCoord q.1 = 0 := by
  have h : q ∈ ((𝓡∂ 1).prod (𝓡 2)).boundary (EuclideanHalfSpace 1 × M) :=
    (IsLocalDiffeomorphAt.isBoundaryPoint_iff (by simp) (hloc q)).2 hq
  rw [ModelWithCorners.boundary_of_boundaryless_right] at h
  exact (mem_boundary_euclideanHalfSpace_iff _).1 h.1

/-- A collar of one base does not meet another closed part of the boundary away from it. -/
theorem notMem_range_collar {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    {c : EuclideanHalfSpace 1 × M → W.W} {i : M → W.W} {i' : N → W.W}
    (hloc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c)
    (hc0 : ∀ m, c (halfLineMk 0, m) = i m) (hbd : range i' ⊆ (𝓡∂ 3).boundary W.W)
    (hdis : Disjoint (range i) (range i')) (m : N) : i' m ∉ range c := by
  rintro ⟨q, hq⟩
  refine disjoint_left.1 hdis ⟨q.2, ?_⟩ ⟨m, rfl⟩
  have h0 := halfLineCoord_eq_zero_of_mem_boundary hloc (q := q) (hq ▸ hbd ⟨m, rfl⟩)
  rw [← hq, ← hc0, show halfLineMk 0 = q.1 from h0 ▸ halfLineMk_coord q.1]

/-- The part of height at most one of a collar is a neighbourhood of its bottom. -/
theorem image_collar_le_mem_nhds {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {c : EuclideanHalfSpace 1 × M → W.W}
    (hloc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) (m : M) :
    c '' {q | halfLineCoord q.1 ≤ 1} ∈ 𝓝 (c (halfLineMk 0, m)) :=
  Filter.mem_of_superset
    ((hloc.isOpenMap _ ((isOpen_Iio (a := (1 : ℝ))).preimage
      (continuous_halfLineCoord.comp continuous_fst))).mem_nhds
        ⟨(halfLineMk 0, m), by simp, rfl⟩)
    (image_mono fun q hq => le_of_lt (show halfLineCoord q.1 < 1 from hq))

/-- Away from a collar of a compact base, the points outside its part of height less than one
form a neighbourhood. -/
theorem compl_image_collar_lt_mem_nhds {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {c : EuclideanHalfSpace 1 × M → W.W} (hc : Continuous c) {y : W.W} (hy : y ∉ range c) :
    (c '' {q | halfLineCoord q.1 < 1})ᶜ ∈ 𝓝 y :=
  Filter.mem_of_superset
    ((isClosed_image_halfLineCoord_le hc 1).isOpen_compl.mem_nhds
      fun h => hy (image_subset_range _ _ h))
    (compl_subset_compl.2 (image_mono fun q hq => le_of_lt (show halfLineCoord q.1 < 1 from hq)))

/-- The reversed homotopy of a push, as a homotopy from the characteristic map after the push to
the characteristic map. -/
theorem exists_pushTrack {σ : C(W.W, W.W)} {H : C(unitInterval × W.W, W.W)}
    (h0 : ∀ y, H (0, y) = y) (h1 : ∀ y, H (1, y) = σ y) :
    ∃ F : (W.charMap.comp σ).Homotopy W.charMap,
      ∀ s y, F (s, y) = W.charMap (H (unitInterval.symm s, y)) :=
  ⟨{  toFun := fun p => W.charMap (H (unitInterval.symm p.1, p.2))
      continuous_toFun := W.charMap.continuous.comp (H.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))
      map_zero_left := fun w => by simp [h1]
      map_one_left := fun w => by simp [h0] }, fun _ _ => rfl⟩

/-- The shrinking of a collar to its bottom, as a homotopy on the cylinder over the base. -/
theorem exists_collarTrack {M : XManifold.{u} X x 2} {c : EuclideanHalfSpace 1 × M.M → W.W}
    (hc : Continuous c) {hgt : Icc (0 : ℝ) 1 → ℝ} (hhgt : Continuous hgt)
    (j : C(M.cylinderCobordism.W, W.W))
    (hj : ∀ t m, j (M.slice t m) = c (halfLineMk (hgt t), m))
    (hg : ∀ m, W.charMap (c (halfLineMk 0, m)) = M.charMap m) :
    ∃ F : (W.charMap.comp j).Homotopy M.cylinderCobordism.charMap, ∀ (s : unitInterval) t m,
      F (s, M.slice t m) = W.charMap (c (halfLineMk ((1 - (s : ℝ)) * hgt t), m)) := by
  have htp : Continuous fun p : unitInterval × M.cylinderCobordism.W =>
      ProdOverHalfSpace.toProd (m := 2) (show OrientedCylinder.Space 2 M.M from p.2) :=
    (ModelChange.homeomorph _ _ _).symm.continuous.comp continuous_snd
  refine ⟨{
    toFun := fun p => W.charMap (c (halfLineMk ((1 - (p.1 : ℝ)) *
      hgt (ProdOverHalfSpace.toProd (m := 2) (show OrientedCylinder.Space 2 M.M from p.2)).1),
      (ProdOverHalfSpace.toProd (m := 2) (show OrientedCylinder.Space 2 M.M from p.2)).2))
    continuous_toFun := W.charMap.continuous.comp (hc.comp ((continuous_halfLineMk.comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (hhgt.comp (continuous_fst.comp htp)))).prodMk (continuous_snd.comp htp)))
    map_zero_left := fun q => ?_
    map_one_left := fun q => ?_ }, fun s t m => rfl⟩
  · obtain ⟨t, m, rfl⟩ : ∃ t m, M.slice t m = q := ⟨_, _, rfl⟩
    refine Eq.trans ?_ (congrArg W.charMap (hj t m)).symm
    show W.charMap (c (halfLineMk ((1 - 0) * hgt t), m)) = W.charMap (c (halfLineMk (hgt t), m))
    rw [sub_zero, one_mul]
  · obtain ⟨t, m, rfl⟩ : ∃ t m, M.slice t m = q := ⟨_, _, rfl⟩
    refine Eq.trans ?_ (hg m)
    show W.charMap (c (halfLineMk ((1 - 1) * hgt t), m)) = W.charMap (c (halfLineMk 0, m))
    rw [sub_self, zero_mul]

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ)

/-- The track of the push at a point of a base is the one of the shrinking of the collar at the
level one. -/
theorem charMap_track_eq {M : Type*} {c : EuclideanHalfSpace 1 × M → W.W}
    {H : C(unitInterval × W.W, W.W)} {i : M → W.W} (hc0 : ∀ m, c (halfLineMk 0, m) = i m)
    (hH : ∀ (s : unitInterval) m, H (s, c (halfLineMk 0, m)) = c (halfLineMk s, m))
    (s : unitInterval) (m : M) :
    W.charMap (H (unitInterval.symm s, i m)) =
      W.charMap (c (halfLineMk ((1 - (s : ℝ)) * 1), m)) := by
  rw [← hc0, hH, mul_one]
  rfl

open Classical in
/-- **A collar of the incoming base** splits an X-cobordism, and fillings amalgamate along it. -/
theorem exists_amalgam_collar₀ {c : EuclideanHalfSpace 1 × W.base₀.M → W.W}
    (hloc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) (hinj : Injective c)
    (hc0 : ∀ m, c (halfLineMk 0, m) = W.incl₀ m) {j : W.xBase₀.cylinderCobordism.W → W.W}
    (hjs : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ j) (hjinj : Injective j)
    (hjp : W.xBase₀.cylinderCobordism.orientation.IsPreserving W.orientation j)
    (hj : ∀ t m, j (W.xBase₀.slice t m) = c (halfLineMk (t : ℝ), m)) :
    ∃ σ : W.W → W.W, Continuous σ ∧ Injective σ ∧ (∀ m, range j ∈ 𝓝 (W.incl₀ m)) ∧
      (∀ m, σ (W.incl₁ m) = W.incl₁ m ∧ range σ ∈ 𝓝 (W.incl₁ m)) ∧
      ∀ {a' a : Mark x W.xBase₀} {b : Mark x W.xBase₁}
        (A : Filling W.xBase₀.cylinderCobordism a' a) (F : Filling W a b),
        (∀ u v, A.ι₁ u < A.ι₁ v ↔ F.ι₀ u < F.ι₀ v) →
        (∀ s : Finset (Fin a.T.numVertices), s.image A.ι₁ ∈ A.T.faces →
          s.image F.ι₀ ∈ F.T.faces → s ∈ a.T.faces) →
        ∃ (F' : Filling W a' b) (g₀ : Fin A.T.numVertices → Fin F'.T.numVertices)
          (g₁ : Fin F.T.numVertices → Fin F'.T.numVertices),
          TriangulationB.IsAmalgam F'.T j σ A.ι₁ F.ι₀ g₀ g₁ ∧
          (∀ v, F'.ι₀ v = g₀ (A.ι₀ v)) ∧ (∀ v, F'.ι₁ v = g₁ (F.ι₁ v)) ∧
          F'.value φ R = F.value φ R * cylValue φ R A := by
  have : IsManifold (𝓡∂ 3) 1 W.W := IsManifold.of_le (n := ∞) (by simp)
  have hcc : Continuous c := hloc.contMDiff.continuous
  obtain ⟨σ, H, hσs, hσinj, -, hσr, hσ0, hH0, hH1, hHc, hHout, hσo⟩ :=
    Canon.exists_collarPushMap hloc hinj
  have hp₁ : W.orientation.IsPreserving W.orientation σ :=
    (ManifoldOrientation.isPreserving_iff_preservesAt _ _).2 fun y => hσo _ y
  have hbot : ∀ m : W.base₀.M, j (W.xBase₀.slice ⊥ m) = W.incl₀ m := fun m =>
    (hj ⊥ m).trans (hc0 m)
  have htop : ∀ m, j (W.xBase₀.slice ⊤ m) = c (halfLineMk 1, m) := fun m => hj ⊤ m
  have hout : ∀ m, W.incl₁ m ∉ range c := notMem_range_collar hloc hc0
    (W.range_union ▸ subset_union_right) W.disjoint_range
  have hσ1 : ∀ m, σ (W.incl₁ m) = W.incl₁ m := fun m =>
    (hH1 _).symm.trans (hHout 1 _ (hout m))
  have hrange : range j = c '' {q | halfLineCoord q.1 ≤ 1} := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨q, rfl⟩
      obtain ⟨t, m, rfl⟩ : ∃ t m, W.xBase₀.slice t m = q := ⟨_, _, rfl⟩
      exact ⟨(halfLineMk t, m), by simpa using t.2.2, (hj t m).symm⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨W.xBase₀.slice ⟨halfLineCoord q.1, halfLineCoord_nonneg q.1, hq⟩ q.2,
        (hj _ _).trans (congrArg c (Prod.ext (halfLineMk_coord q.1) rfl))⟩
  obtain ⟨F₁, hF₁⟩ := exists_pushTrack (σ := ⟨σ, hσs.continuous⟩) hH0 hH1
  obtain ⟨F₀, hF₀⟩ := exists_collarTrack (M := W.xBase₀) hcc continuous_subtype_val
    ⟨j, hjs.continuous⟩ hj (fun m => congrArg W.charMap (hc0 m))
  have hcov : ∀ y, y ∈ range j ∨ y ∈ range σ := fun y => by
    by_cases hy : y ∈ c '' {q | halfLineCoord q.1 < 1}
    · obtain ⟨q, hq, rfl⟩ := hy
      exact Or.inl (hrange ▸ ⟨q, le_of_lt (show halfLineCoord q.1 < 1 from hq), rfl⟩)
    · exact Or.inr (hσr ▸ hy)
  have hsub : range j ∩ range σ ⊆ range fun m => j (W.xBase₀.slice ⊤ m) := by
    rintro y ⟨hy, hy'⟩
    rw [hrange] at hy
    rw [hσr] at hy'
    obtain ⟨q, hq, rfl⟩ := hy
    refine ⟨q.2, (htop q.2).trans ?_⟩
    have h1 : halfLineCoord q.1 = 1 := le_antisymm hq (not_lt.1 fun h => hy' ⟨q, h, rfl⟩)
    rw [← h1, halfLineMk_coord]
  have hglue : ∀ m : W.base₀.M, j (W.xBase₀.slice ⊤ m) = σ (W.incl₀ m) := fun m =>
    (htop m).trans ((hσ0 m).symm.trans (congrArg σ (hc0 m)))
  have htriv₀ : ∀ m, ∃ h : W.xBase₀.cylinderCobordism.charMap (W.xBase₀.slice ⊥ m) =
      W.charMap (j (W.xBase₀.slice ⊥ m)),
      ((F₀.evalAt (W.xBase₀.slice ⊥ m)).cast rfl h.symm).Homotopic (Path.refl _) := fun m => by
    have h : W.xBase₀.cylinderCobordism.charMap (W.xBase₀.slice ⊥ m) =
        W.charMap (j (W.xBase₀.slice ⊥ m)) := (congrArg W.charMap (hbot m)).symm
    refine ⟨h, ?_⟩
    rw [show (F₀.evalAt (W.xBase₀.slice ⊥ m)).cast rfl h.symm = Path.refl _ from
      Path.ext (funext fun s => (hF₀ s ⊥ m).trans ((congrArg (fun t : ℝ =>
        W.charMap (c (halfLineMk t, m))) (mul_zero _)).trans
          (congrArg W.charMap ((hc0 m).trans (hbot m).symm))))]
  have htriv₁ : ∀ m, ∃ h : W.charMap (W.incl₁ m) = W.charMap (σ (W.incl₁ m)),
      ((F₁.evalAt (W.incl₁ m)).cast rfl h.symm).Homotopic (Path.refl _) := fun m => by
    have h : W.charMap (W.incl₁ m) = W.charMap (σ (W.incl₁ m)) :=
      (congrArg W.charMap (hσ1 m)).symm
    refine ⟨h, ?_⟩
    rw [show (F₁.evalAt (W.incl₁ m)).cast rfl h.symm = Path.refl _ from
      Path.ext (funext fun s => (hF₁ s _).trans (congrArg W.charMap
        ((hHout _ _ (hout m)).trans (hσ1 m).symm)))]
  have hmid : ∀ m : W.base₀.M, ∃ (h : W.charMap (j (W.xBase₀.slice ⊤ m)) =
      W.charMap (σ (W.incl₀ m)))
      (h' : W.xBase₀.cylinderCobordism.charMap (W.xBase₀.slice ⊤ m) = W.charMap (W.incl₀ m)),
      (F₀.evalAt (W.xBase₀.slice ⊤ m)).Homotopic ((F₁.evalAt (W.incl₀ m)).cast h h') :=
    fun m => by
    have hg : W.charMap (j (W.xBase₀.slice ⊤ m)) = W.charMap (σ (W.incl₀ m)) :=
      congrArg W.charMap ((htop m).trans ((hσ0 m).symm.trans (congrArg σ (hc0 m))))
    refine ⟨hg, rfl, ?_⟩
    rw [show F₀.evalAt (W.xBase₀.slice ⊤ m) = (F₁.evalAt (W.incl₀ m)).cast hg rfl from
      Path.ext (funext fun s => (hF₀ s ⊤ m).trans
        ((charMap_track_eq hc0 hHc s m).symm.trans (hF₁ s _).symm))]
    exact Path.Homotopic.refl _
  refine ⟨σ, hσs.continuous, hσinj, fun m => ?_, fun m => ⟨hσ1 m, ?_⟩,
    fun {a' a b} A F hord hinter => ?_⟩
  · rw [hrange, ← hc0]
    exact image_collar_le_mem_nhds hloc m
  · rw [hσr]
    exact compl_image_collar_lt_mem_nhds hcc (hout m)
  obtain ⟨F', g₀, g₁, hA, hι₀, hι₁, hv⟩ := exists_filling_amalgam
    (f := XManifold.XHomeomorph.refl W.xBase₀) (W₀ := W.xBase₀.cylinderCobordism) (W₁ := W)
    (hjs.of_le (by simp)) (hσs.of_le (by simp)) hjinj hσinj hjp hp₁
    hcov hsub hglue
    (XManifold.XHomeomorph.refl W.xBase₀) (fun m => hbot m)
    (XManifold.XHomeomorph.refl W.xBase₁) (fun m => hσ1 m)
    F₀.evalAt F₁.evalAt (fun _ _ l => Path.Homotopic.map_trans_evalAt F₀ l)
    (fun _ _ l => Path.Homotopic.map_trans_evalAt F₁ l)
    htriv₀ htriv₁ hmid
    (Mark.Iso.refl a) (Mark.Iso.refl a') (Mark.Iso.refl b) A F hord
    (fun s h h' => hinter s h (by simpa [Mark.Iso.refl] using h'))
  refine ⟨F', g₀, g₁, hA, fun v => hι₀ v, fun v => hι₁ v, ?_⟩
  have h : (F'.value φ R).submatrix ((Mark.Iso.refl b).colEquiv φ R)
          ((Mark.Iso.refl a').colEquiv φ R) =
        (F.value φ R).submatrix id ((Mark.Iso.refl a).colEquiv φ R) * cylValue φ R A := hv φ R
  simpa only [Mark.Iso.colEquiv_refl, Equiv.coe_refl, Matrix.submatrix_id_id] using h

open Classical in
/-- **A collar of the outgoing base** splits an X-cobordism, and fillings amalgamate along it. -/
theorem exists_amalgam_collar₁ {c : EuclideanHalfSpace 1 × W.base₁.M → W.W}
    (hloc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) (hinj : Injective c)
    (hc0 : ∀ m, c (halfLineMk 0, m) = W.incl₁ m) {j : W.xBase₁.cylinderCobordism.W → W.W}
    (hjs : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ j) (hjinj : Injective j)
    (hjp : W.xBase₁.cylinderCobordism.orientation.IsPreserving W.orientation j)
    (hj : ∀ t m, j (W.xBase₁.slice t m) = c (halfLineMk (1 - (t : ℝ)), m)) :
    ∃ σ : W.W → W.W, Continuous σ ∧ Injective σ ∧ (∀ m, range j ∈ 𝓝 (W.incl₁ m)) ∧
      (∀ m, σ (W.incl₀ m) = W.incl₀ m ∧ range σ ∈ 𝓝 (W.incl₀ m)) ∧
      ∀ {a : Mark x W.xBase₀} {b b' : Mark x W.xBase₁}
        (F : Filling W a b) (B : Filling W.xBase₁.cylinderCobordism b b'),
        (∀ u v, F.ι₁ u < F.ι₁ v ↔ B.ι₀ u < B.ι₀ v) →
        (∀ s : Finset (Fin b.T.numVertices), s.image F.ι₁ ∈ F.T.faces →
          s.image B.ι₀ ∈ B.T.faces → s ∈ b.T.faces) →
        ∃ (F' : Filling W a b') (g₀ : Fin F.T.numVertices → Fin F'.T.numVertices)
          (g₁ : Fin B.T.numVertices → Fin F'.T.numVertices),
          TriangulationB.IsAmalgam F'.T σ j F.ι₁ B.ι₀ g₀ g₁ ∧
          (∀ v, F'.ι₀ v = g₀ (F.ι₀ v)) ∧ (∀ v, F'.ι₁ v = g₁ (B.ι₁ v)) ∧
          F'.value φ R = cylValue φ R B * F.value φ R := by
  have : IsManifold (𝓡∂ 3) 1 W.W := IsManifold.of_le (n := ∞) (by simp)
  have hcc : Continuous c := hloc.contMDiff.continuous
  obtain ⟨σ, H, hσs, hσinj, -, hσr, hσ0, hH0, hH1, hHc, hHout, hσo⟩ :=
    Canon.exists_collarPushMap hloc hinj
  have hp₀ : W.orientation.IsPreserving W.orientation σ :=
    (ManifoldOrientation.isPreserving_iff_preservesAt _ _).2 fun y => hσo _ y
  have hbot : ∀ m : W.base₁.M, j (W.xBase₁.slice ⊥ m) = c (halfLineMk 1, m) := fun m =>
    (hj ⊥ m).trans (congrArg (fun t : ℝ => c (halfLineMk t, m)) (sub_zero (1 : ℝ)))
  have htop : ∀ m : W.base₁.M, j (W.xBase₁.slice ⊤ m) = W.incl₁ m := fun m =>
    (hj ⊤ m).trans ((congrArg (fun t : ℝ => c (halfLineMk t, m)) (sub_self (1 : ℝ))).trans (hc0 m))
  have hout : ∀ m, W.incl₀ m ∉ range c := notMem_range_collar hloc hc0
    (W.range_union ▸ subset_union_left) W.disjoint_range.symm
  have hσ0' : ∀ m, σ (W.incl₀ m) = W.incl₀ m := fun m =>
    (hH1 _).symm.trans (hHout 1 _ (hout m))
  have hrange : range j = c '' {q | halfLineCoord q.1 ≤ 1} := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨q, rfl⟩
      obtain ⟨t, m, rfl⟩ : ∃ t m, W.xBase₁.slice t m = q := ⟨_, _, rfl⟩
      exact ⟨(halfLineMk (1 - t), m), by simpa using t.2.1, (hj t m).symm⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨W.xBase₁.slice ⟨1 - halfLineCoord q.1, sub_nonneg.2 hq,
        sub_le_self _ (halfLineCoord_nonneg q.1)⟩ q.2, (hj _ _).trans (congrArg c (Prod.ext
          (by simp only [sub_sub_cancel, halfLineMk_coord]) rfl))⟩
  obtain ⟨F₀, hF₀⟩ := exists_pushTrack (σ := ⟨σ, hσs.continuous⟩) hH0 hH1
  obtain ⟨F₁, hF₁⟩ := exists_collarTrack (M := W.xBase₁) hcc
    (continuous_const.sub continuous_subtype_val) ⟨j, hjs.continuous⟩ hj
    (fun m => congrArg W.charMap (hc0 m))
  have hcov : ∀ y, y ∈ range σ ∨ y ∈ range j := fun y => by
    by_cases hy : y ∈ c '' {q | halfLineCoord q.1 < 1}
    · obtain ⟨q, hq, rfl⟩ := hy
      exact Or.inr (hrange ▸ ⟨q, le_of_lt (show halfLineCoord q.1 < 1 from hq), rfl⟩)
    · exact Or.inl (hσr ▸ hy)
  have hsub : range σ ∩ range j ⊆ range (σ ∘ W.incl₁) := by
    rintro y ⟨hy', hy⟩
    rw [hrange] at hy
    rw [hσr] at hy'
    obtain ⟨q, hq, rfl⟩ := hy
    refine ⟨q.2, ?_⟩
    rw [comp_apply, ← hc0, hσ0, show (1 : ℝ) = halfLineCoord q.1 from
      (le_antisymm hq (not_lt.1 fun h => hy' ⟨q, h, rfl⟩)).symm, halfLineMk_coord]
  have hglue : ∀ m : W.base₁.M, σ (W.incl₁ m) = j (W.xBase₁.slice ⊥ m) := fun m =>
    ((congrArg σ (hc0 m).symm).trans (hσ0 m)).trans (hbot m).symm
  have htriv₀ : ∀ m, ∃ h : W.charMap (W.incl₀ m) = W.charMap (σ (W.incl₀ m)),
      ((F₀.evalAt (W.incl₀ m)).cast rfl h.symm).Homotopic (Path.refl _) := fun m => by
    have h : W.charMap (W.incl₀ m) = W.charMap (σ (W.incl₀ m)) :=
      (congrArg W.charMap (hσ0' m)).symm
    refine ⟨h, ?_⟩
    rw [show (F₀.evalAt (W.incl₀ m)).cast rfl h.symm = Path.refl _ from
      Path.ext (funext fun s => (hF₀ s _).trans (congrArg W.charMap
        ((hHout _ _ (hout m)).trans (hσ0' m).symm)))]
  have htriv₁ : ∀ m, ∃ h : W.xBase₁.cylinderCobordism.charMap (W.xBase₁.slice ⊤ m) =
      W.charMap (j (W.xBase₁.slice ⊤ m)),
      ((F₁.evalAt (W.xBase₁.slice ⊤ m)).cast rfl h.symm).Homotopic (Path.refl _) := fun m => by
    have h : W.xBase₁.cylinderCobordism.charMap (W.xBase₁.slice ⊤ m) =
        W.charMap (j (W.xBase₁.slice ⊤ m)) := (congrArg W.charMap (htop m)).symm
    refine ⟨h, ?_⟩
    rw [show (F₁.evalAt (W.xBase₁.slice ⊤ m)).cast rfl h.symm = Path.refl _ from
      Path.ext (funext fun s => (hF₁ s ⊤ m).trans ((congrArg (fun t : ℝ =>
        W.charMap (c (halfLineMk t, m))) (mul_eq_zero_of_right _ (sub_self (1 : ℝ)))).trans
          (congrArg W.charMap ((hc0 m).trans (htop m).symm))))]
  have hmid : ∀ m : W.base₁.M, ∃ (h : W.charMap (σ (W.incl₁ m)) =
      W.charMap (j (W.xBase₁.slice ⊥ m)))
      (h' : W.charMap (W.incl₁ m) = W.xBase₁.cylinderCobordism.charMap (W.xBase₁.slice ⊥ m)),
      (F₀.evalAt (W.incl₁ m)).Homotopic ((F₁.evalAt (W.xBase₁.slice ⊥ m)).cast h h') :=
    fun m => by
    have hg : W.charMap (σ (W.incl₁ m)) = W.charMap (j (W.xBase₁.slice ⊥ m)) :=
      congrArg W.charMap (((congrArg σ (hc0 m).symm).trans (hσ0 m)).trans (hbot m).symm)
    refine ⟨hg, rfl, ?_⟩
    have he : (F₁.evalAt (W.xBase₁.slice ⊥ m)).cast hg rfl = F₀.evalAt (W.incl₁ m) :=
      Path.ext (funext fun s => (hF₁ s ⊥ m).trans ((congrArg (fun t : ℝ =>
        W.charMap (c (halfLineMk t, m))) (congrArg _ (sub_zero (1 : ℝ)))).trans
          ((charMap_track_eq hc0 hHc s m).symm.trans (hF₀ s _).symm)))
    exact (congrArg (Path.Homotopic (F₀.evalAt (W.incl₁ m))) he).mpr (Path.Homotopic.refl _)
  refine ⟨σ, hσs.continuous, hσinj, fun m => ?_, fun m => ⟨hσ0' m, ?_⟩,
    fun {a b b'} F B hord hinter => ?_⟩
  · rw [hrange, ← hc0]
    exact image_collar_le_mem_nhds hloc m
  · rw [hσr]
    exact compl_image_collar_lt_mem_nhds hcc (hout m)
  obtain ⟨F', g₀, g₁, hA, hι₀, hι₁, hv⟩ := exists_filling_amalgam
    (f := XManifold.XHomeomorph.refl W.xBase₁) (W₀ := W) (W₁ := W.xBase₁.cylinderCobordism)
    (hσs.of_le (by simp)) (hjs.of_le (by simp)) hσinj hjinj hp₀ hjp
    hcov hsub hglue
    (XManifold.XHomeomorph.refl W.xBase₀) (fun m => hσ0' m)
    (XManifold.XHomeomorph.refl W.xBase₁) (fun m => htop m)
    F₀.evalAt F₁.evalAt (fun _ _ l => Path.Homotopic.map_trans_evalAt F₀ l)
    (fun _ _ l => Path.Homotopic.map_trans_evalAt F₁ l)
    htriv₀ htriv₁ hmid
    (Mark.Iso.refl b) (Mark.Iso.refl a) (Mark.Iso.refl b') F B hord
    (fun s h h' => hinter s h (by simpa [Mark.Iso.refl] using h'))
  refine ⟨F', g₀, g₁, hA, fun v => hι₀ v, fun v => hι₁ v, ?_⟩
  have h : (F'.value φ R).submatrix ((Mark.Iso.refl b').colEquiv φ R)
          ((Mark.Iso.refl a).colEquiv φ R) =
        (cylValue φ R B).submatrix id ((Mark.Iso.refl b).colEquiv φ R) * F.value φ R := hv φ R
  simpa only [Mark.Iso.colEquiv_refl, Equiv.coe_refl, Matrix.submatrix_id_id] using h

end HQFT.StateSum

end
