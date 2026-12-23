import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Uniqueness.CollarPush
import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Main
import Canon.Lemmas.DefectTQFT.Orbifold.PrismCylinder
import Canon.Lemmas.Triangulation.CommonPieces
import Canon.Lemmas.Triangulation.PiecewiseLinear

/-!
# Triangulations with one boundary triangulation acquire one collar

Let `c` be a collar of the whole boundary of a compact manifold and `S` a `C¹` triangulation of
the boundary. Every `C¹` triangulation restricting to `S` on the boundary amalgamates with the
staircase prism over `S` along one push off the collar. Two triangulations so enlarged differ
linearly near the boundary, so their complexes are piecewise-linearly homeomorphic by the
renaming on the outer end.

Everything here serves the proof that an orbifold does not depend on the triangulation.

## Main results

* `DefectTQFT.exists_plHomeomorph_collared_of`: the same along given maps of the collar.
* `DefectTQFT.exists_plHomeomorph_collared`: the two enlargements and the homeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold AbstractSimplicialComplex TriangulationB

noncomputable section

namespace DefectTQFT

/-- Extending by zero along a composite and reading it on the range of the outer map. -/
theorem extend_comp_apply {a b c : ℕ} {g : Fin b → Fin c} {f : Fin a → Fin b} (hg : Injective g)
    (hf : Injective f) (z : Fin a → ℝ) (v : Fin b) :
    extend (fun u => g (f u)) z (0 : Fin c → ℝ) (g v) = extend f z (0 : Fin b → ℝ) v := by
  by_cases hv : ∃ u, f u = v
  · obtain ⟨u, rfl⟩ := hv
    exact ((hg.comp hf).extend_apply z 0 u).trans (hf.extend_apply z 0 u).symm
  · rw [extend_apply' (f := fun u => g (f u)) _ _ _ fun ⟨u, hu⟩ => hv ⟨u, hg hu⟩,
      extend_apply' _ _ _ hv]
    rfl

/-- The sum of layers of a point on the top copy is the point. -/
theorem prismBase_extend_natAdd {n : ℕ} (z : Fin n → ℝ) :
    prismBase (extend (Fin.natAdd n) z (0 : Fin (n + n) → ℝ)) = z := funext fun i => by
  show extend (Fin.natAdd n) z 0 (Fin.castAdd n i) + extend (Fin.natAdd n) z 0 (Fin.natAdd n i) = _
  rw [extend_apply' _ _ _ fun ⟨j, hj⟩ => castAdd_ne_natAdd i j hj.symm,
    (Fin.natAdd_injective _ n).extend_apply, Pi.zero_apply, zero_add]

/-- The sum of layers of a point on the bottom copy is the point. -/
theorem prismBase_extend_castAdd {n : ℕ} (z : Fin n → ℝ) :
    prismBase (extend (Fin.castAdd n) z (0 : Fin (n + n) → ℝ)) = z := funext fun i => by
  show extend (Fin.castAdd n) z 0 (Fin.castAdd n i) +
    extend (Fin.castAdd n) z 0 (Fin.natAdd n i) = _
  rw [(Fin.castAdd_injective n n).extend_apply,
    extend_apply' _ _ _ fun ⟨j, hj⟩ => castAdd_ne_natAdd j i hj, Pi.zero_apply, add_zero]

/-- The height of a point on the top copy is its total weight. -/
theorem prismHeight_extend_natAdd {n : ℕ} (z : Fin n → ℝ) :
    prismHeight (extend (Fin.natAdd n) z (0 : Fin (n + n) → ℝ)) = ∑ i, z i :=
  Finset.sum_congr rfl fun i _ => (Fin.natAdd_injective _ n).extend_apply _ _ i

/-- The height of a point on the bottom copy is zero. -/
theorem prismHeight_extend_castAdd {n : ℕ} (z : Fin n → ℝ) :
    prismHeight (extend (Fin.castAdd n) z (0 : Fin (n + n) → ℝ)) = 0 :=
  Finset.sum_eq_zero fun i _ => extend_apply' _ _ _ fun ⟨j, hj⟩ => castAdd_ne_natAdd j i hj

/-- A renumbered triangulation places renumbered coordinates where the triangulation places the
coordinates. -/
theorem reindex_toHomeomorph {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    {π : Equiv.Perm (Fin T.numVertices)} (y : T.complex.stdRealization)
    (y' : (T.reindex π).complex.stdRealization)
    (h : ∀ v, y'.1 (π v) = (y : Fin T.numVertices → ℝ) v) :
    (T.reindex π).toHomeomorph y' = T.toHomeomorph y :=
  congrArg T.toHomeomorph (Subtype.ext (funext h))

/-- The renumbered image of a simplex is a simplex of the renumbered triangulation. -/
theorem image_mem_reindex {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    (π : Equiv.Perm (Fin T.numVertices)) {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) :
    s.image π ∈ (T.reindex π).faces := by
  show (s.image π).map π.symm.toEmbedding ∈ T.faces
  rwa [Finset.map_eq_image, Finset.image_image, show ⇑π.symm.toEmbedding ∘ ⇑π = id from
    funext π.symm_apply_apply, Finset.image_id]

/-- Renumbering keeps the class. -/
theorem isOfClass_reindex {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I 1 X] {T : TriangulationB X} (hT : T.IsOfClass I 1)
    (π : Equiv.Perm (Fin T.numVertices)) : (T.reindex π).IsOfClass I 1 := by
  refine ⟨le_rfl, fun s hs => ?_⟩
  have e : ∀ u : Finset (Fin T.numVertices), (u.map π.symm.toEmbedding).image π = u := fun u => by
    rw [Finset.map_eq_image, Finset.image_image, show ⇑π ∘ ⇑π.symm.toEmbedding = id from
      funext π.apply_symm_apply, Finset.image_id]
  rw [← e s]
  refine exists_classFun_of_piece (T := T.reindex π) (g := π) π.injective contMDiff_id
    (fun p => ?_) (fun y y' h => reindex_toHomeomorph y y' h) hT hs
  rw [mfderiv_id]
  exact injective_id

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]
  [IsManifold (𝓡 m) ∞ Y] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W]

section Copies

variable (S : TriangulationB Y) (w : S.complex.stdRealization)

omit [IsManifold (𝓡 m) ∞ Y] in
/-- The top copy of a point of the triangulation lies in the prism. -/
theorem extend_natAdd_mem :
    extend (Fin.natAdd S.numVertices) w.1 0 ∈
      (prismCylinder (m := m) S).complex.stdRealization := by
  classical
  obtain ⟨s, hs, hw⟩ := mem_iUnion₂.1 w.2
  refine mem_iUnion₂.2 ⟨s.image (Fin.natAdd S.numVertices), ?_,
    extend_mem_closedFace (Fin.natAdd_injective _ _) hw⟩
  have h := map_natAdd_mem_prismFaces S hs
  rw [Finset.map_eq_image] at h
  exact h

omit [IsManifold (𝓡 m) ∞ Y] in
/-- The bottom copy of a point of the triangulation lies in the prism. -/
theorem extend_castAdd_mem :
    extend (Fin.castAdd S.numVertices) w.1 0 ∈
      (prismCylinder (m := m) S).complex.stdRealization := by
  classical
  obtain ⟨s, hs, hw⟩ := mem_iUnion₂.1 w.2
  refine mem_iUnion₂.2 ⟨s.image (Fin.castAdd S.numVertices), ?_,
    extend_mem_closedFace (Fin.castAdd_injective _ _) hw⟩
  have h := map_castAdd_mem_prismFaces S hs
  rw [Finset.map_eq_image] at h
  exact h

omit [IsManifold (𝓡 m) ∞ Y] in
/-- The top copy of a point lies over it at height one. -/
theorem prismCylinder_natAdd :
    (prismCylinder (m := m) S).toHomeomorph ⟨_, extend_natAdd_mem S w⟩ =
      toPrismSpace m Y ((1 : Icc (0 : ℝ) 1), S.toHomeomorph w) := by
  refine congrArg (toPrismSpace m Y) (Prod.ext (Subtype.ext ?_)
    (congrArg S.toHomeomorph (Subtype.ext (prismBase_extend_natAdd w.1))))
  exact (prismHeight_extend_natAdd w.1).trans (realization_subset_stdSimplex _ w.2).2

omit [IsManifold (𝓡 m) ∞ Y] in
/-- The bottom copy of a point lies over it at height zero. -/
theorem prismCylinder_castAdd :
    (prismCylinder (m := m) S).toHomeomorph ⟨_, extend_castAdd_mem S w⟩ =
      toPrismSpace m Y ((0 : Icc (0 : ℝ) 1), S.toHomeomorph w) := by
  exact congrArg (toPrismSpace m Y) (Prod.ext
    (Subtype.ext (prismHeight_extend_castAdd w.1))
    (congrArg S.toHomeomorph (Subtype.ext (prismBase_extend_castAdd w.1))))

end Copies

variable [IsManifold (𝓡∂ (m + 1)) ∞ W] [T2Space W]

open Classical in
/-- A triangulation restricting to `S` on the bottom of a collar amalgamates with the prism over
`S`, embedded by the collar, along a push off it. -/
theorem exists_amalgam_prism {c : EuclideanHalfSpace 1 × Y → W} {j : PrismSpace m Y → W}
    {σ : W → W} (hj : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j)
    (hjinj : Injective j) (hjd : ∀ p, Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j p))
    (hjr : range j = c '' {q | halfLineCoord q.1 ≤ 1})
    (hjc : ∀ (t : Icc (0 : ℝ) 1) (y : Y),
      j (toPrismSpace m Y (t, y)) = c (halfLineMk t, y))
    (hσ : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ σ) (hσinj : Injective σ)
    (hσd : ∀ y, Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) σ y))
    (hσr : range σ = (c '' {q | halfLineCoord q.1 < 1})ᶜ)
    (hσ0 : ∀ y, σ (c (halfLineMk 0, y)) = c (halfLineMk 1, y))
    {S : TriangulationB Y} (hS : S.IsOfClass (𝓡 m) 1)
    {T : TriangulationB W} (hT : T.IsOfClass (𝓡∂ (m + 1)) 1)
    {ι : Fin S.numVertices → Fin T.numVertices} (hι : Injective ι)
    (hmem : ∀ s ∈ S.faces, s.image ι ∈ T.faces)
    (happly : ∀ (y : S.complex.stdRealization) (z : T.complex.stdRealization),
      (∀ v, (z : Fin T.numVertices → ℝ) (ι v) = (y : Fin S.numVertices → ℝ) v) →
        T.toHomeomorph z = c (halfLineMk 0, S.toHomeomorph y)) :
    ∃ (π : Equiv.Perm (Fin T.numVertices)) (T₁ : TriangulationB W)
      (g₀ : Fin (S.numVertices + S.numVertices) → Fin T₁.numVertices)
      (g₁ : Fin T.numVertices → Fin T₁.numVertices),
      IsAmalgam (T₀ := prismCylinder (m := m) S) (T₁ := T.reindex π) T₁ j σ
        (Fin.natAdd S.numVertices) (fun u => π (ι u)) g₀ g₁ ∧
      T₁.IsOfClass (𝓡∂ (m + 1)) 1 := by
  have : IsManifold (𝓡∂ (m + 1)) 1 W := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 m) 1 Y := IsManifold.of_le (n := ∞) (by simp)
  have hle : S.numVertices ≤ T.numVertices := by
    simpa using Fintype.card_le_of_injective ι hι
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ι (Fin.castLE hle) hι
    (Fin.castLE_injective hle)
  set k : Fin S.numVertices → Fin (T.reindex π).numVertices := fun u => π (ι u)
  have hk : k = Fin.castLE hle := funext hπ
  have hki : Injective k := π.injective.comp hι
  have hkmem : ∀ (w : S.complex.stdRealization),
      ∃ z : (T.reindex π).complex.stdRealization,
        (z : Fin (T.reindex π).numVertices → ℝ) = extend k w.1 0 ∧
          (T.reindex π).toHomeomorph z = c (halfLineMk 0, S.toHomeomorph w) := by
    intro w
    obtain ⟨s, hs, hw⟩ := mem_iUnion₂.1 w.2
    have hs' : s.image k ∈ (T.reindex π).faces := by
      rw [show s.image k = (s.image ι).image π from Finset.image_image.symm]
      exact image_mem_reindex π (hmem s hs)
    let z₀ : T.complex.stdRealization := ⟨extend ι w.1 0,
      mem_iUnion₂.2 ⟨_, hmem s hs, extend_mem_closedFace hι hw⟩⟩
    refine ⟨⟨extend k w.1 0, mem_iUnion₂.2 ⟨_, hs', extend_mem_closedFace hki hw⟩⟩, rfl, ?_⟩
    exact (reindex_toHomeomorph z₀ _ fun v => extend_comp_apply π.injective hι w.1 v).trans
      (happly w z₀ fun v => hι.extend_apply _ _ v)
  have hpoint : ∀ (p : (prismCylinder (m := m) S).complex.stdRealization)
      (q : (T.reindex π).complex.stdRealization),
      j ((prismCylinder (m := m) S).toHomeomorph p) = σ ((T.reindex π).toHomeomorph q) ↔
        ∃ z : Fin S.numVertices → ℝ,
          (p : Fin (S.numVertices + S.numVertices) → ℝ) =
              extend (Fin.natAdd S.numVertices) z 0 ∧
            (q : Fin (T.reindex π).numVertices → ℝ) = extend k z 0 := by
    intro p q
    constructor
    · intro h
      obtain ⟨⟨t, y⟩, hty⟩ := (toPrismSpace m Y).surjective
        ((prismCylinder (m := m) S).toHomeomorph p)
      obtain ⟨w, rfl⟩ := S.toHomeomorph.surjective y
      have hnot : j ((prismCylinder (m := m) S).toHomeomorph p) ∈
          (c '' {q | halfLineCoord q.1 < 1})ᶜ := hσr ▸ h ▸ mem_range_self _
      rw [← hty, hjc] at hnot h
      have ht : t = 1 := Subtype.ext (le_antisymm t.2.2 (not_lt.1 fun hlt => hnot
        ⟨_, show halfLineCoord (halfLineMk (t : ℝ)) < 1 by
          rwa [halfLineCoord_mk_of_nonneg t.2.1], rfl⟩))
      subst ht
      refine ⟨w.1, ?_, ?_⟩
      · exact congrArg Subtype.val ((prismCylinder (m := m) S).toHomeomorph.injective
          (hty.symm.trans (prismCylinder_natAdd S w).symm))
      · obtain ⟨z, hz, hz'⟩ := hkmem w
        rw [← hz]
        exact congrArg Subtype.val ((T.reindex π).toHomeomorph.injective
          ((hσinj (h.symm.trans (hσ0 _).symm)).trans hz'.symm))
    · rintro ⟨z, hp, hq⟩
      have hz : z ∈ S.complex.stdRealization := by
        have h := (S.prismMap p).1.2
        rwa [show ((S.prismMap p).1 : Fin S.numVertices → ℝ) = z from
          (congrArg prismBase hp).trans (prismBase_extend_natAdd z)] at h
      obtain ⟨z', hz', hz''⟩ := hkmem ⟨z, hz⟩
      obtain rfl : p = ⟨_, extend_natAdd_mem S ⟨z, hz⟩⟩ := Subtype.ext hp
      obtain rfl : q = z' := Subtype.ext (hq.trans hz'.symm)
      rw [prismCylinder_natAdd, hjc, hz'', hσ0]
      rfl
  have hcov : ∀ y, y ∈ range j ∨ y ∈ range σ := fun y => by
    by_cases hy : y ∈ c '' {q | halfLineCoord q.1 < 1}
    · obtain ⟨q, hq, rfl⟩ := hy
      exact Or.inl (hjr ▸ ⟨q, le_of_lt (show halfLineCoord q.1 < 1 from hq), rfl⟩)
    · exact Or.inr (hσr ▸ hy)
  obtain ⟨T₁, g₀, g₁, h⟩ := exists_isAmalgam (T₀ := prismCylinder (m := m) S) (T₁ := T.reindex π)
    hj.continuous hσ.continuous hjinj hσinj hcov (Fin.natAdd S.numVertices) k
    (Fin.natAdd_injective _ _) hki (fun u v => by
      rw [hk]
      exact (Fin.strictMono_natAdd _).lt_iff_lt.trans (Fin.strictMono_castLE hle).lt_iff_lt.symm)
    hpoint
  exact ⟨π, T₁, g₀, g₁, h, h.isOfClass (isOfClass_prismCylinder hS) (isOfClass_reindex hT π)
    (hj.of_le (by simp)) hjd (hσ.of_le (by simp)) hσd⟩

variable [CompactSpace W] [CompactSpace Y]

omit [CompactSpace Y] in
open Classical in
/-- **Smooth invariance along given collar maps.** Two `C¹` triangulations with one boundary
triangulation are amalgamated with the prism over it along the embedding `j` of the collar and the
push `σ` off it, and then their complexes are piecewise-linearly homeomorphic by a map that
renames the outer end. -/
theorem exists_plHomeomorph_collared_of {c : EuclideanHalfSpace 1 × Y → W}
    (hloc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c)
    (hbd : (𝓡∂ (m + 1)).boundary W = c '' {p | halfLineCoord p.1 = 0}) {j : PrismSpace m Y → W}
    {σ : W → W} (hj : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j) (hjinj : Injective j)
    (hjd : ∀ p, Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j p))
    (hjr : range j = c '' {q | halfLineCoord q.1 ≤ 1})
    (hjc : ∀ (t : Icc (0 : ℝ) 1) (y : Y), j (toPrismSpace m Y (t, y)) = c (halfLineMk t, y))
    (hσ : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ σ) (hσinj : Injective σ)
    (hσd : ∀ y, Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) σ y))
    (hσr : range σ = (c '' {q | halfLineCoord q.1 < 1})ᶜ)
    (hσ0 : ∀ y, σ (c (halfLineMk 0, y)) = c (halfLineMk 1, y))
    {S : TriangulationB Y} (hS : S.IsOfClass (𝓡 m) 1)
    {T T' : TriangulationB W} (hT : T.IsOfClass (𝓡∂ (m + 1)) 1)
    (hT' : T'.IsOfClass (𝓡∂ (m + 1)) 1)
    {ι : Fin S.numVertices → Fin T.numVertices} {ι' : Fin S.numVertices → Fin T'.numVertices}
    (hι : Injective ι) (hι' : Injective ι') (hmem : ∀ s ∈ S.faces, s.image ι ∈ T.faces)
    (hmem' : ∀ s ∈ S.faces, s.image ι' ∈ T'.faces)
    (happly : ∀ (y : S.complex.stdRealization) (z : T.complex.stdRealization),
      (∀ v, (z : Fin T.numVertices → ℝ) (ι v) = (y : Fin S.numVertices → ℝ) v) →
        T.toHomeomorph z = c (halfLineMk 0, S.toHomeomorph y))
    (happly' : ∀ (y : S.complex.stdRealization) (z : T'.complex.stdRealization),
      (∀ v, (z : Fin T'.numVertices → ℝ) (ι' v) = (y : Fin S.numVertices → ℝ) v) →
        T'.toHomeomorph z = c (halfLineMk 0, S.toHomeomorph y)) :
    ∃ (π : Equiv.Perm (Fin T.numVertices)) (π' : Equiv.Perm (Fin T'.numVertices))
      (T₁ T₁' : TriangulationB W)
      (g₀ : Fin (S.numVertices + S.numVertices) → Fin T₁.numVertices)
      (g₀' : Fin (S.numVertices + S.numVertices) → Fin T₁'.numVertices)
      (g₁ : Fin T.numVertices → Fin T₁.numVertices)
      (g₁' : Fin T'.numVertices → Fin T₁'.numVertices),
      IsAmalgam (T₀ := prismCylinder (m := m) S) (T₁ := T.reindex π) T₁ j σ
        (Fin.natAdd S.numVertices) (fun u => π (ι u)) g₀ g₁ ∧
      IsAmalgam (T₀ := prismCylinder (m := m) S) (T₁ := T'.reindex π') T₁' j σ
        (Fin.natAdd S.numVertices) (fun u => π' (ι' u)) g₀' g₁' ∧
      T₁.IsOfClass (𝓡∂ (m + 1)) 1 ∧ T₁'.IsOfClass (𝓡∂ (m + 1)) 1 ∧
      (∀ (w : S.complex.stdRealization) (z : T₁.complex.stdRealization),
        (z : Fin T₁.numVertices → ℝ) = extend (g₀ ∘ Fin.castAdd S.numVertices) w.1 0 →
          T₁.toHomeomorph z = c (halfLineMk 0, S.toHomeomorph w)) ∧
      (∀ (w : S.complex.stdRealization) (z : T₁'.complex.stdRealization),
        (z : Fin T₁'.numVertices → ℝ) = extend (g₀' ∘ Fin.castAdd S.numVertices) w.1 0 →
          T₁'.toHomeomorph z = c (halfLineMk 0, S.toHomeomorph w)) ∧
      ∃ (h : Canon.PLHomeomorph T₁.complex T₁'.complex)
        (cc : C(T₁.complex.stdRealization, T₁'.complex.stdRealization)),
        (∀ y, (cc y : Fin T₁'.numVertices → ℝ) = h.toFun y) ∧
        ContinuousMap.HomotopicRel (T₁.toHomeomorph : C(T₁.complex.stdRealization, W))
          ((T₁'.toHomeomorph : C(T₁'.complex.stdRealization, W)).comp cc)
          (T₁.toHomeomorph ⁻¹' (𝓡∂ (m + 1)).boundary W) ∧
        ∀ y : S.complex.stdRealization, h.toFun (extend (g₀ ∘ Fin.castAdd S.numVertices)
            (y : Fin S.numVertices → ℝ) 0) =
          extend (g₀' ∘ Fin.castAdd S.numVertices) (y : Fin S.numVertices → ℝ) 0 := by
  have : IsManifold (𝓡∂ (m + 1)) 1 W := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨π, T₁, g₀, g₁, hA, hT₁⟩ := exists_amalgam_prism hj hjinj hjd hjr hjc hσ hσinj hσd
    hσr hσ0 hS hT hι hmem happly
  obtain ⟨π', T₁', g₀', g₁', hA', hT₁'⟩ := exists_amalgam_prism hj hjinj hjd hjr hjc hσ hσinj
    hσd hσr hσ0 hS hT' hι' hmem' happly'
  have hU : (𝓡∂ (m + 1)).boundary W ⊆ interior (range j) := by
    rw [hbd]
    rintro _ ⟨q, hq, rfl⟩
    rw [hjr, mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset ((hloc.isOpenMap _ ((isOpen_Iio (a := (1 : ℝ))).preimage
      (continuous_halfLineCoord.comp continuous_fst))).mem_nhds ⟨q, ?_, rfl⟩)
      (image_mono fun p hp => le_of_lt (show halfLineCoord p.1 < 1 from hp))
    show halfLineCoord q.1 < 1
    rw [show halfLineCoord q.1 = 0 from hq]
    exact one_pos
  let A : (Fin T₁.numVertices → ℝ) →ᴬ[ℝ] (Fin T₁'.numVertices → ℝ) :=
    (commonVertexMap T₁ T₁').toContinuousLinearMap.toContinuousAffineMap
  obtain ⟨h, cc, hcc, V, -, hV, hH⟩ := hT₁.exists_plHomeomorph_rel hT₁' isOpen_interior hU
    (τ₀ := A) ⟨A.continuous.continuousOn,
      fun _ _ => ⟨_, self_mem_nhdsWithin, {A}, finite_singleton A, fun y _ => ⟨A, rfl, rfl⟩⟩⟩
    fun y hy => hA.isPiece₀.commonVertexMap_apply hA'.isPiece₀ y (interior_subset hy)
  obtain ⟨H⟩ := hH
  have hin : ∀ {U : TriangulationB W} {g : Fin (S.numVertices + S.numVertices) → Fin U.numVertices},
      U.IsPiece (prismCylinder (m := m) S) j g →
      ∀ w : S.complex.stdRealization, ∃ z : U.complex.stdRealization,
        (z : Fin U.numVertices → ℝ) = extend (g ∘ Fin.castAdd S.numVertices) w.1 0 ∧
          U.toHomeomorph z = c (halfLineMk 0, S.toHomeomorph w) := by
    intro U g hg w
    obtain ⟨s, hs, hw⟩ := mem_iUnion₂.1 w.2
    have hinj : Injective (g ∘ Fin.castAdd S.numVertices) :=
      hg.injective.comp (Fin.castAdd_injective _ _)
    have hs' : s.image (g ∘ Fin.castAdd S.numVertices) ∈ U.faces := by
      rw [← Finset.image_image]
      refine hg.mem _ ?_
      have h := map_castAdd_mem_prismFaces S hs
      rw [Finset.map_eq_image] at h
      exact h
    refine ⟨⟨_, mem_iUnion₂.2 ⟨_, hs', extend_mem_closedFace hinj hw⟩⟩, rfl, ?_⟩
    refine (hg.apply ⟨_, extend_castAdd_mem S w⟩ _ fun v =>
      extend_comp_apply hg.injective (Fin.castAdd_injective _ _) w.1 v).trans ?_
    rw [prismCylinder_castAdd, hjc]
    rfl
  have hbot : ∀ {U : TriangulationB W}
      {g : Fin (S.numVertices + S.numVertices) → Fin U.numVertices},
      U.IsPiece (prismCylinder (m := m) S) j g →
      ∀ (w : S.complex.stdRealization) (z : U.complex.stdRealization),
        (z : Fin U.numVertices → ℝ) = extend (g ∘ Fin.castAdd S.numVertices) w.1 0 →
          U.toHomeomorph z = c (halfLineMk 0, S.toHomeomorph w) := by
    intro U g hg w z hz
    obtain ⟨z', hz', hTz'⟩ := hin hg w
    obtain rfl : z' = z := Subtype.ext (hz'.trans hz.symm)
    exact hTz'
  refine ⟨π, π', T₁, T₁', g₀, g₀', g₁, g₁', hA, hA', hT₁, hT₁',
    hbot hA.isPiece₀, hbot hA'.isPiece₀, h, cc, hcc,
    ⟨{ toHomotopy := H.toHomotopy, prop' := fun t y hy => H.prop' t y (hV hy) }⟩, fun w => ?_⟩
  obtain ⟨z, hz, hTz⟩ := hin hA.isPiece₀ w
  obtain ⟨z', hz', hTz'⟩ := hin hA'.isPiece₀ w
  have hmemV : z ∈ T₁.toHomeomorph ⁻¹' V := hV (by
    rw [hbd, hTz]
    exact ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)
  have hczz : cc z = z' := T₁'.toHomeomorph.injective
    (((H.apply_one z).symm.trans (H.eq_fst 1 hmemV)).trans (hTz.trans hTz'.symm))
  rw [← hz, ← hcc, hczz, hz']

open Classical in
/-- **Smooth invariance.** Two `C¹` triangulations with one boundary triangulation `S` acquire
the prism over `S` as a common collar, and then their complexes are piecewise-linearly
homeomorphic by a map that renames the outer end, which sits at the bottom of the collar.  The push
off the collar preserves orientations. -/
theorem exists_plHomeomorph_collared {c : EuclideanHalfSpace 1 × Y → W}
    (hloc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hc : Injective c)
    (hbd : (𝓡∂ (m + 1)).boundary W = c '' {p | halfLineCoord p.1 = 0})
    {S : TriangulationB Y} (hS : S.IsOfClass (𝓡 m) 1)
    {T T' : TriangulationB W} (hT : T.IsOfClass (𝓡∂ (m + 1)) 1)
    (hT' : T'.IsOfClass (𝓡∂ (m + 1)) 1)
    {ι : Fin S.numVertices → Fin T.numVertices} {ι' : Fin S.numVertices → Fin T'.numVertices}
    (hι : Injective ι) (hι' : Injective ι') (hmem : ∀ s ∈ S.faces, s.image ι ∈ T.faces)
    (hmem' : ∀ s ∈ S.faces, s.image ι' ∈ T'.faces)
    (happly : ∀ (y : S.complex.stdRealization) (z : T.complex.stdRealization),
      (∀ v, (z : Fin T.numVertices → ℝ) (ι v) = (y : Fin S.numVertices → ℝ) v) →
        T.toHomeomorph z = c (halfLineMk 0, S.toHomeomorph y))
    (happly' : ∀ (y : S.complex.stdRealization) (z : T'.complex.stdRealization),
      (∀ v, (z : Fin T'.numVertices → ℝ) (ι' v) = (y : Fin S.numVertices → ℝ) v) →
        T'.toHomeomorph z = c (halfLineMk 0, S.toHomeomorph y)) :
    ∃ (j : PrismSpace m Y → W) (σ : W → W)
      (π : Equiv.Perm (Fin T.numVertices)) (π' : Equiv.Perm (Fin T'.numVertices))
      (T₁ T₁' : TriangulationB W)
      (g₀ : Fin (S.numVertices + S.numVertices) → Fin T₁.numVertices)
      (g₀' : Fin (S.numVertices + S.numVertices) → Fin T₁'.numVertices)
      (g₁ : Fin T.numVertices → Fin T₁.numVertices)
      (g₁' : Fin T'.numVertices → Fin T₁'.numVertices),
      IsAmalgam (T₀ := prismCylinder (m := m) S) (T₁ := T.reindex π) T₁ j σ
        (Fin.natAdd S.numVertices) (fun u => π (ι u)) g₀ g₁ ∧
      IsAmalgam (T₀ := prismCylinder (m := m) S) (T₁ := T'.reindex π') T₁' j σ
        (Fin.natAdd S.numVertices) (fun u => π' (ι' u)) g₀' g₁' ∧
      T₁.IsOfClass (𝓡∂ (m + 1)) 1 ∧ T₁'.IsOfClass (𝓡∂ (m + 1)) 1 ∧
      (ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ σ ∧ Injective σ ∧
        ∀ (o : Manifold.Orientation (𝓡∂ (m + 1)) W) (y), o.PreservesAt o σ y) ∧
      (∀ (w : S.complex.stdRealization) (z : T₁.complex.stdRealization),
        (z : Fin T₁.numVertices → ℝ) = extend (g₀ ∘ Fin.castAdd S.numVertices) w.1 0 →
          T₁.toHomeomorph z = c (halfLineMk 0, S.toHomeomorph w)) ∧
      (∀ (w : S.complex.stdRealization) (z : T₁'.complex.stdRealization),
        (z : Fin T₁'.numVertices → ℝ) = extend (g₀' ∘ Fin.castAdd S.numVertices) w.1 0 →
          T₁'.toHomeomorph z = c (halfLineMk 0, S.toHomeomorph w)) ∧
      ∃ (h : Canon.PLHomeomorph T₁.complex T₁'.complex)
        (cc : C(T₁.complex.stdRealization, T₁'.complex.stdRealization)),
        (∀ y, (cc y : Fin T₁'.numVertices → ℝ) = h.toFun y) ∧
        ContinuousMap.HomotopicRel (T₁.toHomeomorph : C(T₁.complex.stdRealization, W))
          ((T₁'.toHomeomorph : C(T₁'.complex.stdRealization, W)).comp cc)
          (T₁.toHomeomorph ⁻¹' (𝓡∂ (m + 1)).boundary W) ∧
        ∀ y : S.complex.stdRealization, h.toFun (extend (g₀ ∘ Fin.castAdd S.numVertices)
            (y : Fin S.numVertices → ℝ) 0) =
          extend (g₀' ∘ Fin.castAdd S.numVertices) (y : Fin S.numVertices → ℝ) 0 := by
  have : IsManifold (𝓡∂ (m + 1)) 1 W := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨j, hj, hjinj, hjd, hjr, hjc⟩ := exists_cylinderEmbedding hloc hc
  obtain ⟨σ, -, hσ, hσinj, hσd, hσr, hσ0, -, -, -, -, hσo⟩ := Canon.exists_collarPushMap hloc hc
  obtain ⟨π, π', T₁, T₁', g₀, g₀', g₁, g₁', hA, hA', hT₁, hT₁', h⟩ :=
    exists_plHomeomorph_collared_of hloc hbd hj hjinj hjd hjr hjc hσ hσinj hσd hσr hσ0 hS hT hT'
      hι hι' hmem hmem' happly happly'
  exact ⟨j, σ, π, π', T₁, T₁', g₀, g₀', g₁, g₁', hA, hA', hT₁, hT₁', ⟨hσ, hσinj, hσo⟩, h⟩

end DefectTQFT

end
