/-
The model discs, the embeddings of planes and the marked discs against their sources.
-/
import Canon.Lemmas.FactorizationHomology.CornerPoint
import Canon.Lemmas.FactorizationHomology.MarkedLift
import Canon.Lemmas.FactorizationHomology.OrthantBoundary
import Canon.Lemmas.FactorizationHomology.PlaneJacobian
import Canon.Lemmas.FactorizationHomology.PlaneShrink
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.Manifold.Orientation.Descent

/-!
# Discs in surfaces

Ben-Zvi, Brochier and Jordan, *Integrating quantum groups over surfaces*, Section 2.1, build
surfaces from three discs, the plane, the half-plane and the quadrant, framed or oriented, with
their embeddings as morphisms; *Quantum character varieties and braided module categories*, Section
2.2, adds discs with a marked point and restricts to the discs without marked point. This file
proves how the discs of the library embed in each other, that its embeddings of planes are all of
them, and that its discs are the marked discs without marked point.

## Main results

* `Checks.Discs.nonempty_hom_disk_iff`: the plane embeds in the half-plane and this one in the
  quadrant, and there are no embeddings backwards.
* `Checks.Discs.existsUnique_toHom_eq`: `FactorizationHomology.Disk2Op.PlanesEmbedding` are all the
  embeddings of disjoint unions of planes.
* `Checks.Discs.image_disk2Op`: the discs are the marked discs without marked point, in the
  ∞-categories of discs and of marked discs.
-/

universe u

open CategoryTheory Simplicial Opposite Topology Set
open scoped ContDiff Manifold
open FactorizationHomology InfinityCat InfinityCat.OperadicNerve

namespace Checks.Discs

/-! ### The model discs -/

/-- The coordinate plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {σ τ : Finset (Fin 2)}

/-- The differential of the coordinates of a model disc is the identity. -/
theorem hasMFDerivAt_val (p : ModelDisk.{u} (Orthant σ)) :
    HasMFDerivAt (orthantCorners σ) 𝓘(ℝ, Plane)
      (fun x : ModelDisk.{u} (Orthant σ) => (ModelDisk.down x).val) p
      (ContinuousLinearMap.id ℝ Plane) := by
  have h := (ModelWithCorners.hasMFDerivAt (I := orthantCorners σ)
    (x := ModelDisk.down p)).comp p
    ((ModelDisk.contMDiff_down (orthantCorners σ) 1 p).mdifferentiableAt one_ne_zero).hasMFDerivAt
  rw [ModelDisk.mfderiv_down] at h
  exact h

/-- The coordinates of a model disc are smooth. -/
theorem contMDiff_val : ContMDiff (orthantCorners σ) 𝓘(ℝ, Plane) ∞
    fun x : ModelDisk.{u} (Orthant σ) => (ModelDisk.down x).val :=
  (ModelWithCorners.contMDiff (orthantCorners σ)).comp (ModelDisk.contMDiff_down _ ∞)

/-- A smooth map of the plane that restricts to a bijection from a model disc to an open part of
another one, with a smooth inverse, and whose differential is joined to the identity by invertible
maps, gives a morphism, framed or oriented. -/
theorem nonempty_hom_disk (s : Bool) (F G : Plane → Plane) (A : Set Plane) (hA : IsOpen A)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiffOn ℝ ∞ G A)
    (hFG : ∀ p, (∀ i ∈ σ, 0 ≤ p i) → (∀ i ∈ τ, 0 ≤ F p i) ∧ F p ∈ A ∧ G (F p) = p)
    (hGF : ∀ q ∈ A, (∀ i ∈ τ, 0 ≤ q i) → (∀ i ∈ σ, 0 ≤ G q i) ∧ F (G q) = q)
    (K : C(Plane × unitInterval, (Plane →L[ℝ] Plane)ˣ)) (hK₀ : ∀ p, (K (p, 0)).1 = fderiv ℝ F p)
    (hK₁ : ∀ p, K (p, 1) = 1) :
    Nonempty (Surface.disk.{u} s σ ⟶ Surface.disk.{u} s τ) := by
  let f : ModelDisk.{u} (Orthant σ) → ModelDisk.{u} (Orthant τ) := fun x =>
    ModelDisk.up ((orthantCorners τ).symm (F (ModelDisk.down x).val))
  let g : ModelDisk.{u} (Orthant τ) → ModelDisk.{u} (Orthant σ) := fun y =>
    ModelDisk.up ((orthantCorners σ).symm (G (ModelDisk.down y).val))
  have hfval : ∀ x, (ModelDisk.down (f x)).val = F (ModelDisk.down x).val := fun x =>
    (orthantCorners τ).right_inv (by
      rw [range_orthantCorners]
      exact (hFG _ (ModelDisk.down x).2).1)
  have hgval : ∀ y, (ModelDisk.down y).val ∈ A →
      (ModelDisk.down (g y)).val = G (ModelDisk.down y).val := fun y hy =>
    (orthantCorners σ).right_inv (by
      rw [range_orthantCorners]
      exact (hGF _ hy (ModelDisk.down y).2).1)
  have hsmooth : ContMDiff (orthantCorners σ) (orthantCorners τ) ∞ f :=
    (ModelDisk.contMDiff_up.{u} (orthantCorners τ) ∞).comp
      ((orthantCorners τ).contMDiffOn_symm.comp_contMDiff (hF.contMDiff.comp contMDiff_val)
        fun x => by
          rw [range_orthantCorners]
          exact (hFG _ (ModelDisk.down x).2).1)
  have hext : ∀ {ρ : Finset (Fin 2)} {x y : ModelDisk.{u} (Orthant ρ)},
      (ModelDisk.down x).val = (ModelDisk.down y).val → x = y := fun h =>
    ModelDisk.homeomorph.injective (Subtype.ext h)
  let Φ : PartialDiffeomorph (orthantCorners σ) (orthantCorners τ) (ModelDisk.{u} (Orthant σ))
      (ModelDisk.{u} (Orthant τ)) ∞ :=
    { toFun := f
      invFun := g
      source := univ
      target := {y | (ModelDisk.down y).val ∈ A}
      map_source' := fun x _ => by
        change (ModelDisk.down (f x)).val ∈ A
        rw [hfval]
        exact (hFG _ (ModelDisk.down x).2).2.1
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun x _ => by
        have h := hFG _ (ModelDisk.down x).2
        refine hext ((hgval _ ?_).trans ?_)
        · rw [hfval]
          exact h.2.1
        · rw [hfval]
          exact h.2.2
      right_inv' := fun y hy => hext ((hfval _).trans (by
        rw [hgval y hy]
        exact (hGF _ hy (ModelDisk.down y).2).2))
      open_source := isOpen_univ
      open_target := hA.preimage (Orthant.continuous_val.comp ModelDisk.continuous_down)
      contMDiffOn_toFun := hsmooth.contMDiffOn
      contMDiffOn_invFun := (ModelDisk.contMDiff_up.{u} (orthantCorners σ) ∞).comp_contMDiffOn
        ((orthantCorners σ).contMDiffOn_symm.comp
          (hG.contMDiffOn.comp contMDiff_val.contMDiffOn fun y hy => hy) fun y hy => by
            change G (ModelDisk.down y).val ∈ range (orthantCorners σ)
            rw [range_orthantCorners]
            exact (hGF _ hy (ModelDisk.down y).2).1) }
  have hinj : Function.Injective f := fun x y h => Φ.injOn (mem_univ x) (mem_univ y) h
  have hloc : IsLocalDiffeomorph (orthantCorners σ) (orthantCorners τ) ∞ f :=
    fun x => ⟨Φ, mem_univ x, fun _ _ => rfl⟩
  have hd : ∀ x, mfderiv (orthantCorners σ) (orthantCorners τ) f x =
      fderiv ℝ F (ModelDisk.down x).val := fun x => by
    have h1 := (hasMFDerivAt_val (f x)).comp x
      ((hsmooth x).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := (hF.differentiable (by simp) (ModelDisk.down x).val).hasFDerivAt.hasMFDerivAt.comp x
      (hasMFDerivAt_val x)
    have h3 : (fun y : ModelDisk.{u} (Orthant τ) => (ModelDisk.down y).val) ∘ f =
        F ∘ fun x : ModelDisk.{u} (Orthant σ) => (ModelDisk.down x).val := funext hfval
    rw [h3] at h1
    have h4 := hasMFDerivAt_unique h1 h2
    exact h4
  match s with
  | true =>
    exact ⟨⟨(⟨f, hsmooth.continuous⟩, ⟨fun q => K ((ModelDisk.down q.1).val, q.2),
      K.continuous.comp (((Orthant.continuous_val.comp ModelDisk.continuous_down).comp
        continuous_fst).prodMk continuous_snd)⟩), ⟨hinj, hloc⟩,
      fun p v => congrArg (fun L : Plane →L[ℝ] Plane => L v) ((hK₀ _).trans (hd p).symm),
      fun p => hK₁ _⟩⟩
  | false =>
    refine ⟨⟨⟨f, hsmooth.continuous⟩, ⟨hinj, hloc⟩, fun p => ?_⟩⟩
    refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl (hd p) ?_
    let γ : C(unitInterval, (Plane →L[ℝ] Plane)ˣ) :=
      ⟨fun t => K ((ModelDisk.down p).val, t), K.continuous.comp (Continuous.prodMk_right _)⟩
    have h := det_pos_of_units_path γ (hK₁ _)
    have h0 : (γ 0).1 = fderiv ℝ F (ModelDisk.down p).val := hK₀ _
    rwa [h0] at h

/-- The exponential of the coordinates in `τ` but not in `σ` embeds the model disc of `σ` in that
of `τ`. -/
theorem nonempty_hom_disk_of_subset (s : Bool) (h : σ ⊆ τ) :
    Nonempty (Surface.disk.{u} s σ ⟶ Surface.disk.{u} s τ) := by
  let a : Fin 2 → IncreasingMap := fun i =>
    if i ∈ τ \ σ then IncreasingMap.exp else IncreasingMap.id
  let b : Fin 2 → ℝ → ℝ := fun i => if i ∈ τ \ σ then Real.log else id
  have hF : ∀ p : Plane, ∀ i, PlaneMap.prod (a 0) (a 1) p i = a i (p i) := fun p i => by
    fin_cases i <;> rfl
  have hG : ∀ p : Plane, ∀ i, PlaneMap.prod (b 0) (b 1) p i = b i (p i) := fun p i => by
    fin_cases i <;> rfl
  have ha : ∀ i ∈ τ \ σ, ∀ x, a i x = Real.exp x := fun i hi x => by simp only [a, if_pos hi]; rfl
  have ha' : ∀ i ∉ τ \ σ, ∀ x, a i x = x := fun i hi x => by simp only [a, if_neg hi]; rfl
  have hb : ∀ i ∈ τ \ σ, ∀ x, b i x = Real.log x := fun i hi x => by simp only [b, if_pos hi]
  have hb' : ∀ i ∉ τ \ σ, ∀ x, b i x = x := fun i hi x => by simp only [b, if_neg hi]; rfl
  let d : Plane × unitInterval → Fin 2 → ℝ := fun q i =>
    (1 - (q.2 : ℝ)) * deriv (a i) (q.1 i) + q.2
  have hd : ∀ q i, d q i ≠ 0 := fun q i => (Surface.mix_pos ((a i).deriv_pos _) q.2).ne'
  have hdc : ∀ i, Continuous fun q => d q i := fun i => by
    have h1 : Continuous fun q : Plane × unitInterval => deriv (a i) (q.1 i) :=
      ((a i).contDiff.continuous_deriv (by simp)).comp
        ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous.comp continuous_fst)
    have h2 : Continuous fun q : Plane × unitInterval => (q.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub h2).mul h1).add h2
  refine nonempty_hom_disk s (PlaneMap.prod (a 0) (a 1)) (PlaneMap.prod (b 0) (b 1))
    (⋂ i ∈ τ \ σ, {q | 0 < q i})
    (isOpen_biInter_finset fun i _ => isOpen_lt continuous_const
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous)
    (PlaneMap.contDiff_prod (a 0).contDiff (a 1).contDiff) ?_ (fun p hp => ⟨fun i hi => ?_, ?_, ?_⟩)
    (fun q hq hq' => ⟨fun i hi => ?_, ?_⟩)
    ⟨fun q => Surface.diagUnit (d q) (hd q), Surface.continuous_diagUnit hd hdc⟩
    (fun p => ?_) fun p => Units.ext ?_
  · rw [contDiffOn_euclidean]
    intro i
    have hp : ContDiffOn ℝ ∞ (fun q : Plane => q i) (⋂ i ∈ τ \ σ, {q | 0 < q i}) :=
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff.contDiffOn
    refine ContDiffOn.congr (f := fun q : Plane => b i (q i)) ?_ fun q _ => hG q i
    by_cases hi : i ∈ τ \ σ
    · refine (hp.log fun q hq => ?_).congr fun q _ => hb i hi _
      exact (mem_iInter₂.1 hq i hi : 0 < q i).ne'
    · exact hp.congr fun q _ => hb' i hi _
  · rw [hF]
    by_cases hi' : i ∈ σ
    · rw [ha' i (by simp [hi'])]
      exact hp i hi'
    · rw [ha i (Finset.mem_sdiff.2 ⟨hi, hi'⟩)]
      exact (Real.exp_pos _).le
  · refine mem_iInter₂.2 fun i hi => ?_
    change 0 < PlaneMap.prod (a 0) (a 1) p i
    rw [hF, ha i hi]
    exact Real.exp_pos _
  · refine PiLp.ext fun i => ?_
    rw [hG, hF]
    by_cases hi : i ∈ τ \ σ
    · rw [ha i hi, hb i hi, Real.log_exp]
    · rw [ha' i hi, hb' i hi]
  · rw [hG, hb' i (by simp [hi])]
    exact hq' i (h hi)
  · refine PiLp.ext fun i => ?_
    rw [hF, hG]
    by_cases hi : i ∈ τ \ σ
    · rw [ha i hi, hb i hi, Real.exp_log (mem_iInter₂.1 hq i hi)]
    · rw [ha' i hi, hb' i hi]
  · rw [(PlaneMap.hasFDerivAt_prod ((a 0).hasDerivAt _) ((a 1).hasDerivAt _)).fderiv]
    change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Matrix.diagonal (d (p, 0))) = _
    refine congrArg (fun e => Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Matrix.diagonal e))
      (funext fun i => ?_)
    fin_cases i <;> simp [d]
  · change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Matrix.diagonal (d (p, 1))) = 1
    rw [show d (p, 1) = fun _ => (1 : ℝ) from funext fun i => by simp [d], Matrix.diagonal_one,
      map_one]

/-- The rotation by the angle `θ`, as a linear map. -/
noncomputable def rotCLM (θ : ℝ) : Plane →L[ℝ] Plane :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

/-- This linear map is the rotation of the plane by the angle `θ`. -/
theorem rotCLM_apply (θ : ℝ) (p : Plane) : rotCLM θ p = PlaneMap.rot θ p :=
  congrFun (PlaneMap.rot_eq_toEuclideanCLM θ).symm p

/-- The linear map of a rotation depends continuously on the angle. -/
theorem continuous_rotCLM : Continuous rotCLM := by
  refine (LinearMap.continuous_of_finiteDimensional
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).toAlgEquiv.toLinearMap).comp
      (g := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).toAlgEquiv.toLinearMap)
      (f := fun θ : ℝ => !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]) ?_
  fun_prop

/-- The rotation by the angle `θ`, as an invertible linear map. -/
noncomputable def rotUnit (θ : ℝ) : (Plane →L[ℝ] Plane)ˣ where
  val := rotCLM θ
  inv := rotCLM (-θ)
  val_inv := ContinuousLinearMap.ext fun p => by
    change rotCLM θ (rotCLM (-θ) p) = p
    rw [rotCLM_apply, rotCLM_apply]
    simpa using PlaneMap.rot_neg_rot (-θ) p
  inv_val := ContinuousLinearMap.ext fun p => by
    change rotCLM (-θ) (rotCLM θ p) = p
    rw [rotCLM_apply, rotCLM_apply, PlaneMap.rot_neg_rot]

/-- As an invertible linear map, too, a rotation depends continuously on the angle. -/
theorem continuous_rotUnit : Continuous rotUnit :=
  Units.continuous_iff.2 ⟨continuous_rotCLM, continuous_rotCLM.comp continuous_neg⟩

/-- A rotation that carries one model disc onto another is an embedding. -/
theorem nonempty_hom_disk_rot (s : Bool) (θ : ℝ)
    (hθ : ∀ p : Plane, (∀ i ∈ σ, 0 ≤ p i) ↔ ∀ i ∈ τ, 0 ≤ PlaneMap.rot θ p i) :
    Nonempty (Surface.disk.{u} s σ ⟶ Surface.disk.{u} s τ) := by
  have hr : ∀ p, PlaneMap.rot θ (PlaneMap.rot (-θ) p) = p := fun p => by
    simpa using PlaneMap.rot_neg_rot (-θ) p
  refine nonempty_hom_disk s (PlaneMap.rot θ) (PlaneMap.rot (-θ)) univ isOpen_univ
    (PlaneMap.contDiff_rot θ) (PlaneMap.contDiff_rot _).contDiffOn
    (fun p hp => ⟨(hθ p).1 hp, mem_univ _, PlaneMap.rot_neg_rot θ p⟩)
    (fun q _ hq => ⟨(hθ _).2 (by rwa [hr]), hr q⟩)
    ⟨fun q => rotUnit ((1 - (q.2 : ℝ)) * θ), continuous_rotUnit.comp (by fun_prop)⟩
    (fun p => ?_) fun p => Units.ext ?_
  · have h : PlaneMap.rot θ = rotCLM θ := funext fun q => (rotCLM_apply θ q).symm
    rw [h, ContinuousLinearMap.fderiv]
    change rotCLM ((1 - ((0 : unitInterval) : ℝ)) * θ) = _
    simp
  · refine ContinuousLinearMap.ext fun v => ?_
    change rotCLM ((1 - ((1 : unitInterval) : ℝ)) * θ) v = v
    rw [rotCLM_apply]
    simp [PlaneMap.rot_zero]

/-- A morphism of surfaces sends corners to corners. -/
theorem isCornerPoint_of_hom {s : Bool} {M N : Surface.{u} s} (f : M ⟶ N) {x : M}
    (hx : M.IsCornerPoint x) : N.IsCornerPoint (Surface.Hom.toContinuousMap f x) := by
  obtain ⟨Φ, hΦ, he⟩ := (Surface.Hom.isEmbedding f).2 x
  have h1 : Surface.Hom.toContinuousMap f x = Φ x := he hΦ
  rw [h1]
  have h2 : Φ.invFun (Φ x) = x := Φ.left_inv hΦ
  exact Surface.IsCornerPoint.of_isLocalDiffeomorphAt (f := Φ.invFun) (h2.symm ▸ hx)
    ⟨Φ.symm, Φ.map_source hΦ, fun _ _ => rfl⟩

/-- **The model discs.** Framed or oriented, the model disc with `k` nonnegative coordinates embeds
in the one with `l` exactly when `k ≤ l`: the plane embeds in the half-plane and this one in the
quadrant, and none of them embeds backwards. -/
theorem nonempty_hom_disk_iff (s : Bool) (σ τ : Finset (Fin 2)) :
    Nonempty (Surface.disk.{u} s σ ⟶ Surface.disk.{u} s τ) ↔ σ.card ≤ τ.card := by
  constructor
  · rintro ⟨f⟩
    by_contra hlt
    have key : ∀ σ τ : Finset (Fin 2), ¬ σ.card ≤ τ.card →
        (τ = ∅ ∧ σ.Nonempty) ∨ σ = Finset.univ ∧ τ ≠ Finset.univ := by decide
    rcases key σ τ hlt with ⟨rfl, i, hi⟩ | ⟨rfl, hτ⟩
    · exact ModelDisk.not_isBoundaryPoint_orthant_empty _
        ((Surface.Hom.isBoundaryPoint_iff f _).2 (ModelDisk.isBoundaryPoint_orthant_zero hi))
    · exact hτ (Finset.eq_univ_iff_forall.2 fun i =>
        ((isCornerPoint_of_hom f Surface.isCornerPoint_disk_zero).coord_eq_zero i).1)
  · intro h
    have h : σ ⊆ τ ∨ (σ = {0} ∧ τ = {1}) ∨ σ = {1} ∧ τ = {0} := by
      revert σ τ
      decide
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact nonempty_hom_disk_of_subset s h
    · exact nonempty_hom_disk_rot s (Real.pi / 2) fun p => by simp [PlaneMap.rot]
    · exact nonempty_hom_disk_rot s (-(Real.pi / 2)) fun p => by simp [PlaneMap.rot]

/-! ### The embeddings of planes -/

/-- A morphism from the plane to itself is, in coordinates, a smooth injective map with positive
Jacobian determinant. -/
theorem exists_planeHom_eq (f : Surface.plane.{u} false ⟶ Surface.plane.{u} false) :
    ∃ (F : Plane → Plane) (hF : ContDiff ℝ ∞ F) (hinj : Function.Injective F)
      (hdet : ∀ p, 0 < LinearMap.det (fderiv ℝ F p : Plane →ₗ[ℝ] Plane)),
      Surface.planeHom.{u} F hF hinj hdet = f := by
  let F : Plane → Plane := fun p =>
    ModelDisk.toPlane (Surface.Hom.toContinuousMap f (ModelDisk.ofPlane.{u} p))
  have hmap : ModelDisk.planeMap.{u} F = Surface.Hom.toContinuousMap f := rfl
  have hF : ContDiff ℝ ∞ F := ((ModelDisk.contMDiff_toPlane ∞).comp
    ((Surface.Hom.isEmbedding f).2.contMDiff.comp (ModelDisk.contMDiff_ofPlane ∞))).contDiff
  refine ⟨F, hF, fun p q h => ?_, fun p => ?_, Subtype.ext (ContinuousMap.ext fun x => rfl)⟩
  · exact congrArg ModelDisk.toPlane ((Surface.Hom.isEmbedding f).1 (congrArg ModelDisk.ofPlane h))
  · have h := Surface.det_mfderiv_pos false f (ModelDisk.ofPlane p)
    have e := ModelDisk.mfderiv_planeMap (hF.of_le (by simp)) (ModelDisk.ofPlane.{u} p)
    rw [hmap] at e
    exact lt_of_lt_of_eq h
      (congrArg (fun L : Plane →L[ℝ] Plane => LinearMap.det (L : Plane →ₗ[ℝ] Plane)) e)

/-- The morphisms of discs between families of planes that discard no plane are the embeddings
of planes. -/
theorem existsUnique_toHom_eq {m n : ℕ} (F : Disk2Op.planes.{u} m ⟶ Disk2Op.planes n)
    (hF : ∀ i, (Fam.Hom.index F i).isSome) :
    ∃! f : Disk2Op.PlanesEmbedding m n, f.toHom = F := by
  have h : ∀ i, ∃ (j : Fin n) (φ : Surface.plane.{u} false ⟶ Surface.plane.{u} false),
      F.1 i = Sum.inr ⟨j, φ⟩ := fun i => by
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hF i)
    obtain ⟨φ, hφ⟩ := Fam.Hom.exists_of_index_eq_some F hj
    exact ⟨j, φ, hφ⟩
  choose α φ hα using h
  choose g hg hinj hdet hφ using fun i => exists_planeHom_eq (φ i)
  refine ⟨⟨α, g, hg, hinj, hdet, fun i i' hii' hi p q e => ?_⟩, Subtype.ext (funext fun i => ?_),
    fun f hf => ?_⟩
  · have h1 := hα i'
    rw [← hi] at h1
    refine Set.disjoint_left.1 (F.2.2 i i' (α i) (φ i) (φ i') hii'.ne (hα i) h1)
      ⟨ModelDisk.ofPlane p, rfl⟩ ⟨ModelDisk.ofPlane q, ?_⟩
    rw [← hφ i, ← hφ i']
    exact congrArg ModelDisk.ofPlane e.symm
  · rw [hα i, ← hφ i]
    rfl
  · have h1 : ∀ i, f.index i = α i ∧ f.map i = g i := fun i => by
      have h2 := (congrArg (fun φ => φ.1 i) hf).trans (hα i)
      rw [← hφ i] at h2
      obtain ⟨hi, h3⟩ := Sigma.mk.inj (Sum.inr.inj h2)
      refine ⟨hi, funext fun p => ?_⟩
      exact congrArg (fun φ : Surface.plane.{u} false ⟶ Surface.plane.{u} false =>
        ModelDisk.toPlane ((Surface.forget false).map φ (ModelDisk.ofPlane p))) (eq_of_heq h3)
    exact Disk2Op.PlanesEmbedding.ext' (funext fun i => (h1 i).1) (funext fun i => (h1 i).2)

/-! ### The marked discs -/

open Mkd2Op MarkedPointSurface

/-- The marked surfaces without marked point, as a full part of the marked surfaces. -/
noncomputable def unmarkedPart : (Mkd2Op.{u}).1.Subcomplex :=
  fullSubcomplex (Mkd2Op.{u}).1 {S | ∀ i, ((family S.1).2 i).marks = ∅}

/-- A marked surface whose set of marked points is empty is the surface without marked point. -/
theorem unmarked_surface {X : MarkedPointSurface.{u}} (h : X.marks = ∅) :
    unmarked X.surface = X := by
  obtain ⟨S, M, hM⟩ := X
  obtain rfl : M = ∅ := h
  rfl

/-- Forgetting the marks of surfaces without marked point changes nothing. -/
theorem forgetMarks_app_unmarked {Δ : SimplexCategoryᵒᵖ} (x : (Mfld2Op.{u} false).1.obj Δ) :
    forgetMarks.app Δ (Mkd2Op.unmarked.app Δ x) = x := by
  refine EnrichedFunctor.ext _ (fun i => rfl) (fun i j => ?_)
  refine (Category.comp_id _).trans ?_
  ext d σ
  have key : ∀ (X Y : Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false))
      (a : Fin X.1) (c : Fam.Component X Y a),
      mapComponent (hC := MarkedPointSurface.continuous_comp.{u})
        (hC' := Surface.continuous_comp.{u} false) (U' := Surface.forget.{u} false)
        forgetMarksFunctor (mapComponent (hC := Surface.continuous_comp.{u} false)
          (hC' := MarkedPointSurface.continuous_comp.{u}) (U' := MarkedPointSurface.forget.{u})
          unmarkedFunctor c) = c := fun X Y a c => by rcases c with c | ⟨b, f⟩ <;> rfl
  exact ULift.ext _ _ (TopCat.hom_ext (ContinuousMap.ext fun t =>
    Subtype.ext (funext fun a => key _ _ a _)))

/-- A simplex of marked surfaces without marked point comes from surfaces. -/
theorem unmarked_app_forgetMarks {Δ : SimplexCategoryᵒᵖ} {x : (Mkd2Op.{u}).1.obj Δ}
    (hx : x ∈ unmarkedPart.{u}.obj Δ) :
    Mkd2Op.unmarked.app Δ (forgetMarks.app Δ x) = x := by
  refine Subtype.ext ?_
  have h := forgetMarks_app_unmarked (forgetMarks.app Δ x)
  obtain ⟨x, hc⟩ := x
  refine @CoherentNerve.eq_of_comp_eq _ _ _ _ _ _ _ _ _ _
    (fun A B => mono_toSSet_map_famFunctor A B) _ _ (funext fun i => ?_) h
  obtain ⟨⟨i⟩⟩ := i
  have m := hx (SimplexCategory.const ⦋0⦌ Δ.unop i)
  change ∀ a : Fin (x.obj ⟨⟨i⟩⟩).1, ((x.obj ⟨⟨i⟩⟩).2 a).marks = ∅ at m
  change (⟨(x.obj ⟨⟨i⟩⟩).1, fun a => unmarked ((x.obj ⟨⟨i⟩⟩).2 a).surface⟩ : Families.{u}) =
    x.obj ⟨⟨i⟩⟩
  exact Sigma.ext rfl (heq_of_eq (funext fun a => unmarked_surface (m a)))

/-- The surfaces have no marked point as marked surfaces. -/
theorem unmarked_app_mem {Δ : SimplexCategoryᵒᵖ} (x : (Mfld2Op.{u} false).1.obj Δ) :
    Mkd2Op.unmarked.app Δ x ∈ unmarkedPart.{u}.obj Δ :=
  fun _ _ => rfl

/-- A disjoint union of marked discs without marked point is a disjoint union of planes. -/
theorem isDiskUnion_surface {X : MarkedPointSurface.{u}} (h : MarkedPointSurface.IsDiskUnion X)
    (hX : X.marks = ∅) : X.surface.IsDiskUnion false := by
  obtain ⟨k, P, φ, hP, hd, hc⟩ := h
  have key : ∀ a, ∃ ψ : Surface.disk.{u} false ∅ ⟶ X.surface,
      Set.range (Surface.Hom.toContinuousMap ψ) =
        Set.range (MarkedPointSurface.forget.map (φ a)) := fun a => by
    generalize φ a = f
    rcases hP a with e | e <;> generalize P a = Y at f e <;> subst e
    · exact ⟨f.1, rfl⟩
    · have h0 := (f.2 (ModelDisk.ofPlane 0)).2 (Finset.mem_singleton_self _)
      exact absurd (hX.subset h0) (Finset.notMem_empty _)
  choose ψ hψ using key
  refine ⟨k, fun _ => ∅, ψ, fun _ => Finset.mem_singleton_self _, fun _ => trivial,
    fun a b hab => ?_, ?_⟩
  · have := hd hab
    simp only [Function.onFun] at this ⊢
    rwa [hψ, hψ]
  · exact (Set.iUnion_congr hψ).trans hc

/-- The discs are exactly the marked discs without marked point. -/
theorem image_disk2Op :
    (Disk2Op.{u} false false).image Mkd2Op.unmarked = Disk2MkdOp.{u} ⊓ unmarkedPart := by
  ext Δ x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun v i => isDiskUnion_unmarked (hy v i), unmarked_app_mem y⟩
  · rintro ⟨hd, hu⟩
    exact ⟨forgetMarks.app Δ x, fun v i => isDiskUnion_surface (hd v i) (hu v i),
      unmarked_app_forgetMarks hu⟩

end Checks.Discs
