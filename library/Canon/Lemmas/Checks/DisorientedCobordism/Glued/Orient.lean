/-
Orientations of two surfaces at the points of a common boundary curve.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.Basic
import Canon.Lemmas.Checks.DisorientedCobordism.Glued.Smooth
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.OutwardMinimum

/-!
# Orientations at a common boundary curve

Two surfaces are glued along boundary curves.  If a curve is directed as the boundary of the one and
against the boundary of the other, the orientations of the two surfaces agree along it.

## Main result

* `ClarkMorrisonWalker.carriesOrientation_of_directedAlong`.
-/

open Set Filter Topology Function Module Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker

/-- Two bases of a plane with the same second vector and first vectors on different sides of it
have opposite orientations. -/
theorem orientation_eq_neg_of_sides {V : Type*} [AddCommGroup V] [Module ℝ V]
    {e f : Basis (Fin 2) ℝ V} (h1 : e 1 = f 1) {ℓ : V →ₗ[ℝ] ℝ} (h0 : ℓ (e 1) = 0)
    (he : 0 < ℓ (e 0)) (hf : ℓ (f 0) < 0) : f.orientation = -e.orientation := by
  have h2 := congrArg ℓ (e.sum_repr (f 0))
  rw [Fin.sum_univ_two, map_add, map_smul, map_smul, h0, smul_zero, add_zero, smul_eq_mul] at h2
  have h3 : e.det f < 0 := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp only [Basis.toMatrix_apply, ← h1, Basis.repr_self]
    simpa using neg_of_mul_neg_left (h2.trans_lt hf) he.le
  exact (e.orientation_ne_iff_eq_neg _).1 fun h =>
    ((e.orientation_eq_iff_det_pos f).1 h.symm).not_gt h3

/-- A function with a local minimum at a point and with differential not zero there decreases in the
outward directions. -/
theorem mfderiv_neg_of_isOutwardPointing {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 2) W] {f : W → ℝ} {p : W}
    (hf : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) f p) (hmin : ∀ᶠ x in 𝓝 p, f p ≤ f x)
    (hne : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f p ≠ 0) {v : TangentSpace (𝓡∂ 2) p}
    (hv : IsOutwardPointing (𝓡∂ 2) p v) : @id ℝ (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f p v) < 0 := by
  have h : (fun x => max (f p) (f x)) =ᶠ[𝓝 p] f := hmin.mono fun x hx => max_eq_right hx
  have h1 := h.mfderiv_eq (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ))
  have h2 := hv.mfderiv_neg (hf.congr_of_eventuallyEq h) (fun x => by simp) (h1 ▸ hne)
  rwa [h1] at h2

section Common

variable {A : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanHalfSpace 2) A]
  [IsManifold (𝓡∂ 2) ∞ A] {d : Khovanov.DisorientedManifold (𝓡∂ 2) A}
  {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 2) B]
  [IsManifold (𝓡∂ 2) ∞ B] {d' : Khovanov.DisorientedManifold (𝓡∂ 2) B}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Q]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {c₁ : EuclideanHalfSpace 1 × Q → A} {c₂ : EuclideanHalfSpace 1 × Q → B} {j₁ : A → X} {j₂ : B → X}

omit [IsManifold (𝓡∂ 2) ∞ A] [IsManifold (𝓡∂ 2) ∞ B] in
/-- At a common point of two glued surfaces there is a function on one side of its value on each
piece. -/
theorem exists_height_of_isGluedAlong (h : IsGluedAlong (𝓡∂ 2) (𝓡 1) c₁ c₂ j₁ j₂)
    (hc₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c₁)
    (hc₂ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c₂) {a : A} {b : B}
    (hab : j₁ a = j₂ b) :
    ∃ τ : X → ℝ, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) τ (j₁ a) ∧
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) τ (j₁ a) ≠ 0 ∧ τ (j₁ a) = 0 ∧
      (∀ᶠ x in 𝓝 a, τ (j₁ x) ≤ 0) ∧ ∀ᶠ x in 𝓝 b, 0 ≤ τ (j₂ x) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨q, rfl, rfl⟩ := (h.left_eq_right_iff a b).1 hab
  obtain ⟨ρ, hρ, hρc⟩ := h.exists_coordinates q
  refine ⟨fun x => (ρ x).1, (contMDiffAt_fst.comp _ hρ.contMDiffAt).mdifferentiableAt hn,
    fun h0 => ?_, ?_, hc₁.isOpenMap.nhds_le _ ?_, hc₂.isOpenMap.nhds_le _ ?_⟩
  · let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 1) :=
      mfderiv (𝓡∂ 2) (𝓘(ℝ, ℝ).prod (𝓡 1)) ρ (j₁ (c₁ (halfLineMk 0, q)))
    obtain ⟨v, hv⟩ := (hρ.mfderivToContinuousLinearEquiv hn).surjective
      ((1, 0) : ℝ × EuclideanSpace ℝ (Fin 1))
    have h1 := mfderiv_comp (j₁ (c₁ (halfLineMk 0, q))) (mdifferentiableAt_fst (I := 𝓘(ℝ, ℝ))
      (I' := 𝓡 1)) (hρ.mdifferentiableAt hn)
    have h2 := DFunLike.congr_fun (h1.symm.trans h0) v
    rw [mfderiv_fst] at h2
    exact one_ne_zero (α := ℝ) ((congrArg Prod.fst hv).symm.trans h2)
  · have h1 := hρc.self_of_nhds.1
    simp [h1, halfLineCoord_mk_of_nonneg le_rfl]
  · exact hρc.mono fun p hp =>
      (congrArg Prod.fst hp.1).trans_le (neg_nonpos.2 (halfLineCoord_nonneg _))
  · exact hρc.mono fun p hp => (halfLineCoord_nonneg _).trans_eq (congrArg Prod.fst hp.2).symm

/-- **Orientations at a common boundary point.**  If a common boundary curve is directed along the
boundary of the first piece and against that of the second, their orientations agree in the glued
surface. -/
theorem carriesOrientation_of_directedAlong (h : IsGluedAlong (𝓡∂ 2) (𝓡 1) c₁ c₂ j₁ j₂)
    (hc₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c₁)
    (hc₂ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c₂) {γ : ℝ → A} {γ' : ℝ → B} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t) (hγ' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ' t)
    (hj : ∀ᶠ s in 𝓝 t, j₁ (γ s) = j₂ (γ' s)) (hs : γ t ∉ d.seam) (hs' : γ' t ∉ d'.seam)
    (hd : DirectedAlong d (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ)) true)
    (hd' : DirectedAlong d' (γ' t) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ' t (1 : ℝ)) false)
    {o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    (ho : CarriesOrientation (E := EuclideanSpace ℝ (Fin 2)) (E' := EuclideanSpace ℝ (Fin 2))
      (d.orient (γ t) hs) o (mfderiv (𝓡∂ 2) (𝓡∂ 2) j₁ (γ t))) :
    CarriesOrientation (E := EuclideanSpace ℝ (Fin 2)) (E' := EuclideanSpace ℝ (Fin 2))
      (d'.orient (γ' t) hs') o (mfderiv (𝓡∂ 2) (𝓡∂ 2) j₂ (γ' t)) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨h1, hb1⟩ := h.contMDiffAt_and_bijective hc₁ (γ t)
  obtain ⟨h2, hb2⟩ := h.symm.contMDiffAt_and_bijective hc₂ (γ' t)
  obtain ⟨τ, hτ, hτ0, hτy, hτ1, hτ2⟩ := exists_height_of_isGluedAlong h hc₁ hc₂ hj.self_of_nhds
  have hy := hj.self_of_nhds
  let ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) τ (j₁ (γ t))
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) j₁ (γ t)
  let D' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) j₂ (γ' t)
  have e1 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (τ ∘ j₁) (γ t) (ℓ ∘L D) :=
    hτ.hasMFDerivAt.comp _ (h1.mdifferentiableAt hn).hasMFDerivAt
  have e2 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (τ ∘ j₂) (γ' t) (ℓ ∘L D') := by
    refine HasMFDerivAt.comp (γ' t) ?_ (h2.mdifferentiableAt hn).hasMFDerivAt
    rw [← hy]
    exact hτ.hasMFDerivAt
  have hℓ : ∀ {K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}, Surjective K →
      ℓ ∘L K ≠ 0 := fun hK h0 => hτ0 (ContinuousLinearMap.ext fun v => by
    obtain ⟨w, rfl⟩ := hK v
    exact DFunLike.congr_fun h0 w)
  have f1 : ∀ v, IsOutwardPointing (𝓡∂ 2) (γ t) v → 0 < ℓ (D v) := fun v hv => by
    have h3 := mfderiv_neg_of_isOutwardPointing e1.neg.mdifferentiableAt
      (hτ1.mono fun x hx => by simpa [hτy] using hx) (by
        rw [e1.neg.mfderiv]
        exact neg_ne_zero.2 (hℓ hb1.2)) hv
    rw [e1.neg.mfderiv] at h3
    exact neg_neg_iff_pos.1 h3
  have f2 : ∀ v, IsOutwardPointing (𝓡∂ 2) (γ' t) v → ℓ (D' v) < 0 := fun v hv => by
    have h3 := mfderiv_neg_of_isOutwardPointing e2.mdifferentiableAt
      (hτ2.mono fun x hx => by simpa [← hy, hτy] using hx) (by
        rw [e2.mfderiv]
        exact hℓ hb2.2) hv
    rw [e2.mfderiv] at h3
    exact h3
  have f3 : D (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ)) = D' (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ' t (1 : ℝ)) := by
    have h3 := mfderiv_comp t (h1.mdifferentiableAt hn) hγ
    have h4 := mfderiv_comp t (h2.mdifferentiableAt hn) hγ'
    have h5 : j₁ ∘ γ =ᶠ[𝓝 t] j₂ ∘ γ' := hj
    exact (DFunLike.congr_fun h3 1).symm.trans
      ((DFunLike.congr_fun h5.mfderiv_eq 1).trans (DFunLike.congr_fun h4 1))
  have f4 : ℓ (D (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ))) = 0 := by
    have h3 : (τ ∘ j₁) ∘ γ =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [hj, hγ.continuousAt.eventually hτ1, hγ'.continuousAt.eventually hτ2]
        with s h3 h4 h5
      exact le_antisymm h4 (h5.trans_eq (congrArg τ h3).symm)
    have h4 := (e1.comp t hγ.hasMFDerivAt).mfderiv
    exact (DFunLike.congr_fun (h4.symm.trans (h3.mfderiv_eq.trans mfderiv_const)) 1)
  obtain ⟨_, e, he0, he1, he⟩ := hd
  obtain ⟨_, f, hf0, hf1, hf⟩ := hd'
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofBijective (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) hb1
  let L' : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofBijective (D' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) hb2
  let e' : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := e
  let f' : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := f
  have key := orientation_eq_neg_of_sides (e := e'.map L) (f := f'.map L')
    (ℓ := (ℓ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ))
    ((congrArg D he1).trans (f3.trans (congrArg D' hf1).symm)) ((congrArg (ℓ ∘ D) he1).trans f4)
    (f1 _ he0) (f2 _ hf0)
  obtain ⟨A, hA, hAo⟩ := ho
  obtain rfl : A = L := LinearEquiv.ext hA
  refine ⟨L', fun _ => rfl, ?_⟩
  let r : Fin 2 ≃ Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
    finCongr finrank_euclideanSpace_fin.symm
  have hwa : d.orient (γ t) hs = _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) r
      e'.orientation := (he.2 rfl).symm.trans (e'.orientation_reindex r)
  have hwb : d'.orient (γ' t) hs' = -_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) r
      f'.orientation := by
    rw [← f'.orientation_reindex]
    exact ((f'.reindex r).orientation_ne_iff_eq_neg _).1 fun h => Bool.false_ne_true (hf.1 h.symm)
  rw [hwa, Orientation.reindex_finCongr_self, ← Orientation.reindex_map_apply,
    ← Basis.orientation_map] at hAo
  rw [hwb, Orientation.reindex_finCongr_self, _root_.Orientation.map_neg,
    ← Orientation.reindex_map_apply, ← Basis.orientation_map, key, _root_.Orientation.reindex_neg]
  exact (neg_neg (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) r
    (e'.map L).orientation)).trans hAo

end Common

end ClarkMorrisonWalker
