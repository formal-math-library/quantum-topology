import Canon.Geometry.Manifold.RiemannSurface.CanonicalMap

open Filter Set
open scoped LinearAlgebra.Projectivization

namespace RiemannSurface.ChiPhiSanity

section Canonical

/-- The form `f(z) dz` on the Riemann surface `ℂ` with its identity chart. -/
def formOf (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z) : MeromorphicOneForm ℂ where
  localForm _ := ⟨f, fun z _ => (hf z).meromorphicAt⟩
  pullback_eq := by
    rintro ⟨e, he⟩ ⟨e', he'⟩
    rw [chartedSpaceSelf_atlas] at he he'
    subst he he'
    exact Eventually.of_forall fun z => by simp

/-- Order and trailing coefficient of `f(z) dz` at `x` from a factorisation
`f(z) = (z - x)^n g(z)` with `g(x) ≠ 0`. -/
theorem order_trailing (f g : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z) (x : ℂ) (n : ℤ)
    (hg : AnalyticAt ℂ g x) (hgx : g x ≠ 0) (h : ∀ z, f z = (z - x) ^ n * g z) :
    (formOf f hf).order x = n ∧ meromorphicTrailingCoeffAt f x = g x := by
  have h' : f =ᶠ[nhdsWithin x {x}ᶜ] fun z => (z - x) ^ n • g z :=
    Eventually.of_forall fun z => by simpa using h z
  exact ⟨(meromorphicOrderAt_eq_int_iff (hf x).meromorphicAt).2 ⟨g, hg, hgx, h'⟩,
    hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hgx h'⟩

/-- `φ(P)` is the point with homogeneous coordinates `canonicalMapCoords ω P` when these are not
all zero. -/
theorem canonicalMap_eq {n : ℕ} (ω : Fin (n + 1) → MeromorphicOneForm ℂ) (P : ℂ)
    (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) (h : canonicalMapCoords ω P = v) :
    canonicalMap ω P = Projectivization.mk ℂ v hv := by
  subst h
  exact dif_pos hv

/-- The coefficients `1, z` of `dz, z dz`. -/
noncomputable def fA : Fin 2 → ℂ → ℂ := ![fun _ => 1, fun z => z]

/-- The coefficients `z², z` of `z² dz, z dz`. -/
noncomputable def fB : Fin 2 → ℂ → ℂ := ![fun z => z ^ 2, fun z => z]

theorem hA : ∀ i z, AnalyticAt ℂ (fA i) z :=
  Fin.forall_fin_two.2 ⟨fun _ => analyticAt_const, fun _ => analyticAt_id⟩

theorem hB : ∀ i z, AnalyticAt ℂ (fB i) z :=
  Fin.forall_fin_two.2 ⟨fun _ => analyticAt_id.pow 2, fun _ => analyticAt_id⟩

theorem coe_one_ne_coe_zero : ((1 : ℤ) : WithTop ℤ) ≠ ((0 : ℤ) : WithTop ℤ) :=
  fun h => one_ne_zero (WithTop.coe_inj.1 h)

theorem coe_two_ne_coe_one : ((2 : ℤ) : WithTop ℤ) ≠ ((1 : ℤ) : WithTop ℤ) :=
  fun h => by simpa using WithTop.coe_inj.1 h

/-- Source formula at a point that is no common zero: for `(dz, z dz)` on `ℂ`,
`φ(2) = (1 : 2)`, the values of the coefficients `1` and `z` at `2`.
Catalogue: nt-con-canonical-map. -/
theorem canonicalMap_dz_zdz_two :
    canonicalMap (fun j => formOf (fA j) (hA j)) 2 = Projectivization.mk ℂ ![1, 2] fun h => by
      simpa using congrFun h 0 := by
  obtain ⟨o0, t0⟩ := order_trailing (fA 0) (fun _ => 1) (hA 0) 2 0 analyticAt_const one_ne_zero
    fun z => by simp [fA]
  obtain ⟨o1, t1⟩ := order_trailing (fA 1) (fun z => z) (hA 1) 2 0 analyticAt_id two_ne_zero
    fun z => by simp [fA]
  have hm : (Finset.univ.inf fun j => (formOf (fA j) (hA j)).order 2) = ((0 : ℤ) : WithTop ℤ) :=
    have key : ∀ j : Fin 2, ((0 : ℤ) : WithTop ℤ) ≤ (formOf (fA j) (hA j)).order 2 :=
      Fin.forall_fin_two.2 ⟨o0.ge, o1.ge⟩
    le_antisymm ((Finset.inf_le (Finset.mem_univ 0)).trans_eq o0) (Finset.le_inf fun j _ => key j)
  have hc : ∀ i, canonicalMapCoords (fun j => formOf (fA j) (hA j)) 2 i =
      if (formOf (fA i) (hA i)).order 2 = ((0 : ℤ) : WithTop ℤ)
        then meromorphicTrailingCoeffAt (fA i) 2
        else 0 := fun i => by rw [← hm]; rfl
  refine canonicalMap_eq _ _ _ _ (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · rw [hc, if_pos o0, t0]
    rfl
  · rw [hc, if_pos o1, t1]
    rfl

/-- Forms of different orders at `P`: for `(dz, z dz)` on `ℂ`, `φ(0) = (1 : 0)`; the coordinate of
`z dz`, which vanishes at `0` to higher order than `dz`, is `0`, not its leading coefficient.
Catalogue: nt-con-canonical-map. -/
theorem canonicalMap_dz_zdz_zero :
    canonicalMap (fun j => formOf (fA j) (hA j)) 0 = Projectivization.mk ℂ ![1, 0] fun h => by
      simpa using congrFun h 0 := by
  obtain ⟨o0, t0⟩ := order_trailing (fA 0) (fun _ => 1) (hA 0) 0 0 analyticAt_const one_ne_zero
    fun z => by simp [fA]
  obtain ⟨o1, -⟩ := order_trailing (fA 1) (fun _ => 1) (hA 1) 0 1 analyticAt_const one_ne_zero
    fun z => by simp [fA]
  have hm : (Finset.univ.inf fun j => (formOf (fA j) (hA j)).order 0) = ((0 : ℤ) : WithTop ℤ) :=
    have key : ∀ j : Fin 2, ((0 : ℤ) : WithTop ℤ) ≤ (formOf (fA j) (hA j)).order 0 :=
      Fin.forall_fin_two.2 ⟨o0.ge, by rw [o1]; exact WithTop.coe_le_coe.2 zero_le_one⟩
    le_antisymm ((Finset.inf_le (Finset.mem_univ 0)).trans_eq o0) (Finset.le_inf fun j _ => key j)
  have hc : ∀ i, canonicalMapCoords (fun j => formOf (fA j) (hA j)) 0 i =
      if (formOf (fA i) (hA i)).order 0 = ((0 : ℤ) : WithTop ℤ)
        then meromorphicTrailingCoeffAt (fA i) 0
        else 0 := fun i => by rw [← hm]; rfl
  refine canonicalMap_eq _ _ _ _ (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · rw [hc, if_pos o0, t0]
    rfl
  · rw [hc, if_neg (by rw [o1]; exact coe_one_ne_coe_zero)]
    rfl

/-- Base point: `(z² dz, z dz)` on `ℂ` both vanish at `0`, and `φ(0) = (0 : 1)` (divide both by
`z`); evaluating the coefficients `z², z` at `0` gives no point of `ℙ¹(ℂ)`.
Catalogue: nt-con-canonical-map. -/
theorem canonicalMap_z2dz_zdz_zero :
    canonicalMap (fun j => formOf (fB j) (hB j)) 0 = Projectivization.mk ℂ ![0, 1] fun h => by
      simpa using congrFun h 1 := by
  obtain ⟨o0, -⟩ := order_trailing (fB 0) (fun _ => 1) (hB 0) 0 2 analyticAt_const one_ne_zero
    fun z => by simp [fB]
  obtain ⟨o1, t1⟩ := order_trailing (fB 1) (fun _ => 1) (hB 1) 0 1 analyticAt_const one_ne_zero
    fun z => by simp [fB]
  have hm : (Finset.univ.inf fun j => (formOf (fB j) (hB j)).order 0) = ((1 : ℤ) : WithTop ℤ) :=
    have key : ∀ j : Fin 2, ((1 : ℤ) : WithTop ℤ) ≤ (formOf (fB j) (hB j)).order 0 :=
      Fin.forall_fin_two.2 ⟨by rw [o0]; exact WithTop.coe_le_coe.2 one_le_two, o1.ge⟩
    le_antisymm ((Finset.inf_le (Finset.mem_univ 1)).trans_eq o1) (Finset.le_inf fun j _ => key j)
  have hc : ∀ i, canonicalMapCoords (fun j => formOf (fB j) (hB j)) 0 i =
      if (formOf (fB i) (hB i)).order 0 = ((1 : ℤ) : WithTop ℤ)
        then meromorphicTrailingCoeffAt (fB i) 0
        else 0 := fun i => by rw [← hm]; rfl
  refine canonicalMap_eq _ _ _ _ (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · rw [hc, if_neg (by rw [o0]; exact coe_two_ne_coe_one)]
    rfl
  · rw [hc, if_pos o1, t1]
    rfl

end Canonical

end RiemannSurface.ChiPhiSanity
