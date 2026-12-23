import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Transport
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Taylor expansions in several variables

An expansion of a function of several variables in an algebra `R` along a point `h` writes it as a
combination of products of values at `h` of differential operators of the variables. A product of
maps of finite order has one, and any two give the same combination in every multilinear setting,
so the transport of multilinear maps between infinitesimally close points can be computed from
any expansion.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.IsExpansion`: expansions.
* `exists_isExpansion_prod`: existence.
* `IsExpansion.sum_smul_eq`: independence.
* `IsExpansion.trans`, `IsExpansion.map`, `IsExpansion.blocks`: composition.
-/

noncomputable section

universe u

open TensorProduct

namespace DerivedGeometry.SmoothCrystals

variable {k R B : Type u} [CommRing k] [CommRing R] [Algebra k R] [CommRing B]

/-- `(c, P)` expands `F` along `h`: `F r = ∑ i, c i * ∏ a, h (P i a (r a))`. -/
def IsExpansion {ι : Type*} [Fintype ι] {σ : Type*} [Fintype σ] (h : R → B) (F : (ι → R) → B)
    (c : σ → B) (P : σ → ι → operators k R R) : Prop :=
  ∀ r, F r = ∑ i, c i * ∏ a, h ((P i a).1 (r a))

/-- The composite of two operators of finite order. -/
def composeOperators (P Q : operators k R R) : operators k R R :=
  composeRight k R (toDifferentialOperator k R Q) P

@[simp]
theorem composeOperators_apply (P Q : operators k R R) (r : R) :
    (composeOperators P Q).1 r = P.1 (Q.1 r) :=
  rfl

section Independence

variable [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]

/-- A combination of products of operators vanishing on functions vanishes on every multilinear
map. -/
theorem sum_eq_zero_of_forall_prod_fin {σ : Type*} [Fintype σ] : ∀ {p : ℕ} {N : Type u}
    [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N] {N' : Type u}
    [AddCommGroup N'] [Module R N'] (c : σ → N) (P : σ → Fin p → operators k R R)
    (_ : ∀ r : Fin p → R, ∑ i, (∏ a, (P i a).1 (r a)) • c i = 0)
    (Φ : N →ₗ[R] MultilinearMap R (fun _ : Fin p => operators k R R) N'),
      ∑ i, Φ (c i) (P i) = 0 := by
  intro p
  induction p with
  | zero =>
    intro N _ _ _ _ N' _ _ c P h Φ
    have h₀ : ∑ i, c i = 0 := by simpa using h Fin.elim0
    have hP : ∀ i, P i = Fin.elim0 := fun i => funext fun a => a.elim0
    simp only [hP]
    rw [← sum_apply, ← map_sum, h₀, map_zero, zero_apply]
  | succ p ih =>
    intro N _ _ _ _ N' _ _ c P h Φ
    have key : ∀ r : Fin p → R,
        ∑ i, (∏ a : Fin p, (P i a.succ).1 (r a)) • (c i ⊗ₜ[R] P i 0) = 0 := by
      intro r
      refine (contract_bijective k R N).1 (LinearMap.ext fun r₀ => ?_)
      have := h (Fin.cons r₀ r)
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at this
      simp only [map_sum, map_smul, map_zero, LinearMap.zero_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, contractOn_tmul, smul_smul]
      simpa only [mul_comm] using this
    let Φ' : N ⊗[R] operators k R R →ₗ[R]
        MultilinearMap R (fun _ : Fin p => operators k R R) N' :=
      TensorProduct.lift
        { toFun := fun n => (Φ n).curryLeft
          map_add' := fun n n' => by ext; simp
          map_smul' := fun a n => by ext; simp }
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (ih (fun i => c i ⊗ₜ[R] P i 0) (fun i => Fin.tail (P i)) key Φ')
    change Φ (c i) (P i) = Φ (c i) (Fin.cons (P i 0) (Fin.tail (P i)))
    rw [Fin.cons_self_tail]

/-- The same for any finite set of variables. -/
theorem sum_eq_zero_of_forall_prod {ι σ : Type*} [Fintype ι] [Fintype σ] {N : Type u}
    [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N] {N' : Type u}
    [AddCommGroup N'] [Module R N'] (c : σ → N) (P : σ → ι → operators k R R)
    (h : ∀ r : ι → R, ∑ i, (∏ a, (P i a).1 (r a)) • c i = 0)
    (Φ : N →ₗ[R] MultilinearMap R (fun _ : ι => operators k R R) N') :
    ∑ i, Φ (c i) (P i) = 0 := by
  let e := Fintype.equivFin ι
  let Φ' := (MultilinearMap.domDomCongrLinearEquiv R R (operators k R R) N' e).toLinearMap ∘ₗ Φ
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (sum_eq_zero_of_forall_prod_fin c (fun i a => P i (e.symm a)) (fun r => ?_) Φ')
  · exact congrArg (Φ (c i)) (funext fun a => (congrArg (P i) (e.symm_apply_apply a)).symm)
  · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h (r ∘ e))
    rw [← e.symm.prod_comp fun a => (P i a).1 ((r ∘ e) a)]
    simp

variable {ι σ τ : Type*} [Fintype ι] [Fintype σ] [Fintype τ] [Algebra k B]
  {G : Type u} [AddCommGroup G] [Module B G]

/-- Two expansions of one function give the same combination of values of a multilinear map. -/
theorem IsExpansion.sum_smul_eq (h : R →ₐ[k] B) {F : (ι → R) → B} {c : σ → B}
    {P : σ → ι → operators k R R} {d : τ → B} {Q : τ → ι → operators k R R}
    (hP : IsExpansion h F c P) (hQ : IsExpansion h F d Q) :
    letI := Module.compHom G h.toRingHom
    ∀ Ψ : MultilinearMap R (fun _ : ι => operators k R R) G,
      ∑ i, c i • Ψ (P i) = ∑ i, d i • Ψ (Q i) := by
  let := h.toRingHom.toAlgebra
  let := Module.compHom G h.toRingHom
  intro Ψ
  have : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq fun x => (h.commutes x).symm
  have : IsScalarTower R B G := ⟨fun r b x => mul_smul (h r) b x⟩
  let Φ : B →ₗ[R] MultilinearMap R (fun _ : ι => operators k R R) G :=
    { toFun := fun b => b • Ψ
      map_add' := fun b b' => add_smul b b' Ψ
      map_smul' := fun r b => MultilinearMap.ext fun x => smul_assoc r b (Ψ x) }
  have key := sum_eq_zero_of_forall_prod (Sum.elim c fun i => - d i) (Sum.elim P Q) (fun r => ?_) Φ
  · rw [Fintype.sum_sum_type] at key
    simp only [Sum.elim_inl, Sum.elim_inr, Φ, LinearMap.coe_mk, AddHom.coe_mk,
      smul_apply, neg_smul, neg_apply, Finset.sum_neg_distrib] at key
    exact add_neg_eq_zero.1 key
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_prod, mul_neg, Finset.sum_neg_distrib]
    simp only [mul_comm _ (c _), mul_comm _ (d _)]
    exact add_neg_eq_zero.2 ((hP r).symm.trans (hQ r))

end Independence

/-- The identity operator in every variable expands the product of the values at `h`. -/
theorem isExpansion_refl {ι : Type*} [Fintype ι] (h : R → B) :
    IsExpansion (k := k) h (fun r : ι → R => ∏ a, h (r a)) (fun _ : Unit => 1)
      (fun _ _ => ⟨1, (mem_operators k R R).2 ⟨0, fun _ _ => rfl⟩⟩) := fun r => by
  simp

variable [Algebra k B]

/-- A product of maps of finite order has an expansion. -/
theorem exists_isExpansion_prod [∀ n, Module.Finite R (PrincipalParts k R n)]
    [∀ n, Module.Projective R (PrincipalParts k R n)] {ι : Type} [Fintype ι] [DecidableEq ι]
    (h : R →ₐ[k] B) (g : ι → R →ₗ[k] B)
    (hg : letI := h.toRingHom.toAlgebra
      haveI : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq fun x => (h.commutes x).symm
      ∀ a, g a ∈ operators k R B) :
    ∃ (σ : Type) (_ : Fintype σ) (c : σ → B) (P : σ → ι → operators k R R),
      IsExpansion h (fun r => ∏ a, g a (r a)) c P := by
  let := h.toRingHom.toAlgebra
  have : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq fun x => (h.commutes x).symm
  have hex : ∀ a, ∃ (p : ℕ) (c : Fin p → B) (P : Fin p → operators k R R),
      ∀ r, g a r = ∑ i, c i * h ((P i).1 r) := by
    intro a
    have ha := hg a
    rw [← (contract_bijective k R B).2] at ha
    obtain ⟨t, ht⟩ := ha
    obtain ⟨S, hS⟩ := TensorProduct.exists_finset (R := R) t
    refine ⟨S.card, fun i => (S.equivFin.symm i).1.1, fun i => (S.equivFin.symm i).1.2, fun r => ?_⟩
    rw [← DFunLike.congr_fun ht r, hS, ← Finset.sum_attach]
    simp only [map_sum, LinearMap.sum_apply, contractOn_tmul, Algebra.smul_def,
      RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← Finset.univ_eq_attach, ← S.equivFin.symm.sum_comp]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  choose p c P hP using hex
  refine ⟨∀ a, Fin (p a), inferInstance, fun i => ∏ a, c a (i a), fun i a => P a (i a), fun r => ?_⟩
  simp only [hP, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib]

variable {ι σ τ : Type*} [Fintype ι] [Fintype σ] [Fintype τ]

omit [Algebra k B] in
/-- Expansions compose along three points. -/
theorem IsExpansion.trans {f g : R → B} {F : (ι → R) → B} {c : σ → B}
    {P : σ → ι → operators k R R} {d : τ → B} {Q : τ → ι → operators k R R}
    (hP : IsExpansion g F c P) (hQ : IsExpansion f (fun r => ∏ a, g (r a)) d Q) :
    IsExpansion f F (fun i : σ × τ => c i.1 * d i.2)
      fun i a => composeOperators (Q i.2 a) (P i.1 a) := fun r => by
  rw [hP, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show ∏ a, g ((P i a).1 (r a)) = _ from hQ fun a => (P i a).1 (r a), Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => (mul_assoc _ _ _).symm

omit [Algebra k B] in
/-- Expansions map along maps of rings. -/
theorem IsExpansion.map {B' : Type u} [CommRing B'] (φ : B →+* B') {h : R → B} {F : (ι → R) → B}
    {c : σ → B} {P : σ → ι → operators k R R} (hP : IsExpansion h F c P) :
    IsExpansion (φ ∘ h) (φ ∘ F) (φ ∘ c) P := fun r => by
  simp [hP r, map_sum, map_mul, map_prod]

omit [Algebra k B] in
/-- Expansions of blocks of variables multiply to one of all the variables. -/
theorem IsExpansion.blocks {κ : Type*} [Fintype κ] [DecidableEq κ] {ρ : κ → Type*}
    [∀ j, Fintype (ρ j)] (e : (Σ j, ρ j) ≃ ι) {υ : κ → Type*} [∀ j, Fintype (υ j)] {h : R → B}
    {F : ∀ j, (ρ j → R) → B} {c : ∀ j, υ j → B} {P : ∀ j, υ j → ρ j → operators k R R}
    (hP : ∀ j, IsExpansion h (F j) (c j) (P j)) :
    IsExpansion h (fun r => ∏ j, F j fun a => r (e ⟨j, a⟩)) (fun i : ∀ j, υ j => ∏ j, c j (i j))
      fun i a => P (e.symm a).1 (i (e.symm a).1) (e.symm a).2 := fun r => by
  simp only [fun j => hP j fun a => r (e ⟨j, a⟩), Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_
  rw [← e.prod_comp, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun a _ => ?_
  rw [e.symm_apply_apply]

end DerivedGeometry.SmoothCrystals
