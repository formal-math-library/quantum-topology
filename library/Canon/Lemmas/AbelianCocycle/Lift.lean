import Canon.GroupCohomology.AbelianCocycle
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Every quadratic form is the diagonal of an abelian 3-cocycle

For an abelian group `A` and a divisible abelian group `M`, every quadratic form `q : A → M` is
`a ↦ c (a, a)` for some abelian 3-cocycle `(ω, c)`: the surjectivity half of the theorem of
Eilenberg and Mac Lane.

The form is pulled back to the free abelian group `F` on the underlying set of `A`, where it is
the diagonal of a bilinear form `β`.  On the subgroup `R` of relations `β` is alternating.  An
alternating form on `R` is `γ - γᵗ` for a bilinear form `γ` on all of `F`, as `R ⊗ R → F ⊗ F` is
injective and `M` is an injective `ℤ`-module, so `β` can be made to vanish on `R × R` without
changing its diagonal.  For a set-theoretic section `s : A → F` with
`r (a, b) = s a + s b - s (a + b)` the pair `ω (a, b, d) = β (s d, r (a, b))`,
`c (a, b) = β (s a, s b)` is then an abelian 3-cocycle.

## Main results

* `BilinearLift.exists_sub_flip_eq_on_submodule`: an alternating bilinear map on a submodule of
  a free `ℤ`-module with divisible values is antisymmetrised from the whole module.
* `BilinearLift.exists_diag_eq_and_vanish_on_ker`: the pullback of a quadratic form to a free
  abelian group is the diagonal of a bilinear form vanishing on pairs of relations.
* `groupCohomology.exists_isAbelianMulCocycle₃_diag_eq`: every quadratic form with divisible
  values is the diagonal of an abelian 3-cocycle.
-/

open TensorProduct

namespace BilinearLift

variable {V M : Type*} [AddCommGroup V] [AddCommGroup M]

/-- An alternating bilinear map on a free `ℤ`-module is `γ - γᵗ`, with `γ` its upper triangle in
an ordered basis. -/
theorem exists_sub_flip_eq_of_basis {ι : Type*} [LinearOrder ι] (v : Module.Basis ι ℤ V)
    (α : V →ₗ[ℤ] V →ₗ[ℤ] M) (hα : ∀ x, α x x = 0) :
    ∃ γ : V →ₗ[ℤ] V →ₗ[ℤ] M, γ - γ.flip = α := by
  have hanti : ∀ x y, α y x = -α x y := fun x y => by
    have h := hα (x + y)
    simp only [map_add, LinearMap.add_apply, hα, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  refine ⟨v.constr ℕ fun i => v.constr ℕ fun j => if i < j then α (v i) (v j) else 0,
    v.ext fun i => v.ext fun j => ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.flip_apply, Module.Basis.constr_basis]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.asymm]
  · simp [hα]
  · simp [h, h.asymm, hanti (v j) (v i)]

/-- An alternating bilinear map on a torsion-free abelian group kills every symmetric tensor. -/
theorem lift_eq_zero_of_comm_eq [Module.IsTorsionFree ℤ V] (α : V →ₗ[ℤ] V →ₗ[ℤ] M)
    (hα : ∀ x, α x x = 0) (t : V ⊗[ℤ] V) (ht : TensorProduct.comm ℤ V V t = t) :
    TensorProduct.lift α t = 0 := by
  classical
  obtain ⟨N₁, N₂, _, _, hN⟩ :=
    TensorProduct.exists_finite_submodule_of_setFinite {t} (Set.finite_singleton t)
  let N : Submodule ℤ V := N₁ ⊔ N₂
  have : Module.Finite ℤ N := inferInstance
  have : Module.Free ℤ N := Module.free_of_finite_type_torsion_free'
  let ι : N ⊗[ℤ] N →ₗ[ℤ] V ⊗[ℤ] V := TensorProduct.map N.subtype N.subtype
  have hι : Function.Injective ι := TensorProduct.map_injective_of_flat_flat _ _
    N.subtype_injective N.subtype_injective
  obtain ⟨u, hu⟩ := hN (Set.mem_singleton t)
  let t' : N ⊗[ℤ] N :=
    TensorProduct.map (Submodule.inclusion le_sup_left) (Submodule.inclusion le_sup_right) u
  have ht' : ι t' = t := by
    rw [← hu]
    exact (LinearMap.congr_fun (TensorProduct.map_comp N.subtype N.subtype
      (Submodule.inclusion (le_sup_left : N₁ ≤ N))
      (Submodule.inclusion (le_sup_right : N₂ ≤ N))).symm u)
  have hsymm : TensorProduct.comm ℤ N N t' = t' := by
    apply hι
    rw [ht']
    refine Eq.trans ?_ (congrArg (TensorProduct.comm ℤ V V) ht' |>.trans ht)
    exact TensorProduct.map_comm _ _ _
  let b := Module.Free.chooseBasis ℤ N
  let : LinearOrder (Module.Free.ChooseBasisIndex ℤ N) := linearOrderOfSTO WellOrderingRel
  obtain ⟨γ, hγ⟩ := exists_sub_flip_eq_of_basis b (α.compl₁₂ N.subtype N.subtype) fun x => hα x
  have hlift : ∀ z, TensorProduct.lift α (ι z) =
      TensorProduct.lift γ z - TensorProduct.lift γ (TensorProduct.comm ℤ N N z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']; abel
    | tmul x y =>
      have h := congr($hγ x y)
      simp only [LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.compl₁₂_apply] at h
      change α (N.subtype x) (N.subtype y) = γ x y - γ y x
      exact h.symm
  rw [← ht', hlift, hsymm, sub_self]

/-- An alternating bilinear map, with values in a divisible group, on a submodule `R` of a free
`ℤ`-module `V` is the restriction of `γ - γᵗ` for a bilinear map `γ` on all of `V`. -/
theorem exists_sub_flip_eq_on_submodule [Module.Free ℤ V] [DivisibleBy M ℤ] (R : Submodule ℤ V)
    (α : R →ₗ[ℤ] R →ₗ[ℤ] M) (hα : ∀ x, α x x = 0) :
    ∃ γ : V →ₗ[ℤ] V →ₗ[ℤ] M, ∀ x y : R, γ x y - γ y x = α x y := by
  let ι : R ⊗[ℤ] R →ₗ[ℤ] V ⊗[ℤ] V := TensorProduct.map R.subtype R.subtype
  have hι : Function.Injective ι := TensorProduct.map_injective_of_flat_flat _ _
    R.subtype_injective R.subtype_injective
  let Ψ : R ⊗[ℤ] R →+ V ⊗[ℤ] V :=
    AddMonoidHom.mk' (fun t => ι (t - TensorProduct.comm ℤ R R t)) fun s t => by
      rw [← map_add, map_add (TensorProduct.comm ℤ R R)]
      congr 1
      abel
  have hker : Ψ.ker ≤ (TensorProduct.lift α).toAddMonoidHom.ker := fun t ht => by
    have h : t - TensorProduct.comm ℤ R R t = 0 := hι (ht.trans (map_zero ι).symm)
    exact lift_eq_zero_of_comm_eq α hα t (sub_eq_zero.mp h).symm
  obtain ⟨g, hg⟩ := (Module.Baer.of_divisible M).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift Ψ) (QuotientAddGroup.kerLift_injective Ψ)
    (QuotientAddGroup.lift Ψ.ker (TensorProduct.lift α).toAddMonoidHom hker)
  refine ⟨LinearMap.mk₂ ℤ (fun x y => g (x ⊗ₜ y)) (fun _ _ _ => by rw [add_tmul, map_add])
    (fun n x y => by rw [← TensorProduct.smul_tmul', map_zsmul])
    (fun _ _ _ => by rw [tmul_add, map_add])
    (fun n x y => by rw [TensorProduct.tmul_smul, map_zsmul]), fun x y => ?_⟩
  have h : g (Ψ (x ⊗ₜ[ℤ] y)) = α x y := DFunLike.congr_fun hg (QuotientAddGroup.mk (x ⊗ₜ[ℤ] y))
  rw [← h]
  exact (map_sub g _ _).symm.trans (congrArg g ((map_sub ι (x ⊗ₜ[ℤ] y) (y ⊗ₜ[ℤ] x)).symm))

variable {A : Type*} [AddCommGroup A]

/-- For a quadratic form `q` on an abelian group `A` with divisible values there is a bilinear
form on the free abelian group on `A` whose diagonal is `q` composed with the projection to `A`
and which vanishes when both arguments are relations. -/
theorem exists_diag_eq_and_vanish_on_ker [DivisibleBy M ℤ] (q : A → M)
    (hneg : ∀ a, q (-a) = q a)
    (hb : ∀ a b d, q (a + b + d) - q (a + b) - q d =
      (q (a + d) - q a - q d) + (q (b + d) - q b - q d)) :
    ∃ β : (A →₀ ℤ) →ₗ[ℤ] (A →₀ ℤ) →ₗ[ℤ] M,
      (∀ x, β x x = q (Finsupp.linearCombination ℤ id x)) ∧
      ∀ x y, Finsupp.linearCombination ℤ (id : A → A) x = 0 →
        Finsupp.linearCombination ℤ (id : A → A) y = 0 → β x y = 0 := by
  classical
  have q0 : q 0 = 0 := by
    have h := hb 0 0 0
    simp only [add_zero, sub_self, zero_sub] at h
    exact neg_eq_zero.mp (left_eq_add.mp h)
  have q2 : ∀ a, q (a + a) - q a - q a = q a + q a := fun a => by
    have h := hb a a (-a)
    simp only [add_neg_cancel_right, add_neg_cancel, q0, hneg] at h
    linear_combination (norm := abel) -h
  let π : (A →₀ ℤ) →ₗ[ℤ] A := Finsupp.linearCombination ℤ id
  have hπ : ∀ a, π (Finsupp.single a 1) = a := fun a => by simp [π]
  let b : A →+ A →+ M := AddMonoidHom.mk'
    (fun a => AddMonoidHom.mk' (fun d => q (a + d) - q a - q d) fun d d' => by
      have h := hb d d' a
      rw [add_comm a d, add_comm a d', add_comm a (d + d')]
      linear_combination (norm := abel) h)
    fun a a' => AddMonoidHom.ext fun d => hb a a' d
  have hbdef : ∀ a d, b a d = q (a + d) - q a - q d := fun _ _ => rfl
  let : LinearOrder A := linearOrderOfSTO WellOrderingRel
  let v : Module.Basis A ℤ (A →₀ ℤ) := Finsupp.basisSingleOne
  let β₀ : (A →₀ ℤ) →ₗ[ℤ] (A →₀ ℤ) →ₗ[ℤ] M :=
    v.constr ℕ fun i => v.constr ℕ fun j => if i < j then b i j else if i = j then q i else 0
  have hβ₀ : ∀ i j, β₀ (v i) (v j) = if i < j then b i j else if i = j then q i else 0 :=
    fun i j => by simp only [β₀, Module.Basis.constr_basis]
  have hv : ∀ i, π (v i) = i := fun i => by simp [v, hπ]
  let bπ : (A →₀ ℤ) →ₗ[ℤ] (A →₀ ℤ) →ₗ[ℤ] M :=
    LinearMap.mk₂ ℤ (fun x y => b (π x) (π y)) (fun _ _ _ => by simp)
      (fun _ _ _ => by simp [AddMonoidHom.map_zsmul]) (fun _ _ _ => by simp)
      (fun _ _ _ => by simp [map_zsmul])
  have hflip : β₀ + β₀.flip = bπ := v.ext fun i => v.ext fun j => by
    simp only [LinearMap.add_apply, LinearMap.flip_apply, hβ₀, bπ, LinearMap.mk₂_apply, hv]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.asymm, h.ne']
    · simp [hbdef, q2]
    · simp only [h.asymm, h.ne', h, if_false, if_true, zero_add, hbdef, add_comm i j]
      abel
  have hpol : ∀ x y, β₀ x y + β₀ y x = b (π x) (π y) := fun x y => congr($hflip x y)
  have hdiag : ∀ x, β₀ x x = q (π x) := by
    let d : (A →₀ ℤ) →+ M := AddMonoidHom.mk' (fun x => β₀ x x - q (π x)) fun x y => by
      have h := hpol x y
      rw [hbdef] at h
      simp only [map_add β₀, LinearMap.add_apply, map_add]
      linear_combination (norm := abel) h
    have hd : d = 0 := Finsupp.addHom_ext' fun a => AddMonoidHom.ext_int <| by
      show β₀ (v a) (v a) - q (π (v a)) = 0
      simp [hβ₀, hv]
    exact fun x => sub_eq_zero.mp (DFunLike.congr_fun hd x)
  obtain ⟨γ, hγ⟩ := exists_sub_flip_eq_on_submodule π.ker
    (β₀.compl₁₂ π.ker.subtype π.ker.subtype) fun x => by
      simp [hdiag, LinearMap.mem_ker.mp x.2, q0]
  refine ⟨β₀ - (γ - γ.flip), fun x => by simp [hdiag, π], fun x y hx hy => ?_⟩
  have h := hγ ⟨x, hx⟩ ⟨y, hy⟩
  simp only [LinearMap.compl₁₂_apply, Submodule.subtype_apply] at h
  simp [h]

end BilinearLift

namespace groupCohomology

/-- Every quadratic form on an abelian group with values in a divisible abelian group is the
diagonal `a ↦ c (a, a)` of an abelian 3-cocycle `(ω, c)`. -/
theorem exists_isAbelianMulCocycle₃_diag_eq {A M : Type*} [CommGroup A] [CommGroup M]
    (hdiv : ∀ (x : M) (n : ℕ), n ≠ 0 → ∃ y, y ^ n = x) (q : A → M)
    (hinv : ∀ a, q a⁻¹ = q a)
    (hb : ∀ a b d, q (a * b * d) / (q (a * b) * q d) =
      q (a * d) / (q a * q d) * (q (b * d) / (q b * q d))) :
    ∃ (ω : A → A → A → M) (c : A → A → M),
      IsAbelianMulCocycle₃ ω c ∧ ∀ a, c a a = q a := by
  have hnat : ∀ {n : ℕ}, n ≠ 0 → Function.Surjective fun x : Additive M => n • x := fun hn x =>
    let ⟨y, hy⟩ := hdiv x.toMul _ hn
    ⟨Additive.ofMul y, congrArg Additive.ofMul hy⟩
  let : DivisibleBy (Additive M) ℕ := divisibleByOfSMulRightSurj _ _ hnat
  let : DivisibleBy (Additive M) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨β, hdiag, hker⟩ := BilinearLift.exists_diag_eq_and_vanish_on_ker
    (fun a : Additive A => Additive.ofMul (q a.toMul))
    (fun a => congrArg Additive.ofMul (hinv a.toMul)) fun a b d => by
      have h := congrArg Additive.ofMul (hb a.toMul b.toMul d.toMul)
      simp only [ofMul_mul, ofMul_div] at h
      simp only [toMul_add]
      linear_combination (norm := abel) h
  let π : (Additive A →₀ ℤ) →ₗ[ℤ] Additive A := Finsupp.linearCombination ℤ id
  let s : A → (Additive A →₀ ℤ) := fun a => Finsupp.single (Additive.ofMul a) 1
  have hs : ∀ a, π (s a) = Additive.ofMul a := fun a => by simp [π, s]
  let r : A → A → (Additive A →₀ ℤ) := fun a b => s a + s b - s (a * b)
  have hr : ∀ a b, π (r a b) = 0 := fun a b => by simp [r, hs]
  have hrcomm : ∀ a b, r a b = r b a := fun a b => by simp [r, mul_comm a b, add_comm (s a)]
  have hrcoc : ∀ a b d, r a b + r (a * b) d = r b d + r a (b * d) := fun a b d => by
    simp only [r, mul_assoc]; abel
  -- `β` is antisymmetric between a relation and any element
  have hskew : ∀ x a b, β x (r a b) + β (r a b) x = 0 := fun x a b => by
    have h := hdiag (x + r a b)
    rw [map_add (Finsupp.linearCombination ℤ id), hr, add_zero, ← hdiag x] at h
    simp only [map_add, LinearMap.add_apply, hker _ _ (hr a b) (hr a b), add_zero] at h
    linear_combination (norm := abel) h
  refine ⟨fun a b d => (β (s d) (r a b)).toMul, fun a b => (β (s a) (s b)).toMul,
    ⟨fun a b d e => ?_, fun a b d => ?_, fun a b d => ?_⟩, fun a => ?_⟩
  · apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_toMul]
    have h₁ := congrArg (β (s e)) (hrcoc a b d)
    simp only [map_add] at h₁
    have h₂ : β (s (d * e)) (r a b) = β (s d) (r a b) + β (s e) (r a b) := by
      have h := hker (r d e) (r a b) (hr d e) (hr a b)
      simp only [r, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h ⊢
      linear_combination (norm := abel) -h
    linear_combination (norm := abel) h₁ + h₂
  · apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_toMul, hrcomm b a]
    simp only [r, map_add, map_sub]
    abel
  · apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_toMul, hrcomm d a]
    have h := hskew (s d) a b
    simp only [r, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h ⊢
    linear_combination (norm := abel) -h
  · have h := hdiag (s a)
    change _ = Additive.ofMul (q (π (s a)).toMul) at h
    rw [hs] at h
    exact congrArg Additive.toMul h

end groupCohomology
