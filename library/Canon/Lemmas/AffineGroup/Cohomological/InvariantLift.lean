/-
Semi-invariants become invariants on a twisted Laurent extension.
-/
import Canon.Lemmas.AffineGroup.Cohomological.Localization
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# From semi-invariants to invariants

Let `qᵢ` be nonzero semi-invariants of a comodule algebra `A` of weights `uᵢ`. On the Laurent
extension `A[tᵢ, tᵢ⁻¹]`, with `tᵢ` of weight `uᵢ⁻¹`, the products `qᵢ tᵢ` are invariant. They
still generate the unit ideal if the `qᵢ` do, their localisations inherit total integrals, and a
normalised invariant functional on `A` extends by the constant coefficient.

## Main results

* `RightComodule.IsAlgebraCoaction.exists_invariant_lift`: the extension.
-/

noncomputable section

open TensorProduct

universe u

namespace RightComodule.IsAlgebraCoaction

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  {P : RightComodule k H A} (hP : P.IsAlgebraCoaction)

/-- The weight of a nonzero semi-invariant is group-like. -/
theorem comul_eq_tmul_self_of_coact_eq {q : A} (hq : q ≠ 0) {u : H} (hu : P.coact q = q ⊗ₜ u) :
    Coalgebra.comul (R := k) u = u ⊗ₜ u ∧ Coalgebra.counit (R := k) u = 1 := by
  have hinj : ∀ (X : Type u) [AddCommGroup X] [Module k X] (x y : X),
      q ⊗ₜ[k] x = q ⊗ₜ[k] y → x = y := fun X _ _ x y hxy ↦ by
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero k hq
    have := congrArg (fun z ↦ TensorProduct.lid k X (f.rTensor X z)) hxy
    simpa [hf] using this
  constructor
  · refine hinj _ _ _ ?_
    have h := P.assoc_rTensor_coact q
    rw [hu, LinearMap.rTensor_tmul, hu, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul] at h
    exact h.symm
  · have h := P.rid_lTensor_counit_coact q
    rw [hu, LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h
    by_contra hne
    apply hq
    have h' : (Coalgebra.counit (R := k) u - 1) • q = 0 := by rw [sub_smul, h, one_smul, sub_self]
    exact (smul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hne)

variable {ι : Type} [Fintype ι]

omit hP in
/-- The monomials, tensored with their weights. -/
private def weight (u : ι → Hˣ) :
    Multiplicative (ι → ℤ) →* AddMonoidAlgebra A (ι → ℤ) ⊗[k] H where
  toFun e := AddMonoidAlgebra.single e.toAdd (1 : A) ⊗ₜ ↑(∏ i, u i ^ (-(e.toAdd i)))
  map_one' := by simp [Algebra.TensorProduct.one_def, AddMonoidAlgebra.one_def]
  map_mul' a b := by
    simp [Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.single_mul_single,
      zpow_add, Finset.prod_mul_distrib, mul_comm]

include hP in
/-- Semi-invariants with total integrals give invariants with total integrals on a Laurent
extension. -/
theorem exists_invariant_lift (q : ι → A) (hq₀ : ∀ i, q i ≠ 0)
    (hq : ∀ i, P.IsSemiInvariant (q i)) (hspan : Ideal.span (Set.range q) = ⊤)
    (hφ : ∀ i, ∃ φ : H →ₗ[k] Localization.Away (q i),
      (hP.away (Localization.Away (q i)) (q i) (hq i)).IsTotalIntegral φ)
    (ψ : A →ₗ[k] k) (hψ₁ : ψ 1 = 1)
    (hψ : ∀ a, TensorProduct.lid k H (ψ.rTensor H (P.coact a)) = ψ a • (1 : H)) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra k A') (P' : RightComodule k H A')
      (hP' : P'.IsAlgebraCoaction) (ψ' : A' →ₗ[k] k) (r : ι → A'),
      ψ' 1 = 1 ∧
      (∀ a, TensorProduct.lid k H (ψ'.rTensor H (P'.coact a)) = ψ' a • (1 : H)) ∧
      (∀ i, P'.coact (r i) = r i ⊗ₜ 1) ∧ Ideal.span (Set.range r) = ⊤ ∧
      ∀ i, ∃ (hr : P'.IsSemiInvariant (r i)) (φ : H →ₗ[k] Localization.Away (r i)),
        (hP'.away (Localization.Away (r i)) (r i) hr).IsTotalIntegral φ := by
  classical
  choose u hu hqu using fun i ↦ hq i
  let v : ι → Hˣ := fun i ↦ (hu i).unit
  let A' := AddMonoidAlgebra A (ι → ℤ)
  let w : (ι → ℤ) → H := fun e ↦ ↑(∏ i, v i ^ (-(e i)))
  let ι₀ : A →ₐ[k] A' := AddMonoidAlgebra.singleZeroAlgHom
  have hι₀ : ∀ x, ι₀ x = AddMonoidAlgebra.single 0 x := fun _ ↦ rfl
  let ρ : A' →ₐ[k] A' ⊗[k] H := AddMonoidAlgebra.liftNCAlgHom
    ((Algebra.TensorProduct.map ι₀ (AlgHom.id k H)).comp hP.algHom) (weight v)
    fun _ _ ↦ Commute.all _ _
  have hρ₀ : ∀ a, ρ (ι₀ a) = Algebra.TensorProduct.map ι₀ (AlgHom.id k H) (P.coact a) := fun a ↦ by
    simp [ρ, ι₀, A', AddMonoidAlgebra.liftNC_single, weight, hP.algHom_apply,
      ← AddMonoidAlgebra.one_def, ← Algebra.TensorProduct.one_def]
  have hρt : ∀ e : ι → ℤ, ρ (AddMonoidAlgebra.single e 1) =
      AddMonoidAlgebra.single e (1 : A) ⊗ₜ w e := fun e ↦ by
    simp [w, ρ, A', AddMonoidAlgebra.liftNC_single, weight, hP.coact_one, hP.algHom_apply,
      Algebra.TensorProduct.one_def]
  have hgl : ∀ i, Coalgebra.comul (R := k) (u i) = u i ⊗ₜ u i ∧
      Coalgebra.counit (R := k) (u i) = 1 :=
    fun i ↦ comul_eq_tmul_self_of_coact_eq (hq₀ i) (hqu i)
  have hw : ∀ e : ι → ℤ, Coalgebra.comul (R := k) (w e) = w e ⊗ₜ w e ∧
      Coalgebra.counit (R := k) (w e) = 1 := by
    intro e
    change Coalgebra.comul (R := k) ((∏ i, v i ^ (-(e i)) : Hˣ) : H) =
        ((∏ i, v i ^ (-(e i)) : Hˣ) : H) ⊗ₜ ((∏ i, v i ^ (-(e i)) : Hˣ) : H) ∧
      Coalgebra.counit (R := k) ((∏ i, v i ^ (-(e i)) : Hˣ) : H) = 1
    let L : Hˣ →* (H ⊗[k] H)ˣ :=
      Units.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H).toMonoidHom
    let R : Hˣ →* (H ⊗[k] H)ˣ :=
      Units.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H).toMonoidHom
    let D : Hˣ →* (H ⊗[k] H)ˣ := Units.map (Bialgebra.comulAlgHom k H).toMonoidHom
    let E : Hˣ →* kˣ := Units.map (Bialgebra.counitAlgHom k H).toMonoidHom
    have hD : ∀ i, D (v i) = L (v i) * R (v i) := fun i ↦ Units.ext <| by
      simp [D, L, R, v, (hgl i).1, Algebra.TensorProduct.tmul_mul_tmul]
    have hE : ∀ i, E (v i) = 1 := fun i ↦ Units.ext <| by simp [E, v, (hgl i).2]
    constructor
    · have h : D (∏ i, v i ^ (-(e i))) =
          L (∏ i, v i ^ (-(e i))) * R (∏ i, v i ^ (-(e i))) := by
        simp only [map_prod, map_zpow, hD, mul_zpow, Finset.prod_mul_distrib]
      have h' := congrArg Units.val h
      revert h'
      generalize ∏ i, v i ^ (-(e i)) = W
      intro h'
      simpa [D, L, R, Algebra.TensorProduct.tmul_mul_tmul] using h'
    · have h : E (∏ i, v i ^ (-(e i))) = 1 := by
        simp only [map_prod, map_zpow, hE, one_zpow, Finset.prod_const_one]
      exact congrArg Units.val h
  let P' : RightComodule k H A' := RightComodule.ofAlgHom ρ
    (by
      have : (Algebra.TensorProduct.assoc k k k A' H H).toAlgHom.comp
          ((Algebra.TensorProduct.map ρ (AlgHom.id k H)).comp ρ) =
          (Algebra.TensorProduct.map (AlgHom.id k A') (Bialgebra.comulAlgHom k H)).comp ρ := by
        refine AddMonoidAlgebra.algHom_ext (fun e ↦ ?_) (AlgHom.ext fun a ↦ ?_)
        · simp [hρt, (hw e).1]
        · change _ = Algebra.TensorProduct.map _ _ (ρ (ι₀ a))
          change Algebra.TensorProduct.assoc k k k A' H H
            (Algebra.TensorProduct.map ρ (AlgHom.id k H) (ρ (ι₀ a))) = _
          rw [hρ₀]
          have h₁ : ∀ z : A ⊗[k] H, Algebra.TensorProduct.assoc k k k A' H H
              (Algebra.TensorProduct.map ρ (AlgHom.id k H)
                (Algebra.TensorProduct.map ι₀ (AlgHom.id k H) z)) =
              TensorProduct.map ι₀.toLinearMap LinearMap.id
                (TensorProduct.assoc k A H H (P.coact.rTensor H z)) := fun z ↦ by
            induction z using TensorProduct.induction_on with
            | zero => simp
            | tmul x c =>
              simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hρ₀,
                LinearMap.rTensor_tmul]
              induction P.coact x using TensorProduct.induction_on with
              | zero => simp
              | tmul y g => simp
              | add s t hs ht => simp only [map_add, add_tmul, hs, ht]
            | add s t hs ht => simp only [map_add, hs, ht]
          rw [h₁, P.assoc_rTensor_coact]
          induction P.coact a using TensorProduct.induction_on with
          | zero => simp
          | tmul x c => simp
          | add s t hs ht => simp only [map_add, hs, ht]
      exact congrArg AlgHom.toLinearMap this)
    (by
      have : (Algebra.TensorProduct.rid k k A').toAlgHom.comp
          ((Algebra.TensorProduct.map (AlgHom.id k A') (Bialgebra.counitAlgHom k H)).comp ρ) =
          AlgHom.id k A' := by
        refine AddMonoidAlgebra.algHom_ext (fun e ↦ ?_) (AlgHom.ext fun a ↦ ?_)
        · simp [hρt, (hw e).2]
          rfl
        · change Algebra.TensorProduct.rid k k A'
            (Algebra.TensorProduct.map (AlgHom.id k A') (Bialgebra.counitAlgHom k H) (ρ (ι₀ a))) =
            ι₀ a
          rw [hρ₀]
          conv_rhs => rw [← P.rid_lTensor_counit_coact a]
          induction P.coact a using TensorProduct.induction_on with
          | zero => simp
          | tmul x c => simp
          | add s t hs ht => simp only [map_add, hs, ht]
      exact congrArg AlgHom.toLinearMap this)
  have hP' : P'.IsAlgebraCoaction := RightComodule.isAlgebraCoaction_ofAlgHom _ _
  let r : ι → A' := fun i ↦ AddMonoidAlgebra.single (Pi.single i 1) (q i)
  have hr' : ∀ i, r i = ι₀ (q i) * AddMonoidAlgebra.single (Pi.single i 1) 1 := fun i ↦ by
    change _ = AddMonoidAlgebra.single 0 (q i) * _
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  have hinv : ∀ i, P'.coact (r i) = r i ⊗ₜ 1 := fun i ↦ by
    change ρ (r i) = _
    rw [hr', map_mul, hρ₀, hρt, hqu, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.tmul_mul_tmul]
    congr 1
    simp only [w]
    rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp [v]
  let ψ' : A' →ₗ[k] k :=
    { toFun := fun x ↦ ψ (x.coeff 0)
      map_add' := fun x y ↦ by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
      map_smul' := fun c x ↦ by
        rw [AddMonoidAlgebra.coeff_smul_apply, map_smul, RingHom.id_apply] }
  refine ⟨A', inferInstance, inferInstance, P', hP', ψ', r, ?_, ?_, hinv, ?_, fun i ↦ ?_⟩
  · simp [ψ', A', AddMonoidAlgebra.one_def, hψ₁]
  · intro a
    change TensorProduct.lid k H (ψ'.rTensor H (ρ a)) = _
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, add_smul]
    | single e a =>
      have he : AddMonoidAlgebra.single e a = ι₀ a * AddMonoidAlgebra.single e 1 := by
        change _ = AddMonoidAlgebra.single 0 a * _
        rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      rw [he, map_mul, hρ₀, hρt, ← he]
      have hz : ∀ z : A ⊗[k] H, TensorProduct.lid k H (ψ'.rTensor H
          (Algebra.TensorProduct.map ι₀ (AlgHom.id k H) z *
            AddMonoidAlgebra.single e (1 : A) ⊗ₜ w e)) =
          if e = 0 then TensorProduct.lid k H (ψ.rTensor H z) else 0 := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul x c =>
          by_cases he0 : e = 0
          · subst he0
            have hw0 : w 0 = 1 := by simp [w]
            simp [hw0, ψ', hι₀, ← AddMonoidAlgebra.one_def]
          · have hx : ι₀ x * AddMonoidAlgebra.single e 1 = AddMonoidAlgebra.single e x := by
              change AddMonoidAlgebra.single 0 x * _ = _
              rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
            simp [ψ', hx, he0]
        | add s t hs ht =>
          simp only [map_add, add_mul, hs, ht]
          split_ifs <;> simp
      rw [hz, hψ]
      by_cases he0 : e = 0
      · subst he0
        simp [ψ']
      · simp [ψ', he0]
  · rw [Ideal.eq_top_iff_one]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).1
      (hspan.ge (Submodule.mem_top : (1 : A) ∈ ⊤))
    refine (Submodule.mem_span_range_iff_exists_fun A').2
      ⟨fun i ↦ AddMonoidAlgebra.single (-Pi.single i 1) (c i), ?_⟩
    simp only [r, smul_eq_mul]
    rw [AddMonoidAlgebra.one_def, ← hc]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
      (map_sum (AddMonoidAlgebra.singleAddHom (R := A) (0 : ι → ℤ)) _ _).symm
    rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel]
    rfl
  · obtain ⟨φ, hφi⟩ := hφ i
    refine ⟨⟨1, isUnit_one, hinv i⟩, ?_⟩
    let B' := Localization.Away (r i)
    let f : A →ₐ[k] B' := (IsScalarTower.toAlgHom k A' B').comp ι₀
    have hfu : IsUnit (f (q i)) := by
      have h : IsUnit (algebraMap A' B' (r i)) := IsLocalization.Away.algebraMap_isUnit (r i)
      exact isUnit_of_mul_isUnit_left
        (((congrArg (algebraMap A' B') (hr' i)).trans (map_mul _ _ _)) ▸ h)
    let g : Localization.Away (q i) →ₐ[k] B' := IsLocalization.Away.liftAlgHom (q i) hfu
    have hgf : g.comp (IsScalarTower.toAlgHom k A (Localization.Away (q i))) = f :=
      AlgHom.ext fun a ↦ IsLocalization.Away.lift_eq (S := Localization.Away (q i)) (q i) hfu a
    refine ⟨g.toLinearMap ∘ₗ φ, hφi.map ?_ (map_one g)⟩
    refine hP.isEquivariant_away_of_comp _ _ _ (hP'.isAlgebraCoaction_away _ _ _) ?_
    rw [hgf, AlgHom.comp_toLinearMap]
    refine (hP'.isEquivariant_algebraMap_away _ _ _).comp ?_
    exact LinearMap.ext fun a ↦ (hρ₀ a).symm

end RightComodule.IsAlgebraCoaction
