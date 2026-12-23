import Canon.Bridge.Proofs.Export.FiniteType.StandardCasimir
import Canon.Lemmas.Lie.Split.KillingCoroot

/-!
# The normalised invariant form of a semisimple Lie algebra with Chevalley generators

Serre's Lie algebra of the datum is isomorphic to the Lie algebra, as the Killing form pulls back
to a nondegenerate form. So the Lie algebra has exactly one nondegenerate symmetric invariant
form with `d i * B (e i) (f i) = 1`.

## Main results

* `Export.StandardForm.exists_form`
* `Export.StandardForm.eq_of_forms`
-/

noncomputable section

open Finsupp LieAlgebra QuantumGroup Bridge.SimpleLie Canon.SerreAlgebra

namespace Export.StandardForm

variable {ι : Type*} [Fintype ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  {H : LieSubalgebra ℂ g} {b : LieAlgebra.Basis ι H} {C : CartanDatum ι}
  (hA : ∀ i j, C.cartan i j = b.A j i) (hC : C.IsFiniteType)

omit hA hC in
/-- The Killing form does not vanish on a pair of opposite generators. -/
theorem killingForm_e_f_ne_zero (i : ι) : killingForm ℂ g (b.e i) (b.f i) ≠ 0 := fun h0 => by
  refine b.killingForm_h_h_ne_zero i ?_
  conv_lhs => arg 1; arg 2; rw [← (b.sl2 i).lie_e_f]
  rw [LieModule.traceForm_apply_lie_apply, ← lie_skew (b.f i) (b.h i),
    (b.sl2 i).lie_h_f_nsmul, neg_neg, map_nsmul, h0, smul_zero]

include hC in
/-- Serre's Lie algebra of the datum maps isomorphically to the Lie algebra. -/
theorem serreHom_bijective {I : Type} [DecidableEq I] (e : I ≃ ι) :
    Function.Bijective (serreHom e hA) := by
  refine ⟨(injective_iff_map_eq_zero (serreHom e hA)).2 fun x hx => ?_, serreHom_surjective e hA⟩
  let Ψ := (serreHom e hA).toLinearMap
  refine eq_zero_of_form (B := (killingForm ℂ g).compl₁₂ Ψ Ψ)
    (StandardCasimir.isFiniteType_datum e hC) (fun u v => ?_) (fun u v w => ?_) (fun i => ?_)
    fun y => ?_
  · exact LieModule.traceForm_comm ℂ g g _ _
  · change killingForm ℂ g (serreHom e hA ⁅u, v⁆) _ = killingForm ℂ g _ (serreHom e hA ⁅v, w⁆)
    rw [LieHom.map_lie, LieHom.map_lie]
    exact LieModule.traceForm_apply_lie_apply ℂ g g _ _ _
  · change killingForm ℂ g (serreHom e hA ((datum C e).lieE ℂ i))
      (serreHom e hA ((datum C e).lieF ℂ i)) ≠ 0
    rw [(serreHom_gen e hA i).2.1, (serreHom_gen e hA i).2.2]
    exact killingForm_e_f_ne_zero _
  · change killingForm ℂ g (serreHom e hA x) _ = 0
    rw [hx, map_zero, LinearMap.zero_apply]

include hA hC in
/-- There is a nondegenerate symmetric invariant form with `d i * B (e i) (f i) = 1`. -/
theorem exists_form : ∃ B : LinearMap.BilinForm ℂ g, B.IsSymm ∧ B.lieInvariant g ∧
    B.Nondegenerate ∧ ∀ i, (C.d i : ℂ) * B (b.e i) (b.f i) = 1 := by
  let e := (Fintype.equivFin ι).symm
  have hD := StandardCasimir.isFiniteType_datum e hC
  have hd : ∀ i, ((datum C e).d i : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.2 ((datum C e).d_pos i).ne'
  obtain ⟨B₀, hs, hi, hw⟩ := exists_invariantForm (k := ℂ) hD
    (fun i => ((datum C e).d i : ℂ)⁻¹) fun i j => by
      have h := congrArg (Int.cast : ℤ → ℂ) ((datum C e).symmetrizable i j)
      push_cast at h
      change (((datum C e).a j i : ℂ)) * ((datum C e).d i : ℂ)⁻¹ =
        ((datum C e).a i j : ℂ) * ((datum C e).d j : ℂ)⁻¹
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (hd i) (hd j)]
      linear_combination -h
  let φ : (datum C e).lieAlgebra ℂ ≃ₗ[ℂ] g :=
    LinearEquiv.ofBijective (serreHom e hA).toLinearMap (serreHom_bijective hA hC e)
  have hφ : ∀ x, φ.symm (serreHom e hA x) = x := φ.symm_apply_apply
  let B : LinearMap.BilinForm ℂ g := B₀.compl₁₂ φ.symm.toLinearMap φ.symm.toLinearMap
  have hB : ∀ x y, B (serreHom e hA x) (serreHom e hA y) = B₀ x y := fun x y => by
    simp [B, hφ]
  have hsymm : B.IsSymm := ⟨fun x y => hs _ _⟩
  refine ⟨B, hsymm, (B.lieInvariant_iff_forall_apply_lie).2 fun x y z => ?_, ?_, fun i => ?_⟩
  · obtain ⟨x, rfl⟩ := serreHom_surjective e hA x
    obtain ⟨y, rfl⟩ := serreHom_surjective e hA y
    obtain ⟨z, rfl⟩ := serreHom_surjective e hA z
    rw [← LieHom.map_lie, ← LieHom.map_lie, hB, hB, hi]
  · have h0 : ∀ x, (∀ y, B x y = 0) → x = 0 := fun x hx => by
      obtain ⟨x, rfl⟩ := serreHom_surjective e hA x
      rw [eq_zero_of_form hD hs hi (fun i => by rw [hw]; exact inv_ne_zero (hd i))
        (fun y => (hB x y).symm.trans (hx _)), map_zero]
    exact ⟨h0, fun y hy => h0 y fun x => (hsymm.eq y x).trans (hy x)⟩
  · obtain ⟨i, rfl⟩ := e.surjective i
    rw [← (serreHom_gen e hA i).2.1, ← (serreHom_gen e hA i).2.2, hB,
      show B₀ ((datum C e).lieE ℂ i) ((datum C e).lieF ℂ i) = _ from hw i]
    exact mul_inv_cancel₀ (hd i)

include hA hC in
/-- Symmetric invariant forms that agree on every pair of opposite generators are equal. -/
theorem eq_of_forms {B B' : LinearMap.BilinForm ℂ g} (hs : B.IsSymm) (hs' : B'.IsSymm)
    (hi : B.lieInvariant g) (hi' : B'.lieInvariant g)
    (h : ∀ i, B (b.e i) (b.f i) = B' (b.e i) (b.f i)) : B = B' := by
  let e := (Fintype.equivFin ι).symm
  have hD := StandardCasimir.isFiniteType_datum e hC
  let Ψ := (serreHom e hA).toLinearMap
  let G := B - B'
  let G₀ := G.compl₁₂ Ψ Ψ
  have hG : ∀ x y z, G ⁅x, y⁆ z = G x ⁅y, z⁆ := fun x y z => by
    simp only [G, LinearMap.sub_apply]
    rw [B.lieInvariant_iff_forall_apply_lie.1 hi, B'.lieInvariant_iff_forall_apply_lie.1 hi']
  have hGs : ∀ x y, G x y = G y x := fun x y => by
    simp only [G, LinearMap.sub_apply, hs.eq x y, hs'.eq x y]
  have hG₀ : ∀ x y z, G₀ ⁅x, y⁆ z = G₀ x ⁅y, z⁆ := fun x y z => by
    simp only [G₀, Ψ, LinearMap.compl₁₂_apply, LieHom.coe_toLinearMap, LieHom.map_lie, hG]
  let R : LieSubalgebra ℂ g :=
    { LinearMap.ker G with
      lie_mem' := fun {x y} hx _ => LinearMap.mem_ker.2 <| LinearMap.ext fun z => by
        rw [hG, LinearMap.mem_ker.1 hx]
        rfl }
  have hpiece : ∀ i, ∀ y ∈ piece (datum C e) ℂ (-single i 1),
      y ∈ Submodule.span ℂ {genF ℂ (Matrix.of (datum C e).a) i} := fun i y hy => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      ((piece_single_le i one_pos).1 (neg_neg (single i (1 : ℤ)) ▸ chevalley_mem hy))
    refine Submodule.mem_span_singleton.2 ⟨-c, ?_⟩
    rw [← chevalley_chevalley y, ← hc, map_smul, (chevalley_gen i).2.1, neg_smul, smul_neg]
  have hzero : ∀ i x, x ∈ piece (datum C e) ℂ (single i 1) ∨
      x ∈ piece (datum C e) ℂ (-single i 1) → serreHom e hA x ∈ R := by
    intro i x hx
    refine LinearMap.mem_ker.2 (LinearMap.ext fun z => ?_)
    obtain ⟨z, rfl⟩ := serreHom_surjective e hA z
    have hef : G₀ (genE ℂ _ i) (genF ℂ _ i) = 0 := by
      change G (serreHom e hA ((datum C e).lieE ℂ i)) (serreHom e hA ((datum C e).lieF ℂ i)) = 0
      rw [(serreHom_gen e hA i).2.1, (serreHom_gen e hA i).2.2, LinearMap.sub_apply,
        LinearMap.sub_apply, h, sub_self]
    change G₀ x z = 0
    refine (iSup_le fun γ w hw => ?_ : (⨆ γ, piece (datum C e) ℂ γ) ≤ LinearMap.ker (G₀ x))
      ((iSup_piece (D := datum C e) (k := ℂ)).symm ▸ Submodule.mem_top (x := z))
    rw [LinearMap.mem_ker]
    rcases hx with hx | hx
    · by_cases hγ : single i 1 + γ = 0
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ((piece_single_le i one_pos).1 hx)
        obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1
          (hpiece i w (neg_eq_of_add_eq_zero_right hγ ▸ hw))
        simp [hef]
      · exact form_eq_zero_of_add_ne_zero hD hG₀ hx hw hγ
    · by_cases hγ : -single i 1 + γ = 0
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hpiece i x hx)
        obtain rfl : γ = single i 1 := (neg_add_eq_zero.1 hγ).symm
        obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 ((piece_single_le i one_pos).1 hw)
        rw [show ∀ u v, G₀ u v = G₀ v u from fun u v => hGs _ _]
        simp [hef]
      · exact form_eq_zero_of_add_ne_zero hD hG₀ hx hw hγ
  have hR : R = ⊤ := eq_top_iff.2 <| b.span_ef ▸ LieSubalgebra.lieSpan_le.2 (by
    rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> obtain ⟨i, rfl⟩ := e.surjective j
    · exact (serreHom_gen e hA i).2.1 ▸ hzero i _ (.inl (genE_mem i))
    · exact (serreHom_gen e hA i).2.2 ▸ hzero i _ (.inr (genF_mem i)))
  refine sub_eq_zero.1 (LinearMap.ext fun x => ?_)
  exact LinearMap.mem_ker.1 (hR ▸ LieSubalgebra.mem_top x : x ∈ R)

end Export.StandardForm

end
