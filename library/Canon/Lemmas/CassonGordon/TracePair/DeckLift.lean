/-
Lifting a homeomorphism to abelian covers with the whole first homology as group.
-/
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifting a homeomorphism to abelian covers

If the abelianised fundamental groups of two spaces have as many elements as the finite abelian
group of connected quotient covering maps onto them, the loops which lift are the commutators, so
every homeomorphism of the spaces lifts, carrying the action by an automorphism of the group.

## Main results

* `Knot.CassonGordon.range_mapOfEq_eq_commutator`.
* `Knot.CassonGordon.exists_deckLift`.
-/

open Function Topology Set

noncomputable section

namespace Knot.CassonGordon

variable {G : Type*} [CommGroup G] {L M : Type*} [TopologicalSpace L] [TopologicalSpace M]
  [MulAction G L] {f : L → M}

/-- **The loops which lift** to a connected abelian cover with as large a group as the first
homology are the commutators. -/
theorem range_mapOfEq_eq_commutator [Finite G] [PathConnectedSpace L]
    (hf : IsQuotientCoveringMap f G) {x : M} (e : L) (he : f e = x)
    (hcard : Nat.card (Abelianization (FundamentalGroup M x)) = Nat.card G) :
    (FundamentalGroup.mapOfEq ⟨f, hf.continuous⟩ he).range =
      commutator (FundamentalGroup M x) := by
  let e' : f ⁻¹' {x} := ⟨e, he⟩
  let φ := hf.fundamentalGroupToMulOpposite e'
  have hker : φ.ker = (FundamentalGroup.mapOfEq ⟨f, hf.continuous⟩ he).range :=
    (hf.ker_fundamentalGroupToMulOpposite e').trans (hf.ker_monodromyPerm e')
  have hne : Nat.card (Abelianization (FundamentalGroup M x)) ≠ 0 := by
    rw [hcard]
    exact Nat.card_pos.ne'
  have : Finite (Abelianization (FundamentalGroup M x)) := Nat.finite_of_card_ne_zero hne
  let φ' := Abelianization.lift φ
  have hφ : ∀ γ, φ' (Abelianization.of γ) = φ γ := fun γ => Abelianization.lift_apply_of φ γ
  have hsurj : Surjective φ' := fun g => by
    obtain ⟨γ, hγ⟩ := hf.fundamentalGroupToMulOpposite_surjective e' g
    exact ⟨Abelianization.of γ, (hφ γ).trans hγ⟩
  have hinj : Injective φ' := (Function.Surjective.bijective_of_nat_card_le hsurj
    (by rw [hcard, Nat.card_congr (MulOpposite.opEquiv (α := G))])).1
  rw [← hker, ← Abelianization.ker_of]
  ext γ
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← hφ, ← map_one φ', hinj.eq_iff]

variable {L' M' : Type*} [TopologicalSpace L'] [TopologicalSpace M'] [MulAction G L']
  {f' : L' → M'}

/-- A map of the bases lifts. -/
theorem exists_liftMap [Finite G] [PathConnectedSpace L] [LocallyPathConnectedSpace L]
    [PathConnectedSpace L'] (hf : IsQuotientCoveringMap f G) (hf' : IsQuotientCoveringMap f' G)
    (g : C(M, M')) (hM : ∀ x : M, Nat.card (Abelianization (FundamentalGroup M x)) = Nat.card G)
    (hM' : ∀ x : M', Nat.card (Abelianization (FundamentalGroup M' x)) = Nat.card G)
    {e : L} {e' : L'} (he : f' e' = g (f e)) :
    ∃ F : C(L, L'), F e = e' ∧ f' ∘ F = g ∘ f := by
  refine (hf'.isCoveringMap.existsUnique_continuousMap_lifts_of_range_le
    (f := g.comp ⟨f, hf.continuous⟩) he ?_).exists
  rw [range_mapOfEq_eq_commutator hf' e' he (hM' _)]
  rintro _ ⟨γ, rfl⟩
  have e₁ : FundamentalGroup.map (g.comp ⟨f, hf.continuous⟩) e γ =
      FundamentalGroup.map g (f e) (FundamentalGroup.map ⟨f, hf.continuous⟩ e γ) :=
    Path.Homotopic.Quotient.map_comp
  rw [e₁]
  have hγ : FundamentalGroup.map ⟨f, hf.continuous⟩ e γ ∈
      commutator (FundamentalGroup M (f e)) := by
    rw [← range_mapOfEq_eq_commutator hf e rfl (hM _)]
    exact ⟨γ, by rw [FundamentalGroup.mapOfEq_apply]; exact Path.Homotopic.Quotient.cast_rfl_rfl _⟩
  have hle : (commutator (FundamentalGroup M (f e))).map (FundamentalGroup.map g (f e)) ≤
      commutator (FundamentalGroup M' (g (f e))) := by
    rw [commutator_def, commutator_def, Subgroup.map_commutator]
    exact Subgroup.commutator_mono le_top le_top
  exact hle (Subgroup.mem_map_of_mem _ hγ)

/-- A lift carries each deck transformation to one. -/
theorem exists_smul_eq_lift [PreconnectedSpace L] [LocallyPathConnectedSpace L]
    (hf : IsQuotientCoveringMap f G) (hf' : IsQuotientCoveringMap f' G) {g : M → M'}
    {F : C(L, L')} (hF : f' ∘ F = g ∘ f) (a : G) :
    ∃ b : G, ∀ x, F (a • x) = b • F x := by
  rcases isEmpty_or_nonempty L with h | ⟨⟨x₀⟩⟩
  · exact ⟨1, fun x => isEmptyElim x⟩
  have hproj : ∀ x, f' (F (a • x)) = f' (F x) := fun x => by
    have h1 : ∀ x, f' (F x) = g (f x) := congrFun hF
    rw [h1, h1, hf.map_smul]
  obtain ⟨b, hb⟩ := hf'.apply_eq_iff_mem_orbit.1 (hproj x₀)
  refine ⟨b, congrFun (hf'.isCoveringMap.eq_of_comp_eq
    (g₁ := fun x => F (a • x)) (g₂ := fun x => b • F x)
    (F.continuous.comp (hf.continuous_const_smul a))
    ((hf'.continuous_const_smul b).comp F.continuous) (funext fun x => ?_) x₀ hb.symm)⟩
  show f' (F (a • x)) = f' (b • F x)
  rw [hproj, hf'.map_smul]

/-- **A homeomorphism lifts**, carrying the action by an automorphism. -/
theorem exists_deckLift [Finite G] [PathConnectedSpace L] [LocallyPathConnectedSpace L]
    [PathConnectedSpace L'] [LocallyPathConnectedSpace L']
    (hf : IsQuotientCoveringMap f G) (hf' : IsQuotientCoveringMap f' G) (g : M ≃ₜ M')
    (hM : ∀ x : M, Nat.card (Abelianization (FundamentalGroup M x)) = Nat.card G)
    (hM' : ∀ x : M', Nat.card (Abelianization (FundamentalGroup M' x)) = Nat.card G) :
    ∃ (H : L ≃ₜ L') (a : G →* G), Bijective a ∧ (∀ y, f' (H y) = g (f y)) ∧
      ∀ (c : G) (y : L), H (c • y) = a c • H y := by
  obtain ⟨e⟩ := (inferInstance : Nonempty L)
  obtain ⟨e', he⟩ := hf'.surjective (g (f e))
  obtain ⟨F, hFe, hF⟩ := exists_liftMap hf hf' (g : C(M, M')) hM hM' he
  obtain ⟨F', hFe', hF'⟩ := exists_liftMap hf' hf (g.symm : C(M', M)) hM' hM (e := e') (e' := e)
    (by show f e = g.symm (f' e'); rw [he, g.symm_apply_apply])
  have h1 : ∀ y, f' (F y) = g (f y) := congrFun hF
  have h2 : ∀ y, f (F' y) = g.symm (f' y) := congrFun hF'
  have hl : ∀ y, F' (F y) = y := congrFun (hf.isCoveringMap.eq_of_comp_eq
    (g₁ := fun y => F' (F y)) (g₂ := id) (F'.continuous.comp F.continuous) continuous_id
    (funext fun y => show f (F' (F y)) = f y by rw [h2, h1, g.symm_apply_apply]) e
    (show F' (F e) = e by rw [hFe, hFe']))
  have hr : ∀ y, F (F' y) = y := congrFun (hf'.isCoveringMap.eq_of_comp_eq
    (g₁ := fun y => F (F' y)) (g₂ := id) (F.continuous.comp F'.continuous) continuous_id
    (funext fun y => show f' (F (F' y)) = f' y by rw [h1, h2, g.apply_symm_apply]) e'
    (show F (F' e') = e' by rw [hFe', hFe]))
  choose a ha using exists_smul_eq_lift hf hf' hF
  have hcancel : ∀ {b b' : G}, b • F e = b' • F e → b = b' := fun h =>
    hf'.isCancelSMul.right_cancel _ _ _ h
  let A : G →* G := MonoidHom.mk' a fun c d => hcancel (by
    rw [← ha, mul_smul, ha, ha, mul_smul])
  refine ⟨⟨⟨F, F', hl, hr⟩, F.continuous, F'.continuous⟩, A, ?_, h1, ha⟩
  refine (Finite.injective_iff_bijective).1 fun c d hcd => ?_
  have h : F (c • e) = F (d • e) := by
    rw [ha, ha]
    exact congrArg (· • F e) hcd
  exact hf.isCancelSMul.right_cancel _ _ _ (Function.LeftInverse.injective hl h)

end Knot.CassonGordon
