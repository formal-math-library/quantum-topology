/-
Tor of the quotients by the ideals of a standard stratification.
-/
import Canon.Lemmas.FloerLinks.Webster.StandardDimension
import Canon.Lemmas.FloerLinks.Webster.Moves.TorTransitive

/-!
# No higher Tor against the quotients of a standard stratification

The quotients by the ideals of the chain of a standard stratification have no higher `Tor` with
the right modules that these ideals kill: the layers are projective over the previous quotient
and are killed by such modules.

## Main statements

* `FloerLinks.Webster.isTorAcyclic_quotient_ideal`: the vanishing.
-/

noncomputable section

universe u

open MulOpposite BalancedTensorProduct

namespace FloerLinks.Webster

variable {A : Type u} [Ring A]

/-- The kernel between two quotients is acyclic with what is acyclic with the first, if it is
projective over it. -/
theorem isTorAcyclic_of_projective_over_quotient (J : Ideal A) [J.IsTwoSided] (M : Type u)
    [AddCommGroup M] [Module Aᵐᵒᵖ M] (hJ : IsTorAcyclic A M (A ⧸ J)) (L : Type u) [AddCommGroup L]
    [Module A L] [Module (A ⧸ J) L] [IsScalarTower A (A ⧸ J) L] [Module.Projective (A ⧸ J) L] :
    IsTorAcyclic A M L := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 (inferInstance : Module.Projective (A ⧸ J) L)
  exact fun n => ((hJ n).finsupp_right L).of_retract_right (s.restrictScalars A)
    ((Finsupp.linearCombination (A ⧸ J) id).restrictScalars A)
    (LinearMap.ext fun x => LinearMap.congr_fun hs x)

/-- **A right module killed by an ideal of a standard stratification has no higher `Tor` with
the quotient.** -/
theorem isTorAcyclic_quotient_ideal (S : StandardStratification A) : ∀ i, i ≤ S.length →
    ∀ (M : Type u) [AddCommGroup M] [Module Aᵐᵒᵖ M],
      (∀ a ∈ S.ideal i, ∀ m : M, op a • m = 0) → IsTorAcyclic A M (A ⧸ S.ideal i)
  | 0, _, M, _, _, _ => by
    have h0 : S.ideal 0 = ⊥ := StandardStratification.chainIdeal_zero S.idem
    have : Module.Projective A (A ⧸ S.ideal 0) :=
      Module.Projective.of_equiv' ((Submodule.quotEquivOfEqBot _ h0).symm)
    exact isTorAcyclic_of_projective_right
  | i + 1, hi, M, _, _, hM => by
    have hle : S.ideal i ≤ S.ideal (i + 1) :=
      StandardStratification.chainIdeal_mono S.idem (Nat.le_succ i)
    have ih := isTorAcyclic_quotient_ideal S i (by omega) M fun a ha => hM a (hle ha)
    have := S.projective ⟨i, by omega⟩
    let L : Ideal (A ⧸ S.ideal i) := (S.ideal (i + 1)).map (Ideal.Quotient.mk (S.ideal i))
    have hL : IsTorAcyclic A M L :=
      isTorAcyclic_of_projective_over_quotient (S.ideal i) M ih L
    let p : (A ⧸ S.ideal i) →ₗ[A] A ⧸ S.ideal (i + 1) := Submodule.factor hle
    let ι : L →ₗ[A] A ⧸ S.ideal i := (Submodule.subtype L).restrictScalars A
    have hip : Function.Exact ι p := fun x => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      constructor
      · exact fun h => ⟨⟨_, Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.1 h)⟩, rfl⟩
      · rintro ⟨⟨y, hy⟩, hy'⟩
        obtain ⟨b, hb, rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hy
        rw [← hy']
        exact Ideal.Quotient.eq_zero_iff_mem.2 hb
    -- the module kills the layer
    have hzero : ∀ (m : M) (l : L), tmulHom A M L m l = 0 := fun m => by
      have key : ∀ y (hy : y ∈ S.ideal (i + 1)),
          tmulHom A M L m ⟨_, Ideal.mem_map_of_mem _ hy⟩ = 0 := by
        intro y hy
        have hy' := TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure.1
          (TwoSidedIdeal.mem_asIdeal.1 hy)
        induction hy' using AddSubgroup.closure_induction with
        | mem x hx =>
          obtain ⟨_, ⟨a, -, e, ⟨j, hj, rfl⟩, rfl⟩, b, -, rfl⟩ := hx
          have he : S.idem j ∈ S.ideal (i + 1) :=
            TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.subset_span ⟨j, hj, rfl⟩)
          have hel : (⟨Ideal.Quotient.mk (S.ideal i) (a * S.idem j * b),
              Ideal.mem_map_of_mem _ hy⟩ : L) = (a * S.idem j) •
              (⟨Ideal.Quotient.mk (S.ideal i) (S.idem j * b),
                Ideal.mem_map_of_mem _ (Ideal.mul_mem_right _ _ he)⟩ : L) := Subtype.ext (by
            show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ ((a * S.idem j) * (S.idem j * b))
            rw [mul_assoc a, mul_assoc a, ← mul_assoc (S.idem j) (S.idem j),
              (S.isIdempotentElem j).eq])
          rw [hel, ← tmulHom_balanced, hM _ (Ideal.mul_mem_left _ _ he), map_zero,
            AddMonoidHom.zero_apply]
        | zero => exact map_zero _
        | add x y hx hyc hx' hy' =>
          have hxm : x ∈ S.ideal (i + 1) :=
            TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure.2 hx)
          have hym : y ∈ S.ideal (i + 1) :=
            TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure.2 hyc)
          refine Eq.trans ?_ ((map_add (tmulHom A M L m) ⟨_, Ideal.mem_map_of_mem _ hxm⟩
            ⟨_, Ideal.mem_map_of_mem _ hym⟩).trans (by rw [hx' hxm, hy' hym, add_zero]))
          exact congrArg _ (Subtype.ext (map_add _ x y))
        | neg x hx hx' =>
          have hxm : x ∈ S.ideal (i + 1) :=
            TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure.2 hx)
          refine Eq.trans ?_ ((map_neg (tmulHom A M L m) ⟨_, Ideal.mem_map_of_mem _ hxm⟩).trans
            (by rw [hx' hxm, neg_zero]))
          exact congrArg _ (Subtype.ext (map_neg _ x))
      rintro ⟨l, hl⟩
      obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hl
      exact key y hy
    have hsub : Subsingleton (BalancedTensorProduct A M L) :=
      subsingleton_of_forall_eq 0 fun z => DFunLike.congr_fun
        (addHom_ext (φ := AddMonoidHom.id _) (ψ := 0) fun m l => hzero m l) z
    intro n
    rcases n with _ | n
    · exact torOneVanishes_of_injective_right hip (Submodule.factor_surjective hle)
        (fun x y _ => Subsingleton.elim x y) (ih 0)
    · exact TorVanishes.of_shortExact_quotient (i := ι) Subtype.val_injective hip
        (Submodule.factor_surjective hle) (hL n) (ih (n + 1))

end FloerLinks.Webster

end
