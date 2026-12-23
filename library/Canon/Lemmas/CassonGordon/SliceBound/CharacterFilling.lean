/-
The connected covering of an extended character, seen over the boundary.
-/
import Canon.Lemmas.CassonGordon.SliceCover.CoverEnd
import Canon.Lemmas.CassonGordon.SliceCover.HomologyLoop
import Canon.Lemmas.CassonGordon.SliceExterior.CharacterExtension
import Canon.Lemmas.Covering.Classification
import Canon.Lemmas.Covering.Existence
import Canon.Lemmas.Covering.InfiniteCyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Coverings of extended characters

A character of prime power order of a space `M` which kills the classes dying in `U` extends,
after an inclusion of cyclic groups of powers of the same prime, to the first homology of `U`.
The covering of the extension is connected, and over `M` it is the covering of the character:
every covering of `M` with that holonomy is equivariantly homeomorphic to its part over `M`.

## Main results

* `CassonGordon.exists_surjective_zmod_extension`.
* `CassonGordon.exists_extendedCover`: the covering, with its holonomy over `M`.
* `CassonGordon.exists_equivariant_homeomorph_fibre`: its part over `M`.
-/

open CategoryTheory AlgebraicTopology Topology Set MulOpposite

noncomputable section

namespace CassonGordon

/-- A character onto a cyclic group of prime power order which kills the kernel of a map into a
finitely generated group extends, onto a possibly larger one. -/
theorem exists_surjective_zmod_extension {C H : Type*} [AddCommGroup C] [AddCommGroup H]
    [Module.Finite ℤ H] (f : C →+ H) {p a : ℕ} (hp : p.Prime) (ψ : C →+ ZMod (p ^ (a + 1)))
    (hψs : Function.Surjective ψ) (hψ : ∀ c, f c = 0 → ψ c = 0) :
    ∃ (b : ℕ) (ι : ZMod (p ^ (a + 1)) →+ ZMod (p ^ (b + 1))) (Φ : H →+ ZMod (p ^ (b + 1))),
      a ≤ b ∧ Function.Injective ι ∧ Function.Surjective Φ ∧ ∀ c, Φ (f c) = ι (ψ c) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (a + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨γ, ι, Φ, hι, hΦ⟩ := Knot.CassonGordon.exists_zmod_extension f ψ hψ
  have : NeZero (p ^ (a + 1 + γ)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hinj : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun x hx => by
    rw [hι, ZMod.natCast_eq_zero_iff, add_comm, pow_add,
      Nat.mul_dvd_mul_iff_left (pow_pos hp.pos γ)] at hx
    exact (ZMod.val_eq_zero x).1 (Nat.eq_zero_of_dvd_of_lt hx (ZMod.val_lt x))
  have hle : ι.range ≤ Φ.range := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨c, rfl⟩ := hψs x
    exact ⟨f c, hΦ c⟩
  have hι' : Nat.card ι.range = p ^ (a + 1) := by
    rw [← Nat.card_congr (AddMonoidHom.ofInjective hinj).toEquiv, Nat.card_zmod]
  have h1 := AddSubgroup.card_dvd_of_le hle
  have h2 := AddSubgroup.card_addSubgroup_dvd_card Φ.range
  rw [hι'] at h1
  rw [Nat.card_zmod] at h2
  obtain ⟨β, -, hβ⟩ := (Nat.dvd_prime_pow hp).1 h2
  rw [hβ] at h1
  have hab : a + 1 ≤ β := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h1
  obtain ⟨b, rfl⟩ : ∃ b, β = b + 1 := ⟨β - 1, by omega⟩
  have hcyc : IsAddCyclic Φ.range := inferInstance
  let e : Φ.range ≃+ ZMod (p ^ (b + 1)) :=
    (zmodAddCyclicAddEquiv hcyc).symm.trans (ZMod.ringEquivCongr hβ).toAddEquiv
  refine ⟨b, (e.toAddMonoidHom.comp (AddSubgroup.inclusion hle)).comp ι.rangeRestrict,
    e.toAddMonoidHom.comp Φ.rangeRestrict, by omega,
    (e.injective.comp (AddSubgroup.inclusion_injective hle)).comp
      fun x y h => hinj (congrArg Subtype.val h),
    e.surjective.comp Φ.rangeRestrict_surjective, fun c => congrArg e (Subtype.ext (hΦ c))⟩

variable {U M : Type} [TopologicalSpace U] [TopologicalSpace M]

/-- **The covering of an extended character.**  It is connected, and along the map of `M` its
holonomy is that of the character. -/
theorem exists_extendedCover [PathConnectedSpace U] [LocallyPathConnectedSpace U]
    (hU : SemilocallySimplyConnected U) (i : C(M, U))
    [Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of U))] {p a : ℕ} (hp : p.Prime)
    (ψ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ ZMod (p ^ (a + 1))) (hψs : Function.Surjective ψ)
    (hψ : ∀ c, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom i)).hom c = 0 → ψ c = 0) :
    ∃ (b : ℕ) (ι : ZMod (p ^ (a + 1)) →+ ZMod (p ^ (b + 1))) (B : Type) (_ : TopologicalSpace B)
      (_ : MulAction (Multiplicative (ZMod (p ^ (b + 1)))) B) (q : C(B, U))
      (hq : IsQuotientCoveringMap q (Multiplicative (ZMod (p ^ (b + 1))))),
      a ≤ b ∧ Function.Injective ι ∧ PathConnectedSpace B ∧
        ∀ x₀ : M, ∃ e : q ⁻¹' {i x₀}, ∀ γ : FundamentalGroup M x₀,
          hq.fundamentalGroupToMulOpposite e (FundamentalGroup.mapOfEq i rfl γ) =
            op (Multiplicative.ofAdd (ι (ψ (intLoopClass x₀ (Additive.ofMul γ))))) := by
  have : @Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of U)) _ _ (AddCommGroup.toIntModule _) := by
    convert (inferInstance : Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of U)))
    exact Subsingleton.elim _ _
  obtain ⟨b, ι, Φ, hab, hι, hΦs, hΦ⟩ := exists_surjective_zmod_extension
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom i)).hom.toAddMonoidHom) hp ψ hψs hψ
  obtain ⟨u₀⟩ := (inferInstance : Nonempty U)
  let G := Multiplicative (ZMod (p ^ (b + 1)))
  let hom : ∀ u : U, FundamentalGroup U u →* Gᵐᵒᵖ := fun u =>
    MonoidHom.mk' (fun g => op (Multiplicative.ofAdd (Φ (intLoopClass u (Additive.ofMul g)))))
      fun g h => by rw [ofMul_mul, map_add, map_add, ofAdd_add, ← op_mul, mul_comm]
  obtain ⟨B, tB, aB, q, hq, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq (β := hom u₀) hU
  refine ⟨b, ι, B, tB, aB, ⟨q, hq.continuous⟩, hq, hab, hι,
    hq.pathConnectedSpace_of_surjective e (by
      rw [he]
      intro g
      obtain ⟨c, hc⟩ := hΦs g.unop.toAdd
      obtain ⟨δ, hδ⟩ := intLoopClass_surjective u₀ c
      refine ⟨δ.toMul, ?_⟩
      show op (Multiplicative.ofAdd (Φ (intLoopClass u₀ δ))) = g
      rw [hδ, hc, ofAdd_toAdd, op_unop]), fun x₀ => ?_⟩
  -- move the base point along a path
  let ω : Path u₀ (i x₀) := PathConnectedSpace.somePath _ _
  refine ⟨hq.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk ω) e, fun γ => ?_⟩
  rw [show Multiplicative.ofAdd (ι (ψ (intLoopClass x₀ (Additive.ofMul γ)))) =
      Multiplicative.ofAdd (Φ (intLoopClass (i x₀)
        (Additive.ofMul (FundamentalGroup.mapOfEq i rfl γ)))) by
    rw [intLoopClass_mapOfEq]; exact congrArg _ (hΦ _).symm]
  generalize FundamentalGroup.mapOfEq i rfl γ = δ
  set w := Path.Homotopic.Quotient.mk ω
  let δ₀ : FundamentalGroup U u₀ :=
    FundamentalGroup.fundamentalGroupMulEquivOfPath ω.symm δ
  refine MulOpposite.unop_injective ?_
  refine hq.isCancelSMul.right_cancel _ _ (hq.isCoveringMap.monodromy w e : B) ?_
  rw [hq.unop_fundamentalGroupToMulOpposite_smul, ← hq.isCoveringMap.monodromy_trans_apply,
    hq.monodromy_eq_smul_monodromy e w (Path.Homotopic.Quotient.trans w δ), he]
  congr 1
  have hcls : intLoopClass u₀ (Additive.ofMul δ₀) = intLoopClass (i x₀) (Additive.ofMul δ) :=
    Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ ω.symm (Additive.ofMul δ)
  show Multiplicative.ofAdd (Φ (intLoopClass u₀ _)) = Multiplicative.ofAdd (Φ _)
  rw [← hcls]
  refine congrArg (fun c => Multiplicative.ofAdd (Φ (intLoopClass u₀ (Additive.ofMul c)))) ?_
  show Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.trans w δ) w.symm =
    Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk ω.symm).symm
      (Path.Homotopic.Quotient.trans δ (Path.Homotopic.Quotient.mk ω.symm))
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm,
    Path.Homotopic.Quotient.trans_assoc]

/-- **The part over a subspace.**  A covering with the holonomy of the restricted covering is
equivariantly homeomorphic to its part over the subspace. -/
theorem exists_equivariant_homeomorph_fibre {B E G : Type} [TopologicalSpace B]
    [TopologicalSpace E] [Group G] [MulAction G B] [MulAction G E] [PathConnectedSpace M]
    [LocallyPathConnectedSpace M] {q : C(B, U)} (hq : IsQuotientCoveringMap q G) {i : C(M, U)}
    (hi : Function.Injective i) {m : C(↥(coverFibre hq i), M)} (hm : IsCoveringMap m)
    (hmq : ∀ x : ↥(coverFibre hq i), q (x : B) = i (m x))
    {π : C(E, M)} (hπ : IsQuotientCoveringMap π G) {x₀ : M} (e₀ : π ⁻¹' {x₀})
    (e : q ⁻¹' {i x₀}) (hmon : ∀ γ : FundamentalGroup M x₀,
      hq.fundamentalGroupToMulOpposite e (FundamentalGroup.mapOfEq i rfl γ) =
        hπ.fundamentalGroupToMulOpposite e₀ γ) :
    ∃ h : E ≃ₜ ↥(coverFibre hq i),
      (∀ (g : G) (a : E), h (g • a) = g • h a) ∧ ∀ a, m (h a) = π a := by
  have := hq.toContinuousConstSMul
  have : ContinuousConstSMul G ↥(coverFibre hq i) :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  have hmg : ∀ (g : G) x, m (g • x) = m x := fun g x => hi (by
    rw [← hmq, ← hmq]
    exact hq.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩)
  have hms : Function.Surjective m := fun x => by
    obtain ⟨b, hb⟩ := hq.surjective (i x)
    exact ⟨⟨b, x, hb.symm⟩, hi ((hmq _).symm.trans hb)⟩
  have hmQ : IsQuotientCoveringMap m G := (isQuotientCoveringMap_iff_isCoveringMap_and _ _).2
    ⟨hm, hms, inferInstance, ⟨fun g h x hx => hq.isCancelSMul.right_cancel g h (x : B)
      (congrArg Subtype.val hx)⟩, fun {x y} => ⟨fun h => by
        obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1
          ((hmq x).trans ((congrArg i h).trans (hmq y).symm))
        exact ⟨g, Subtype.ext hg⟩, by rintro ⟨g, rfl⟩; exact hmg g y⟩⟩
  let e' : m ⁻¹' {x₀} := ⟨⟨e.1, x₀, e.2.symm⟩, hi ((hmq _).symm.trans e.2)⟩
  obtain ⟨φ, hφ, hφm, hφg, -⟩ := hπ.exists_equivariant_map hmQ e₀ e' (MonoidHom.ext fun γ => by
    rw [← hmon γ]
    refine MulOpposite.unop_injective (hq.isCancelSMul.right_cancel _ _ (e : B) ?_)
    rw [hq.unop_fundamentalGroupToMulOpposite_smul]
    have h1 := congrArg Subtype.val (hmQ.unop_fundamentalGroupToMulOpposite_smul (e := e') (γ := γ))
    refine Eq.trans ?_ h1.symm
    obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
    have h0 : (δ : C(unitInterval, M)) 0 = m (e'.1) := δ.source.trans e'.2.symm
    rw [hm.monodromy_mk_eq_of_lift δ e' (Γ := hm.liftPath δ e'.1 h0)
      (hm.liftPath δ e'.1 h0).continuous (congrFun (hm.liftPath_lifts δ e'.1 h0))
      (hm.liftPath_zero δ e'.1 h0)]
    rw [FundamentalGroup.mapOfEq_apply]
    refine (hq.isCoveringMap.monodromy_mk_eq_of_lift _ _
      (Γ := Subtype.val ∘ hm.liftPath δ e'.1 h0)
      (continuous_subtype_val.comp (hm.liftPath δ e'.1 h0).continuous) (fun t => ?_) ?_)
    · show q ((hm.liftPath δ e'.1 h0 t : ↥(coverFibre hq i)) : B) = _
      rw [hmq, show m (hm.liftPath δ e'.1 h0 t) = δ t from congrFun (hm.liftPath_lifts δ e'.1 h0) t]
      rfl
    · exact congrArg Subtype.val (hm.liftPath_zero δ e'.1 h0))
  have hbij : Function.Bijective φ := by
    refine ⟨fun a a' h => ?_, fun y => ?_⟩
    · obtain ⟨g, rfl⟩ := hπ.apply_eq_iff_mem_orbit.1
        ((hφm a).symm.trans ((congrArg m h).trans (hφm a')))
      show g • a' = a'
      have h' : g • φ a' = (1 : G) • φ a' := by rw [one_smul, ← hφg]; exact h
      rw [hmQ.isCancelSMul.right_cancel _ _ _ h', one_smul]
    · obtain ⟨a, ha⟩ := hπ.surjective (m y)
      obtain ⟨g, hg⟩ := hmQ.apply_eq_iff_mem_orbit.1 ((hφm a).trans ha).symm
      exact ⟨g • a, (hφg g a).trans hg⟩
  have hloc : IsLocalHomeomorph φ := IsLocalHomeomorph.of_comp (g := m) (by
    rw [show (m : ↥(coverFibre hq i) → M) ∘ φ = π from funext hφm]
    exact hπ.isCoveringMap.isLocalHomeomorph) hm.isLocalHomeomorph hφ
  exact ⟨hloc.toHomeomorphOfBijective hbij, hφg, hφm⟩

end CassonGordon
