/-
The end of a cyclic cover has no primitive cohomology.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.CyclicComponents
import Canon.Lemmas.CassonGordon.Signature.ClassRepresentation
import Canon.Lemmas.CassonGordon.Signature.FiniteQuotient
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.Zero
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The end of a cyclic cover

An endomorphism of which a power not divisible by `N` is the identity has no primitive part.  So
the cohomology of degree zero of a connected space has none, and neither has the cohomology of
an end made of translates of the image of a connected compact space, when a non-trivial element
of the group lifts to a map of that space homotopic to the identity.

## Main results

* `CassonGordon.primitivePart_eq_bot_of_pow_eq_one`.
* `CassonGordon.map_zero_eq_one_of_pathConnectedSpace`.
* `CassonGordon.map_smul_eq_one_of_homotopic_lift`, `CassonGordon.primitivePart_end_eq_bot`.
-/

open Set Topology Polynomial AlgebraicTopology

noncomputable section

namespace CassonGordon

/-- A cyclotomic polynomial is prime to `X ^ m - 1` when its order does not divide `m`. -/
theorem isCoprime_cyclotomic_X_pow_sub_one {N m : ℕ} (hN : 0 < N) (h : ¬N ∣ m) :
    IsCoprime (cyclotomic N ℚ) (X ^ m - 1) := by
  refine (cyclotomic.irreducible_rat hN).coprime_iff_not_dvd.2 fun hd => h ?_
  have h1 := Polynomial.map_dvd (algebraMap ℚ ℂ) hd
  rw [map_cyclotomic, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one] at h1
  have hζ := Complex.isPrimitiveRoot_exp N hN.ne'
  have h2 := (hζ.isRoot_cyclotomic hN).dvd h1
  simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_one] at h2
  exact hζ.dvd_of_pow_eq_one m (sub_eq_zero.1 h2)

/-- If a power of order not divisible by `N` is the identity there is no primitive part. -/
theorem primitivePart_eq_bot_of_pow_eq_one {V : Type*} [AddCommGroup V] [Module ℚ V] {N m : ℕ}
    (hN : 0 < N) (hm : ¬N ∣ m) {T : Module.End ℚ V} (hT : T ^ m = 1) :
    primitivePart N T = ⊥ := by
  obtain ⟨u, v, huv⟩ := isCoprime_cyclotomic_X_pow_sub_one hN hm
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have h := congrArg (fun q : ℚ[X] => aeval T q x) huv
  simp only [map_add, LinearMap.add_apply, map_one, Module.End.one_apply] at h
  rw [map_mul (aeval T) u, Module.End.mul_apply, show aeval T (cyclotomic N ℚ) x = 0 from hx,
    map_zero, zero_add, map_mul, map_sub, map_pow, aeval_X, map_one, hT, sub_self, mul_zero,
    LinearMap.zero_apply] at h
  exact h.symm

/-- A map of a path-connected space is the identity on cohomology of degree zero. -/
theorem map_zero_eq_one_of_pathConnectedSpace {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] (f : C(X, X)) :
    (singularCohomologyB.map ℚ ℚ 0 f : Module.End ℚ _) = 1 := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  refine (singularCohomologyZeroEquivOfPathConnected ℚ X ℚ).injective ?_
  refine (singularCohomologyZeroEquivOfPathConnected_mk
    (singularCocycleMap ℚ ℚ 0 f φ) x).trans (Eq.trans ?_
      (singularCohomologyZeroEquivOfPathConnected_mk φ (f x)).symm)
  exact congrArg (φ : singularCochain X ℚ 0) (SingularSimplex.ext_toMap fun _ => rfl)

variable {L S : Type} [TopologicalSpace L] [T2Space L] [TopologicalSpace S] [T2Space S]
  [CompactSpace S] [ConnectedSpace S] {G : Type} [CommGroup G] [MulAction G L]
  [ContinuousConstSMul G L] {s : C(S, L)} {ρ : S ≃ₜ S} {k₀ : G}

omit [T2Space L] [T2Space S] [CompactSpace S] [ConnectedSpace S] [ContinuousConstSMul G L] in
/-- The powers of a lift are lifts of the powers. -/
theorem apply_zpow_lift (hρs : ∀ y, s (ρ y) = k₀ • s y) (j : ℤ) (y : S) :
    s ((ρ ^ j) y) = k₀ ^ j • s y := by
  induction j using Int.induction_on generalizing y with
  | zero => rw [zpow_zero, zpow_zero, one_smul, Homeomorph.one_apply]
  | succ i ih => rw [zpow_add_one, zpow_add_one, Homeomorph.mul_apply, ih, hρs, mul_smul]
  | pred i ih =>
    rw [zpow_sub_one, zpow_sub_one, Homeomorph.mul_apply, ih, mul_smul,
      eq_inv_smul_iff.2 ((hρs (ρ⁻¹ y)).symm.trans (congrArg s (ρ.apply_symm_apply y)))]

omit [ContinuousConstSMul G L] in
/-- **Pull-back along the lift.**  If the fibres of a local homeomorphism `s` of a connected
compact space lie in the orbits of the powers of `ρ`, and `s ∘ ρ = k₀ • s` for a free action,
then `s` is injective on rational cohomology, as a map onto its range. -/
theorem injective_map_rangeMap_lift (hfree : ∀ (g : G) (x : L), g • x = x → g = 1)
    (hs : IsLocalHomeomorph s) (hρs : ∀ y, s (ρ y) = k₀ • s y)
    (hfib : ∀ x y, s x = s y → ∃ j : ℤ, (ρ ^ j) x = y) (k : ℕ) :
    Function.Injective (singularCohomologyB.map ℚ ℚ k
      (rangeMap (W := (univ : Set S)) (s.comp ⟨Subtype.val, continuous_subtype_val⟩))) := by
  classical
  let _ : CommGroup ↥(Subgroup.zpowers ρ) := IsCyclic.commGroup
  let H : Subgroup ↥(Subgroup.zpowers ρ) :=
    { carrier := {h | ∀ y, s (h.1 y) = s y}
      mul_mem' := fun {h h'} hh hh' y => (hh (h'.1 y)).trans (hh' y)
      one_mem' := fun _ => rfl
      inv_mem' := fun {h} hh y =>
        (hh (h.1⁻¹ y)).symm.trans (congrArg s (h.1.apply_symm_apply y)) }
  let _ : MulAction ↥H S :=
    { smul := fun h y => h.1.1 y
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have : ContinuousConstSMul ↥H S := ⟨fun h => h.1.1.continuous⟩
  have hfix : ∀ (h : ↥H) y, h • y = y → h = 1 := fun h y hy => by
    refine Subtype.ext (Subtype.ext (Homeomorph.ext fun z => ?_))
    exact congrFun ((T2Space.isSeparatedMap s).eq_of_comp_eq hs.isLocallyInjective
      h.1.1.continuous continuous_id (funext h.2) y hy) z
  obtain ⟨y₀⟩ := (inferInstance : Nonempty S)
  have hfin : (s ⁻¹' {s y₀}).Finite := by
    refine ((isClosed_singleton.preimage s.continuous).isCompact).finite
      (isDiscrete_iff_forall_mem_exists_isOpen.2 fun x hx => ?_)
    obtain ⟨O, hO, hxO, hinj⟩ := hs.isLocallyInjective x
    exact ⟨O, hO, Subset.antisymm (fun z hz => hinj hz.1 hxO (hz.2.trans hx.symm))
      (singleton_subset_iff.2 ⟨hxO, hx⟩)⟩
  have := hfin.to_subtype
  have : Finite ↥H := Finite.of_injective
    (fun h : ↥H => (⟨h • y₀, h.2 y₀⟩ : ↥(s ⁻¹' {s y₀}))) fun h h' e => by
      have e' : (h'⁻¹ * h) • y₀ = y₀ := by
        rw [mul_smul, show h • y₀ = h' • y₀ from congrArg Subtype.val e, inv_smul_smul]
      exact (inv_mul_eq_one.1 (hfix _ _ e')).symm
  let _ := Fintype.ofFinite ↥H
  have horb : IsOrbitMap (univ : Set S) (s.comp ⟨Subtype.val, continuous_subtype_val⟩) ↥H := by
    refine ⟨isOpen_univ, fun _ _ _ => trivial, fun h y _ => hfix h y,
      hs.comp isOpen_univ.isOpenEmbedding_subtypeVal.isLocalHomeomorph,
      fun x y => ⟨fun e => ?_, ?_⟩⟩
    · obtain ⟨j, hj⟩ := hfib y x e.symm
      have hk : k₀ ^ j = 1 :=
        hfree _ (s y) ((apply_zpow_lift hρs j y).symm.trans ((congrArg s hj).trans e))
      exact ⟨⟨⟨ρ ^ j, j, rfl⟩, fun z => by
        show s ((ρ ^ j) z) = s z
        rw [apply_zpow_lift hρs, hk, one_smul]⟩, hj⟩
    · rintro ⟨h, hh⟩
      exact (congrArg s hh).symm.trans (h.2 _)
  let _ := invariantAction horb.mem
  exact injective_map_quotient horb.isQuotientCoveringMap k

/-- **An element with a lift homotopic to the identity acts as the identity.**  The space is
covered by the translates of the image of the lift. -/
theorem map_smul_eq_one_of_homotopic_lift (hfree : ∀ (g : G) (x : L), g • x = x → g = 1)
    (hs : IsLocalHomeomorph s) (hρid : ContinuousMap.Homotopic (ρ : C(S, S)) (ContinuousMap.id S))
    (hρs : ∀ y, s (ρ y) = k₀ • s y) (hfib : ∀ x y, s x = s y → ∃ j : ℤ, (ρ ^ j) x = y)
    (hcov : ∀ x : L, ∃ (g : G) (y : S), g • s y = x) (k : ℕ) :
    (singularCohomologyB.map ℚ ℚ k ((Homeomorph.smul k₀ : L ≃ₜ L) : C(L, L)) :
      Module.End ℚ _) = 1 := by
  refine LinearMap.ext fun c => ?_
  rw [Module.End.one_apply, ← sub_eq_zero]
  let σ : G → C(S, L) := fun g => ((Homeomorph.smul g : L ≃ₜ L) : C(L, L)).comp s
  have hσ : ∀ g, IsLocalHomeomorph (σ g) := fun g =>
    (Homeomorph.smul g).isLocalHomeomorph.comp hs
  let π : G → C(↥(univ : Set S), L) := fun g =>
    (σ g).comp ⟨Subtype.val, continuous_subtype_val⟩
  have hopen : ∀ g, IsOpen (range (π g)) := fun g =>
    ((hσ g).comp isOpen_univ.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenMap.isOpen_range
  have : CompactSpace ↥(univ : Set S) := (Homeomorph.Set.univ S).symm.compactSpace
  have hclosed : ∀ g, IsClosed (range (π g)) := fun g =>
    (isCompact_range (π g).continuous).isClosed
  have : ConnectedSpace ↥(univ : Set S) :=
    (Homeomorph.Set.univ S).symm.surjective.connectedSpace (Homeomorph.Set.univ S).symm.continuous
  have hpre : ∀ g, IsPreconnected (range (π g)) := fun g =>
    isPreconnected_range (π g).continuous
  refine eq_zero_of_forall_map_subsetInclusion_eq_zero
    (S := fun C : ↥(range fun g => range (π g)) => (C : Set L)) (fun C => ?_) ?_
    (fun x => ?_) fun C => ?_
  · obtain ⟨g, hg⟩ := C.2
    exact hg ▸ hopen g
  · rintro ⟨_, g, rfl⟩ ⟨_, g', rfl⟩ hne
    refine Set.disjoint_left.2 fun x hx hx' => hne (Subtype.ext ?_)
    exact Subset.antisymm
      ((hpre g).subset_isClopen ⟨hclosed g', hopen g'⟩ ⟨x, hx, hx'⟩)
      ((hpre g').subset_isClopen ⟨hclosed g, hopen g⟩ ⟨x, hx', hx⟩)
  · obtain ⟨g, y, rfl⟩ := hcov x
    exact ⟨⟨_, g, rfl⟩, ⟨y, trivial⟩, rfl⟩
  · obtain ⟨_, g, rfl⟩ := C
    refine injective_map_rangeMap_lift hfree (hσ g)
      (fun y => (congrArg (g • ·) (hρs y)).trans (smul_comm g k₀ (s y)))
      (fun x y e => hfib x y (MulAction.injective g e)) k ((Eq.trans ?_ (map_zero _).symm))
    show singularCohomologyB.map ℚ ℚ k (rangeMap (π g))
      (singularCohomologyB.map ℚ ℚ k (subsetInclusion (range (π g))) _) = 0
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show (subsetInclusion (range (π g))).comp (rangeMap (π g)) =
        (σ g).comp ⟨Subtype.val, continuous_subtype_val⟩ from rfl,
      singularCohomologyB.map_comp, LinearMap.comp_apply]
    refine Eq.trans (congrArg _ ?_) (map_zero _)
    rw [map_sub, sub_eq_zero, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show ((Homeomorph.smul k₀ : L ≃ₜ L) : C(L, L)).comp (σ g) = (σ g).comp (ρ : C(S, S)) from
        ContinuousMap.ext fun y =>
          (smul_comm k₀ g (s y)).trans (congrArg (g • ·) (hρs y)).symm,
      singularCohomologyB.map_comp, LinearMap.comp_apply,
      singularCohomologyB.map_eq_of_homotopic ℚ ℚ k hρid, singularCohomologyB.map_id,
      LinearMap.id_apply]

variable {N : ℕ} {g : G}

/-- **The end has no primitive cohomology.**  Some power of the generator whose exponent `N` does
not divide acts as the identity. -/
theorem primitivePart_end_eq_bot (hN : 0 < N) (hg : orderOf g = N)
    (hgen : k₀ ∈ Subgroup.zpowers g) (hk₀ : k₀ ≠ 1)
    (hfree : ∀ (g : G) (x : L), g • x = x → g = 1)
    (hs : IsLocalHomeomorph s) (hρid : ContinuousMap.Homotopic (ρ : C(S, S)) (ContinuousMap.id S))
    (hρs : ∀ y, s (ρ y) = k₀ • s y) (hfib : ∀ x y, s x = s y → ∃ j : ℤ, (ρ ^ j) x = y)
    (hcov : ∀ x : L, ∃ (g : G) (y : S), g • s y = x) (k : ℕ) :
    primitivePart N (cohomologyRep G L k g) = ⊥ := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, g ^ m = k₀⁻¹ :=
    (orderOf_pos_iff.1 (hg.symm ▸ hN)).mem_powers_iff_mem_zpowers.2 (inv_mem hgen)
  refine primitivePart_eq_bot_of_pow_eq_one (m := m) hN (fun h => hk₀ (inv_eq_one.1 ?_)) ?_
  · rw [← hm, orderOf_dvd_iff_pow_eq_one.1 (hg.symm ▸ h)]
  · rw [← map_pow, hm]
    show singularCohomologyB.map ℚ ℚ k ((Homeomorph.smul k₀⁻¹⁻¹ : L ≃ₜ L) : C(L, L)) = _
    rw [inv_inv]
    exact map_smul_eq_one_of_homotopic_lift hfree hs hρid hρs hfib hcov k

end CassonGordon
