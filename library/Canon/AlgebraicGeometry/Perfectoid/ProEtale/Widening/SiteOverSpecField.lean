import Canon.AlgebraicGeometry.Perfectoid.ProEtale
import Mathlib.Algebra.Field.ZMod
import Mathlib.AlgebraicGeometry.Spec
import Mathlib.Topology.Instances.ZMod

noncomputable section

namespace ProEtaleWidening.SiteOverSpecField

open CategoryTheory TopologicalSpace Opposite Topology AlgebraicGeometry

universe u

section Discrete
variable {A : Type u} [CommRing A] [TopologicalSpace A] [DiscreteTopology A] (T : Finset A)
  (s : A)

instance : DiscreteTopology (Spa.RationalLocalization T s) := by
  let t₀ : TopologicalSpace (Localization.Away s) := ⊥
  have : DiscreteTopology (Localization.Away s) := ⟨rfl⟩
  let τ₀ : RingTopology (Localization.Away s) :=
    { toTopologicalSpace := t₀, toIsTopologicalRing := inferInstance }
  have hle : Spa.rationalLocalizationTopology T s ≤ τ₀ := by
    refine sInf_le ⟨fun U hU => ⟨⊥, isOpen_discrete _, ?_⟩, continuous_of_discreteTopology,
      fun t _ U hU => ⟨{0}, (isOpen_discrete _).mem_nhds rfl, fun v hv _ _ => ?_⟩⟩
    · rintro x hx
      rw [SetLike.mem_coe, AddSubgroup.mem_bot] at hx
      exact hx ▸ mem_of_mem_nhds hU
    · rw [Set.mem_singleton_iff.1 hv, zero_mul]
      exact mem_of_mem_nhds hU
  exact ⟨le_antisymm hle bot_le⟩

instance : DiscreteUniformity (Spa.RationalLocalization T s) := by
  rw [discreteUniformity_iff_setRelId_mem_uniformity, uniformity_eq_comap_nhds_zero]
  refine ⟨{0}, (isOpen_discrete _).mem_nhds rfl, fun p hp => ?_⟩
  exact (sub_eq_zero.1 (Set.mem_singleton_iff.1 hp)).symm

instance : CompleteSpace (Spa.RationalLocalization T s) := by
  refine ⟨fun {F} hF => ?_⟩
  obtain ⟨S, hS, hSS⟩ :=
    Filter.mem_prod_self_iff.1 (hF.2 (DiscreteUniformity.relId_mem_uniformity _))
  obtain ⟨a, ha⟩ := hF.1.nonempty_of_mem hS
  refine ⟨a, ?_⟩
  rw [nhds_discrete, Filter.le_pure_iff]
  exact Filter.mem_of_superset hS fun x hx => hSS (Set.mk_mem_prod hx ha)

/-- For a discrete ring, `A(T/s) → A(T/s)^` is onto. -/
theorem coe_surjective :
    Function.Surjective ((↑) : Spa.RationalLocalization T s → Spa.RationalCompletion T s) := by
  have h := (UniformSpace.Completion.isUniformEmbedding_coe
    (Spa.RationalLocalization T s)).isUniformInducing.isComplete_range.isClosed
  rw [← Set.range_eq_univ, ← (UniformSpace.Completion.denseRange_coe).closure_range,
    h.closure_eq]

instance : DiscreteTopology (Spa.RationalCompletion T s) :=
  ((UniformSpace.Completion.isUniformEmbedding_coe
    (Spa.RationalLocalization T s)).isEmbedding.toHomeomorphOfSurjective
      (coe_surjective T s)).discreteTopology

/-- For a discrete ring and `s = 0`, the completed rational localisation `A(T/0)^` is the zero ring.
-/
theorem subsingleton_rationalCompletion_of_eq_zero (h : s = 0) :
    Subsingleton (Spa.RationalCompletion T s) := by
  have : Subsingleton (Spa.RationalLocalization T s) := by
    subst h
    exact IsLocalization.subsingleton (S := Localization.Away (0 : A))
      (M := Submonoid.powers (0 : A)) (Submonoid.mem_powers 0)
  exact (coe_surjective T s).subsingleton

end Discrete

section DiscreteField
variable {k : Type u} [Field k] [TopologicalSpace k] [DiscreteTopology k] (T : Finset k) (s : k)

/-- For a discrete field `k`, the map `k → k(T/s)^` is onto. -/
theorem toRationalCompletion_surjective :
    Function.Surjective (Spa.toRationalCompletion T s) := by
  refine (coe_surjective T s).comp fun z => ?_
  obtain ⟨⟨a, m⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (S := Localization.Away s) (Submonoid.powers s) z
  by_cases hs : s = 0
  · have : Subsingleton (Spa.RationalLocalization T s) := by
      subst hs
      exact IsLocalization.subsingleton (S := Localization.Away (0 : k))
        (Submonoid.mem_powers (0 : k))
    exact ⟨0, Subsingleton.elim _ _⟩
  · obtain ⟨n, hn⟩ := m.2
    refine ⟨a * (m : k)⁻¹, ?_⟩
    show algebraMap k (Localization.Away s) (a * (m : k)⁻¹) =
      IsLocalization.mk' (Localization.Away s) a m
    rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, mul_assoc,
      inv_mul_cancel₀ (hn ▸ pow_ne_zero n hs), mul_one]

/-- For a discrete field `k` and `s ≠ 0`, the map `k → k(T/s)^` is injective. -/
theorem toRationalCompletion_injective (hs : s ≠ 0) :
    Function.Injective (Spa.toRationalCompletion T s) := by
  have : Nontrivial (Spa.RationalLocalization T s) :=
    (IsLocalization.atUnit k (Localization.Away s) s (Ne.isUnit hs)).toEquiv.symm.nontrivial
  have : Nontrivial (Spa.RationalCompletion T s) :=
    (UniformSpace.Completion.coe_injective _).nontrivial
  exact (Spa.toRationalCompletion T s).injective

end DiscreteField

/-- The pullback `|σ(·)|` of a valuative relation along a ring map `σ`. -/
abbrev comapRel {R R' : Type u} [CommRing R] [CommRing R'] (σ : R →+* R')
    (v : ValuativeRel R') : ValuativeRel R where
  vle a b := v.vle (σ a) (σ b)
  vle_total a b := v.vle_total _ _
  vle_trans h₁ h₂ := v.vle_trans h₁ h₂
  vle_add h₁ h₂ := by rw [map_add]; exact v.vle_add h₁ h₂
  mul_vle_mul_left h z := by rw [map_mul, map_mul]; exact v.mul_vle_mul_left h _
  vle_mul_cancel h₀ h := by
    rw [map_mul, map_mul] at h; rw [map_zero] at h₀; exact v.vle_mul_cancel h₀ h
  not_vle_one_zero := by rw [map_one, map_zero]; exact v.not_vle_one_zero
  vle_mul_comm := fun {_ _} => by rw [map_mul, map_mul]; exact v.vle_mul_comm

/-- The trivial valuative relation `|x| ≤ |y| ↔ (y = 0 → x = 0)` on a field. -/
abbrev trivialRel (k : Type u) [Field k] : ValuativeRel k where
  vle x y := y = 0 → x = 0
  vle_total x y := (em (x = 0)).imp (fun hx _ => hx) fun hx h => (hx h).elim
  vle_trans h₁ h₂ hz := h₁ (h₂ hz)
  vle_add h₁ h₂ hz := by rw [h₁ hz, h₂ hz, add_zero]
  mul_vle_mul_left h z hz := by
    rcases mul_eq_zero.1 hz with hy | hz'
    · rw [h hy, zero_mul]
    · rw [hz', mul_zero]
  vle_mul_cancel {x y z} h₀ h hy := by
    have hz : z ≠ 0 := fun hz => h₀ fun _ => hz
    exact (mul_eq_zero.1 (h (by rw [hy, zero_mul]))).resolve_right hz
  not_vle_one_zero h := one_ne_zero (h rfl)
  vle_mul_comm h := by rwa [mul_comm]

section SpecField
variable (k : Type u) [Field k]

/-- In a field, every element outside a prime is a unit. -/
theorem primeCompl_le_isUnit (x : PrimeSpectrum k) :
    x.asIdeal.primeCompl ≤ IsUnit.submonoid k :=
  fun _ hm => Ne.isUnit fun h => hm (h ▸ x.asIdeal.zero_mem)

/-- `Spec k` as a locally ringed space. -/
abbrev specFieldSpace : LocallyRingedSpace.{u} :=
  Spec.locallyRingedSpaceObj (CommRingCat.of k)

/-- The stalk of `Spec k` at its point is `k`. -/
def stalkEquiv (x : PrimeSpectrum k) : k ≃+* (specFieldSpace k).presheaf.stalk x :=
  (IsLocalization.atUnits k x.asIdeal.primeCompl
    (S := (Spec.structureSheaf k).presheaf.stalk x) (primeCompl_le_isUnit k x)).toRingEquiv

/-- The isomorphism `k ≅ 𝒪_{Spec k, x}` is `toStalk`. -/
theorem stalkEquiv_apply (x : PrimeSpectrum k) (a : k) :
    stalkEquiv k x a = StructureSheaf.toStalk k x a :=
  AlgEquiv.commutes (IsLocalization.atUnits k x.asIdeal.primeCompl
    (S := (Spec.structureSheaf k).presheaf.stalk x) (primeCompl_le_isUnit k x)) a

/-- `Spec k` with the trivial valuation on its stalk. -/
abbrev specFieldVLRS : ValuedLocallyRingedSpace.{u} where
  toLocallyRingedSpace := specFieldSpace k
  valuation x := comapRel (stalkEquiv k x).symm.toRingHom (trivialRel k)
  vle_zero_iff x f := by
    obtain ⟨a, rfl⟩ := (stalkEquiv k x).surjective f
    show ((stalkEquiv k x).symm 0 = 0 →
      (stalkEquiv k x).symm (stalkEquiv k x a) = 0) ↔ _
    rw [map_zero, RingEquiv.symm_apply_apply]
    refine ⟨fun h hu => ?_, fun h _ => ?_⟩
    · rw [h rfl, map_zero] at hu
      exact not_isUnit_zero hu
    · by_contra ha
      exact h ((Ne.isUnit ha).map _)

/-- The map `k → 𝒪_{Spec k}(U)`. -/
abbrev specFieldSection (U : Opens (specFieldVLRS k).carrier) :
    k →+* (specFieldVLRS k).presheaf.obj (op U) :=
  @algebraMap k _ _ _ (StructureSheaf.openAlgebra k (op U))

/-- The germ of `a ∈ k` at the point of `Spec k`. -/
theorem germ_specFieldSection (U : Opens (specFieldVLRS k).carrier)
    (x : (specFieldVLRS k).carrier) (hx : x ∈ U) (a : k) :
    (specFieldVLRS k).presheaf.germ U x hx (specFieldSection k U a) = stalkEquiv k x a := by
  exact (StructureSheaf.algebraMap_germ_apply U x hx a).trans (stalkEquiv_apply k x a).symm

variable [TopologicalSpace k] [DiscreteTopology k]

/-- The point of `Spa(k, k)`, `k` a discrete field: the trivial valuation. -/
def trivialPoint : Spa (HuberPair.ofDiscrete k) :=
  ⟨trivialRel k, fun _ => isOpen_discrete _, fun _ _ h => (one_ne_zero h).elim⟩

/-- `Spa(k, k)` is the single point `trivialPoint`. -/
theorem eq_trivialPoint (x : Spa (HuberPair.ofDiscrete k)) : x = trivialPoint k := by
  refine Subtype.ext <| ValuativeRel.ext <| funext fun a => funext fun b => propext ⟨fun h hb => ?_,
    fun h => ?_⟩
  · subst hb
    by_contra ha
    have h' := x.1.mul_vle_mul_left h a⁻¹
    rw [mul_inv_cancel₀ ha, zero_mul] at h'
    exact x.1.not_vle_one_zero h'
  · by_cases hb : b = 0
    · rw [h hb, hb]; exact @ValuativeRel.vle_refl _ _ x.1 0
    · have h1 := x.1.mul_vle_mul_left (x.2.2 b⁻¹ trivial) b
      rw [inv_mul_cancel₀ hb, one_mul] at h1
      exact x.1.vle_trans (x.2.2 a trivial) h1

/-- The homeomorphism `Spec k ≃ Spa(k, k)` of one-point spaces. -/
def specFieldHomeomorph : (⊤ : Opens (specFieldVLRS k).carrier) ≃ₜ Spa (HuberPair.ofDiscrete k)
    where
  toFun _ := trivialPoint k
  invFun _ := ⟨(default : PrimeSpectrum k), trivial⟩
  left_inv _ := Subtype.ext (Subsingleton.elim (α := PrimeSpectrum k) _ _)
  right_inv x := (eq_trivialPoint k x).symm
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- `e⁻¹ U(T/s)` is all of `Spec k` if `s ≠ 0` and empty if `s = 0`. -/
theorem mem_V_iff (W : RationalPreimage (specFieldHomeomorph k))
    (x : (specFieldVLRS k).carrier) : x ∈ W.V ↔ W.s ≠ 0 := by
  refine (W.mem_iff ⟨x, trivial⟩).trans ?_
  show (∀ t ∈ W.T, W.s = 0 → t = 0) ∧ ¬ ((0 : k) = 0 → W.s = 0) ↔ _
  exact ⟨fun h hs => h.2 fun _ => hs, fun h => ⟨fun _ _ hs => (h hs).elim, fun h' => h (h' rfl)⟩⟩

/-- `ψ_W : k(T/s)^ → 𝒪(W)` for `Spec k`; `k(T/s)^` is `k` or `0`. -/
def specFieldψ (W : RationalPreimage (specFieldHomeomorph k)) :
    Spa.RationalCompletion W.T W.s →+* (specFieldVLRS k).presheaf.obj (op W.V) :=
  RingHom.liftOfRightInverse (Spa.toRationalCompletion W.T W.s) _
    (Function.rightInverse_surjInv (toRationalCompletion_surjective W.T W.s))
    ⟨specFieldSection k W.V, fun a ha => by
      by_cases hs : W.s = 0
      · have hV : W.V = ⊥ := eq_bot_iff.2 fun x hx => ((mem_V_iff k W x).1 hx hs).elim
        exact @Subsingleton.elim _ (CommRingCat.subsingleton_of_isTerminal
          ((Spec.structureSheaf k).isTerminalOfEqEmpty hV)) _ _
      · rw [RingHom.mem_ker] at ha ⊢
        rw [toRationalCompletion_injective W.T W.s hs (ha.trans (map_zero _).symm), map_zero]⟩

/-- `ψ_W` extends `k → 𝒪(W)`. -/
theorem specFieldψ_comp (W : RationalPreimage (specFieldHomeomorph k)) :
    (specFieldψ k W).comp (Spa.toRationalCompletion W.T W.s) = specFieldSection k W.V :=
  RingHom.liftOfRightInverse_comp _ _ _ _

/-- `ψ_W` extends `k → 𝒪(W)`, pointwise. -/
theorem specFieldψ_apply (W : RationalPreimage (specFieldHomeomorph k)) (a : k) :
    specFieldψ k W (Spa.toRationalCompletion W.T W.s a) = specFieldSection k W.V a :=
  RingHom.congr_fun (specFieldψ_comp k W) a

/-- The chart `Spec k ≅ Spa^ind(k, k)`. -/
def specFieldChart : (specFieldVLRS k).AffinoidChart where
  U := ⊤
  A := k
  P := HuberPair.ofDiscrete k
  t2Space := inferInstance
  complete F hF hC := by
    obtain ⟨S, hS, hSS⟩ := hC {0} ((isOpen_discrete _).mem_nhds rfl)
    obtain ⟨a, ha⟩ := hF.nonempty_of_mem hS
    refine ⟨a, ?_⟩
    rw [nhds_discrete, Filter.le_pure_iff]
    exact Filter.mem_of_superset hS fun x hx => sub_eq_zero.1 (hSS x hx a ha)
  e := specFieldHomeomorph k
  φ := specFieldSection k ⊤
  vle_iff y a b := by
    show ((stalkEquiv k y.1).symm ((specFieldVLRS k).presheaf.germ
        ⊤ y.1 y.2 (specFieldSection k ⊤ b)) = 0 →
      (stalkEquiv k y.1).symm ((specFieldVLRS k).presheaf.germ
        ⊤ y.1 y.2 (specFieldSection k ⊤ a)) = 0) ↔ (b = 0 → a = 0)
    rw [germ_specFieldSection, germ_specFieldSection, RingEquiv.symm_apply_apply,
      RingEquiv.symm_apply_apply]
  ψ := specFieldψ k
  ψ_comp W := by rw [specFieldψ_comp]; rfl
  exists_restrict W W' h := by
    have hker : RingHom.ker (Spa.toRationalCompletion W.T W.s) ≤
        RingHom.ker (Spa.toRationalCompletion W'.T W'.s) := by
      by_cases hs : W.s = 0
      · have hs' : W'.s = 0 := by
          by_contra hs'
          exact (mem_V_iff k W (default : PrimeSpectrum k)).1
            (h ((mem_V_iff k W' (default : PrimeSpectrum k)).2 hs')) hs
        have := subsingleton_rationalCompletion_of_eq_zero W'.T W'.s hs'
        exact fun _ _ => Subsingleton.elim _ _
      · intro a ha
        rw [RingHom.mem_ker] at ha ⊢
        rw [toRationalCompletion_injective W.T W.s hs (ha.trans (map_zero _).symm), map_zero]
    let ρ := RingHom.liftOfRightInverse (Spa.toRationalCompletion W.T W.s) _
      (Function.rightInverse_surjInv (toRationalCompletion_surjective W.T W.s)) ⟨_, hker⟩
    have hρ : ρ.comp (Spa.toRationalCompletion W.T W.s) = Spa.toRationalCompletion W'.T W'.s :=
      RingHom.liftOfRightInverse_comp _ _ _ _
    refine ⟨ρ, continuous_of_discreteTopology, hρ, ?_⟩
    refine (RingHom.cancel_right (toRationalCompletion_surjective W.T W.s)).1
      (RingHom.ext fun a => ?_)
    have h3 := RingHom.congr_fun hρ a
    simp only [RingHom.comp_apply] at h3 ⊢
    rw [specFieldψ_apply, h3, specFieldψ_apply]
    rfl
  exists_germ_eq y f := by
    let W₀ : RationalPreimage (specFieldHomeomorph k) :=
      ⟨∅, 1, isOpen_discrete _, ⊤, le_rfl, fun _ => iff_of_true trivial
        ⟨fun t ht => absurd ht (Finset.notMem_empty t), fun h => one_ne_zero (h rfl)⟩⟩
    refine ⟨W₀, trivial, Spa.toRationalCompletion W₀.T W₀.s ((stalkEquiv k y.1).symm f), ?_⟩
    exact (congrArg _ (specFieldψ_apply k W₀ _)).trans
      ((germ_specFieldSection k W₀.V y.1 trivial _).trans (RingEquiv.apply_symm_apply _ f))
  exists_restrict_eq_zero y W hy g h0 := by
    obtain ⟨a, rfl⟩ := toRationalCompletion_surjective W.T W.s g
    refine ⟨W, le_rfl, hy, RingHom.id _, continuous_id, RingHom.id_comp _, ?_⟩
    rw [specFieldψ_apply, germ_specFieldSection] at h0
    rw [RingHom.id_apply, (stalkEquiv k y.1).map_eq_zero_iff.1 h0, map_zero]
  isOpen_not_vle _ _ _ _ := isOpen_discrete _

end SpecField

/-- `2` is prime, so `ZMod 2` is the field `𝔽₂`. -/
instance fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

end ProEtaleWidening.SiteOverSpecField
