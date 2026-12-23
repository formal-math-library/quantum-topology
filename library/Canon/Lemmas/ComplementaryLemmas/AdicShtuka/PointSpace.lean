import Canon.AlgebraicGeometry.Adic.PreAdicSpace
import Mathlib.AlgebraicGeometry.Spec
import Mathlib.Algebra.DualNumber

/-!
# One-point spaces

For a discrete ring `R` in which every element is a unit or nilpotent, `Spa(R, R) = Spec R` is a
space with one point (a field, or the dual numbers).
-/

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

namespace ComplementaryLemmas.PointSpace

noncomputable section
set_option linter.unusedSectionVars false
open Topology

/-- Every element of `R` is a unit or nilpotent. -/
def UnitOrNil (R : Type u) [CommRing R] : Prop :=
  ∀ x : R, IsUnit x ∨ IsNilpotent x

section Ring
variable {R : Type u} [CommRing R]

/-- `x * y` is nilpotent if `x` is. -/
theorem nil_mul {x : R} (y : R) (hx : IsNilpotent x) : IsNilpotent (x * y) := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, by rw [mul_pow, hn, zero_mul]⟩

/-- If `x * u` is nilpotent for a unit `u`, so is `x`. -/
theorem nil_of_mul_unit {x u : R} (hu : IsUnit u) (h : IsNilpotent (x * u)) : IsNilpotent x := by
  have := nil_mul (↑hu.unit⁻¹ : R) h
  rwa [mul_assoc, IsUnit.mul_val_inv, mul_one] at this

theorem UnitOrNil.isNilpotent_iff [Nontrivial R] (hR : UnitOrNil R) (x : R) :
    IsNilpotent x ↔ ¬ IsUnit x :=
  ⟨fun h hu => hu.not_isNilpotent h, fun h => (hR x).resolve_left h⟩

theorem UnitOrNil.of_ringEquiv {S : Type u} [CommRing S] (hR : UnitOrNil R) (e : R ≃+* S) :
    UnitOrNil S := by
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  exact (hR x).imp (fun h => h.map e) (fun h => h.map e)

/-- The valuative relation `|x| ≤ |y| ↔ (y nilpotent → x nilpotent)`. -/
@[instance_reducible]
def nilRel [Nontrivial R] (hR : UnitOrNil R) : ValuativeRel R where
  vle x y := IsNilpotent y → IsNilpotent x
  vle_total x y := by
    by_cases hx : IsNilpotent x
    · exact Or.inl fun _ => hx
    · exact Or.inr fun h => (hx h).elim
  vle_trans h₁ h₂ hz := h₁ (h₂ hz)
  vle_add h₁ h₂ hz := Commute.isNilpotent_add (Commute.all _ _) (h₁ hz) (h₂ hz)
  mul_vle_mul_left {x y} h z hyz := by
    rcases hR z with hz | hz
    · exact nil_mul z (h (nil_of_mul_unit hz hyz))
    · rw [mul_comm]; exact nil_mul x hz
  vle_mul_cancel {x y z} h₀ h hy := by
    have hz : IsUnit z := (hR z).resolve_right fun hz => h₀ fun _ => hz
    exact nil_of_mul_unit hz (h (nil_mul z hy))
  not_vle_one_zero h := isUnit_one.not_isNilpotent (h IsNilpotent.zero)
  vle_mul_comm h := by rwa [mul_comm]

/-- Nilpotents lie in every prime. -/
theorem mem_of_isNilpotent (p : PrimeSpectrum R) {x : R} (hx : IsNilpotent x) :
    x ∈ p.asIdeal := by
  obtain ⟨n, hn⟩ := hx
  exact p.isPrime.mem_of_pow_mem n (hn ▸ p.asIdeal.zero_mem)

theorem mem_prime_iff (hR : UnitOrNil R) (p : PrimeSpectrum R) (x : R) :
    x ∈ p.asIdeal ↔ IsNilpotent x :=
  ⟨fun h => (hR x).resolve_left fun hu => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu),
    mem_of_isNilpotent p⟩

theorem subsingleton_primeSpectrum (hR : UnitOrNil R) : Subsingleton (PrimeSpectrum R) :=
  ⟨fun p q => PrimeSpectrum.ext (Ideal.ext fun x =>
    (mem_prime_iff hR p x).trans (mem_prime_iff hR q x).symm)⟩

theorem primeCompl_le_isUnit (hR : UnitOrNil R) (p : PrimeSpectrum R) :
    p.asIdeal.primeCompl ≤ IsUnit.submonoid R :=
  fun a ha => (hR a).resolve_right fun h => ha (mem_of_isNilpotent p h)

end Ring

namespace DiscreteSpa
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

/-- `A(T/s) → A(T/s)^` is onto for discrete `A`. -/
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

/-- For nilpotent `s`, `A(T/s)^ = 0`. -/
theorem subsingleton_of_isNilpotent (h : IsNilpotent s) :
    Subsingleton (Spa.RationalCompletion T s) := by
  obtain ⟨n, hn⟩ := h
  have : Subsingleton (Spa.RationalLocalization T s) :=
    IsLocalization.subsingleton (S := Localization.Away s) (M := Submonoid.powers s)
      ⟨n, hn⟩
  exact (coe_surjective T s).subsingleton

/-- For a unit `s`, `A → A(T/s)^` is bijective. -/
theorem bijective_of_isUnit (hs : IsUnit s) :
    Function.Bijective (Spa.toRationalCompletion T s) := by
  let e := IsLocalization.atUnit A (Localization.Away s) s hs
  have he : ∀ a, e a = algebraMap A (Localization.Away s) a := fun a => e.commutes a
  have hb : Function.Bijective (algebraMap A (Spa.RationalLocalization T s)) := by
    refine ⟨fun a b h => e.injective ?_, fun y => ?_⟩
    · rw [he, he]; exact h
    · obtain ⟨a, ha⟩ := e.surjective y
      exact ⟨a, (he a).symm.trans ha⟩
  refine ⟨(UniformSpace.Completion.coe_injective _).comp hb.1,
    (coe_surjective T s).comp hb.2⟩

/-- `A → A(T/s)^` is onto when `s` is a unit or nilpotent. -/
theorem surjective_of_unitOrNil (hA : UnitOrNil A) :
    Function.Surjective (Spa.toRationalCompletion T s) := by
  rcases hA s with hs | hs
  · exact (bijective_of_isUnit T s hs).2
  · have := subsingleton_of_isNilpotent T s hs
    exact fun _ => ⟨0, Subsingleton.elim _ _⟩

end DiscreteSpa

section SpecSpace
variable {R : Type u} [CommRing R] [Nontrivial R] (hR : UnitOrNil R)

/-- The stalk of `Spec R` is `R`. -/
def stalkEquiv (x : PrimeSpectrum R) :
    R ≃+* (Spec.locallyRingedSpaceObj (CommRingCat.of R)).presheaf.stalk x :=
  (IsLocalization.atUnits R x.asIdeal.primeCompl
    (S := (Spec.structureSheaf R).presheaf.stalk x) (primeCompl_le_isUnit hR x)).toRingEquiv

theorem stalkEquiv_apply (x : PrimeSpectrum R) (a : R) :
    stalkEquiv hR x a = StructureSheaf.toStalk R x a :=
  AlgEquiv.commutes (IsLocalization.atUnits R x.asIdeal.primeCompl
    (S := (Spec.structureSheaf R).presheaf.stalk x) (primeCompl_le_isUnit hR x)) a

include hR in
theorem unitOrNil_stalk (x : PrimeSpectrum R) :
    UnitOrNil ((Spec.locallyRingedSpaceObj (CommRingCat.of R)).presheaf.stalk x) :=
  hR.of_ringEquiv (stalkEquiv hR x)

/-- `Spec R` with the valuation `nilRel` on its stalk. -/
abbrev vlrs : ValuedLocallyRingedSpace.{u} where
  toLocallyRingedSpace := Spec.locallyRingedSpaceObj (CommRingCat.of R)
  valuation x := nilRel (unitOrNil_stalk hR x)
  vle_zero_iff x f :=
    ⟨fun h => ((unitOrNil_stalk hR x).isNilpotent_iff f).1 (h IsNilpotent.zero),
      fun h _ => ((unitOrNil_stalk hR x).isNilpotent_iff f).2 h⟩

/-- The map `R → 𝒪(U)`. -/
abbrev section' (U : Opens (vlrs hR).carrier) : R →+* (vlrs hR).presheaf.obj (op U) :=
  @algebraMap R _ _ _ (StructureSheaf.openAlgebra R (op U))

theorem germ_section' (U : Opens (vlrs hR).carrier) (x : (vlrs hR).carrier) (hx : x ∈ U)
    (a : R) : (vlrs hR).presheaf.germ U x hx (section' hR U a) = stalkEquiv hR x a :=
  (StructureSheaf.algebraMap_germ_apply U x hx a).trans (stalkEquiv_apply hR x a).symm

variable [TopologicalSpace R] [DiscreteTopology R]

/-- The point `nilRel` of `Spa(R, R)`. -/
def spaPt : Spa (HuberPair.ofDiscrete R) :=
  ⟨nilRel hR, fun _ => isOpen_discrete _, fun _ _ h => (isUnit_one.not_isNilpotent h).elim⟩

theorem vle_zero_of_isNilpotent (v : ValuativeRel R) {n : R} (hn : IsNilpotent n) :
    v.vle n 0 := by
  by_contra h
  have key : ∀ k : ℕ, ¬ v.vle (n ^ k) 0 := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact v.not_vle_one_zero
    | succ k ih =>
      intro hk
      rw [pow_succ, ← zero_mul n] at hk
      exact ih (v.vle_mul_cancel h hk)
  obtain ⟨m, hm⟩ := hn
  exact key m (hm ▸ @ValuativeRel.vle_refl _ _ v 0)

/-- `Spa(R, R)` is the single point `spaPt`. -/
theorem eq_spaPt (x : Spa (HuberPair.ofDiscrete R)) : x = spaPt hR := by
  have hplus : ∀ a, x.1.vle a 1 := fun a => x.2.2 a trivial
  have hunit : ∀ {u : R}, IsUnit u → x.1.vle 1 u := fun {u} hu => by
    have h := x.1.mul_vle_mul_left (hplus ↑hu.unit⁻¹) u
    rwa [IsUnit.val_inv_mul, one_mul] at h
  refine Subtype.ext <| ValuativeRel.ext <| funext fun a => funext fun b => propext ⟨fun h hb => ?_,
    fun h => ?_⟩
  · refine (hR a).resolve_left fun ha => x.1.not_vle_one_zero ?_
    exact x.1.vle_trans (hunit ha) (x.1.vle_trans h (vle_zero_of_isNilpotent x.1 hb))
  · rcases hR b with hb | hb
    · exact x.1.vle_trans (hplus a) (hunit hb)
    · exact x.1.vle_trans (vle_zero_of_isNilpotent x.1 (h hb)) (@ValuativeRel.zero_vle _ _ x.1 b)

/-- The point of `Spec R`. -/
def pt : PrimeSpectrum R :=
  Classical.choice (PrimeSpectrum.nonempty_iff_nontrivial.2 inferInstance)

/-- `Spec R ≃ Spa(R, R)`. -/
def homeomorph : (⊤ : Opens (vlrs hR).carrier) ≃ₜ Spa (HuberPair.ofDiscrete R) where
  toFun _ := spaPt hR
  invFun _ := ⟨pt, trivial⟩
  left_inv _ := Subtype.ext ((subsingleton_primeSpectrum hR).elim _ _)
  right_inv x := (eq_spaPt hR x).symm
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

theorem mem_V_iff (W : RationalPreimage (homeomorph hR)) (x : (vlrs hR).carrier) :
    x ∈ W.V ↔ IsUnit W.s := by
  refine (W.mem_iff ⟨x, trivial⟩).trans ?_
  show (∀ t ∈ W.T, IsNilpotent W.s → IsNilpotent t) ∧ ¬ (IsNilpotent (0 : R) → IsNilpotent W.s)
    ↔ _
  refine ⟨fun h => (hR W.s).resolve_right fun hs => h.2 fun _ => hs, fun h => ⟨fun _ _ hs =>
    (h.not_isNilpotent hs).elim, fun h' => h.not_isNilpotent (h' IsNilpotent.zero)⟩⟩

/-- `ψ_W : R(T/s)^ → 𝒪(W)`. -/
def ψ (W : RationalPreimage (homeomorph hR)) :
    Spa.RationalCompletion W.T W.s →+* (vlrs hR).presheaf.obj (op W.V) :=
  RingHom.liftOfRightInverse (Spa.toRationalCompletion W.T W.s) _
    (Function.rightInverse_surjInv (DiscreteSpa.surjective_of_unitOrNil W.T W.s hR))
    ⟨section' hR W.V, fun a ha => by
      rcases hR W.s with hs | hs
      · rw [RingHom.mem_ker] at ha ⊢
        rw [(DiscreteSpa.bijective_of_isUnit W.T W.s hs).1 (ha.trans (map_zero _).symm),
          map_zero]
      · have hV : W.V = ⊥ := eq_bot_iff.2 fun x hx =>
          (((mem_V_iff hR W x).1 hx).not_isNilpotent hs).elim
        exact @Subsingleton.elim _ (CommRingCat.subsingleton_of_isTerminal
          ((Spec.structureSheaf R).isTerminalOfEqEmpty hV)) _ _⟩

theorem ψ_comp (W : RationalPreimage (homeomorph hR)) :
    (ψ hR W).comp (Spa.toRationalCompletion W.T W.s) = section' hR W.V :=
  RingHom.liftOfRightInverse_comp _ _ _ _

theorem ψ_apply (W : RationalPreimage (homeomorph hR)) (a : R) :
    ψ hR W (Spa.toRationalCompletion W.T W.s a) = section' hR W.V a :=
  RingHom.congr_fun (ψ_comp hR W) a

/-- The chart `Spec R ≅ Spa^ind(R, R)`. -/
def chart : (vlrs hR).AffinoidChart where
  U := ⊤
  A := R
  P := HuberPair.ofDiscrete R
  t2Space := inferInstance
  complete F hF hC := by
    obtain ⟨S, hS, hSS⟩ := hC {0} ((isOpen_discrete _).mem_nhds rfl)
    obtain ⟨a, ha⟩ := hF.nonempty_of_mem hS
    refine ⟨a, ?_⟩
    rw [nhds_discrete, Filter.le_pure_iff]
    exact Filter.mem_of_superset hS fun x hx => sub_eq_zero.1 (hSS x hx a ha)
  e := homeomorph hR
  φ := section' hR ⊤
  vle_iff y a b := by
    show (IsNilpotent ((vlrs hR).presheaf.germ ⊤ y.1 y.2 (section' hR ⊤ b)) →
      IsNilpotent ((vlrs hR).presheaf.germ ⊤ y.1 y.2 (section' hR ⊤ a))) ↔
        (IsNilpotent b → IsNilpotent a)
    rw [germ_section', germ_section', IsNilpotent.map_iff (stalkEquiv hR y.1).injective,
      IsNilpotent.map_iff (stalkEquiv hR y.1).injective]
  ψ := ψ hR
  ψ_comp W := by rw [ψ_comp]; rfl
  exists_restrict W W' h := by
    have hker : RingHom.ker (Spa.toRationalCompletion W.T W.s) ≤
        RingHom.ker (Spa.toRationalCompletion W'.T W'.s) := by
      rcases hR W.s with hs | hs
      · intro a ha
        rw [RingHom.mem_ker] at ha ⊢
        rw [(DiscreteSpa.bijective_of_isUnit W.T W.s hs).1 (ha.trans (map_zero _).symm),
          map_zero]
      · have hs' : IsNilpotent W'.s := by
          refine (hR W'.s).resolve_left fun h' => ?_
          exact ((mem_V_iff hR W pt).1 (h ((mem_V_iff hR W' pt).2 h'))).not_isNilpotent hs
        have := DiscreteSpa.subsingleton_of_isNilpotent W'.T W'.s hs'
        exact fun _ _ => Subsingleton.elim _ _
    let ρ := RingHom.liftOfRightInverse (Spa.toRationalCompletion W.T W.s) _
      (Function.rightInverse_surjInv (DiscreteSpa.surjective_of_unitOrNil W.T W.s hR))
      ⟨_, hker⟩
    have hρ : ρ.comp (Spa.toRationalCompletion W.T W.s) = Spa.toRationalCompletion W'.T W'.s :=
      RingHom.liftOfRightInverse_comp _ _ _ _
    refine ⟨ρ, continuous_of_discreteTopology, hρ, ?_⟩
    refine (RingHom.cancel_right (DiscreteSpa.surjective_of_unitOrNil W.T W.s hR)).1
      (RingHom.ext fun a => ?_)
    have h3 := RingHom.congr_fun hρ a
    simp only [RingHom.comp_apply] at h3 ⊢
    rw [ψ_apply, h3, ψ_apply]
    rfl
  exists_germ_eq y f := by
    let W₀ : RationalPreimage (homeomorph hR) :=
      ⟨∅, 1, isOpen_discrete _, ⊤, le_rfl, fun _ => iff_of_true trivial
        ⟨fun t ht => absurd ht (Finset.notMem_empty t),
          fun h => isUnit_one.not_isNilpotent (h IsNilpotent.zero)⟩⟩
    refine ⟨W₀, trivial, Spa.toRationalCompletion W₀.T W₀.s ((stalkEquiv hR y.1).symm f), ?_⟩
    exact (congrArg _ (ψ_apply hR W₀ _)).trans
      ((germ_section' hR W₀.V y.1 trivial _).trans (RingEquiv.apply_symm_apply _ f))
  exists_restrict_eq_zero y W hy g h0 := by
    obtain ⟨a, rfl⟩ := DiscreteSpa.surjective_of_unitOrNil W.T W.s hR g
    refine ⟨W, le_rfl, hy, RingHom.id _, continuous_id, RingHom.id_comp _, ?_⟩
    rw [ψ_apply, germ_section'] at h0
    rw [RingHom.id_apply, (stalkEquiv hR y.1).map_eq_zero_iff.1 h0, map_zero]
  isOpen_not_vle _ _ _ _ := isOpen_discrete _

end SpecSpace

section Space
variable {R : Type u} [CommRing R] [Nontrivial R]

/-- A ring map out of a ring whose elements are units or nilpotent reflects nilpotence. -/
theorem isNilpotent_map_iff {S : Type*} [CommRing S] [Nontrivial S] (hR : UnitOrNil R)
    (f : R →+* S) (r : R) : IsNilpotent (f r) ↔ IsNilpotent r :=
  ⟨fun h => (hR r).resolve_left fun hu => (hu.map f).not_isNilpotent h, fun h => h.map f⟩

end Space

/-- In a field every element is a unit or zero. -/
theorem unitOrNil_field (k : Type u) [Field k] : UnitOrNil k := fun x =>
  (eq_or_ne x 0).elim (fun h => Or.inr (h ▸ IsNilpotent.zero)) fun h => Or.inl h.isUnit

/-- In the dual numbers of a field every element is a unit or has square zero. -/
theorem unitOrNil_dualNumber (k : Type u) [Field k] : UnitOrNil (DualNumber k) := fun x =>
  (eq_or_ne x.fst 0).elim (fun h => Or.inr ⟨2, by
    ext
    · simp [h, pow_two]
    · simp [h, pow_two]⟩)
    fun h => Or.inl (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 h.isUnit)

end

end ComplementaryLemmas.PointSpace
