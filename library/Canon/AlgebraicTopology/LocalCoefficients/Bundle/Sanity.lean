import Canon.AlgebraicTopology.LocalCoefficients.Bundle
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.Instances.ZMod
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.FiberBundle.Basic

open Bundle Topology

noncomputable section

namespace Bundle.BundleSanity

variable {X : Type*}

/-- The fibres of the trivial bundle `X × G` are the group `G`. -/
instance trivialGroup (G : Type*) [Group G] (x : X) : Group (Trivial X G x) :=
  inferInstanceAs (Group G)

/-- The fibres of the trivial bundle `X × A` are the abelian group `A`. -/
instance trivialAddCommGroup (A : Type*) [AddCommGroup A] (x : X) :
    AddCommGroup (Trivial X A x) :=
  inferInstanceAs (AddCommGroup A)

/-- The fibres of the trivial bundle `X × R` are the ring `R`. -/
instance trivialRing (R : Type*) [Ring R] (x : X) : Ring (Trivial X R x) :=
  inferInstanceAs (Ring R)

/-- The identity is a bundle map of any bundle of groups to itself.
Catalogue: ht-def-bundle-map-of-bundles-of-groups. -/
theorem exists_bundleOfGroupsMap_id (G : Type*) (E : X → Type*) [∀ x, Group (E x)]
    [TopologicalSpace (TotalSpace G E)] :
    ∃ φ : BundleOfGroupsMap id G G E E, ∀ x a, φ.toFun x a = a :=
  ⟨⟨fun _ a => a, fun _ _ _ => rfl, fun _ => Function.bijective_id, continuous_id⟩,
    fun _ _ => rfl⟩

variable [TopologicalSpace X]

/-- A discrete space is homeomorphic to its copy `WithDiscreteTopology F`, the model fibre of the
charts of a bundle of groups. -/
def discreteHomeomorph (F : Type*) [TopologicalSpace F] [DiscreteTopology F] :
    F ≃ₜ WithDiscreteTopology F where
  toEquiv := (WithTopology.equiv F ⊥).symm
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- A local trivialisation is injective on each fibre over its base set. -/
theorem trivialization_snd_injective {F F' : Type*} [TopologicalSpace F] {E : X → Type*}
    [TopologicalSpace (TotalSpace F' E)] (e : Trivialization F (π F' E)) {y : X}
    (hy : y ∈ e.baseSet) : Function.Injective fun a : E y => (e ⟨y, a⟩).2 := by
  intro a b hab
  have ha : (⟨y, a⟩ : TotalSpace F' E) ∈ e.source := e.mem_source.2 hy
  have hb : (⟨y, b⟩ : TotalSpace F' E) ∈ e.source := e.mem_source.2 hy
  have h : e.toOpenPartialHomeomorph ⟨y, a⟩ = e.toOpenPartialHomeomorph ⟨y, b⟩ := by
    change e ⟨y, a⟩ = e ⟨y, b⟩
    rw [← e.mk_proj_snd ha, ← e.mk_proj_snd hb]
    exact Prod.ext rfl hab
  exact TotalSpace.mk_inj.1 (e.toOpenPartialHomeomorph.injOn ha hb h)

/-- The trivial bundle `X × G` of a discrete group is a bundle of groups with fibre `G`.
Catalogue: ht-def-bundle-of-groups. -/
theorem isBundleOfGroups_trivial (G : Type*) [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    IsBundleOfGroups G (Trivial X G) :=
  ⟨fun x => ⟨(Trivial.trivialization X G).transFiberHomeomorph (discreteHomeomorph G),
    Set.mem_univ x, fun _ _ _ _ => rfl⟩⟩

/-- Non-instance: fibres the cyclic group `(ℤ/5)ˣ` of order 4 have no trivialisation by group
isomorphisms onto the Klein four-group `ℤˣ × ℤˣ` (same cardinality, not isomorphic).
Catalogue: ht-def-bundle-of-groups. -/
theorem not_isBundleOfGroups_cyclic_four [Nonempty X]
    [TopologicalSpace (TotalSpace (ℤˣ × ℤˣ) fun _ : X => (ZMod 5)ˣ)] :
    ¬ IsBundleOfGroups (ℤˣ × ℤˣ) (fun _ : X => (ZMod 5)ˣ) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨e, hx, hmul⟩ := h.exists_trivialization x
  have hsq : ∀ y : ℤˣ × ℤˣ, y * y = 1 := fun y => Prod.ext (Int.units_mul_self _)
    (Int.units_mul_self _)
  have h1 := hmul x hx 1 1
  have hg := hmul x hx ⟨2, 3, by decide, by decide⟩ ⟨2, 3, by decide, by decide⟩
  rw [one_mul, hsq] at h1
  rw [hsq, ← h1] at hg
  have := trivialization_snd_injective e hx ((WithTopology.ofTopology_inj ⊥).1 hg)
  exact absurd this (by decide)

/-- Non-instance: over a nonempty base the product `X × ℝ`, with its usual total-space topology,
is not a bundle of (additive) groups with fibre `ℝ`: a chart would map the connected fibre
`{x} × ℝ` continuously and injectively into the discrete `ℝ`.
Catalogue: ht-def-bundle-of-groups. -/
theorem not_isBundleOfAddGroups_real [Nonempty X] : ¬ IsBundleOfAddGroups ℝ (Trivial X ℝ) := by
  rintro ⟨h⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨e, hx, -⟩ := h x
  have hmk : Continuous fun a : ℝ => (⟨x, a⟩ : TotalSpace ℝ (Trivial X ℝ)) :=
    (Trivial.homeomorphProd X ℝ).symm.continuous.comp (continuous_const.prodMk continuous_id)
  have he : Continuous (e ∘ fun a : ℝ => (⟨x, a⟩ : TotalSpace ℝ (Trivial X ℝ))) :=
    e.toOpenPartialHomeomorph.continuousOn.comp_continuous hmk fun _ => e.mem_source.2 hx
  have h10 := PreconnectedSpace.constant inferInstance (continuous_snd.comp he)
    (x := (1 : ℝ)) (y := 0)
  exact one_ne_zero (trivialization_snd_injective e hx h10)

/-- The trivial bundle `X × A` with its single chart is a local coefficient system with
trivial structure group.
Catalogue: ht-def-local-coefficient-system. -/
theorem exists_localCoefficientSystem_trivial (A : Type*) [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] :
    ∃ L : LocalCoefficientSystem A ⊥ (Trivial X A),
      L.atlas = {(Trivial.trivialization X A).transFiberHomeomorph (discreteHomeomorph A)} := by
  refine ⟨{ atlas := {(Trivial.trivialization X A).transFiberHomeomorph (discreteHomeomorph A)}
            exists_mem_atlas := fun x => ⟨_, rfl, Set.mem_univ x⟩
            map_add := fun e he _ _ _ _ => ?_
            coordChange_mem := fun e e' he he' _ _ => ?_ }, rfl⟩
  · rw [Set.mem_singleton_iff] at he; subst he; rfl
  · rw [Set.mem_singleton_iff] at he he'; subst he he'
    exact ⟨0, AddSubgroup.zero_mem _, Filter.Eventually.of_forall fun _ _ => rfl⟩

/-- Non-instance: an atlas of `X × ℤ` containing the identity chart and the chart composed with
`a ↦ -a` has transition `-1`, so it is not an atlas with trivial structure group.
Catalogue: ht-def-local-coefficient-system. -/
theorem not_localCoefficientSystem_neg_chart [Nonempty X] :
    ¬ ∃ L : LocalCoefficientSystem ℤ ⊥ (Trivial X ℤ),
      (Trivial.trivialization X ℤ).transFiberHomeomorph (discreteHomeomorph ℤ) ∈ L.atlas ∧
      (Trivial.trivialization X ℤ).transFiberHomeomorph
        ((Homeomorph.neg ℤ).trans (discreteHomeomorph ℤ)) ∈ L.atlas := by
  rintro ⟨L, h₁, h₂⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨g, hg, hev⟩ := L.coordChange_mem _ _ h₁ h₂ x ⟨Set.mem_univ x, Set.mem_univ x⟩
  rw [AddSubgroup.mem_bot] at hg
  subst hg
  obtain ⟨y, hy⟩ := hev.exists
  have h : (-1 : ℤ) = 1 := hy 1
  omega

/-- Non-instance: the trivial homomorphism of a nontrivial bundle of groups is not a bundle map
(bundle maps are isomorphisms on fibres).
Catalogue: ht-def-bundle-map-of-bundles-of-groups. -/
theorem not_bundleOfGroupsMap_one [Nonempty X] (G : Type*) [Group G] [Nontrivial G]
    [TopologicalSpace G] :
    ¬ ∃ φ : BundleOfGroupsMap id G G (Trivial X G) (Trivial X G), ∀ x a, φ.toFun x a = 1 := by
  rintro ⟨φ, hφ⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  exact ha ((φ.bijective' x).1 ((hφ x a).trans (hφ x 1).symm))

/-- The trivial bundle `X × ℤ` is a bundle of rings with fibre `ℤ`.
Catalogue: ht-def-bundle-of-rings. -/
theorem isBundleOfRings_trivial_int : IsBundleOfRings ℤ (Trivial X ℤ) :=
  ⟨fun x => ⟨(Trivial.trivialization X ℤ).transFiberHomeomorph (discreteHomeomorph ℤ),
    Set.mem_univ x, fun _ _ => ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩⟩⟩

/-- The product `X × ℚ`, `ℚ` given the discrete topology (Hatcher's `ℚ_δ`, not Mathlib's
instance on `ℚ`), is a bundle of rings with fibre `ℚ`.
Catalogue: ht-def-bundle-of-rings. -/
theorem isBundleOfRings_trivial_rat :
    letI : TopologicalSpace (TotalSpace ℚ (Trivial X ℚ)) := Trivial.topologicalSpace X ℚ (t₂ := ⊥)
    IsBundleOfRings ℚ (Trivial X ℚ) := by
  let : TopologicalSpace ℚ := ⊥
  have : DiscreteTopology ℚ := ⟨rfl⟩
  exact ⟨fun x => ⟨(Trivial.trivialization X ℚ).transFiberHomeomorph (discreteHomeomorph ℚ),
    Set.mem_univ x, fun _ _ => ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩⟩⟩

/-- Agreement: the underlying family of additive groups of a bundle of rings is a bundle of
groups.
Catalogue: ht-def-bundle-of-rings. -/
theorem IsBundleOfRings.isBundleOfAddGroups {R : Type*} [Ring R]
    {E : X → Type*} [∀ x, Ring (E x)] [TopologicalSpace (TotalSpace R E)]
    (h : IsBundleOfRings R E) : IsBundleOfAddGroups R E :=
  ⟨fun x => (h.exists_trivialization x).imp fun _ he =>
    ⟨he.1, fun y hy a b => ((he.2 y hy).2 a b).1⟩⟩

/-- Non-instance: `ℤ[i]` is additively but not as a ring isomorphic to `ℤ × ℤ`, so the constant
family `ℤ[i]` is not a bundle of rings with fibre `ℤ × ℤ` (`i² = -1` has no image).
Catalogue: ht-def-bundle-of-rings. -/
theorem not_isBundleOfRings_gaussianInt [Nonempty X]
    [TopologicalSpace (TotalSpace (ℤ × ℤ) fun _ : X => GaussianInt)] :
    ¬ IsBundleOfRings (ℤ × ℤ) (fun _ : X => GaussianInt) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨e, hx, he⟩ := h.exists_trivialization x
  obtain ⟨h1, hab⟩ := he x hx
  let φ : GaussianInt →+ ℤ × ℤ :=
    AddMonoidHom.mk' (fun a => (e ⟨x, a⟩).2.ofTopology) fun a b => (hab a b).1
  have hneg : (e ⟨x, -1⟩).2.ofTopology = -1 := (map_neg φ 1).trans (congrArg Neg.neg h1)
  have hII : (⟨0, 1⟩ * ⟨0, 1⟩ : GaussianInt) = -1 := by decide
  have key := (hab ⟨0, 1⟩ ⟨0, 1⟩).2
  rw [hII, hneg] at key
  have h2 := congrArg Prod.fst key
  simp only [Prod.fst_neg, Prod.fst_one, Prod.fst_mul] at h2
  nlinarith [mul_self_nonneg (e ⟨x, ⟨0, 1⟩⟩).2.ofTopology.1]

end Bundle.BundleSanity

namespace TopCat.BundleSanity

variable {M : TopCat.{0}} {n : ℕ} {x : M}

/-- Any two generators of `H_n(M, M - x; ℤ)` differ by a unit. -/
theorem exists_unit (μ ν : OrientationGenerators M n x) :
    ∃ u : ℤˣ, ν.1 = LinearMap.toSpanSingleton ℤ _ μ.1 u := by
  obtain ⟨r, hr⟩ := μ.2.2 ν.1
  obtain ⟨s, hs⟩ := ν.2.2 μ.1
  have h : r * s = 1 := μ.2.1 <| by
    have e1 := (LinearMap.toSpanSingleton ℤ _ μ.1).map_smul s r
    have e2 := LinearMap.toSpanSingleton_apply ℤ _ ν.1 s
    rw [hr] at e1
    rw [smul_eq_mul, mul_comm] at e1
    exact e1.trans (e2.symm.trans (hs.trans (LinearMap.toSpanSingleton_apply_one ℤ _ μ.1).symm))
  exact ⟨⟨r, s, h, by rw [mul_comm]; exact h⟩, hr.symm⟩

/-- The negative `-μ` of a generator, again a generator. -/
def negGenerator (μ : OrientationGenerators M n x) : OrientationGenerators M n x :=
  ⟨LinearMap.toSpanSingleton ℤ _ μ.1 (-1), by
    have : ⇑(LinearMap.toSpanSingleton ℤ _ (LinearMap.toSpanSingleton ℤ _ μ.1 (-1))) =
        ⇑(LinearMap.toSpanSingleton ℤ _ μ.1) ∘ Neg.neg := by
      funext r
      exact (LinearMap.toSpanSingleton_apply ℤ _ _ r).trans
        (((LinearMap.toSpanSingleton ℤ _ μ.1).map_smul r (-1)).symm.trans
          (by simp only [smul_eq_mul, mul_neg_one, Function.comp_apply]))
    rw [this]; exact μ.2.comp neg_involutive.bijective⟩

/-- At a point with a generator `μ`, evaluation at `μ` identifies the fibre of `M_G`
with `G`.
Catalogue: ht-con-bundle-of-groups-m-g-associated-to-an-abelian-coefficient-gr. -/
theorem twistedFiber_eval_bijective (G : Type*) [AddCommGroup G]
    (μ : OrientationGenerators M n x) :
    Function.Bijective fun f : twistedFiber M n G x => f.1 μ := by
  choose c hc using fun ν : OrientationGenerators M n x => exists_unit μ ν
  refine ⟨fun f g hfg => Subtype.ext (funext fun ν => ?_), fun a => ?_⟩
  · rw [f.2 μ ν (c ν) (hc ν), g.2 μ ν (c ν) (hc ν)]; exact congrArg _ hfg
  · refine ⟨⟨fun ν => (c ν : ℤ) • a, ?_⟩, ?_⟩
    · intro μ' ν' u h
      have : (c ν' : ℤ) = u * c μ' := μ.2.1 <| by
        have e1 := (LinearMap.toSpanSingleton ℤ _ μ.1).map_smul (u : ℤ) (c μ' : ℤ)
        rw [← hc μ', smul_eq_mul] at e1
        exact (hc ν').symm.trans
          (h.trans ((LinearMap.toSpanSingleton_apply ℤ _ μ'.1 u).trans e1.symm))
      simp only [this, mul_smul]
    · have : (c μ : ℤ) = 1 :=
        μ.2.1 ((hc μ).symm.trans (LinearMap.toSpanSingleton_apply_one _ _ _).symm)
      simp [this]

/-- Non-instance: at a point with a generator, the constant function `1` is not in the fibre of
`M_ℤ` (the orientation character acts by `-1` on `-μ`).
Catalogue: ht-con-bundle-of-groups-m-g-associated-to-an-abelian-coefficient-gr. -/
theorem const_one_not_mem_twistedFiber_int (μ : OrientationGenerators M n x) :
    (fun _ => (1 : ℤ)) ∉ twistedFiber M n ℤ x := fun h => by
  have := h μ (negGenerator μ) (-1) rfl
  simp at this

/-- Characterisation: `M_{ℤ/2}` is untwisted, its fibre elements are constant on generators.
Catalogue: ht-con-bundle-of-groups-m-g-associated-to-an-abelian-coefficient-gr. -/
theorem mem_twistedFiber_zmod_two_iff (f : OrientationGenerators M n x → ZMod 2) :
    f ∈ twistedFiber M n (ZMod 2) x ↔ ∀ μ ν, f ν = f μ := by
  refine ⟨fun h μ ν => ?_, fun h μ ν u _ => ?_⟩
  · obtain ⟨u, hu⟩ := exists_unit μ ν
    rw [h μ ν u hu]
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [ZMod.neg_eq_self_mod_two]
  · rw [h μ ν]
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [ZMod.neg_eq_self_mod_two]

/-- Characterisation: the Gaussian bundle splits as `(M × ℤ) ⊕ M_ℤ`: real parts are untwisted and
imaginary parts lie in the fibre of `M_ℤ`.
Catalogue: ht-con-bundle-of-rings-with-fiber-the-gaussian-integers-over-a-nono. -/
theorem gaussianTwistedFiber_re_im {f : OrientationGenerators M n x → GaussianInt}
    (hf : f ∈ gaussianTwistedFiber M n x) :
    (∀ μ ν, (f ν).re = (f μ).re) ∧ (fun μ => (f μ).im) ∈ twistedFiber M n ℤ x := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  refine ⟨fun μ ν => ?_, fun μ ν u h => ?_⟩
  · obtain ⟨u, hu⟩ := exists_unit μ ν
    rw [hf μ ν u hu]
    split_ifs <;> simp
  · show (f ν).im = (u : ℤ) • (f μ).im
    rw [hf μ ν u h]
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [hne]

/-- Non-instance: at a point with a generator, the constant function `i` is not in the fibre of the
Gaussian bundle (`-μ` acts by conjugation).
Catalogue: ht-con-bundle-of-rings-with-fiber-the-gaussian-integers-over-a-nono. -/
theorem const_I_not_mem_gaussianTwistedFiber (μ : OrientationGenerators M n x) :
    (fun _ => (⟨0, 1⟩ : GaussianInt)) ∉ gaussianTwistedFiber M n x := fun h => by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have := h μ (negGenerator μ) (-1) rfl
  simp [hne] at this

end TopCat.BundleSanity

namespace Bundle.BundleSanity.CircleTwist

open Set Filter Function

variable {F : Type*}

/-- The chart domains: `S¹ ∖ {-1}` for `false`, `S¹ ∖ {1}` for `true`. -/
def chartSet (i : Bool) : Set Circle := {z | (z : ℂ) ≠ if i then 1 else -1}

theorem isOpen_chartSet (i : Bool) : IsOpen (chartSet i) :=
  isOpen_ne_fun continuous_subtype_val continuous_const

/-- A point of the circle other than `±1` is off the real axis. -/
theorem im_ne_zero_of_mem {z : Circle} (h : z ∈ chartSet false ∩ chartSet true) :
    (z : ℂ).im ≠ 0 := by
  intro him
  have hn := Circle.normSq_coe z
  rw [Complex.normSq_apply, him, mul_zero, add_zero] at hn
  rcases mul_self_eq_one_iff.1 hn with h1 | h1
  · exact h.2 (Complex.ext (by simpa using h1) (by simpa using him))
  · exact h.1 (Complex.ext (by simpa using h1) (by simpa using him))

/-- The transition from chart `i` to chart `j`: the identity on the upper arc, `σ` below. -/
def twist (σ : F → F) (i j : Bool) (z : Circle) (v : F) : F :=
  if i = j ∨ 0 < (z : ℂ).im then v else σ v

theorem twist_map₂ (σ : F → F) (op : F → F → F) (hσ : ∀ a b, σ (op a b) = op (σ a) (σ b))
    (i j : Bool) (z : Circle) (a b : F) :
    twist σ i j z (op a b) = op (twist σ i j z a) (twist σ i j z b) := by
  unfold twist; split_ifs <;> simp [hσ]

theorem twist_comm (σ τ : F → F) (h : ∀ a, σ (τ a) = τ (σ a)) (i j : Bool) (z : Circle)
    (a : F) : twist σ i j z (τ a) = τ (twist σ i j z a) := by
  unfold twist; split_ifs <;> simp [h]

variable [TopologicalSpace F]

/-- A chart read into `WithDiscreteTopology F`. -/
abbrev toDiscrete {B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    {proj : Z → B} [DiscreteTopology F] (e : Trivialization F proj) :
    Trivialization (WithDiscreteTopology F) proj :=
  e.transFiberHomeomorph (discreteHomeomorph F)

/-- The twisted bundle over `S¹` with fibre `F` and monodromy the involution `σ`. -/
def twistedCore (σ : F → F) (hσ : Involutive σ) (hσc : Continuous σ) :
    FiberBundleCore Bool Circle F where
  baseSet := chartSet
  isOpen_baseSet := isOpen_chartSet
  indexAt z := if (z : ℂ) = 1 then false else true
  mem_baseSet_at z := by
    by_cases h : (z : ℂ) = 1
    · rw [if_pos h]; norm_num [chartSet, h]
    · rw [if_neg h]; simpa [chartSet] using h
  coordChange := twist σ
  coordChange_self i z _ v := by simp [twist]
  continuousOn_coordChange i j := by
    by_cases hij : i = j
    · simpa [twist, hij] using continuous_snd.continuousOn
    intro p hp
    have hov : p.1 ∈ chartSet false ∩ chartSet true := by
      obtain ⟨⟨h1, h2⟩, -⟩ := hp
      cases i <;> cases j <;> simp_all
    have hc : Continuous fun q : Circle × F => ((q.1 : ℂ)).im :=
      Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)
    refine ContinuousAt.continuousWithinAt ?_
    rcases (im_ne_zero_of_mem hov).lt_or_gt with hneg | hpos
    · refine (hσc.comp continuous_snd).continuousAt.congr ?_
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hneg)] with q hq
      simp [twist, hij, not_lt.2 hq.le]
    · refine continuous_snd.continuousAt.congr ?_
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hpos)] with q hq
      simp [twist, hq]
  coordChange_comp i j k z _ v := by
    unfold twist
    cases i <;> cases j <;> cases k <;> split_ifs <;> simp_all [hσ v]

variable {σ : F → F} {hσ : Involutive σ} {hσc : Continuous σ}

/-- The transition of two charts of the twisted bundle is `twist σ i j`. -/
theorem twistedCore_coordChange (i j : Bool) {y : Circle} (hy : y ∈ chartSet i ∩ chartSet j)
    (a : F) :
    ((twistedCore σ hσ hσc).localTriv i).coordChange ((twistedCore σ hσ hσc).localTriv j) y a =
      twist σ i j y a := by
  set Z := twistedCore σ hσ hσc
  change (Z.localTriv j (Z.localTriv i |>.toOpenPartialHomeomorph.symm (y, a))).2 = _
  rw [FiberBundleCore.localTriv_symm_apply, FiberBundleCore.localTriv_apply]
  exact Z.coordChange_comp i (Z.indexAt y) j y ⟨⟨hy.1, Z.mem_baseSet_at y⟩, hy.2⟩ a

/-- A fibrewise map `τ` commuting with the monodromy is continuous on the total space. -/
theorem twistedCore_continuous_map {τ : F → F} (hτ : Continuous τ) (h : ∀ a, σ (τ a) = τ (σ a)) :
    Continuous fun v : (twistedCore σ hσ hσc).TotalSpace =>
      (⟨v.proj, τ v.2⟩ : (twistedCore σ hσ hσc).TotalSpace) := by
  set Z := twistedCore σ hσ hσc
  refine continuous_iff_continuousAt.2 fun p => ?_
  set e := Z.localTrivAt p.proj
  have hp : p ∈ e.source := Z.mk_mem_localTrivAt_source p.proj p.2
  refine (e.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left ?_).2 ?_
  · exact e.open_source.mem_nhds hp
  · have heq : (e ∘ fun v : Z.TotalSpace => (⟨v.proj, τ v.2⟩ : Z.TotalSpace)) =
        Prod.map id τ ∘ e := by
      funext v
      exact Prod.ext rfl (twist_comm σ τ h _ _ _ _)
    change ContinuousAt (e ∘ _) p
    rw [heq]
    exact (continuous_id.prodMap hτ).continuousAt.comp (e.continuousAt hp)

/-- The twisted `ℤ`-bundle over `S¹` (monodromy `-1`). -/
abbrev negCore : FiberBundleCore Bool Circle ℤ :=
  twistedCore Neg.neg neg_involutive continuous_neg

instance negCoreAddCommGroup (z : Circle) : AddCommGroup (negCore.Fiber z) :=
  inferInstanceAs (AddCommGroup ℤ)

/-- The twisted bundle of infinite cyclic groups over `S¹` (monodromy `g ↦ g⁻¹`). -/
abbrev invCore : FiberBundleCore Bool Circle (Multiplicative ℤ) :=
  twistedCore Inv.inv inv_involutive continuous_of_discreteTopology

instance invCoreCommGroup (z : Circle) : CommGroup (invCore.Fiber z) :=
  inferInstanceAs (CommGroup (Multiplicative ℤ))

/-- The discrete topology on the Gaussian integers (scoped to this namespace). -/
scoped instance gaussianIntTopology : TopologicalSpace GaussianInt := ⊥

scoped instance gaussianIntDiscrete : DiscreteTopology GaussianInt := ⟨rfl⟩

/-- The bundle of rings over `S¹` with fibre `ℤ[i]` and monodromy complex conjugation. -/
abbrev conjCore : FiberBundleCore Bool Circle GaussianInt :=
  twistedCore star star_involutive continuous_of_discreteTopology

instance conjCoreCommRing (z : Circle) : CommRing (conjCore.Fiber z) :=
  inferInstanceAs (CommRing GaussianInt)

end Bundle.BundleSanity.CircleTwist

namespace Bundle.BundleSanity

open Set Filter Function CircleTwist

/-- Inhabitant: the bundle over the circle with fibre the infinite cyclic group
`Multiplicative ℤ` and monodromy inversion is a bundle of groups (a non-trivial twist: the
orientation cover of the Möbius band, written multiplicatively).
Catalogue: ht-def-bundle-of-groups. -/
theorem invGroupBundle_prepWitness : IsBundleOfGroups (Multiplicative ℤ) invCore.Fiber :=
  ⟨fun x => ⟨toDiscrete (invCore.localTriv (invCore.indexAt x)), invCore.mem_baseSet_at x,
    fun y _ a b => twist_map₂ _ (· * ·) mul_inv _ _ y a b⟩⟩

/-- Inhabitant: the Möbius-twisted `ℤ`-bundle over the circle (fibre `ℤ`, monodromy `-1`) is a
bundle of additive groups.
Catalogue: ht-def-bundle-of-groups. -/
theorem negAddGroupBundle_prepWitness : IsBundleOfAddGroups ℤ negCore.Fiber :=
  ⟨fun x => ⟨toDiscrete (negCore.localTriv (negCore.indexAt x)), negCore.mem_baseSet_at x,
    fun y _ a b => twist_map₂ _ (· + ·) neg_add _ _ y a b⟩⟩

/-- Inhabitant: the bundle over the circle with fibre the Gaussian integers `ℤ[i]` and monodromy
complex conjugation (Hatcher's Gaussian twist, p. 336) is a bundle of rings.
Catalogue: ht-def-bundle-of-rings. -/
theorem conjRingBundle_prepWitness : IsBundleOfRings GaussianInt conjCore.Fiber :=
  ⟨fun x => ⟨toDiscrete (conjCore.localTriv (conjCore.indexAt x)), conjCore.mem_baseSet_at x,
    fun y _ => by
      refine ⟨?_, fun a b => ⟨?_, ?_⟩⟩
      · change twist (F := GaussianInt) star _ _ y 1 = 1
        unfold twist; split_ifs <;> simp
      · exact twist_map₂ (F := GaussianInt) star (· + ·) star_add _ _ y a b
      · exact twist_map₂ (F := GaussianInt) star (· * ·) star_mul' _ _ y a b⟩⟩

/-- Inhabitant: the Möbius-twisted `ℤ`-bundle over the circle with its two charts is a local
coefficient system with fibre `ℤ` and structure group `Aut ℤ = {±1}`; the transitions are `1` on
the upper arc and `-1` on the lower arc.
Catalogue: ht-def-local-coefficient-system. -/
def negLocalSystem_prepWitness : LocalCoefficientSystem ℤ ⊤ negCore.Fiber where
  atlas := range fun i => toDiscrete (negCore.localTriv i)
  exists_mem_atlas x := ⟨_, mem_range_self (negCore.indexAt x), negCore.mem_baseSet_at x⟩
  map_add e he y _ a b := by
    obtain ⟨i, rfl⟩ := he
    exact twist_map₂ _ (· + ·) neg_add _ _ y a b
  coordChange_mem e e' he he' x hx := by
    obtain ⟨i, rfl⟩ := he
    obtain ⟨j, rfl⟩ := he'
    simp only
    change ∃ g ∈ (⊤ : AddSubgroup (AddAut ℤ)), ∀ᶠ y in 𝓝 x, ∀ a : ℤ,
      (negCore.localTriv i).coordChange (negCore.localTriv j) y a = g a
    replace hx : x ∈ chartSet i ∩ chartSet j := hx
    have hU : ∀ᶠ y in 𝓝 x, y ∈ chartSet i ∩ chartSet j :=
      ((isOpen_chartSet i).inter (isOpen_chartSet j)).mem_nhds hx
    have hc : Continuous fun z : Circle => (z : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    by_cases hij : i = j
    · refine ⟨AddEquiv.refl ℤ, AddSubgroup.mem_top _, ?_⟩
      filter_upwards [hU] with y hy a
      rw [twistedCore_coordChange i j hy]
      simp [twist, hij]
    have hov : x ∈ chartSet false ∩ chartSet true := by
      obtain ⟨h1, h2⟩ := hx
      cases i <;> cases j <;> simp_all
    rcases (im_ne_zero_of_mem hov).lt_or_gt with hneg | hpos
    · refine ⟨AddEquiv.neg ℤ, AddSubgroup.mem_top _, ?_⟩
      filter_upwards [hU, hc.continuousAt.eventually (gt_mem_nhds hneg)] with y hy hy' a
      rw [twistedCore_coordChange i j hy]
      simp [twist, hij, not_lt.2 hy'.le]
    · refine ⟨AddEquiv.refl ℤ, AddSubgroup.mem_top _, ?_⟩
      filter_upwards [hU, hc.continuousAt.eventually (lt_mem_nhds hpos)] with y hy hy' a
      rw [twistedCore_coordChange i j hy]
      simp [twist, hy']

/-- Inhabitant: fibrewise inversion of the twisted infinite cyclic bundle over the circle,
covering the identity, is a bundle map of bundles of groups (it commutes with the monodromy);
it is not the identity on any fibre.
Catalogue: ht-def-bundle-map-of-bundles-of-groups. -/
def invBundleMap_prepWitness : BundleOfGroupsMap id (Multiplicative ℤ) (Multiplicative ℤ)
    invCore.Fiber invCore.Fiber where
  toFun _ a := a⁻¹
  map_mul' _ a b := mul_inv a b
  bijective' _ := inv_involutive.bijective
  continuous_totalMap :=
    twistedCore_continuous_map (F := Multiplicative ℤ) continuous_of_discreteTopology
      (fun _ => rfl)

end Bundle.BundleSanity

