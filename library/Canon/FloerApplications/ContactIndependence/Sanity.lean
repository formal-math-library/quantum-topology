/-
Tests of the class of an open book over the integers.
-/
import Canon.FloerApplications.ContactIndependence
import Canon.HeegaardFloer.ContactClass.Cobordism.Sanity
import Canon.Lemmas.FloerTheory.ContactIndependenceTests.GenusDomain
import Canon.Lemmas.FloerTheory.TriangleEdges.StepTriple
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Canon.Lemmas.FloerAnalysis.SpinClass.JoinedGenerators
import Canon.Lemmas.Supplements.TriangleRatio.LevelCount
import Canon.Lemmas.StatementNotions.SignedContactElement.GeneratorClass
import Canon.Lemmas.StatementNotions.SignedPerturbation.PointMaps
import Canon.Lemmas.StatementNotions.SignedTriangleMap.DataSystems
import Canon.Lemmas.StatementNotions.SignedTriangleMap.SignedMaps
import Canon.Manifold3.ContactSpinClass.Sanity
import Canon.Models.FloerApplications.ContactIndependence.UnknotMap
import Canon.Models.StatementNotions.SignedStepMap.SphereCircle
import Canon.StatementNotions.SignedTriangleMap.Sanity
import Mathlib.Tactic

/-!
# Tests for `Canon.FloerApplications.ContactIndependence`

* The zero-framed unknot, turned around, has a map `ĤF(S² × S¹; ℤ) → ĤF(S³; ℤ)` that is surjective
  and not injective.  Its only other map is the negative, and both reduce to the map modulo two.  A
  map can carry the class of a generator to `1` in the group `ℤ` of a diagram with one generator.
* Every triple has systems of orientations for its discs and triangles, and the negative of a map
  of it is one.
* In a model with starting classes `± 1` in `ℤ` and the maps `± 3 id` the image up to sign is `3`
  alone; without a starting class or a map there is none, nor where two choices disagree.
* The group of a structure is a part of the total group, and the class of a generator is its class
  there.  On `S² × S¹` the total group of a diagram can be `ℤ²` and a part zero.
* An open book has at most one class.  For fibres of genus less than two nothing is a class, as for
  the surgery on the great circle.
-/

noncomputable section

namespace FarFloer.ContactIndependence.ContactIndependenceSanity

open scoped Manifold ContDiff Polynomial ENNReal
open Set HeegaardFloer FloerAnalysis StatementNotions
open FloerTheory.ContactIndependenceTests (not_exists_two_le)

section TwoHandle

open FloerAnalysis.TurnedUnknot (reversedSide sideDiagram sphereDiagram countData)
open FloerAnalysis.TurnedTwoHandleSanity (unknotTriple)

/-- `ĤF(S² × S¹; ℤ)` from the diagram of the surgery on the zero-framed unknot. -/
abbrev SideGroup (o₀ : sideDiagram.Orientations) : ModuleCat ℤ[X] :=
  sideDiagram.integralHomology o₀ (complexStructurePath _) Flavour.hat univ

/-- `ĤF(S³; ℤ)` from the diagram of the sphere. -/
abbrev SphereGroup (o : sphereDiagram.Orientations) : ModuleCat ℤ[X] :=
  sphereDiagram.integralHomology o (complexStructurePath _) Flavour.hat univ

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}

/-- **Orientations exist**: the discs of the three pairs of circles of every triple have systems of
orientations that go with one for its triangles, as the signed count needs. -/
theorem exists_triangleOrientation (σ : TurnedTwoHandleTriple h D₀ J₀ D J) :
    ∃ (o₀ : D₀.Orientations)
      (oβ : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
        (torus (range ∘ D₀.upper)) (torus (range ∘ σ.third)))
      (oγ : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
        (torus (range ∘ D₀.lower)) (torus (range ∘ σ.third))),
      ∀ J₂ ∈ nearlySymmetricFor σ.nearDiagonal σ.metric,
        Nonempty (TriangleOrientation o₀ oβ oγ J₀ J₂ σ.output (triangleFamilies (range ∘ D₀.lower)
          (range ∘ D₀.upper) (range ∘ σ.third) σ.marked σ.nearDiagonal σ.metric J₀ J₂ σ.output)
            ∅) := by
  obtain ⟨-, -, -, ⟨-, -, L, hL, -⟩, -⟩ := σ.surfaceEquiv.2
  obtain ⟨i, -⟩ := Finset.card_pos.1 (hL.symm ▸ one_pos)
  let Δ := FloerTheory.TriangleEdges.tripleData σ.toTripleData i.pos
  obtain ⟨o₀, oβ, oγ, H⟩ := exists_systems_of_data Δ (i := 0) (j := 1) (l := 2) (by decide)
    (by decide) (by decide) (𝒥ab := {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk
      D₀.nearDiagonal D₀.metric J}) (fun _ h => D₀.isTamedPath h)
    (fun _ => isTamedPath_of_mem Δ (by decide)) fun _ => isTamedPath_of_mem Δ (by decide)
  exact ⟨o₀, oβ, oγ, fun J₂ hJ₂ => H _ σ.isNearlySymmetric.1 _ hJ₂ _ ∅ subsingleton_empty⟩

/-- The negative of a map is one. -/
theorem isIntegralTwoHandleMap_neg {σ : TurnedTwoHandleTriple h D₀ J₀ D J} {o₀ : D₀.Orientations}
    {o : D.Orientations} {m} (hm : IsIntegralTwoHandleMap σ o₀ o m) :
    IsIntegralTwoHandleMap σ o₀ o (-m) := by
  have h := IsSignedUpperMap.ofTriple.signs (X := TurnedTwoHandleTriple.reversed X₀)
    (X' := TurnedTwoHandleTriple.reversed X) (ε := 1) (ε' := -1) (o₁ := o₀) (o₁' := o) hm
    (fun _ _ _ _ _ _ _ _ _ => (one_mul _).symm) (fun _ _ _ _ _ _ _ _ _ => (one_mul _).symm)
    (SignedTriangleMapSanity.hasCoefficients_sign 1)
    (SignedTriangleMapSanity.hasCoefficients_sign (-1))
  simpa [IsIntegralTwoHandleMap] using h

section Sign

open FurtherNotions.GenusOneTriangles FurtherNotions.UnbrokenTriangles FloerTheory.FingerTriangle
open FloerAnalysis.CliffordFinger FloerTheory.CliffordMoves TorusSphereMaps UnknotMap

/-- Each map of the zero-framed unknot has a sign as coefficient at the first crossing of the two
circles and zero at the second: the one triangle is counted, in every regular family alike. -/
theorem exists_sign_of_isIntegralTwoHandleMap {o₀ : sideDiagram.Orientations}
    {o : sphereDiagram.Orientations} {m : SideGroup o₀ →ₗ[ℤ[X]] SphereGroup o}
    (h : IsIntegralTwoHandleMap unknotTriple o₀ o m) :
    ∃ (ε : ℤˣ) (F : ↥(univ : Set sideDiagram.Generator) →
        ↥(univ : Set sphereDiagram.Generator) → ℤ → ℤ),
      (∀ y, F ⟨corners.1.1, trivial⟩ y 0 = ε) ∧ (∀ y, F ⟨corners.1.2, trivial⟩ y 0 = 0) ∧
        HasCoefficients (X := reversedSide) (X' := reversedSphere) F m := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hJ := complexStructurePath_mem_nearlySymmetricFor countData 0
  obtain ⟨J₂, oβ, oγ, θ, τ, K, -, hθ, hK, hreg, -, -, hm⟩ := h
  have hJ₂ := hθ.1.1.1
  obtain ⟨T, hT⟩ := id hK
  obtain ⟨hμ, hn, hφ⟩ := TurnedUnknot.standard_class corners.2.1.2
  obtain ⟨δ, rfl⟩ := exists_eq_single_of_isIntegralTopGenerator (x := corners.2.1)
    (fun y => Subtype.ext (eq_xCorner y.2)) hμ hn hφ hθ
  obtain ⟨u, k, hu, ⟨Λ⟩, hk⟩ := exists_unique_triangle_finger'
  have hk₀ : ∀ s ∈ swap '' markedPoints, IsTriangleMultiplicity s k 0 :=
    forall_mem_image.2 fun p hp => hk p (notMem_curvedTriangle hp)
  have hk₁ : ∀ s ∈ swap '' markedPoints, ∀ n, IsTriangleMultiplicity s k n → 0 ≤ n :=
    fun s hs n hn => (isTriangleMultiplicity_unique (fun i => by
      have := notMem_of_mem_swap_markedPoints hs i
      tauto) (hk₀ s hs) hn).le
  have hP : SeesDiscs (FloerTheory.TriangleEdges.triple FingerSteps.lowerData one_pos) 2 0 1
    (swap '' markedPoints) := seesDiscs_lower _ _ _ _ _ _ _ _
  obtain ⟨c, hc⟩ := Supplements.TriangleRatio.exists_units_levelCount countData (i := 2) (j := 0)
    (l := 1) (by decide) (by decide) (by decide) hP (x := corners.1.1) (y := corners.2.1)
    (v := corners.2.2) (z := swap point) (hP.notMem _ (mem_image_of_mem _ (.inl rfl)))
    (isTriangleMultiplicity_swap_point k)
    (fun ψ _ _ hψ => (eq_of_lower_multiplicities_nonneg hψ hk₁).1) hk₀
    (Set.ext fun w => (hu k w).trans (and_iff_right rfl)) Λ (p := 3) (by norm_num) (by norm_num)
    hJ hJ₂ hJ τ
  have hreg' := (Links5.hasRegularTriangles_iff countData (i := 2) (j := 0) (l := 1) (p := 3)
    (by decide) (by decide) (by decide) hJ hJ₂ hJ hT (by norm_num) (by norm_num)).1 hreg
  refine ⟨δ * c, fun x y => middleCoefficient τ (swap point) K (Homeomorph.refl AngleTorus)
    (Finsupp.single (corners.2.1, ⟨0, self_mem_Iic⟩) δ) 1 x.1 y.1.1, fun y => ?_, fun y => ?_, hm⟩
  · exact (middleCoefficient_eq τ K δ corners.1.1 y.1 0).trans
      (congrArg _ (hc K hK (hreg' _ _ _ _)))
  · exact (middleCoefficient_eq τ K δ corners.1.2 y.1 0).trans
      (mul_eq_zero_of_right _ (odd_levelCount_and_eq_zero hJ hJ₂ hJ τ hT hK hreg).2)

/-- Two maps of hat groups, from two generators to one, agree up to sign if the coefficients of both
are a sign and zero. -/
theorem eq_or_eq_neg_of_sign {G G' : Type*} {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ} {x₀ x₁ : G}
    {y₀ : G'} (hx : ∀ x, x = x₀ ∨ x = x₁) (hy : ∀ y, y = y₀) {F F' : G → G' → ℤ → ℤ} {ε ε' : ℤˣ}
    (h₀ : F x₀ y₀ 0 = ε) (h₁ : F x₁ y₀ 0 = 0) (h₀' : F' x₀ y₀ 0 = ε') (h₁' : F' x₁ y₀ 0 = 0)
    {m m' : levelHomology c Flavour.hat.levels →ₗ[ℤ[X]] levelHomology c' Flavour.hat.levels}
    (hm : InducesOnHomology (levelMap F Flavour.hat.levels) m)
    (hm' : InducesOnHomology (levelMap F' Flavour.hat.levels) m') : m' = m ∨ m' = -m := by
  have e : levelMap F' Flavour.hat.levels =
      ((ε' * ε : ℤˣ) : ℤ) • levelMap F Flavour.hat.levels := Finsupp.lhom_ext fun ⟨x, i⟩ r => by
    rw [LinearMap.smul_apply, TurnedUnknot.levelMap_hat_single hy,
      TurnedUnknot.levelMap_hat_single hy, Finsupp.smul_single, smul_eq_mul]
    rcases hx x with rfl | rfl
    · rw [h₀, h₀', mul_left_comm, Units.val_mul, mul_assoc, Int.units_coe_mul_self, mul_one]
    · rw [h₁, h₁', mul_zero, mul_zero]
  rw [e] at hm'
  have h := hm'.unique ((ScalarMaps.inducesOnHomology_smul_id _).comp hm)
  rw [LinearMap.smul_comp, LinearMap.id_comp] at h
  rcases Int.units_eq_one_or (ε' * ε) with hε | hε <;> rw [hε] at h
  exacts [.inl (h.trans (one_smul _ _)), .inr (h.trans (neg_one_smul _ _))]

/-- **Unique up to sign**: whatever the systems of orientations, the maps of the zero-framed unknot
are one map and its negative. -/
theorem isIntegralTwoHandleMap_unknotTriple_iff {o₀ : sideDiagram.Orientations}
    {o : sphereDiagram.Orientations} {m : SideGroup o₀ →ₗ[ℤ[X]] SphereGroup o}
    (h : IsIntegralTwoHandleMap unknotTriple o₀ o m) (m' : SideGroup o₀ →ₗ[ℤ[X]] SphereGroup o) :
    IsIntegralTwoHandleMap unknotTriple o₀ o m' ↔ m' = m ∨ m' = -m := by
  refine ⟨fun h' => ?_, ?_⟩
  · obtain ⟨ε, F, h₀, h₁, hm⟩ := exists_sign_of_isIntegralTwoHandleMap h
    obtain ⟨ε', F', h₀', h₁', hm'⟩ := exists_sign_of_isIntegralTwoHandleMap h'
    exact eq_or_eq_neg_of_sign (fun x =>
      (TurnedUnknot.eq_lowerThetaCorner_or_eq_lowCorner x.1.2).imp
        (fun h => Subtype.ext (Subtype.ext h)) fun h => Subtype.ext (Subtype.ext h))
      (fun y => Subtype.ext (Subtype.ext (eq_lowerVCorner y.1.2))) (h₀ ⟨corners.2.2, trivial⟩)
      (h₁ _) (h₀' _) (h₁' _) hm hm'
  · rintro (rfl | rfl)
    exacts [h, isIntegralTwoHandleMap_neg h]

end Sign

/-- Example: the two-handle cobordism of the zero-framed unknot, turned around, has for suitable
orientations a map `ĤF(S² × S¹; ℤ) → ĤF(S³; ℤ)`, which is surjective, not injective and of infinite
order.  It and its negative are the only maps. -/
theorem exists_isIntegralTwoHandleMap :
    ∃ (o₀ : sideDiagram.Orientations) (o : sphereDiagram.Orientations)
      (m : SideGroup o₀ →ₗ[ℤ[X]] SphereGroup o),
      (∀ m' : SideGroup o₀ →ₗ[ℤ[X]] SphereGroup o,
        IsIntegralTwoHandleMap unknotTriple o₀ o m' ↔ m' = m ∨ m' = -m) ∧
        Function.Surjective m ∧ ¬ Function.Injective m ∧ ∀ k : ℤ, k • m = 0 → k = 0 := by
  obtain ⟨o₀, o, m, h, hs, hi, hf, -⟩ := UnknotMap.exists_isMap
  exact ⟨o₀, o, m, isIntegralTwoHandleMap_unknotTriple_iff h, hs, hi, hf⟩

/-- `ĤF(S² × S¹)` of the first diagram over the field with two elements. -/
abbrev SideGroupTwo : ModuleCat (ZMod 2)[X] :=
  sideDiagram.homology (complexStructurePath _) Flavour.hat univ

/-- `ĤF(S³)` of the second diagram over the field with two elements. -/
abbrev SphereGroupTwo : ModuleCat (ZMod 2)[X] :=
  sphereDiagram.homology (complexStructurePath _) Flavour.hat univ

/-- Modulo two the maps of this triple reduce to its map over the field with two elements. -/
theorem reducesModTwo_of_isIntegralTwoHandleMap {o₀ : sideDiagram.Orientations}
    {o : sphereDiagram.Orientations} {m : SideGroup o₀ →ₗ[ℤ[X]] SphereGroup o}
    (h : IsIntegralTwoHandleMap unknotTriple o₀ o m)
    {m₂ : SideGroupTwo →ₗ[(ZMod 2)[X]] SphereGroupTwo} (h₂ : unknotTriple.IsMap univ univ m₂)
    {a : SideGroup o₀} {g : SideGroupTwo} (ha : AnalyticDiagram.ReducesModTwo a g) :
    AnalyticDiagram.ReducesModTwo (m a) (m₂ g) :=
  UnknotMap.reducesModTwo_of_isMap h h₂ ha

/-- Non-examples: a triple can have a map `m` that is not `-m`, which is a map too, while neither
zero nor `2 m` is one. -/
theorem exists_not_isIntegralTwoHandleMap :
    ∃ (X X₀ : BasedThreeManifold) (K : Knot.Link (𝓡 3) X.carrier 1) (W : BasedCobordism X X₀)
      (T : Knot.Tube K) (c : X.carrier × unitInterval → W.bordism.carrier) (h : W.IsTwoHandle T c)
      (D₀ : AnalyticDiagram (-X₀.orientation)) (J₀ : D₀.StructurePath)
      (D : AnalyticDiagram (-X.orientation)) (J : D.StructurePath)
      (σ : TurnedTwoHandleTriple h D₀ J₀ D J) (o₀ : D₀.Orientations) (o : D.Orientations) (m : _),
      IsIntegralTwoHandleMap σ o₀ o m ∧ IsIntegralTwoHandleMap σ o₀ o (-m) ∧ -m ≠ m ∧
        ¬ IsIntegralTwoHandleMap σ o₀ o 0 ∧ ¬ IsIntegralTwoHandleMap σ o₀ o ((2 : ℤ) • m) := by
  obtain ⟨o₀, o, m, h, -, -, hfree, hm⟩ := UnknotMap.exists_isMap
  have hodd : ∀ k : ℤ, IsIntegralTwoHandleMap unknotTriple o₀ o (k • m) → Odd k := fun k h' => by
    obtain ⟨l, hl, e⟩ := hm _ h'
    rw [← sub_eq_zero, ← sub_smul] at e
    rwa [sub_eq_zero.1 (hfree _ e)]
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, unknotTriple, o₀, o, m, h, isIntegralTwoHandleMap_neg h,
    fun h' => ?_, fun h' => ?_, fun h' => absurd (hodd 2 h') (by decide)⟩
  · have := hfree (-1 - 1) (by rw [sub_smul, neg_one_smul, one_smul, h', sub_self])
    exact absurd this (by decide)
  · exact absurd (hodd 0 (by rwa [zero_smul])) (by decide)

/-- On hat groups without discs a map whose coefficient from `x₀` to the one generator of the target
is a sign carries the class of `x₀` to `1` in the group `ℤ`. -/
theorem exists_equiv_eq_one {G G' : Type} {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ}
    (hc : ∀ x y n, c x y n = 0) (hc' : ∀ x y n, c' x y n = 0) {x₀ : G} {y₀ : G'}
    (hy : ∀ y, y = y₀) {F : G → G' → ℤ → ℤ} {ε : ℤˣ} (hF : F x₀ y₀ 0 = ε)
    {m : levelHomology c Flavour.hat.levels →ₗ[ℤ[X]] levelHomology c' Flavour.hat.levels}
    (hm : InducesOnHomology (levelMap F Flavour.hat.levels) m) :
    ∃ (a : levelHomology c Flavour.hat.levels) (e : levelHomology c' Flavour.hat.levels ≃+ ℤ),
      IsGeneratorClass x₀ a ∧ e (m a) = 1 := by
  have : Subsingleton G' := ⟨fun y y' => (hy y).trans (hy y').symm⟩
  obtain ⟨e, he⟩ := exists_equiv_isGeneratorClass_iff y₀ hc'
  have hd := levelDifferential_hat_eq_zero fun x y => hc' x y 0
  have hx : Module.AEval'.of (lowerLevel ℤ G Flavour.hat.levels) (Finsupp.single (x₀, ⟨0, rfl⟩) 1) ∈
      stableCycles (lowerLevel ℤ G Flavour.hat.levels) (levelDifferential c Flavour.hat.levels) :=
    fun P => by
      rw [levelDifferential_hat_eq_zero fun x y => hc x y 0]
      rfl
  obtain ⟨hw, e₁⟩ := hm.2.2 _ hx
  refine ⟨_, e.trans (DistribMulAction.toAddEquiv ℤ ε), ⟨hx, rfl⟩, ?_⟩
  have h1 : IsGeneratorClass y₀ ((ε : ℤ) • m (Submodule.Quotient.mk ⟨_, hx⟩)) := by
    refine ⟨fun P => by rw [hd]; rfl, ?_⟩
    rw [e₁]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    refine Eq.trans ?_ (map_zsmul (Module.AEval'.of (lowerLevel ℤ G' Flavour.hat.levels)) (ε : ℤ) _)
    rw [TurnedUnknot.levelMap_hat_single hy, hF, one_mul, Finsupp.smul_single,
      smul_eq_mul, Int.units_coe_mul_self]
  have h2 := (he y₀ _).1 h1
  rw [map_zsmul] at h2
  exact h2

/-- Value: the map of a two-handle can carry the class of a generator to `1` in the group `ℤ` of a
diagram with one generator, and its negative, which carries it to `-1`, is a map as well. -/
theorem exists_isIntegralTwoHandleMap_eq_one :
    ∃ (X X₀ : BasedThreeManifold) (K : Knot.Link (𝓡 3) X.carrier 1) (W : BasedCobordism X X₀)
      (T : Knot.Tube K) (c : X.carrier × unitInterval → W.bordism.carrier) (h : W.IsTwoHandle T c)
      (D₀ : AnalyticDiagram (-X₀.orientation)) (J₀ : D₀.StructurePath)
      (D : AnalyticDiagram (-X.orientation)) (J : D.StructurePath)
      (σ : TurnedTwoHandleTriple h D₀ J₀ D J) (o₀ : D₀.Orientations) (o : D.Orientations) (m : _)
      (x : ↥(univ : Set D₀.Generator)) (a : D₀.integralHomology o₀ J₀ .hat univ)
      (e : D.integralHomology o J .hat univ ≃+ ℤ), Subsingleton D.Generator ∧
        IsGeneratorClass (c := fun u v : ↥(univ : Set D₀.Generator) =>
          AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ D₀.lower)
            (range ∘ D₀.upper) D₀.basepoint J₀ u.1 v.1 (CoherentOrientation.diskSign o₀ J₀)) x a ∧
        IsIntegralTwoHandleMap σ o₀ o m ∧ IsIntegralTwoHandleMap σ o₀ o (-m) ∧ e (m a) = 1 := by
  obtain ⟨o₀, o, ε, F, h0, hF, hmap⟩ := UnknotMap.exists_forall_isMap
  let c := fun x y : ↥(univ : Set sideDiagram.Generator) => discCount (X := reversedSide)
    sideDiagram o₀ (complexStructurePath sideDiagram.SymProduct) x.1 y.1
  let c' := fun x y : ↥(univ : Set sphereDiagram.Generator) => discCount
    (X := UnknotMap.reversedSphere) sphereDiagram o
    (complexStructurePath sphereDiagram.SymProduct) x.1 y.1
  have hc : ∀ x y n, c x y n = 0 := fun x y => h0 x.1 y.1
  have hc' : ∀ x y n, c' x y n = 0 := fun x y => UnknotMap.discCount_sphereDiagram o _ x.1 y.1
  obtain ⟨m, hm⟩ := exists_inducesOnHomology_of_zero (fun x y => hc x y 0) (fun x y => hc' x y 0)
    (levelMap F Flavour.hat.levels)
  obtain ⟨a, e, ha, he⟩ := exists_equiv_eq_one hc hc' (fun y => Subtype.ext (Subtype.ext
    (FloerTheory.FingerTriangle.eq_lowerVCorner y.1.2))) (hF ⟨UnknotMap.corners.2.2, trivial⟩).1 hm
  have hm' := hmap m hm
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, unknotTriple, o₀, o, m, _, a, e, ⟨fun y y' => Subtype.ext
    ((FloerTheory.FingerTriangle.eq_lowerVCorner y.2).trans
      (FloerTheory.FingerTriangle.eq_lowerVCorner y'.2).symm)⟩, ha, hm',
    isIntegralTwoHandleMap_neg hm', he⟩

end TwoHandle

section Image

/-- Value: from `± 1` under `± 3 id` the image up to sign is `3` and nothing else. -/
theorem haveImages_signs (c : ℕ) :
    IsOpenBookClass.HaveImages (ι := Unit) (κ := Unit) (A₀ := fun _ => ℤ) (A := fun _ => ℤ)
      (fun _ x => x = 1 ∨ x = -1) (fun _ _ x y => y = 3 * x ∨ y = -(3 * x))
      (fun _ y => y.natAbs = c) ↔ c = 3 := by
  refine ⟨fun h => (h.2 () () 1 3 (.inl rfl) (.inl rfl)).symm, ?_⟩
  rintro rfl
  refine ⟨⟨(), (), 1, 3, .inl rfl, .inl rfl⟩, ?_⟩
  rintro - - x y (rfl | rfl) (rfl | rfl) <;> rfl

/-- Non-example: without an element to start from or without a map there is no image. -/
theorem not_haveImages_empty :
    ¬ IsOpenBookClass.HaveImages (ι := Unit) (κ := Unit) (A₀ := fun _ => ℤ) (A := fun _ => ℤ)
        (fun _ _ => False) (fun _ _ x y => y = x) (fun _ _ => True) ∧
      ¬ IsOpenBookClass.HaveImages (ι := Unit) (κ := Unit) (A₀ := fun _ => ℤ) (A := fun _ => ℤ)
        (fun _ x => x = 1) (fun _ _ _ _ => False) (fun _ _ => True) :=
  ⟨fun ⟨⟨_, _, _, _, h, _⟩, _⟩ => h, fun ⟨⟨_, _, _, _, _, h⟩, _⟩ => h⟩

/-- Non-example: where two choices have different images neither is the one that arises. -/
theorem not_haveImages_disagree (c : ℤ) :
    ¬ IsOpenBookClass.HaveImages (ι := Bool) (κ := Unit) (A₀ := fun _ => ℤ) (A := fun _ => ℤ)
      (fun _ x => x = 1) (fun i _ x y => y = if i then x else 2 * x) (fun _ y => y = c) :=
  fun h => absurd ((h.2 true () 1 1 rfl rfl).trans (h.2 false () 1 2 rfl rfl).symm) (by decide)

end Image

section Match

variable {Γ : Type*} {G G' : Set Γ} {L : Set ℤ}

open Classical in
/-- The chains over the generators in `G` are matched with those over `G'`. -/
abbrev matched (G G' : Set Γ) (L : Set ℤ) : (G × L →₀ ℤ) →ₗ[ℤ] (G' × L →₀ ℤ) :=
  levelMap (fun x y k => if x.1 = y.1 ∧ k = 0 then 1 else 0) L

/-- A generator of both sets goes to itself. -/
theorem matched_of_mem (p : G × L) (hp : p.1.1 ∈ G') (r : ℤ) :
    matched G G' L (Finsupp.single p r) = Finsupp.single (⟨p.1.1, hp⟩, p.2) r := by
  refine (Finsupp.linearCombination_single _ _ _).trans ?_
  rw [finsum_eq_single _ (⟨p.1.1, hp⟩, p.2), Finsupp.smul_single, smul_eq_mul]
  · simp
  · rintro ⟨y, j⟩ hne
    rw [Finsupp.single_eq_zero]
    exact if_neg fun h => hne (Prod.ext (Subtype.ext h.1.symm)
      (Subtype.ext (sub_eq_zero.1 h.2).symm))

/-- A generator of the first set alone goes to zero. -/
theorem matched_of_notMem (p : G × L) (hp : p.1.1 ∉ G') (r : ℤ) :
    matched G G' L (Finsupp.single p r) = 0 := by
  refine (Finsupp.linearCombination_single _ _ _).trans ?_
  rw [finsum_eq_zero_of_forall_eq_zero, smul_zero]
  rintro ⟨y, j⟩
  rw [Finsupp.single_eq_zero]
  refine if_neg ?_
  rintro ⟨h, -⟩
  exact hp (h ▸ y.2)

/-- The coefficients of the differential. -/
theorem levelDifferential_single_apply [Finite G] [Finite L] (c : G → G → ℤ → ℤ) (p q : G × L)
    (r : ℤ) : levelDifferential c L (Finsupp.single p r) q = r * c p.1 q.1 ((p.2 : ℤ) - q.2) := by
  have := Fintype.ofFinite (G × L)
  rw [levelDifferential, Finsupp.linearCombination_single, finsum_eq_sum_of_fintype,
    Finsupp.smul_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single q (fun q' _ hq =>
      Finsupp.single_eq_of_ne' hq) fun h => absurd (Finset.mem_univ _) h, Finsupp.single_eq_same,
    smul_eq_mul]

/-- The matching induces a map of hat groups if no coefficient leads from common generators to
others or back. -/
theorem exists_inducesOnHomology_matched [Finite Γ]
    (c : Γ → Γ → ℤ → ℤ) (h : ∀ x ∈ G, ∀ y ∈ G', c x y 0 ≠ 0 → (x ∈ G' ↔ y ∈ G)) :
    ∃ m, InducesOnHomology (cG := fun x y : G => c x y) (cG' := fun x y : G' => c x y)
      (matched G G' Flavour.hat.levels) m := by
  classical
  have : Finite ↥Flavour.hat.levels := inferInstanceAs (Finite ↥({0} : Set ℤ))
  have hz : ∀ i : ↥Flavour.hat.levels, (i : ℤ) = 0 := fun i => i.2
  have h0 : ∀ {Γ' : Type _}, lowerLevel ℤ Γ' Flavour.hat.levels = 0 := fun {Γ'} =>
    Finsupp.lhom_ext fun ⟨x, i⟩ r => by
      rw [lowerLevel, Finsupp.linearCombination_single, dif_neg, smul_zero]
      · rfl
      · intro h
        have := hz i
        have h' : (i : ℤ) - 1 = 0 := h
        omega
  refine exists_inducesOnHomology (Finsupp.lhom_ext fun p r => Finsupp.ext fun q => ?_)
    (by rw [h0, h0]; simp)
  have hf : ∀ w (hq : q.1.1 ∈ G), matched G G' Flavour.hat.levels w q = w (⟨q.1.1, hq⟩, q.2) :=
    fun w hq => by
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add u w hu hw => rw [map_add, Finsupp.add_apply, hu, hw, Finsupp.add_apply]
      | single a t =>
        by_cases ha : a.1.1 ∈ G'
        · rw [matched_of_mem a ha, Finsupp.single_apply, Finsupp.single_apply]
          exact if_congr ⟨fun h => Prod.ext (Subtype.ext (congrArg (fun p => p.1.1) h))
            (congrArg (fun p => p.2) h), fun h => Prod.ext
              (Subtype.ext (congrArg (fun p => p.1.1) h)) (congrArg (fun p => p.2) h)⟩ rfl rfl
        · rw [matched_of_notMem a ha, Finsupp.single_eq_of_ne fun h => ha ?_]
          · rfl
          · exact (congrArg (fun p => p.1.1) h) ▸ q.1.2
  have hf' : ∀ w, q.1.1 ∉ G → matched G G' Flavour.hat.levels w q = 0 := fun w hq => by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => rw [map_add, Finsupp.add_apply, hu, hw, add_zero]
    | single a t =>
      by_cases ha : a.1.1 ∈ G'
      · rw [matched_of_mem a ha, Finsupp.single_eq_of_ne fun h => hq ?_]
        exact (congrArg (fun p => p.1.1) h) ▸ a.1.2
      · rw [matched_of_notMem a ha]
        rfl
  have h' : r * c p.1 q.1 0 ≠ 0 → (p.1.1 ∈ G' ↔ q.1.1 ∈ G) := fun hne =>
    h p.1 p.1.2 q.1 q.1.2 fun h => hne (by rw [h, mul_zero])
  have e₁ : ∀ hq : q.1.1 ∈ G, levelDifferential (fun x y : G => c x y) Flavour.hat.levels
      (Finsupp.single p r) (⟨q.1.1, hq⟩, q.2) = r * c p.1 q.1 0 := fun hq => by
    rw [levelDifferential_single_apply, hz, hz, sub_zero]
  have e₂ : ∀ hp : p.1.1 ∈ G', levelDifferential (fun x y : G' => c x y) Flavour.hat.levels
      (Finsupp.single (⟨p.1.1, hp⟩, p.2) r) q = r * c p.1 q.1 0 := fun hp => by
    rw [levelDifferential_single_apply, hz, hz, sub_zero]
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  by_cases hp : p.1.1 ∈ G' <;> by_cases hq : q.1.1 ∈ G
  · rw [hf _ hq, e₁, matched_of_mem p hp, e₂]
  · rw [hf' _ hq, matched_of_mem p hp, e₂]
    exact (not_not.1 fun hne => hq ((h' hne).1 hp)).symm
  · rw [hf _ hq, e₁, matched_of_notMem p hp, map_zero]
    exact not_not.1 fun hne => hp ((h' hne).2 hq)
  · rw [hf' _ hq, matched_of_notMem p hp, map_zero]
    rfl

end Match

section Summand

/-- The summand is included by the matching of the generators. -/
theorem isInSummand_iff {X : BasedThreeManifold} {s : X.SpinClass} {n : FloerVertex X .hat s}
    {o : n.diagram.Orientations} {h : integralGroup n o}
    {e : n.diagram.integralHomology o n.path .hat univ} :
    IsOpenBookClass.IsInSummand n o h e ↔
      ∃ ι : integralGroup n o →ₗ[ℤ[X]] n.diagram.integralHomology o n.path .hat univ,
        InducesOnHomology (matched (n.diagram.spinGenerators s) univ Flavour.hat.levels) ι ∧
          ι h = e := by
  refine exists_congr fun ι => and_congr_left' ?_
  rw [hasCoefficients_iff]
  refine iff_of_eq (congrArg (fun f => InducesOnHomology f ι) (congrArg (levelMap · _) ?_))
  funext x y k
  congr

/-- **The summands**: on a manifold with a frame, as every closed oriented three-manifold is, the
group of a structure is a part of the total group. -/
theorem exists_injective_isInSummand {X : BasedThreeManifold} {s : X.SpinClass}
    {w : Fin 3 → (q : X.carrier) → TangentSpace (𝓡 3) q}
    (hw : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ w univ) (n : FloerVertex X .hat s)
    (o : n.diagram.Orientations) :
    ∃ ι : integralGroup n o →ₗ[ℤ[X]] n.diagram.integralHomology o n.path .hat univ,
      Function.Injective ι ∧ ∀ h e, IsOpenBookClass.IsInSummand n o h e ↔ ι h = e := by
  have := AnalyticBridge.finite_generator n.diagram
  let c := fun x y : n.diagram.Generator =>
    AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ n.diagram.lower)
      (range ∘ n.diagram.upper) n.diagram.basepoint n.path x y
      (CoherentOrientation.diskSign o n.path)
  have hc : ∀ {x y k}, c x y k ≠ 0 →
      Nonempty (WhitneyClass (torus (range ∘ n.diagram.lower)) (torus (range ∘ n.diagram.upper))
        (x : n.diagram.SymProduct) (y : n.diagram.SymProduct)) := fun {x y k} h => by
    by_contra hne
    refine h ?_
    show ite _ _ _ = _
    split_ifs
    · rfl
    · exact finsum_eq_zero_of_forall_eq_zero fun φ => (hne ⟨φ⟩).elim
  obtain ⟨ι, hι⟩ := exists_inducesOnHomology_matched (G := n.diagram.spinGenerators s)
    (G' := univ) c fun x hx y _ h => by
      obtain ⟨φ⟩ := hc h
      simp [SpinClass.mem_spinGenerators_of_whitneyClass n.diagram hw hx φ]
  obtain ⟨ρ, hρ⟩ := exists_inducesOnHomology_matched (G := univ)
    (G' := n.diagram.spinGenerators s) c fun x _ y hy h => by
      obtain ⟨φ⟩ := hc h
      obtain ⟨p, hpy, hp⟩ := id hy
      rw [SpinBalls.isGeneratorSpinClass_iff] at hp
      obtain ⟨u, hu, -⟩ := hp
      obtain ⟨t, ht⟩ := SpinClass.exists_mem_spinGenerators n.diagram hu x
      obtain rfl := SpinClass.eq_of_mem_spinGenerators hw n.diagram
        (SpinClass.mem_spinGenerators_of_whitneyClass n.diagram hw ht φ) hy
      simp [ht]
  refine ⟨ι, ?_, fun h e => isInSummand_iff.trans
    ⟨fun ⟨ι', hι', he⟩ => InducesOnHomology.unique hι hι' ▸ he, fun h => ⟨ι, hι, h⟩⟩⟩
  have hid := InducesOnHomology.comp hρ hι
  rw [show matched univ (n.diagram.spinGenerators s) Flavour.hat.levels ∘ₗ
      matched (n.diagram.spinGenerators s) univ Flavour.hat.levels = LinearMap.id from
    Finsupp.lhom_ext fun p r => by
      rw [LinearMap.comp_apply, matched_of_mem p (mem_univ _)]
      exact matched_of_mem (⟨p.1.1, mem_univ _⟩, p.2) p.1.2 r] at hid
  exact Function.LeftInverse.injective (g := ρ)
    (LinearMap.congr_fun (InducesOnHomology.unique hid InducesOnHomology.id))

/-- The class of a generator in its summand is its class in the total group. -/
theorem isGeneratorClass_of_isInSummand {X : BasedThreeManifold} {s : X.SpinClass}
    {n : FloerVertex X .hat s} {o : n.diagram.Orientations} {h : integralGroup n o}
    {e : n.diagram.integralHomology o n.path .hat univ} {x : n.diagram.spinGenerators s}
    (hx : IsClassAt n o x h) (he : IsOpenBookClass.IsInSummand n o h e) :
    IsGeneratorClass (G := ↥(univ : Set n.diagram.Generator)) (c := fun x y =>
      AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ n.diagram.lower)
        (range ∘ n.diagram.upper) n.diagram.basepoint n.path x.1 y.1
        (CoherentOrientation.diskSign o n.path)) ⟨x.1, mem_univ _⟩ e := by
  obtain ⟨ι, hι, rfl⟩ := isInSummand_iff.1 he
  obtain ⟨hx, rfl⟩ := hx
  obtain ⟨hfv, h⟩ := hι.2.2 _ hx
  have e1 := matched_of_mem (L := Flavour.hat.levels)
    ((x, ⟨0, rfl⟩) : n.diagram.spinGenerators s × _) (mem_univ _) 1
  refine ⟨?_, ?_⟩
  · exact e1 ▸ hfv
  · refine Eq.trans ?_ h.symm
    congr 2
    exact congrArg _ e1.symm

/-- A summand without generators is zero. -/
theorem eq_zero_of_isInSummand {X : BasedThreeManifold} {s : X.SpinClass} {n : FloerVertex X .hat s}
    {o : n.diagram.Orientations} {h : integralGroup n o}
    {e : n.diagram.integralHomology o n.path .hat univ} (hs : n.diagram.spinGenerators s = ∅)
    (he : IsOpenBookClass.IsInSummand n o h e) : e = 0 := by
  obtain ⟨ι, -, rfl⟩ := he
  have : IsEmpty (n.diagram.spinGenerators s) := isEmpty_coe_sort.2 hs
  obtain rfl : h = 0 := by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ h
    have hv : v = 0 := Subtype.ext ((Module.AEval'.of _).symm.injective
      (Finsupp.ext fun p => (this.false p.1).elim))
    rw [hv]
    rfl
  exact map_zero ι

/-- Non-example: on `S² × S¹` the total group of a diagram can be `ℤ²` and a summand zero, so that
no element but zero is in it. -/
theorem exists_not_isInSummand :
    ∃ (X : BasedThreeManifold) (s : X.SpinClass) (n : FloerVertex X .hat s)
      (o : n.diagram.Orientations),
      Nonempty (n.diagram.integralHomology o n.path .hat univ ≃+ ℤ × ℤ) ∧
        ∀ h e, IsOpenBookClass.IsInSummand n o h e → e = 0 := by
  have h := FloerTheory.SphereCircleVertex.spinGenerators_frame_or_radial_eq_empty
  obtain ⟨-, ⟨o, he⟩, -⟩ :=
    FurtherTheory.OrientationSystems.SphereCircle.areEquivalent_iff_nonempty_hat_equiv
      SphereCircle.base FloerTheory.SphereCircleVertex.torusBasepoint_notMem.1
      FloerTheory.SphereCircleVertex.torusBasepoint_notMem.2
  rcases h with h | h
  · exact ⟨_, _, SphereCircle.vertex _, o, he, fun _ _ => eq_zero_of_isInSummand h⟩
  · exact ⟨_, _, SphereCircle.vertex _, o, he, fun _ _ => eq_zero_of_isInSummand h⟩

end Summand

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {π : X.carrier → ℂ}
  {S : BindingSurgery X K π} {s s' : X.SpinClass}
  {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {c : SignedFloerLimit (reversedBased X.orientation X.basepoint) s}
  {c' : SignedFloerLimit (reversedBased X.orientation X.basepoint) s'}

/-- On a manifold with a frame an open book has at most one class, in one summand. -/
theorem isOpenBookClass_unique {w : Fin 3 → (q : X.carrier) → TangentSpace (𝓡 3) q}
    (hw : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ w univ) (h : IsOpenBookClass α S c)
    (h' : IsOpenBookClass α S c') : ∃ e : s = s', e ▸ c = c' := by
  obtain rfl := Manifold3.ContactSpinClassSanity.isContactSpinClass_unique h.2.1 h'.2.1
  refine ⟨rfl, ?_⟩
  obtain ⟨-, -, -, ⟨i, j, a, b, ha, hb⟩, h⟩ := h
  obtain ⟨x, hx, rfl⟩ := h i j a b ha hb
  obtain ⟨y, hy, rfl⟩ := h'.2.2.2.2 i j a b ha hb
  obtain ⟨ι, hι, hm⟩ := exists_injective_isInSummand
    (X := reversedBased X.orientation X.basepoint) hw j.1 j.2
  show SignedFloerLimit.of j.1 j.2 x = SignedFloerLimit.of j.1 j.2 y
  rw [hι (((hm x b).1 hx).trans ((hm y b).1 hy).symm)]

/-- Non-example: for a book whose surgered fibre has genus less than two nothing is a class. -/
theorem not_isOpenBookClass_of_genus_lt_two {g : ℕ}
    (hS : Surface.IsOfType ↥{q | S.fibration q = 1} g 0 0) (hg : g < 2) :
    ¬ IsOpenBookClass α S c :=
  fun h => not_exists_two_le hS hg h.2.2.1

section Surgery

open FloerAnalysis.UnknotTrace HeegaardFloer.CobordismClassSanity
open Manifold3.ContactSanity (pageAngle)

/-- Non-example: the surgery on the great circle of the sphere, which bounds discs, has fibres that
are spheres, and no element is its class. -/
theorem exists_surgery_without_class :
    ∃ S : BindingSurgery sphereBased Knot.SphereTube.greatCircle pageAngle,
      ∀ α s (c : SignedFloerLimit (reversedBased sphereBased.orientation sphereBased.basepoint) s),
        ¬ IsOpenBookClass α S c :=
  ⟨circleSurgery, fun _ _ _ h => FloerTheory.ContactIndependenceTests.not_two_le_factorFibre h.2.2.1⟩

end Surgery

end FarFloer.ContactIndependence.ContactIndependenceSanity

end
