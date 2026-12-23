/-
Every system of orientations of a diagram induces one on a stabilisation.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.AppendedSystems
import Canon.Lemmas.FloerApplications.ContactIndependence.PlacedClasses
import Canon.Lemmas.FloerApplications.ContactIndependence.PlacedPair
import Canon.Lemmas.FloerApplications.ContactIndependence.SignedStabilisation
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.NeckCharacters
import Canon.Lemmas.FloerApplications.Signs.Triangle.Matching
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DiagramRatio

/-!
# Systems of orientations of a stabilisation

A diagram of positive genus and its stabilisation have one pair of systems of orientations that
give equal signs to discs whose boundaries correspond.  Any other system of the diagram differs from
the first by a sign of the classes, which sees the domain up to a constant.  Every class of the
stabilisation comes from one of the diagram, so it has such a sign too, and the second system of the
pair, changed by it, is induced.

## Main results

* `Supplements.ContactIndependence.exists_isStabilisedOrientation`: the induced system.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Orientation FarFloer.Signs FarFloer.ContactIndependence
open FloerTheory.ConjugationDegree FloerTheory.NaturalityStabilisation
open SymmetricProductSpace (points)

noncomputable section

namespace Supplements.ContactIndependence

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {J' : D'.StructurePath} {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)}
  {h : K.ConnectedSum ε ≃ₜ D'.Surface}

/-- The crossing can be added to every tuple. -/
theorem exists_appendsCrossing (hgen : D'.genus = D.genus + 1) (x : D.SymProduct) :
    ∃ x' : D'.SymProduct, K.AppendsCrossing ε h x x' := by
  obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective x
  exact ⟨_, p, (finCongr (by omega)).trans (finSuccEquiv _), hp, rfl⟩

/-- **The ratio character** of two systems of orientations of a diagram. -/
theorem exists_ratio_character (hg : 0 < D.genus) (o o' : D.Orientations) :
    ∃ χ : ∀ ⦃x y : D.Generator⦄, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) y → ℤˣ,
      (∀ ⦃x y : D.Generator⦄ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) y), HasSignRatio (x := x) (y := y) o o' φ (χ φ)) ∧
      (∀ ⦃x y z : D.Generator⦄ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) y) (φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (y : D.SymProduct) z), χ (x := x) (y := z) (juxtapose φ φ') = χ φ * χ φ') ∧
      ∀ ⦃x y : D.Generator⦄ (φ φ' : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x : D.SymProduct) y) (f f' : D.Surface → ℤ) (k : ℤ),
        IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
        IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f' →
        (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f' q = f q + k) → χ φ' = χ φ := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  have : NeZero (D.genus + 1 - 1) := ⟨hd.ne'⟩
  set P := AnalyticBridge.pointed D hd
  have : CompactSpace D.Surface := P.isOfType.compactSpace
  obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families D
  obtain ⟨χ, hr, hmul, hconst⟩ := FarFloer.Signs.exists_ratio_character ha hb hab P.contMDiff_lower
    P.contMDiff_upper (𝒥 := diagramPaths D) (fun _ hJ => D.isTamedPath hJ)
    (fun _ h₀ _ h₁ => exists_joiningPath D hg h₀ h₁)
    (AnalyticBridge.data D hd).isPath_complexStructurePath (fun _ _ _ => rfl) o o'
  exact ⟨χ, hr, hmul, fun x y φ φ' f f' k => character_eq_of_isDomain ha hb hab hmul hconst φ φ' f
    f' k⟩

/-- **The induced system**: every system of orientations of a diagram of positive genus induces one
on each stabilisation. -/
theorem exists_isStabilisedOrientation (hh : K.IsPlacedBy ε D' J' h)
    (hgen : D'.genus = D.genus + 1) (hg : 0 < D.genus) (o : D.Orientations) :
    ∃ o' : D'.Orientations, IsStabilisedOrientation K ε h o o' := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  have hd' : 0 < D'.genus + 1 - 1 := by omega
  set P := AnalyticBridge.pointed D hd
  set P' := AnalyticBridge.pointed D' hd'
  have : CompactSpace D.Surface := P.isOfType.compactSpace
  have : ConnectedSpace D.Surface := P.isOfType.connectedSpace
  have : ConnectedSpace D'.Surface := P'.isOfType.connectedSpace
  obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families D
  obtain ⟨ha', hb', hab'⟩ := RationalGrading.crossing_families D'
  -- the map that adds the crossing
  choose F hF using exists_appendsCrossing (K := K) (ε := ε) (h := h) hgen
  have hpt := isAppendedPair_placedPart hh
  have hn : D'.genus + 1 - 1 = D.genus + 1 - 1 + 1 := by omega
  have hFp : ∀ x, (∀ q ∈ points x, q ∈ (placedPart h).source) →
      points (F x) = h (K.newPart ε K.crossing) ::ₘ (points x).map (placedPart h) :=
    fun x _ => points_of_appendsCrossing (hF x)
  obtain ⟨o₀, o₀', ho⟩ := hpt.exists_orientsImages hn hFp ha hb hab ha' hb' hd P.contMDiff_lower
    P.contMDiff_upper hab' P'.contMDiff_lower P'.contMDiff_upper (P := diagramPaths D)
    (P' := diagramPaths D') (fun _ hJ => D.isTamedPath hJ) (fun _ hJ => D'.isTamedPath hJ)
    (AnalyticBridge.data D hd).isPath_complexStructurePath
    (AnalyticBridge.data D' hd').isPath_complexStructurePath
  obtain ⟨χ, hχ, hmul, hdom⟩ := exists_ratio_character hg o₀ o
  -- the classes of the diagram that classes of the stabilisation come from
  obtain ⟨E, hE⟩ := exists_generatorEquiv hh
  choose dom hdomain using fun (x y : D'.Generator) (ψ : WhitneyClass (torus (range ∘ D'.lower))
    (torus (range ∘ D'.upper)) (x : D'.SymProduct) y) => FloerAnalysis.exists_isDomain ψ
  choose cls fn m hfn hrel using fun (x y : D'.Generator) (ψ : WhitneyClass
    (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) (x : D'.SymProduct) y) =>
    exists_class_of_isPlacedBy hh hg ((hE (E.symm x) x).2 (E.apply_symm_apply x).symm)
      ((hE (E.symm y) y).2 (E.apply_symm_apply y).symm) (hdomain x y ψ)
  have hcls : ∀ (x y : D'.Generator) (ψ : WhitneyClass (torus (range ∘ D'.lower))
      (torus (range ∘ D'.upper)) (x : D'.SymProduct) y) (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (E.symm x : D.SymProduct) (E.symm y)) (f : D.Surface → ℤ) (k : ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      (∀ q ∈ (placedMap h).source, q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) →
        f q = dom x y ψ (placedMap h q) + k) → χ φ = χ (cls x y ψ) := fun x y ψ φ f k hf hk =>
    hdom _ _ _ f (k - m x y ψ) (hfn x y ψ) hf (eq_add_of_placedMap (hfn x y ψ) hf fun q hq hqo => by
      rw [hk q hq hqo, hrel x y ψ q hq]
      ring)
  have hcar := carriesCurves_placedMap hh
  obtain ⟨o', ho'⟩ : ∃ o' : D'.Orientations, ∀ ⦃x y : D'.Generator⦄
      (ψ : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) (x : D'.SymProduct)
        y), HasSignRatio (x := x) (y := y) o₀' o' ψ (χ (cls x y ψ)) := by
    refine exists_orientation_of_character ha' hb' hab' o₀' (fun x y z ψ ψ' => ?_)
      fun x y ψ ψ' g g' k hg hg' hk => ?_
    · rw [← hmul]
      refine (hcls x z (juxtapose ψ ψ') (juxtapose (cls x y ψ) (cls y z ψ')) _
        (m x y ψ + m y z ψ') (isDomain_juxtapose (E.symm x).2 (E.symm y).2 (E.symm z).2
          (hfn x y ψ) (hfn y z ψ')) fun q hq hqo => ?_).symm
      rw [(hdomain x z (juxtapose ψ ψ')).eqOn (isDomain_juxtapose x.2 y.2 z.2 (hdomain x y ψ)
        (hdomain y z ψ')) ((Sheet.mem_offCurves_iff hcar hq).1 hqo), Pi.add_apply, Pi.add_apply,
        hrel x y ψ q hq, hrel y z ψ' q hq]
      ring
    · refine hcls x y ψ _ _ (m x y ψ' + k) (hfn x y ψ') fun q hq hqo => ?_
      have hqo' := (Sheet.mem_offCurves_iff hcar hq).1 hqo
      rw [hrel x y ψ' q hq, (hdomain x y ψ').eqOn hg' hqo', (hdomain x y ψ).eqOn hg hqo', hk _ hqo']
      ring
  refine ⟨o', isStabilisedOrientation_of_orientsImages (fun x _ => hF x)
    fun x y x' y' hx hy φ ψ κ r r' β hr hr' him hsp hβ hβ' => ?_⟩
  obtain rfl := (hE x x').1 (hx ▸ hF x)
  obtain rfl := (hE y y').1 (hy ▸ hF y)
  have hi := (AnalyticBridge.data D hd).isPath_complexStructurePath
  have hi' := (AnalyticBridge.data D' hd').isPath_complexStructurePath
  -- the two classes have one sign
  have hsign : χ (cls (E x) (E y) ψ) = χ φ := by
    have key : ∀ (x₁ y₁ : D.Generator) (φ₁ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x₁ : D.SymProduct) y₁) (f₁ : D.Surface → ℤ) (m₁ : ℤ),
        x₁ = x → y₁ = y → IsDomain (range ∘ D.lower) (range ∘ D.upper) φ₁ f₁ →
        (∀ q ∈ (placedMap h).source, f₁ q = dom (E x) (E y) ψ (placedMap h q) + m₁) →
          χ φ₁ = χ φ := by
      rintro _ _ φ₁ f₁ m₁ rfl rfl hf₁ hrel₁
      obtain ⟨f, hf⟩ := FloerAnalysis.exists_isDomain φ
      obtain ⟨k, hk⟩ := hpt.exists_domain_eq_of_isBorderImage hn hFp ha hb hab ha' hb' hx hy hr hr'
        him hf (hdomain _ _ ψ) (fun p hp => hf₁.eventually_eq ha hb hp) (m := -m₁)
        fun p hp _ => by rw [hrel₁ p hp.1]; exact (add_neg_cancel_right _ _).symm
      exact hdom φ φ₁ f f₁ k hf hf₁ hk
    exact key _ _ _ _ _ (E.symm_apply_apply x) (E.symm_apply_apply y) (hfn _ _ ψ) (hrel _ _ ψ)
  rw [ho' ψ _ r' hi' hr' _ hβ', hsign, ho x y _ _ hx hy φ ψ κ r r' β hr hr' him hsp hβ hβ',
    hχ φ _ r hi hr β hβ]

end Supplements.ContactIndependence

end
