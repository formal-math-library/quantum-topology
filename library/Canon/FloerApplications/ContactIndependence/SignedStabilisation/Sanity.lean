/-
Tests of the map of a stabilisation over the integers.
-/
import Canon.FloerApplications.ContactIndependence.SignedStabilisation
import Canon.FloerApplications.ContactIndependence.SignedStabilisation.Witnesses.InducedSystem
import Canon.FloerAnalysis.Naturality.Stabilisation.Sanity
import Canon.Lemmas.FloerApplications.ContactIndependence.ProductStrips
import Canon.Lemmas.FloerTheory.Naturality.StabilisationPlacement
import Canon.Lemmas.FloerAnalysis.Orientation.Coherent
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Bigon
import Canon.Models.FurtherNotions.ContactIndependence.SphereStabilisation
import Canon.Models.FurtherNotions.SignedEdges.SphereStabilisation

/-!
# Tests for `Canon.FloerApplications.ContactIndependence.SignedStabilisation`

* Example: on the three-sphere the stabilisation map from genus zero to genus one is an isomorphism
  of groups that are not zero, for every flavour; its negative is no stabilisation map.
* Value on the three-sphere: the one generator of genus zero goes to the crossing of the torus.
* A stabilisation raises the genus by one, so no diagram is one of itself.
* Value: in any genus the map comes from a map of chains that sends `[x, i]` to `[x × c, i]`, where
  `x × c` is `x`, at its place in the manifold, with one common point added.
* Signs in any genus: an induced system orients the product of a disc with `c` as the first system
  orients the disc, and the systems of a stabilisation map are of this kind for every placement of
  the connected sum.
* Existence and uniqueness: every system of a diagram of positive genus induces one on each
  stabilisation, and if the genus is at least two only one.  An induced system changed at one of two
  generators that a disc joins is not induced.
* Signs of products: the product of a class with a crossing has representatives for every one of the
  class.  Two systems that orient the products as one system orients the factor agree there: over
  the bigon of a line and a circle one of them is not the other changed at one crossing.
-/

noncomputable section

namespace FarFloer.ContactIndependence.SignedStabilisationSanity

open scoped Manifold ContDiff Polynomial
open Set SingularInstanton HeegaardFloer FloerAnalysis FurtherNotions.SignedEdges

section General

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {K : StabilisationDatum D J} {η : ℝ}
  {J' : D'.StructurePath} {o : D.Orientations} {o' : D'.Orientations}
  {m : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
    D'.integralHomology o' J' f (D'.spinGenerators s)}

/-- Non-example: no diagram is a stabilisation of itself, as the genus is raised by one. -/
theorem not_isSignedStabilisationMap_self (J' : D.StructurePath) (o o' : D.Orientations)
    (m : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D.integralHomology o' J' f (D.spinGenerators s)) :
    ¬ IsSignedStabilisationMap K η J' o o' m := fun h => by
  have := h.1
  omega

/-- **The value on every generator, in any genus**: the map comes from a map of chains that sends
`[x, i]` to `[e x, i]`, where `e x` is `x`, at its place in the manifold, with one common point
added. -/
theorem exists_value (h : IsSignedStabilisationMap K η J' o o' m) :
    ∃ (e : D.Generator ≃ D'.Generator) (c : D'.Surface)
      (F : (D.spinGenerators s × f.levels →₀ ℤ) →ₗ[ℤ] (D'.spinGenerators s × f.levels →₀ ℤ)),
      InducesOnHomology F m ∧
      (∀ x, ∃ (p : Fin (D.genus + 1 - 1) → D.Surface) (q : Fin (D'.genus + 1 - 1) → D'.Surface)
        (σ : Fin (D'.genus + 1 - 1) ≃ Option (Fin (D.genus + 1 - 1))),
        SymmetricProductSpace.mk p = x.1 ∧ SymmetricProductSpace.mk q = (e x).1 ∧
          ∀ i, D'.inclusion (q i) =
            (σ i).elim (D'.inclusion c) fun k => D.inclusion (p k)) ∧
      ∀ (x : D.spinGenerators s) (i : f.levels) (hy : e x.1 ∈ D'.spinGenerators s),
        F (Finsupp.single (x, i) 1) = Finsupp.single (⟨e x.1, hy⟩, i) 1 := by
  obtain ⟨-, hη, k, hk, -, hind⟩ := h
  obtain ⟨e, c, happ, hplace⟩ :=
    StabilisationTests.exists_generatorEquiv_inclusion (η := ⟨η, hη⟩) K hk
  refine ⟨e, c, _, hind, hplace, fun x i hy => ?_⟩
  rw [Finsupp.linearCombination_single, one_smul,
    finsum_eq_single _ (⟨e x.1, hy⟩, i) fun p hp => ?_]
  · simp [signedPointCoefficient, (happ x.1 (e x.1)).2 rfl]
  · rw [Finsupp.single_eq_zero, signedPointCoefficient]
    refine if_neg fun hc => hp ?_
    exact Prod.ext (Subtype.ext ((happ _ _).1 hc.2)) (Subtype.ext (sub_eq_zero.1 hc.1).symm)

end General

section Signs

open FloerTheory.NaturalityStabilisation SymmetricProductSpace

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {K : StabilisationDatum D J}
  {J' : D'.StructurePath} {o : D.Orientations} {o' : D'.Orientations}
  {U : Set D.SymProduct} {F : D.SymProduct → D'.SymProduct} {x y : D.Generator}
  {x' y' : D'.Generator}

/-- **An induced system orients the product of a disc with `c` as the first system orients the
disc**: the points of the disc stay off the disc of the datum, and `F` appends `c` there. -/
theorem sign_eq_of_isStabilisedOrientation {ε : Ioo (0 : ℝ) (1 / 4)}
    {h : K.ConnectedSum ε ≃ₜ D'.Surface} (ho : IsStabilisedOrientation K ε h o o') (hU : IsOpen U)
    (hd : ∀ z ∈ U, ∀ q ∈ points z, q ∉ K.chart.symm '' Metric.closedBall 0 1)
    (hF : ∀ z ∈ U, K.AppendsCrossing ε h z (F z)) (hx : K.AppendsCrossing ε h x.1 x'.1)
    (hy : K.AppendsCrossing ε h y.1 y'.1) (φ : WhitneyClass _ _ x.1 y.1)
    (φ' : WhitneyClass _ _ x'.1 y'.1) {e : Fin (D.genus + 1 - 1) ↪ Fin (D'.genus + 1 - 1)}
    {r : StripRep _ D.SymProduct} {r' : StripRep _ D'.SymProduct} {b : StripBorder _}
    (hr : r.IsOver φ) (hr' : r'.IsOver φ') (him : IsImageRep U F e r r')
    (hsp : IsSplitOff e (r.operator (complexStructurePath D.SymProduct))
      (r'.operator (complexStructurePath D'.SymProduct)))
    (hb : b.IsFraming (r.operator (complexStructurePath D.SymProduct)) (stripSections _)
      (stripTargets _) (stripForms _))
    (hb' : (extendBorder e b).IsFraming (r'.operator (complexStructurePath D'.SymProduct))
      (stripSections _) (stripTargets _) (stripForms _)) :
    o'.sign φ' (complexStructurePath D'.SymProduct) r' (extendBorder e b) =
      o.sign φ (complexStructurePath D.SymProduct) r b := by
  obtain ⟨F₁, hF₁, hs⟩ := ho
  have huniq : ∀ {z : D.SymProduct} {w w' : D'.SymProduct}, K.AppendsCrossing ε h z w →
      K.AppendsCrossing ε h z w' → w = w' := by
    rintro z w w' ⟨p, σ, hp, e⟩ ⟨p', σ', hp', e'⟩
    exact e.symm.trans ((mk_joinTuple_eq h _ _ _ (hp.trans hp'.symm) σ σ').trans e')
  have hgen : ∀ z : D.Generator, ∀ q ∈ points z.1, q ∉ K.chart.symm '' Metric.closedBall 0 1 := by
    rintro ⟨_, ⟨a, ha, rfl⟩, _⟩ q hq
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hq
    exact notMem_disc (Or.inl (mem_iUnion.2 ⟨k, ha k⟩))
  have hFF : ∀ z ∈ U, F z = F₁ z := fun z hz => huniq (hF z hz) (hF₁ z (hd z hz))
  refine hs x y x' y' (huniq (hF₁ _ (hgen x)) hx) (huniq (hF₁ _ (hgen y)) hy) φ φ' e r r' b hr hr'
    (fun p hp _ => ?_) hsp hb hb'
  obtain ⟨h1, h2, h3⟩ := him p hp
  refine ⟨h2.trans (hFF _ h1), fun v => (h3 v).trans ?_⟩
  rw [(Filter.eventuallyEq_of_mem (hU.mem_nhds h1) hFF).mfderiv_eq]
  rfl

/-- Off the disc of the datum, appending `c` does not depend on the placement. -/
theorem appendsCrossing_iff_of_notMem {ε : Ioo (0 : ℝ) (1 / 4)}
    {h h₁ : K.ConnectedSum ε ≃ₜ D'.Surface} (hh : K.IsPlacedBy ε D' J' h)
    (hh₁ : K.IsPlacedBy ε D' J' h₁) {z : D.SymProduct}
    (hz : ∀ q ∈ points z, q ∉ K.chart.symm '' Metric.closedBall 0 1) (w : D'.SymProduct) :
    K.AppendsCrossing ε h z w ↔ K.AppendsCrossing ε h₁ z w := by
  refine exists_congr fun p => exists_congr fun σ => and_congr_right fun hp => ?_
  have e : h ∘ joinTuple (K.oldPart ε) (K.newPart ε) σ (p, K.crossing) =
      h₁ ∘ joinTuple (K.oldPart ε) (K.newPart ε) σ (p, K.crossing) := funext fun i => by
    cases hi : σ i with
    | none => simpa [joinTuple, hi] using apply_crossing_eq hh hh₁
    | some k =>
      simpa [joinTuple, hi] using
        apply_oldPart_eq hh hh₁ (hz _ (hp ▸ mem_points_mk.2 ⟨k, rfl⟩))
  rw [e]

/-- **The systems of a stabilisation map**: the second is induced by the first, whatever the
placement of the connected sum. -/
theorem isStabilisedOrientation_of_isPlacedBy {η : ℝ}
    {m : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D'.integralHomology o' J' f (D'.spinGenerators s)}
    (hm : IsSignedStabilisationMap K η J' o o' m) {hη : η ∈ Ioo (0 : ℝ) (1 / 4)}
    {h : K.ConnectedSum ⟨η, hη⟩ ≃ₜ D'.Surface} (hh : K.IsPlacedBy ⟨η, hη⟩ D' J' h) :
    IsStabilisedOrientation K ⟨η, hη⟩ h o o' :=
  let ⟨_, _, _, hh₁, ⟨F, hF, hs⟩, _⟩ := hm
  ⟨F, fun z hz => (appendsCrossing_iff_of_notMem hh hh₁ hz _).2 (hF z hz), hs⟩

end Signs

section Induced

open FloerAnalysis.Orientation

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {J' : D'.StructurePath} {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)}
  {h : K.ConnectedSum ε ≃ₜ D'.Surface}

/-- **Every system induces one** on each stabilisation of a diagram of positive genus. -/
theorem exists_isStabilisedOrientation (hh : K.IsPlacedBy ε D' J' h)
    (hgen : D'.genus = D.genus + 1) (hg : 0 < D.genus) (o : D.Orientations) :
    ∃ o' : D'.Orientations, IsStabilisedOrientation K ε h o o' :=
  Supplements.ContactIndependence.exists_isStabilisedOrientation hh hgen hg o

/-- **The induced system is unique** when the genus is at least two: a system is induced exactly if
it has the same signs, for all discs and framings, as a fixed one. -/
theorem exists_forall_isStabilisedOrientation_iff (hh : K.IsPlacedBy ε D' J' h)
    (hgen : D'.genus = D.genus + 1) (hg : 1 < D.genus) (o : D.Orientations) :
    ∃ o₁ : D'.Orientations, ∀ o₂ : D'.Orientations, IsStabilisedOrientation K ε h o o₂ ↔
      ∀ (x y : D'.Generator) (ψ : WhitneyClass (torus (range ∘ D'.lower))
        (torus (range ∘ D'.upper)) x.1 y.1), HasSignRatio o₁ o₂ ψ 1 := by
  obtain ⟨o₁, h₁⟩ := exists_isStabilisedOrientation hh hgen (by omega) o
  exact ⟨o₁, fun o₂ => ⟨fun h₂ _ _ => FurtherNotions.InducedSystem.hasSignRatio_one hh hgen hg h₁ h₂,
    FurtherNotions.InducedSystem.isStabilisedOrientation_of_hasSignRatio (by omega) h₁⟩⟩

/-- Non-example: an induced system, changed at one of two generators that a disc joins, is not
induced. -/
theorem not_isStabilisedOrientation_changeAtGenerators (hh : K.IsPlacedBy ε D' J' h)
    (hgen : D'.genus = D.genus + 1) (hg : 1 < D.genus) {o : D.Orientations} {o' : D'.Orientations}
    (ho : IsStabilisedOrientation K ε h o o') {η : D'.Generator → ℤˣ} {x y : D'.Generator}
    (ψ : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) x.1 y.1)
    (hη : η x ≠ η y) : ¬ IsStabilisedOrientation K ε h o (changeAtGenerators o' η) := fun h₂ => by
  obtain ⟨I, r, b, hI, hr, hb⟩ := exists_framed_operator D' (by omega) ψ
  have h1 : ((η x * η y : ℤˣ) : ℤ) * o'.sign ψ I r b = ((1 : ℤˣ) : ℤ) * o'.sign ψ I r b :=
    FurtherNotions.InducedSystem.hasSignRatio_one hh hgen hg ho h₂ ψ I r hI hr b hb
  have h2 : o'.sign ψ I r b ≠ 0 := by
    rcases o'.sign_eq_one_or ψ I r b hI hr hb with h | h <;> simp [h]
  exact hη ((mul_eq_one_iff_eq_inv.1 (Units.ext (mul_right_cancel₀ h2 h1))).trans
    (Int.units_inv_eq_self _))

end Induced

/-- **Example.**  On the three-sphere the stabilisation map from genus zero to genus one is one
isomorphism, for every flavour and all systems of orientations. -/
theorem exists_sphere (f : Flavour) (s : StabilisationExample.baseSphere.SpinClass)
    (o : StabilisationExample.base.Orientations)
    (o' : StabilisationExample.stabilisedBase.Orientations) :
    ∃ e : StabilisationExample.base.integralHomology o StabilisationExample.basePath f
        (StabilisationExample.base.spinGenerators s) ≃ₗ[ℤ[X]]
          StabilisationExample.stabilisedBase.integralHomology o' StabilisedVertex.path f
            (StabilisationExample.stabilisedBase.spinGenerators s),
      ∀ m, IsSignedStabilisationMap StabilisationTests.datum (StabilisationTests.eighth : ℝ)
        StabilisedVertex.path o o' m ↔ m = e.toLinearMap :=
  let ⟨e, he, _⟩ := exists_equiv_isSignedStabilisationMap_iff f s o o'
  ⟨e, he⟩

/-- Non-examples: neither the zero map nor the negative of the stabilisation map of the three-sphere
is its stabilisation map. -/
theorem not_sphere_smul {f : Flavour} {s : StabilisationExample.baseSphere.SpinClass}
    {o : StabilisationExample.base.Orientations}
    {o' : StabilisationExample.stabilisedBase.Orientations}
    {m : StabilisationExample.base.integralHomology o StabilisationExample.basePath f
      (StabilisationExample.base.spinGenerators s) →ₗ[ℤ[X]]
        StabilisationExample.stabilisedBase.integralHomology o' StabilisedVertex.path f
          (StabilisationExample.stabilisedBase.spinGenerators s)}
    (hm : IsSignedStabilisationMap StabilisationTests.datum (StabilisationTests.eighth : ℝ)
      StabilisedVertex.path o o' m) {k : ℤ} (hk : k ≠ 1) :
    ¬ IsSignedStabilisationMap StabilisationTests.datum (StabilisationTests.eighth : ℝ)
      StabilisedVertex.path o o' (k • m) := fun h => by
  obtain ⟨e, he, hone⟩ := exists_equiv_isSignedStabilisationMap_iff f s o o'
  obtain rfl := (he m).1 hm
  exact hk (hone k ((he _).1 h))

open StabilisationExample (base basePath baseSphere stabilisedBase) in
/-- **Value on the three-sphere**: the map of the stabilisation from genus zero to genus one sends
the generator `x`, at each level, to the crossing `y` of the torus, with the coefficient `1`; no
other multiple of it is the stabilisation map. -/
theorem exists_sphere_value (f : Flavour) (s : baseSphere.SpinClass) (o : base.Orientations)
    (o' : stabilisedBase.Orientations) :
    ∃ (K : StabilisationDatum base basePath) (ε : ℝ) (x : base.spinGenerators s)
      (y : stabilisedBase.spinGenerators s)
      (m : base.integralHomology o basePath f (base.spinGenerators s) →ₗ[ℤ[X]]
        stabilisedBase.integralHomology o' StabilisedVertex.path f
          (stabilisedBase.spinGenerators s))
      (F : (base.spinGenerators s × f.levels →₀ ℤ) →ₗ[ℤ]
        (stabilisedBase.spinGenerators s × f.levels →₀ ℤ)),
      IsSignedStabilisationMap K ε StabilisedVertex.path o o' m ∧
        (∀ k : ℤ, IsSignedStabilisationMap K ε StabilisedVertex.path o o' (k • m) → k = 1) ∧
          InducesOnHomology F m ∧
            ∀ i, F (Finsupp.single (x, i) 1) = Finsupp.single (y, i) 1 := by
  obtain ⟨e, he, hone⟩ := exists_equiv_isSignedStabilisationMap_iff f s o o'
  have h := (he _).2 rfl
  obtain ⟨⟨x⟩, ⟨y⟩⟩ := FloerTheory.StabilisationValue.nonempty_spinGenerators s
  obtain ⟨g, -, F, hF, -, hval⟩ := exists_value h
  have hy : g x.1 = y.1 := Subtype.ext
    ((StabilisedVertex.coe_generator _).trans (StabilisedVertex.coe_generator _).symm)
  exact ⟨_, _, x, y, _, F, h, fun k hk => hone k ((he _).1 hk), hF, fun i =>
    (hval x i (hy ▸ y.2)).trans (congrArg (fun z => Finsupp.single (z, i) 1) (Subtype.ext hy))⟩

section Product

open PlaneModel SeidelSmith FloerAnalysis.Orientation

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-- **Signs of products.**  The bigon of the line and the circle, multiplied with the crossing of
`i ℝ` and `ℝ`, has the sign of the bigon.  So of a system with the signs of the products and the one
changed at the crossings by `η`, both have them only if `η` is the same at the two ends. -/
theorem eq_of_hasProductSigns {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))}
    {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin (1 + 1) → ℂ) ((Fin 1 → ℂ) × (Fin 1 → ℂ)))}
    (hJ : (standardStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)) ∈ 𝒥)
    {o : CoherentOrientation 𝒥 realAxisTorus puncturedCircleTorus}
    {o' : CoherentOrientation 𝒥' (realAxisTorus ×ˢ imaginaryVectors 1)
      (puncturedCircleTorus ×ˢ realVectors 1)}
    (h : IsStabilisedOrientation.HasProductSigns univ (fun z => (z, (0 : Fin 1 → ℂ)))
      standardStructure (flatProduct 1 standardStructure) o o')
    (η : ↥(realAxisTorus ×ˢ imaginaryVectors 1 ∩ puncturedCircleTorus ×ˢ realVectors 1) → ℤˣ)
    (h' : IsStabilisedOrientation.HasProductSigns univ (fun z => (z, (0 : Fin 1 → ℂ)))
      standardStructure (flatProduct 1 standardStructure) o (changeAtGenerators o' η))
    (x y : ↥(realAxisTorus ×ˢ imaginaryVectors 1 ∩ puncturedCircleTorus ×ˢ realVectors 1))
    (hx : x.1 = ((bigonStart : Fin 1 → ℂ), (0 : Fin 1 → ℂ)))
    (hy : y.1 = ((bigonEnd : Fin 1 → ℂ), (0 : Fin 1 → ℂ))) : η x = η y := by
  obtain ⟨σ, ⟨-, -, u, -, r, b, hr, -, -, -, -, hb, -⟩, -⟩ := existsUnique_sign_bigon o hJ
  obtain ⟨x, hx'⟩ := x
  obtain ⟨y, hy'⟩ := y
  subst hx hy
  obtain ⟨φ', r', hr', him, hsp, hfr⟩ := exists_productRep (J := standardStructure) hr.1 1
  have h1 := h bigonStart bigonEnd ⟨_, hx'⟩ ⟨_, hy'⟩ rfl rfl _ φ' _ r r' b hr.1 hr'
    (fun p hp _ => (him p hp).2) hsp hb (hfr b hb)
  have h2 : ((η ⟨_, hx'⟩ * η ⟨_, hy'⟩ : ℤˣ) : ℤ) * _ = _ :=
    h' bigonStart bigonEnd ⟨_, hx'⟩ ⟨_, hy'⟩ rfl rfl _ φ' _ r r' b hr.1 hr'
      (fun p hp _ => (him p hp).2) hsp hb (hfr b hb)
  rw [h1] at h2
  rcases Int.units_eq_one_or (η ⟨_, hx'⟩ * η ⟨_, hy'⟩) with h3 | h3
  · exact (mul_eq_one_iff_eq_inv.1 h3).trans (Int.units_inv_eq_self _)
  · rw [h3] at h2
    rcases o.sign_eq_one_or _ _ r b hJ hr.1 hb with h4 | h4 <;> rw [h4] at h2 <;> simp at h2

end Product

end FarFloer.ContactIndependence.SignedStabilisationSanity

end
