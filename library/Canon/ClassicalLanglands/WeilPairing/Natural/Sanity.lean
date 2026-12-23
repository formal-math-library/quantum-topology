import Canon.ClassicalLanglands.WeilPairing.Natural
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.CanonicalDuality
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Trivialised.EmptyCurve
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Trivialised.PointCurve
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.Scalar
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.Twist

/-!
# Tests for natural isomorphisms between determinants of cohomology

Over the empty curve, where determinants of cohomology are trivialised, the families made of
trivialisations are natural in all three senses; the same families with a sign that depends on
the base scheme are not, as they do not commute with base change. On a smooth projective curve
natural families of all three kinds exist, and their values at a bundle determine those at its
pullbacks; in general multiplication of a bundle by a function acts compatibly on both sides:
by the same scalar on the three terms of a sequence, by the inverse scalar on the dual twist.
-/

namespace AlgebraicGeometry.DetCohomology.NaturalSanity

universe u

open CategoryTheory Scheme.Modules EmptyCurve

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsEmpty X] (f : X ⟶ Spec (.of k))
  (c : ∀ S : Over (Spec (.of k)), structureModule S.left ≅ structureModule S.left)
  (hc : ∀ {S S' : Over (Spec (.of k))} (φ : S' ⟶ S),
    (pullback φ.left).map (c S).hom ≫ unitPullback φ.left = unitPullback φ.left ≫ (c S').hom)

include hc

/-- Automorphisms commuting with pullback give natural multiplicativity isomorphisms. -/
theorem isNaturalMultiplicativity_empty :
    IsNaturalMultiplicativity f (multiplicativity f c) := by
  refine ⟨fun S T T' h v₁ v₂ v₃ h' v₁' v₂' v₃' e => comp_trivialised_self (map_triv _)
    (tensorMap_tensorTriv (map_triv _) (map_triv _)) (c S),
    fun S S' φ T h v₁ v₂ v₃ h' v₁' v₂' v₃' => ?_⟩
  obtain ⟨b₁, h₁, t₁⟩ := exists_baseChange φ T.X₁
  obtain ⟨b₂, h₂, t₂⟩ := exists_baseChange φ T.X₂
  obtain ⟨b₃, h₃, t₃⟩ := exists_baseChange φ T.X₃
  exact ⟨b₁, b₂, b₃, h₁, h₂, h₃, comp_trivialised φ.left t₂ (t₁.tensor _ t₃) (hc φ)⟩

/-- Automorphisms commuting with pullback give natural duality isomorphisms. -/
theorem isNaturalDuality_empty (ω : X.Modules) : IsNaturalDuality f ω (duality f c ω) := by
  refine ⟨fun S E E' h h' e => ?_, fun S S' φ E h h' => ?_⟩
  · let ψ : tensorObj (X := Limits.pullback f S.hom) (dual E)
          ((pullback (Limits.pullback.fst f S.hom)).obj ω) ⟶
        tensorObj (dual E') ((pullback (Limits.pullback.fst f S.hom)).obj ω) :=
      tensorMap (dualMap e.inv) (𝟙 _)
    have hψ : IsIso ψ := isIso_of_subsingleton ψ
      (subsingleton_sections_of_isEmpty (f := f) (S := S) _)
      (subsingleton_sections_of_isEmpty (f := f) (S := S) _)
    exact ⟨@asIso _ _ _ _ ψ hψ, rfl, comp_trivialised_self (map_triv e) (map_triv _) (c S)⟩
  · obtain ⟨b, h₁, t₁⟩ := exists_baseChange φ E
    obtain ⟨b', h₂, t₂⟩ := exists_baseChangeTo φ (tensorPullback (totalMap f φ) (dual E)
      (fromCurve f S ω) ≫ tensorMap (dualPullback (totalMap f φ) E) (fromCurvePullback φ ω))
    exact ⟨b, b', h₁, h₂, comp_trivialised φ.left t₁ t₂ (hc φ)⟩

/-- Automorphisms commuting with pullback give natural twist isomorphisms. -/
theorem isNaturalTwist_empty : IsNaturalTwist f (twist f c) := by
  refine ⟨fun S r E E' L L' h hL h' hL' e eL => comp_trivialised_self
    (tensorMap_tensorTriv (map_triv _) (Category.id_comp _))
    (tensorMap_tensorTriv (tensorMap_tensorTriv (map_triv _)
      (tensorPowerMap_tensorPowerTriv (map_triv _) r)) (map_weilTriv _ _)) (c S),
    fun S S' φ r E L h hL h' hL' => ?_⟩
  obtain ⟨bEL, hEL, tEL⟩ := exists_baseChangeTo φ (tensorPullback (totalMap f φ) E L)
  obtain ⟨bE, hE, tE⟩ := exists_baseChange φ E
  obtain ⟨bL, hbL, tL⟩ := exists_baseChange φ L
  obtain ⟨bDL, hDL, tDL⟩ := exists_baseChangeTo φ (tensorPullback (totalMap f φ) (det E r) L ≫
    tensorMap (detPullback (totalMap f φ) E r) (𝟙 _))
  obtain ⟨bD, hD, tD⟩ := exists_baseChangeTo φ (detPullback (totalMap f φ) E r)
  obtain ⟨bO, hO, tO⟩ := exists_baseChangeTo φ (unitPullback (totalMap f φ))
  refine ⟨bEL, bE, bL, bDL, bD, bO, hEL, hE, hbL, hDL, hD, hO, ?_⟩
  have tW : TrivCompat φ.left (weilTriv (det E r) L)
      (weilTriv (det ((pullback (totalMap f φ)).obj E) r) ((pullback (totalMap f φ)).obj L))
      (weilPairingPullback φ bDL bD bL bO) :=
    ((tDL.tensor _ tD.dual).tensor _ tL.dual).tensor _ tO
  exact comp_trivialised φ.left (tEL.tensor _ (tO.tensorPower _ r))
    ((tE.tensor _ (tL.tensorPower _ r)).tensor _ tW) (hc φ)

omit hc

variable (g : (∅ : Scheme.{0}) ⟶ Spec (.of ℚ))

/-- A sign depending on the base spoils multiplicativity's compatibility with base change. -/
theorem not_isNaturalMultiplicativity_sign :
    ¬ IsNaturalMultiplicativity g (multiplicativity g pointSign) := fun h => by
  have := isEmpty_total (f := g) twoPoints
  have := isEmpty_total (f := g) onePoint
  let T : ShortComplex (Limits.pullback g twoPoints.hom).Modules :=
    ShortComplex.mk (0 : structureModule _ ⟶ structureModule _) (0 : _ ⟶ structureModule _)
      (by simp)
  obtain ⟨b₁, b₂, b₃, h₁, h₂, h₃, hb⟩ := h.2 twoPoints onePoint firstPoint T (shortExact T)
    (isVectorBundle_of_isEmpty _) (isVectorBundle_of_isEmpty _) (isVectorBundle_of_isEmpty _)
    (shortExact _) (isVectorBundle_of_isEmpty _) (isVectorBundle_of_isEmpty _)
    (isVectorBundle_of_isEmpty _)
  exact pointSign_not_natural (comp_eq_of_trivialised firstPoint.left
    (trivCompat_of_isDetBaseChange h₂)
    ((trivCompat_of_isDetBaseChange h₁).tensor _ (trivCompat_of_isDetBaseChange h₃)) hb)

/-- A sign depending on the base spoils duality's compatibility with base change. -/
theorem not_isNaturalDuality_sign :
    ¬ IsNaturalDuality g (structureModule _) (duality g pointSign (structureModule _)) :=
    fun h => by
  have := isEmpty_total (f := g) twoPoints
  have := isEmpty_total (f := g) onePoint
  obtain ⟨b, b', h₁, h₂, hb⟩ := h.2 twoPoints onePoint firstPoint (structureModule _)
    (isVectorBundle_of_isEmpty _) (isVectorBundle_of_isEmpty _)
  exact pointSign_not_natural (comp_eq_of_trivialised firstPoint.left
    (trivCompat_of_isDetBaseChange h₁) (trivCompat_of_isDetBaseChangeTo h₂) hb)

/-- A sign depending on the base spoils the twist formula's compatibility with base change. -/
theorem not_isNaturalTwist_sign : ¬ IsNaturalTwist g (twist g pointSign) := fun h => by
  have := isEmpty_total (f := g) twoPoints
  have := isEmpty_total (f := g) onePoint
  obtain ⟨bEL, bE, bL, bDL, bD, bO, hEL, hE, hL, hDL, hD, hO, hb⟩ := h.2 twoPoints onePoint
    firstPoint 1 (structureModule _) (structureModule _) (isLocallyFreeOfRank_of_isEmpty _ _)
    (isInvertible_of_isEmpty _) (isLocallyFreeOfRank_of_isEmpty _ _) (isInvertible_of_isEmpty _)
  have tO := trivCompat_of_isDetBaseChangeTo hO
  have tL := trivCompat_of_isDetBaseChange hL
  exact pointSign_not_natural (comp_eq_of_trivialised firstPoint.left
    ((trivCompat_of_isDetBaseChangeTo hEL).tensor _ (tO.tensorPower _ 1))
    (((trivCompat_of_isDetBaseChange hE).tensor _ (tL.tensorPower _ 1)).tensor _
      ((((trivCompat_of_isDetBaseChangeTo hDL).tensor _
        (trivCompat_of_isDetBaseChangeTo hD).dual).tensor _ tL.dual).tensor _ tO)) hb)

section Properties

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' : Over (Spec (.of k))}

/-- An invertible function scales the three terms of a sequence, compatibly with a natural
multiplicativity. -/
theorem multiplicativity_scale {μ} (hμ : IsNaturalMultiplicativity f μ)
    (T : ShortComplex (Limits.pullback f S.hom).Modules) (h : T.ShortExact)
    (v₁ : T.X₁.IsVectorBundle) (v₂ : T.X₂.IsVectorBundle) (v₃ : T.X₃.IsVectorBundle)
    (c c' : Γ(Total f S, ⊤)) (hc : c * c' = 1) :
    detCohomologyMap (scaleIso T.X₂ c c' hc) ≫ (μ S T h v₁ v₂ v₃).hom =
      (μ S T h v₁ v₂ v₃).hom ≫ tensorMap (detCohomologyMap (scaleIso T.X₁ c c' hc))
        (detCohomologyMap (scaleIso T.X₃ c c' hc)) := by
  let e : T ≅ T := ShortComplex.isoMk (scaleIso T.X₁ c c' hc)
    (scaleIso T.X₂ c c' hc) (scaleIso T.X₃ c c' hc) (scale_naturality T.f c)
    (scale_naturality T.g c)
  have key := hμ.1 S T T h v₁ v₂ v₃ h v₁ v₂ v₃ e
  have e₁ : ShortComplex.π₁.mapIso e = scaleIso T.X₁ c c' hc := Iso.ext rfl
  have e₂ : ShortComplex.π₂.mapIso e = scaleIso T.X₂ c c' hc := Iso.ext rfl
  have e₃ : ShortComplex.π₃.mapIso e = scaleIso T.X₃ c c' hc := Iso.ext rfl
  rw [e₁, e₂, e₃] at key
  exact key

/-- An invertible function on a bundle acts on the dual twist by its inverse, compatibly with a
natural duality. -/
theorem duality_scale {ω : X.Modules} {ν} (hν : IsNaturalDuality f ω ν)
    (E : (Total f S).Modules) (hE : E.IsVectorBundle) (c c' : Γ(Total f S, ⊤))
    (hc : c * c' = 1) :
    detCohomologyMap (scaleIso E c c' hc) ≫ (ν S E hE).hom =
      (ν S E hE).hom ≫ detCohomologyMap
        (scaleIso (tensorObj (dual E) (fromCurve f S ω)) c' c ((mul_comm c' c).trans hc)) := by
  obtain ⟨e', he', h⟩ := hν.1 S E E hE hE (scaleIso E c c' hc)
  have : e' = scaleIso (tensorObj (dual E) (fromCurve f S ω)) c' c ((mul_comm c' c).trans hc) :=
    Iso.ext (by
      rw [he']
      show tensorMap (dualMap (scale E c')) (𝟙 _) = scale _ c'
      rw [dualMap_scale, ← scale_one (fromCurve f S ω), tensorMap_scale, mul_one])
  rwa [this] at h

/-- An invertible function on the line bundle acts on the two sides of a natural twist formula
by the maps it induces on `E ⊗ L`, on `D(L)` and on the Weil pairing. -/
theorem twist_scale {τ} (hτ : IsNaturalTwist f τ) (r : ℕ) (E L : (Total f S).Modules)
    (hE : IsLocallyFreeOfRank r E) (hL : IsInvertible L) (c c' : Γ(Total f S, ⊤))
    (hc : c * c' = 1) :
    tensorMap (detCohomologyMap (scaleIso (tensorObj E L) c c' hc)) (𝟙 _) ≫
        (τ S r E L hE hL).hom =
      (τ S r E L hE hL).hom ≫
        tensorMap (tensorMap (𝟙 _) (tensorPowerMap (detCohomologyMap (scaleIso L c c' hc)) r))
          (weilPairingMap (detIso (Iso.refl E) r) (scaleIso L c c' hc)) := by
  have h := hτ.1 S r E E L L hE hL hE hL (Iso.refl E) (scaleIso L c c' hc)
  rw [show tensorMapIso (Iso.refl E) (scaleIso L c c' hc) = scaleIso (tensorObj E L) c c' hc from
      Iso.ext (by
        show tensorMap (𝟙 E) (𝟙 L) ≫ tensorMap (𝟙 E) (scale L c) = scale _ c
        rw [tensorMap_id, Category.id_comp, ← scale_one E, tensorMap_scale, one_mul]),
    detCohomologyMap_refl_eq] at h
  exact h

variable [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve f]

/-- On a smooth projective curve there are natural families of all three kinds. -/
theorem exists_natural_curve :
    (∃ μ, IsNaturalMultiplicativity f μ) ∧
      (∃ ν, IsNaturalDuality f (Scheme.canonicalBundle f) ν) ∧ ∃ τ, IsNaturalTwist f τ :=
  ⟨exists_isNaturalMultiplicativity f, exists_isNaturalDuality f,
    exists_isNaturalTwist_of_scalar (exists_isTwistScalar f).choose_spec⟩

omit [CharZero k] in
/-- On a curve two natural dualities that agree at a bundle agree at its pullbacks. -/
theorem duality_eq_pullback {ω : X.Modules} {ν ν'} (hν : IsNaturalDuality f ω ν)
    (hν' : IsNaturalDuality f ω ν') (φ : S' ⟶ S) (E : (Total f S).Modules)
    (h : E.IsVectorBundle) (ht : (tensorObj (dual E) (fromCurve f S ω)).IsVectorBundle)
    (h' : ((pullback (totalMap f φ)).obj E).IsVectorBundle) (heq : ν S E h = ν' S E h) :
    ν S' _ h' = ν' S' _ h' := by
  obtain ⟨b, b', hb, ⟨v, β, hv, hβ, hb'⟩, e⟩ := hν.2 S S' φ E h h'
  obtain ⟨d, d', hd, ⟨w, γ, hw, hγ, hd'⟩, e'⟩ := hν'.2 S S' φ E h h'
  obtain ⟨_, -, u⟩ := existsUnique_isDetBaseChange_curve h φ
  have hβγ : β = γ := (existsUnique_isDetBaseChange (exists_resolution_curve ht) φ
    (isQuasiIso_pullback_curve ht φ)).unique hβ hγ
  have : b'.hom = d'.hom := by rw [hb', hd', hβγ, Iso.ext (hv.trans hw.symm) (α := v) (β := w)]
  rw [(u b hb).trans (u d hd).symm, heq, this, ← e'] at e
  exact Iso.ext ((Iso.cancel_iso_hom_left d _ _).1 e)

end Properties

end

end AlgebraicGeometry.DetCohomology.NaturalSanity
