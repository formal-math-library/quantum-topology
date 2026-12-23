/-
Tests of carried orientations and of the signs of strips of families.
-/
import Canon.FloerApplications.ContactIndependence.OrientationTransport
import Canon.FloerAnalysis.Naturality.Deformation.Sanity
import Canon.Lemmas.FloerApplications.ContactIndependence.CrossingCarrying
import Canon.Lemmas.FloerApplications.ContactIndependence.PointStrips
import Canon.Lemmas.FloerApplications.ContactIndependence.StripSignUnique
import Canon.Lemmas.FloerApplications.ContactIndependence.TorusCrossingStrip
import Canon.Lemmas.FloerTheory.ContactIndependence.VaryingFamilySign
import Canon.Lemmas.FloerTheory.ContactIndependenceTests.TwistedBigon.Sign
import Canon.Lemmas.FloerTheory.OrientationTransport.SplitOff
import Canon.Lemmas.FloerTheory.OrientationTransport.StripSign
import Canon.Lemmas.FloerTheory.TriangleSystems.StripFamilies
import Canon.Lemmas.FloerAnalysis.CONT.ContinuationDomain
import Canon.Lemmas.FloerAnalysis.GLUB.StripDisk
import Canon.Lemmas.FloerAnalysis.Orientation.Coherent
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SectionMaps
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FrameConjugation
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Bigon
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Crossing
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DomainsGlue
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Ends
import Canon.Lemmas.HeegaardFloer.BigonModuli
import Canon.Lemmas.HeegaardFloer.PointOrientation
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic

/-!
# Tests for `Canon.FloerApplications.ContactIndependence.OrientationTransport`

* Changing a system of orientations at the generators changes the signs of the carrying, on either
  side, and the signs of strips by the product at their two ends; the signs at the generators
  matter only up to a common one.
* Values in dimension zero: the orientation is forced, so every system is carried to every other
  by every map, every strip has the sign `1` and no other, and one strip of multiplicity zero is
  counted.
* Values in positive dimension: along every continuous path of paths the identity carries a
  system to itself with the sign `1` at the generators, and to no other, up to the signs at the
  generators, at the framings that transport reaches; along a constant path to the system
  changed at the generators with those signs; along a constant family
  a strip has one sign at most, and the constant strip at a crossing of two lines has `1`.
* One strip with a sign is counted with it; a strip of a family of a diagram has one sign at
  most, so the sum over its signs is that sign.
* Link: where finitely many strips are counted, each with a sign, the signed count reduces to
  the count of the continuation map modulo two.
* A change of orientations at the generators multiplies the count by its signs at the two ends.
* Positivity: for a family that is the complex structure near marked points in every region the
  count vanishes at negative multiplicities.
* Value in dimension one: on the diagram of genus one of the three-sphere, for the family that
  stays at the complex structure, the count from the crossing to itself is `1` at multiplicity
  zero and `0` at the others.
* Only representatives in `U` are compared, and their frames are pushed by the differential: for
  `U` empty everything is carried, and under `v ↦ -v` the frame of an image is negated.
* Example with one dimension more: every system of a point is carried to every system of the
  torus by the map to a crossing; the point and the appended crossing have
  corresponding representatives whose operators split off, and the extended empty border has the
  sign `1` there in every system.
* The part split off is invertible and adds no sign: an extended border frames exactly when the
  border does, and extending keeps relative signs, so carrying does not depend on the framing.
* Families that vary with time: with an invertible linearisation a strip of a family of a diagram
  has exactly one sign, `1` or `-1`; structures away from its image do not matter; the constant
  strip at a crossing has the sign `1` for a shear that grows with time.
* Values at two different crossings: for the twisted bigon, along a family equal to the standard
  path only away from the middle times, every system gives the sign `1` or `-1`, and both occur.
* Non-examples: nothing is carried from or to a path outside the set of its system; between the
  line and the circle joined by the bigon the identity carries a system to itself only with equal
  signs at the two crossings; no strip outside the moduli space has a sign.
-/

noncomputable section

namespace FarFloer.ContactIndependence.OrientationTransportSanity

open scoped Manifold ContDiff
open Set SingularInstanton HeegaardFloer FloerAnalysis
open PointStrips (sign_point)
open HeegaardFloer.PointOrientation (nullOperator nullSign operator_eq isFraming_iff
  isFraming_empty transport_eq nullSign_mul_relSign relSign_self_null transportSign_null
  isUnit_nullSign nullSign_append)

section General

variable {d d' : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {X' : Type*} [TopologicalSpace X']
  [ChartedSpace (Fin d' → ℂ) X'] [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ X']
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X')} {Tα Tβ : Set X} {Tα' Tβ' : Set X'}
  {U : Set X} {F : X → X'} {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X'} {o : CoherentOrientation 𝒥 Tα Tβ}
  {o' : CoherentOrientation 𝒥' Tα' Tβ'} {ε : ↥(Tα ∩ Tβ) → ℤˣ}

/-- Turning the orientations at the generators of the target turns the signs of the carrying. -/
theorem carriesOrientation_change_target (h : CarriesOrientation U F L J' o o' ε)
    (η : ↥(Tα' ∩ Tβ') → ℤˣ) (hF : ∀ x : ↥(Tα ∩ Tβ), F x ∈ Tα' ∩ Tβ') :
    CarriesOrientation U F L J' o (FloerAnalysis.Orientation.changeAtGenerators o' η)
      (fun x => η ⟨F x, hF x⟩ * ε x) := by
  refine ⟨h.1, h.2.1, fun x y x' y' hx hy φ φ' e r r' f b σ h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  have key := h.2.2 x y x' y' hx hy φ φ' e r r' f b σ h1 h2 h3 h4 h5 h6 h7
  obtain rfl : x' = ⟨F x, hF x⟩ := Subtype.ext hx.symm
  obtain rfl : y' = ⟨F y, hF y⟩ := Subtype.ext hy.symm
  show ((η _ * η _ : ℤˣ) : ℤ) * o'.sign φ' J' r' (extendBorder e b) = _
  rw [key]
  push_cast
  ring

/-- Turning the orientations at the generators of the source turns the signs of the carrying. -/
theorem carriesOrientation_change_source (h : CarriesOrientation U F L J' o o' ε)
    (η : ↥(Tα ∩ Tβ) → ℤˣ) :
    CarriesOrientation U F L J' (FloerAnalysis.Orientation.changeAtGenerators o η) o'
      (fun x => η x * ε x) := by
  refine ⟨h.1, h.2.1, fun x y x' y' hx hy φ φ' e r r' f b σ h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  rw [h.2.2 x y x' y' hx hy φ φ' e r r' f b σ h1 h2 h3 h4 h5 h6 h7]
  show _ = _ * (σ * (((η x * η y : ℤˣ) : ℤ) * o.sign φ (L 0) r f))
  have hη : ∀ z : ↥(Tα ∩ Tβ), (η z : ℤ) * η z = 1 := fun z => by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  push_cast
  linear_combination (-((ε x : ℤ) * ε y * σ * o.sign φ (L 0) r f) * ((η y : ℤ) * η y)) * hη x +
    (-((ε x : ℤ) * ε y * σ * o.sign φ (L 0) r f)) * hη y

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ X'] in
/-- Only maps that stay in `U` are carried: on the empty set no representative has an image. -/
theorem not_isImageRep_empty {e : Fin d ↪ Fin d'} {r : StripRep d X} {r' : StripRep d' X'} :
    ¬ IsImageRep (∅ : Set X) F e r r' :=
  fun h => (h (0, 0) ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩).1.elim

/-- So off the set `U` nothing is compared: for `U` empty every system is carried to every other,
with any signs at the generators, as soon as the two paths belong. -/
theorem carriesOrientation_empty (hL : L 0 ∈ 𝒥) (hJ' : J' ∈ 𝒥') :
    CarriesOrientation (∅ : Set X) F L J' o o' ε :=
  ⟨hL, hJ', fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ him => absurd him not_isImageRep_empty⟩

/-- Nor is anything compared when the dimension drops: again every system is carried to every
other. -/
theorem carriesOrientation_of_lt (hd : d' < d) (hL : L 0 ∈ 𝒥) (hJ' : J' ∈ 𝒥') :
    CarriesOrientation U F L J' o o' ε :=
  ⟨hL, hJ', fun _ _ _ _ _ _ _ _ e =>
    absurd hd (not_lt.2 (by simpa using Fintype.card_le_of_embedding e))⟩

/-- A common sign at all generators does not matter. -/
theorem carriesOrientation_neg_iff :
    CarriesOrientation U F L J' o o' (fun x => -ε x) ↔ CarriesOrientation U F L J' o o' ε := by
  simp [CarriesOrientation]

/-- Two systems carried from one with the same signs agree on every carried framing. -/
theorem sign_eq_of_carriesOrientation {o'' : CoherentOrientation 𝒥' Tα' Tβ'}
    (h : CarriesOrientation U F L J' o o' ε) (h' : CarriesOrientation U F L J' o o'' ε)
    {x y : ↥(Tα ∩ Tβ)} {x' y' : ↥(Tα' ∩ Tβ')} (hx : F x = x') (hy : F y = y')
    (φ : WhitneyClass Tα Tβ (x : X) y) (φ' : WhitneyClass Tα' Tβ' (x' : X') y')
    (e : Fin d ↪ Fin d') (r : StripRep d X) (r' : StripRep d' X') (f b : StripBorder d) (σ : ℤ)
    (h1 : r.IsOver φ) (h2 : r'.IsOver φ') (h3 : IsImageRep U F e r r')
    (h4 : IsSplitOff e (r.operator (L 1)) (r'.operator J'))
    (h5 : f.IsFraming (r.operator (L 0)) (stripSections d) (stripTargets d) (stripForms d))
    (h6 : TransportSign (fun τ => r.operator (L τ)) (stripSections d) (stripTargets d)
      (stripForms d) f b σ)
    (h7 : (extendBorder e b).IsFraming (r'.operator J') (stripSections d') (stripTargets d')
      (stripForms d')) :
    o'.sign φ' J' r' (extendBorder e b) = o''.sign φ' J' r' (extendBorder e b) :=
  (h.2.2 x y x' y' hx hy φ φ' e r r' f b σ h1 h2 h3 h4 h5 h6 h7).trans
    (h'.2.2 x y x' y' hx hy φ φ' e r r' f b σ h1 h2 h3 h4 h5 h6 h7).symm

/-- Nothing is carried from a path outside the set of the system. -/
theorem not_carriesOrientation_of_notMem (h : L 0 ∉ 𝒥) :
    ¬ CarriesOrientation U F L J' o o' ε := fun hc => h hc.1

/-- Nor is anything carried to a path outside the set of the other system. -/
theorem not_carriesOrientation_of_target_notMem (h : J' ∉ 𝒥') :
    ¬ CarriesOrientation U F L J' o o' ε := fun hc => h hc.2.1

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {K : StripFamily 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}
  {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
  {u : C(Metric.closedBall (0 : ℂ) 1, X)}

/-- A strip changes its sign with the orientations at its two ends. -/
theorem hasStripSign_changeAtGenerators (η : ↥(Tα ∩ Tβ) → ℤˣ) {ε : ℤ}
    (h : HasStripSign o J K T φ u ε) :
    HasStripSign (FloerAnalysis.Orientation.changeAtGenerators o η) J K T φ u
      (((η x * η y : ℤˣ) : ℤ) * ε) := by
  obtain ⟨hJ, hu, r, f, σ, h1, h2, h3, h4, h5, h6, rfl⟩ := h
  refine ⟨hJ, hu, r, f, σ, h1, h2, h3, h4, h5, h6, ?_⟩
  show _ = σ * (((η x * η y : ℤˣ) : ℤ) * o.sign φ J r f)
  ring

/-- At the start the family is cut off before the time `-T`: it is the path of the early times. -/
theorem cutPath_early (hK : ∀ t ≤ -T, ∀ s, K s t = J s) (s t : ℝ) : cutPath K T 0 s t = J s := by
  refine hK _ ?_ s
  simp only [sweepTime]
  have h0 := Real.smoothTransition.nonneg (t - (2 * 0 - 1) * (|T| + 2))
  have h1 := Real.smoothTransition.le_one (t - (2 * 0 - 1) * (|T| + 2))
  have hT := le_abs_self T
  rcases le_total ((2 * 0 - 1) * (|T| + 2) + 1) t with h | h
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    linarith
  · rcases le_total t ((2 * 0 - 1) * (|T| + 2)) with h' | h'
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
      linarith
    · nlinarith

/-- At the end it is cut off after `T`, so it is the family itself. -/
theorem cutPath_late (hK' : ∀ t, T ≤ t → ∀ s, K s t = K s T) : cutPath K T 1 = K := by
  refine funext fun s => funext fun t => ?_
  have hc : T ≤ (2 * (1 : ℝ) - 1) * (|T| + 2) := by linarith [le_abs_self T]
  rcases le_total t ((2 * (1 : ℝ) - 1) * (|T| + 2)) with ht | ht
  · show K s _ = K s t
    rw [Real.smoothTransition.zero_of_nonpos (by simp only [sweepTime]; linarith)]
    simp
  · show K s _ = K s t
    rw [hK' t (hc.trans ht), hK' _ (by
      simp only [sweepTime]
      have := Real.smoothTransition.le_one (t - (2 * 1 - 1) * (|T| + 2))
      nlinarith)]

/-- If the family is the path `J` at the early times and constant at the late ones, a sign of a
strip is `1` or `-1`. -/
theorem hasStripSign_eq_one_or (hK : ∀ t ≤ -T, ∀ s, K s t = J s)
    (hK' : ∀ t, T ≤ t → ∀ s, K s t = K s T) {ε : ℤ}
    (h : HasStripSign o J K T φ u ε) : ε = 1 ∨ ε = -1 := by
  obtain ⟨hJ, -, r, f, σ, hr, -, -, he, hf, hσ, rfl⟩ := h
  have h0 : familyOperator r (cutPath K T 0) = r.operator J := by
    refine funext fun ξ => funext fun p => ?_
    simp only [familyOperator, show (fun s => cutPath K T 0 s p.2) = J from
      funext fun s => cutPath_early hK s p.2]
  have h1 : cutPath K T 1 = K := cutPath_late hK'
  obtain ⟨⟨E, hE, -⟩, F, hF⟩ := hσ.1 0 ⟨le_rfl, zero_le_one⟩
  rw [← hE, ← hF] at hσ hf he
  have hu : IsUnit σ := hσ.isUnit (fun t ht => (hσ.1 t ht).isLinearMap) (h0.symm ▸ hf)
    (h1.symm ▸ he)
  rw [hE, hF] at hf
  rcases Int.isUnit_iff.1 hu with rfl | rfl <;>
    rcases o.sign_eq_one_or φ J r f hJ hr hf with h | h <;> simp [h]

/-- A strip outside the moduli space of the family has no sign. -/
theorem not_hasStripSign_of_notMem
    (hu : u ∉ continuationModuli 𝓘(ℝ, Fin d → ℂ) K Tα Tβ (x : X) y φ) (ε : ℤ) :
    ¬ HasStripSign o J K T φ u ε := fun h => hu h.2.1

end General

section Cut

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- Values: the sweep starts at `-(|T| + 2)`, is at zero half way and ends at `|T| + 2`. -/
theorem sweepTime_values (T : ℝ) :
    sweepTime T 0 = -(|T| + 2) ∧ sweepTime T (1 / 2) = 0 ∧ sweepTime T 1 = |T| + 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [sweepTime] <;> ring

/-- Values: at the start the structures from the time `-(|T| + 2) + 1` on are those of
`-(|T| + 2)`; half way the times up to zero keep their structures and those from one on have those
of zero. -/
theorem cutPath_values (K : StripFamily 𝓘(ℝ, Fin d → ℂ) X) (T s t : ℝ) :
    (-(|T| + 2) + 1 ≤ t → cutPath K T 0 s t = K s (-(|T| + 2))) ∧
      (t ≤ 0 → cutPath K T (1 / 2) s t = K s t) ∧
      (1 ≤ t → cutPath K T (1 / 2) s t = K s 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> refine congrArg (K s) ?_ <;>
    simp only [sweepTime]
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  · rw [Real.smoothTransition.zero_of_nonpos (by norm_num; exact h)]
    ring
  · rw [Real.smoothTransition.one_of_one_le (by norm_num; exact h)]
    ring

end Cut

section Point

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 0 → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin 0 → ℂ) ∞ X] [Subsingleton X]
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) X)} {Tα Tβ : Set X}

variable {J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) X}
  {J' : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) X} {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) X)}
  {Tα' Tβ' : Set X}

/-- Example: in dimension zero every system is carried to every other, with any signs. -/
theorem carriesOrientation_point (o : CoherentOrientation 𝒥 Tα Tβ)
    (o' : CoherentOrientation 𝒥' Tα' Tβ') (U : Set X) (F : X → X) (hJ : J ∈ 𝒥) (hJ' : J' ∈ 𝒥')
    (ε : ↥(Tα ∩ Tβ) → ℤˣ) : CarriesOrientation U F (fun _ => J) J' o o' ε := by
  refine ⟨hJ, hJ', fun x y x' y' _ _ φ φ' e r r' f b σ _ _ _ _ hf hσ hb => ?_⟩
  obtain rfl : x = y := Subtype.ext (Subsingleton.elim _ _)
  rw [operator_eq] at hf hb
  simp only [operator_eq] at hσ
  rw [sign_point o φ hJ r hf, sign_point o' φ' hJ' r' hb,
    TransportSign.eq_sign hσ (transportSign_null hf)]
  obtain ⟨m, n, ψ, Q, A⟩ := b
  have hext : extendBorder e (⟨m, n, ψ, Q, A⟩ : StripBorder 0) = ⟨m, n, ψ, Q, A⟩ := by
    have h1 : (fun j => extendCoord e ∘ ψ j) = ψ := funext fun _ => Subsingleton.elim _ _
    have h2 : (fun ξ : ℝ × ℝ → Fin 0 → ℂ => Q (restrictCoord e ∘ ξ)) = Q :=
      funext fun ξ => congrArg Q (Subsingleton.elim _ _)
    show (⟨m, n, fun j => extendCoord e ∘ ψ j, fun ξ => Q (restrictCoord e ∘ ξ), A⟩ :
      StripBorder 0) = ⟨m, n, ψ, Q, A⟩
    rw [h1, h2]
  rw [hext] at hb ⊢
  rw [nullSign_mul_relSign hf hb, Int.units_mul_self, Units.val_one, one_mul, mul_comm]

variable {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}

/-- Value: in dimension zero the sign of every strip of every family is `1`, and no other. -/
theorem hasStripSign_point_iff (o : CoherentOrientation 𝒥 Tα Tβ) (hJ : J ∈ 𝒥)
    (K : StripFamily 𝓘(ℝ, Fin 0 → ℂ) X) (T : ℝ) (u : C(Metric.closedBall (0 : ℂ) 1, X))
    (hu : u ∈ continuationModuli 𝓘(ℝ, Fin 0 → ℂ) K Tα Tβ (x : X) y φ) (ε : ℤ) :
    HasStripSign o J K T φ u ε ↔ ε = 1 :=
  PointStrips.hasStripSign_point_iff o hJ K T u hu ε

end Point

section Positive

open FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- Representatives with one map lie over one class. -/
theorem class_eq_of_map_eq {x y : X} {φ φ' : WhitneyClass Tα Tβ x y} {r r' : StripRep d X}
    (hr : r.IsOver φ) (hr' : r'.IsOver φ') (h : ∀ p ∈ strip, r'.map p = r.map p) : φ' = φ := by
  obtain ⟨⟨u, hu, rfl, hru⟩, -⟩ := hr
  obtain ⟨⟨v, hv, rfl, hrv⟩, -⟩ := hr'
  obtain rfl : v = u := GLUB.eq_of_stripForm_eq hv hu fun p hp => by
    rw [← FloerAnalysis.Orientation.diskExtension_stripPoint_eq,
      ← FloerAnalysis.Orientation.diskExtension_stripPoint_eq, ← hrv p hp, ← hru p hp, h p hp]
  rfl

/-- Example in every dimension: the identity carries a system to itself along any continuous path
of paths of its set, read from the first path to the last, with the sign `1` at every generator, in
whatever order the coordinates are numbered. -/
theorem carriesOrientation_moving (o : CoherentOrientation 𝒥 Tα Tβ)
    {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hL : ∀ τ ∈ Icc (0 : ℝ) 1, L τ ∈ 𝒥)
    (hc : ContinuousOn L (Icc 0 1))
    (hac : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (L 1)) :
    CarriesOrientation univ id L (L 1) o o 1 := by
  have hJ : L 1 ∈ 𝒥 := hL 1 (right_mem_Icc.2 zero_le_one)
  refine ⟨hL 0 (left_mem_Icc.2 zero_le_one), hJ,
    fun x y x' y' hx hy φ φ' e r r' f b σ hr hr' him hsp hf hσ hb => ?_⟩
  obtain rfl : x = x' := Subtype.ext hx
  obtain rfl : y = y' := Subtype.ext hy
  have hm : ∀ p ∈ strip, r'.map p = r.map p := fun p hp => (him p hp).2.1
  obtain rfl := class_eq_of_map_eq hr hr' hm
  have he : Function.Surjective e := Finite.injective_iff_surjective.1 e.injective
  have hres : ∀ w : Fin d → ℂ, extendCoord e (restrictCoord e w) = w := fun w => funext fun j => by
    obtain ⟨i, rfl⟩ := he j
    exact e.injective.extend_apply _ _ _
  have hex : ∀ v : Fin d → ℂ, restrictCoord e (extendCoord e v) = v := fun v => funext fun i =>
    e.injective.extend_apply _ _ _
  set G := frameChange r r' 0
  set H := frameChange r' r 0
  have hfr : ∀ p ∈ strip, ∀ v, r'.frame p (extendCoord e v) = r.frame p v := fun p hp v => by
    rw [(him p hp).2.2 v, mfderiv_id]
    rfl
  have hG : ∀ p ∈ strip, ∀ v, G p v = extendCoord e v := fun p hp v => by
    show r'.coframe p (r.frame (p.1, p.2 - 0) v) = _
    rw [sub_zero, Prod.mk.eta, ← hfr p hp v]
    exact DFunLike.congr_fun (hr'.2.1 p hp).2 _
  have hH : ∀ p ∈ strip, ∀ w, H p w = restrictCoord e w := fun p hp w => by
    show r.coframe p (r'.frame (p.1, p.2 - 0) w) = _
    rw [sub_zero, Prod.mk.eta, ← hres w, hfr p hp, hres w]
    exact DFunLike.congr_fun (hr.2.1 p hp).2 _
  have hm' : ∀ p ∈ strip, r.map p = r'.map p := fun p hp => (hm p hp).symm
  have hGb : HasBoundedDeriv G strip := hasBoundedDeriv_frameChange (c := 0)
    (isSmoothlyOver_of_isOver hr) (isSmoothlyOver_of_isOver hr') fun p hp => by
      simpa using hm p hp
  have hHb : HasBoundedDeriv H strip := hasBoundedDeriv_frameChange (c := 0)
    (isSmoothlyOver_of_isOver hr') (isSmoothlyOver_of_isOver hr) fun p hp => by
      simpa using hm' p hp
  have h0 : extendCoord e (0 : Fin d → ℂ) = 0 := by
    have := hex (0 : Fin d → ℂ)
    exact (congrArg (extendCoord e) (show (0 : Fin d → ℂ) = restrictCoord e 0 from rfl)).trans
      (hres 0)
  have hGξ : ∀ ξ : ℝ × ℝ → Fin d → ℂ, (∀ p ∉ strip, ξ p = 0) →
      fieldMul G ξ = extendCoord e ∘ ξ := fun ξ hξ => funext fun p => by
    show G p (ξ p) = extendCoord e (ξ p)
    by_cases hp : p ∈ strip
    · rw [hG p hp]
    · rw [hξ p hp, map_zero, h0]
  have hrefr : ∀ r₁ r₂ : StripRep d X, ∀ ξ, r₁.reframe r₂ 0 ξ = fieldMul (frameChange r₁ r₂ 0) ξ :=
    fun r₁ r₂ ξ => funext fun p => by
      simp [StripRep.reframe, fieldMul, frameChange, sub_zero]
  have hop : ∀ ξ ∈ stripSections d,
      r'.operator (L 1) (fieldMul G ξ) = fieldMul G (r.operator (L 1) ξ) :=
    fun ξ hξ => by
      rw [hGξ ξ hξ.1.1, hGξ (r.operator (L 1) ξ) fun p hp => by simp [StripRep.operator, hp]]
      exact hsp.1 ξ hξ
  have hreal : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → ∀ v, v ∈ realVectors d →
      G p v ∈ realVectors d ∧ H p v ∈ realVectors d := fun p hp he v hv =>
    ⟨frameChange_mem_realVectors hr' hr hm hp he hv,
      frameChange_mem_realVectors hr hr' hm' hp he hv⟩
  -- the framing of the changed operator gives one of the first
  let C := fieldChange hGb hHb (fun p hp v => ⟨frameChange_frameChange hr' hr hp v,
    frameChange_frameChange hr hr' hp v⟩) hreal
  obtain ⟨hA₀, hB₀⟩ := hasUniformDerivBounds_coefficients hr' hac
  have hint : C.Intertwines (r'.operator (L 1)) (r.operator (L 1)) :=
    ⟨isLinearMap_operator r' (L 1), fun u hu => by
      rw [operator_eq_fieldOperator]
      exact fieldOperator_mem_targets hA₀ hB₀ ⟨u, hu⟩,
    fun u hu => by
      show _ = fieldMul H (r'.operator (L 1) (fieldMul G u))
      rw [hop u hu]
      funext p
      by_cases hp : p ∈ strip
      · exact (frameChange_frameChange hr' hr hp _).symm
      · show r.operator (L 1) u p = H p (G p (r.operator (L 1) u p))
        simp [StripRep.operator, hp]⟩
  obtain ⟨m, n, ψ, Q, M⟩ := b
  have hψ : ∀ j, ∀ p ∉ strip, ψ j p = 0 := fun j p hp => by
    have h1 := (hb.1 j).1 p hp
    rw [← hex (ψ j p), show extendCoord e (ψ j p) = 0 from h1]
    rfl
  have hQ : ∀ i, ∃ (p : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ), p ∈ strip ∧
      ∀ u, Q u i = ℓ (extendCoord e (u p)) := fun i => by
    obtain ⟨p, ℓ, hp, h⟩ := hb.2.1 i
    refine ⟨p, ℓ, hp, fun u => ?_⟩
    have h1 := congrFun h (extendCoord e ∘ u)
    show Q u i = ℓ ((extendCoord e ∘ u) p)
    rw [← h1]
    show Q u i = Q (restrictCoord e ∘ (extendCoord e ∘ u)) i
    rw [show restrictCoord e ∘ (extendCoord e ∘ u) = u from funext fun q => hex _]
  have hback : (extendBorder e ⟨m, n, ψ, Q, M⟩).transport C.out C.back =
      (⟨m, n, ψ, Q, M⟩ : StripBorder d) := by
    have h1 : (fun j => fieldMul H (extendCoord e ∘ ψ j)) = ψ := by
      funext j p
      show H p (extendCoord e (ψ j p)) = ψ j p
      by_cases hp : p ∈ strip
      · rw [hH p hp, hex]
      · rw [hψ j p hp, h0, map_zero]
    have h2 : (fun u => Q (restrictCoord e ∘ fieldMul G u)) = Q := by
      funext u i
      obtain ⟨p, ℓ, hp, h⟩ := hQ i
      rw [h, h]
      show ℓ (extendCoord e (restrictCoord e (G p (u p)))) = _
      rw [hG p hp, hex]
    show (⟨m, n, fun j => fieldMul H (extendCoord e ∘ ψ j),
      fun u => Q (restrictCoord e ∘ fieldMul G u), M⟩ : StripBorder d) = _
    rw [h1, h2]
  have hb₀ : Border.IsFraming (⟨m, n, ψ, Q, M⟩ : StripBorder d) (r.operator (L 1)) (stripSections d)
      (stripTargets d) (stripForms d) := hback ▸ C.isFraming hint hb
  have hout : Border.transport (r.reframe r' 0) (r'.reframe r (-0))
      (⟨m, n, ψ, Q, M⟩ : StripBorder d) =
      extendBorder e ⟨m, n, ψ, Q, M⟩ := by
    have h1 : (fun j => r.reframe r' 0 (ψ j)) = fun j => extendCoord e ∘ ψ j :=
      funext fun j => (hrefr r r' _).trans (hGξ _ (hψ j))
    have h2 : (fun u => Q (r'.reframe r (-0) u)) = fun u => Q (restrictCoord e ∘ u) := by
      funext u i
      obtain ⟨p, ℓ, hp, h⟩ := hQ i
      rw [h, h, neg_zero, hrefr]
      show ℓ (extendCoord e (H p (u p))) = _
      rw [hH p hp]
      rfl
    show (⟨m, n, fun j => r.reframe r' 0 (ψ j), fun u => Q (r'.reframe r (-0) u), M⟩ :
      StripBorder d) = _
    rw [h1, h2]
    rfl
  have hs := o.sign_reframe φ' (L 1) r (r', 0) _ hJ hr hr' (fun p hp => by simpa using hm p hp)
    (fun ξ hξ p _ => by
      show r'.operator (L 1) (r.reframe r' 0 ξ) p = r.reframe r' 0 (r.operator (L 1) ξ) p
      rw [hrefr, hrefr, hop ξ hξ]) hb₀
  rw [hout] at hs
  rw [hs, o.sign_transport φ' L (fun _ => r) f ⟨m, n, ψ, Q, M⟩ σ
    (fun τ hτ => ⟨hL τ hτ, hr⟩) hc (isContinuousFamily_const hr) hf hb₀ hσ]
  simp

/-- The differential pushes frames forward: under `v ↦ -v` the image of a representative has the
negated map and the negated frame. -/
theorem isImageRep_neg {d : ℕ} (r : StripRep d (Fin d → ℂ)) :
    IsImageRep univ (fun v => -v) (Function.Embedding.refl (Fin d)) r
      ((fun p => -r.map p, fun p => -r.frame p, fun p => -r.coframe p, r.potential) :
        StripRep d (Fin d → ℂ)) := by
  refine fun p _ => ⟨mem_univ _, rfl, fun v => ?_⟩
  rw [show extendCoord (Function.Embedding.refl (Fin d)) v = v from
    funext fun i => (Function.Embedding.refl (Fin d)).injective.extend_apply v 0 i, mfderiv_eq_fderiv]
  show -(r.frame p v) = fderiv ℝ (fun w : Fin d → ℂ => -w) (r.map p) (r.frame p v)
  rw [fderiv_fun_neg, fderiv_fun_id]
  rfl

/-- In particular it carries a system to itself along a constant path. -/
theorem carriesOrientation_refl (o : CoherentOrientation 𝒥 Tα Tβ) (hJ : J ∈ 𝒥)
    (hac : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) :
    CarriesOrientation univ id (fun _ => J) J o o 1 :=
  carriesOrientation_moving o (fun _ _ => hJ) continuousOn_const hac

/-- With the signs `η` at the generators the identity carries a system to the one changed by
`η`, in every dimension. -/
theorem carriesOrientation_refl_change (o : CoherentOrientation 𝒥 Tα Tβ) (hJ : J ∈ 𝒥)
    (hac : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (η : ↥(Tα ∩ Tβ) → ℤˣ) :
    CarriesOrientation univ id (fun _ => J) J o
      (FloerAnalysis.Orientation.changeAtGenerators o η) η := by
  have h := carriesOrientation_refl o hJ hac
  refine ⟨h.1, h.2.1, fun x y x' y' hx hy φ φ' e r r' f b σ h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  obtain rfl : x = x' := Subtype.ext hx
  obtain rfl : y = y' := Subtype.ext hy
  show ((η x * η y : ℤˣ) : ℤ) * o.sign φ' J r' (extendBorder e b) = _
  rw [h.2.2 x y x y rfl rfl φ φ' e r r' f b σ h1 h2 h3 h4 h5 h6 h7]
  simp

/-- Where the identity carries one system to another for one path, the second gives to every
framing over a class the sign of the first times the signs at the two ends: the systems are
equivalent. -/
theorem sign_eq_of_carriesOrientation_id {o o' : CoherentOrientation 𝒥 Tα Tβ}
    {ε : ↥(Tα ∩ Tβ) → ℤˣ} (h : CarriesOrientation univ id (fun _ => J) J o o' ε)
    {x y : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (x : X) y) {r : StripRep d X} (hr : r.IsOver φ)
    {b : StripBorder d}
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    o'.sign φ J r b = (ε x * ε y : ℤˣ) * o.sign φ J r b := by
  let e := Function.Embedding.refl (Fin d)
  have hid : ∀ v : Fin d → ℂ, extendCoord e v = v := fun v => funext fun i =>
    e.injective.extend_apply v 0 i
  have hext : extendBorder e b = b := by
    obtain ⟨m, n, ψ, Q, M⟩ := b
    show (⟨m, n, fun j => extendCoord e ∘ ψ j, fun ξ => Q (restrictCoord e ∘ ξ), M⟩ :
      StripBorder d) = _
    rw [show (fun j => extendCoord e ∘ ψ j) = ψ from funext fun j => funext fun p => hid _]
    rfl
  have hlin : IsLinearMap ℝ fun v : sectionSubmodule d => r.operator J v :=
    isLinearMap_operator r J
  have hσ : TransportSign (fun _ : ℝ => r.operator J) (stripSections d) (stripTargets d)
      (stripForms d) b b 1 := by
    refine ⟨fun _ _ => IsLinearOn.of_isLinearMap (T0 := targetSubmodule d) hlin, 0, ![0, 1],
      fun _ => b, rfl, rfl, Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simp,
      fun _ _ _ => hb, fun _ _ _ _ => ⟨continuousOn_const, fun q _ => continuousOn_const⟩, ?_⟩
    have h1 : relSign (r.operator J) (stripSections d) (stripTargets d) (stripForms d) b b = 1 :=
      relSign_self hb (sectionSubmodule d).zero_mem (targetSubmodule d).zero_mem hlin.map_zero
    show _ * _ * _ = (1 : ℤ)
    erw [h1]
    simp
  have key := h.2.2 x y x y rfl rfl φ φ e r r b b 1 hr hr
    (fun p _ => ⟨mem_univ _, rfl, fun v => by rw [hid, mfderiv_id]; rfl⟩)
    ⟨fun ξ _ => by
      rw [show (extendCoord e ∘ ξ) = ξ from funext fun p => hid _,
        show (extendCoord e ∘ r.operator J ξ) = r.operator J ξ from funext fun p => hid _],
      fun ξ _ => rfl, fun ξ _ hz c => by
        have h0 : r.operator J 0 = 0 := hlin.map_zero
        obtain rfl : ξ = 0 := hz
        show r.operator J 0 = stripShift c (r.operator J 0)
        rw [h0]; rfl⟩ hb hσ (hext.symm ▸ hb)
  rwa [hext, one_mul] at key

/-- Uniqueness along a moving path: a system carried by the identity along a path of structures of
the first system agrees with the first at the last structure, up to the signs at the generators,
at every framing reached by transport along the path. -/
theorem sign_eq_of_carriesOrientation_path {o o' : CoherentOrientation 𝒥 Tα Tβ}
    {ε : ↥(Tα ∩ Tβ) → ℤˣ} {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (h : CarriesOrientation univ id L (L 1) o o' ε) (hL : ∀ τ ∈ Icc (0 : ℝ) 1, L τ ∈ 𝒥)
    (hc : ContinuousOn L (Icc 0 1)) {x y : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (x : X) y)
    {r : StripRep d X} (hr : r.IsOver φ) {f b : StripBorder d} {σ : ℤ}
    (hf : f.IsFraming (r.operator (L 0)) (stripSections d) (stripTargets d) (stripForms d))
    (hσ : TransportSign (fun τ => r.operator (L τ)) (stripSections d) (stripTargets d)
      (stripForms d) f b σ)
    (hb : b.IsFraming (r.operator (L 1)) (stripSections d) (stripTargets d) (stripForms d)) :
    o'.sign φ (L 1) r b = (ε x * ε y : ℤˣ) * o.sign φ (L 1) r b := by
  let e := Function.Embedding.refl (Fin d)
  have hid : ∀ v : Fin d → ℂ, extendCoord e v = v := fun v => funext fun i =>
    e.injective.extend_apply v 0 i
  have hext : extendBorder e b = b := by
    obtain ⟨m, n, ψ, Q, M⟩ := b
    show (⟨m, n, fun j => extendCoord e ∘ ψ j, fun ξ => Q (restrictCoord e ∘ ξ), M⟩ :
      StripBorder d) = _
    rw [show (fun j => extendCoord e ∘ ψ j) = ψ from funext fun j => funext fun p => hid _]
    rfl
  have key := h.2.2 x y x y rfl rfl φ φ e r r f b σ hr hr
    (fun p _ => ⟨mem_univ _, rfl, fun v => by rw [hid, mfderiv_id]; rfl⟩)
    ⟨fun ξ _ => by
      rw [show (extendCoord e ∘ ξ) = ξ from funext fun p => hid _,
        show (extendCoord e ∘ r.operator (L 1) ξ) = r.operator (L 1) ξ from funext fun p => hid _],
      fun ξ _ => rfl, fun ξ _ hz c => by
        have h0 : r.operator (L 1) 0 = 0 := (isLinearMap_operator r (L 1)).map_zero
        obtain rfl : ξ = 0 := hz
        show r.operator (L 1) 0 = stripShift c (r.operator (L 1) 0)
        rw [h0]; rfl⟩ hf hσ (hext.symm ▸ hb)
  rw [hext] at key
  rw [key, o.sign_transport φ L (fun _ => r) f b σ (fun τ hτ => ⟨hL τ hτ, hr⟩) hc
    (isContinuousFamily_const hr) hf hb hσ]

/-- Where the identity carries a system to itself, the signs agree at the two ends of every class
with a framed representative. -/
theorem signs_eq_of_carriesOrientation_refl {o : CoherentOrientation 𝒥 Tα Tβ}
    {ε : ↥(Tα ∩ Tβ) → ℤˣ} (h : CarriesOrientation univ id (fun _ => J) J o o ε)
    {x y : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (x : X) y) {r : StripRep d X} (hr : r.IsOver φ)
    {b : StripBorder d}
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    ε x = ε y := by
  have key := sign_eq_of_carriesOrientation_id h φ hr hb
  rcases Int.units_eq_one_or (ε x * ε y) with h1 | h1
  · exact (mul_eq_one_iff_eq_inv.1 h1).trans (Int.units_inv_eq_self _)
  · rw [h1] at key
    rcases o.sign_eq_one_or φ J r b h.1 hr hb with h2 | h2 <;> rw [h2] at key <;> simp at key

variable {T : ℝ} {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
  {u : C(Metric.closedBall (0 : ℂ) 1, X)}

/-- For a constant family the sign is that of the empty framing of the linearised operator. -/
theorem hasStripSign_const (o : CoherentOrientation 𝒥 Tα Tβ) {ε : ℤ}
    (h : HasStripSign o J (fun s _ => J s) T φ u ε) :
    J ∈ 𝒥 ∧ ∃ r : StripRep d X, r.IsOver φ ∧
      (∀ p ∈ strip, r.map p = diskExtension u (stripPoint p)) ∧ r.IsLinearization J ∧
      (emptyBorder d).IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) ∧
      ε = o.sign φ J r (emptyBorder d) := by
  obtain ⟨hJ, -, r, f, σ, hr, hmap, hl, he, hf, hσ, rfl⟩ := h
  exact ⟨hJ, r, hr, hmap, hl, he,
    (o.sign_transport φ (fun _ => J) (fun _ => r) f (emptyBorder d) σ (fun _ _ => ⟨hJ, hr⟩)
      continuousOn_const (isContinuousFamily_const hr) hf he hσ).symm⟩

/-- Along a constant family a strip has one sign at most, whatever the frame and the framing. -/
theorem hasStripSign_const_unique (o : CoherentOrientation 𝒥 Tα Tβ)
    (hac : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {ε ε' : ℤ}
    (h : HasStripSign o J (fun s _ => J s) T φ u ε)
    (h' : HasStripSign o J (fun s _ => J s) T φ u ε') : ε = ε' := by
  obtain ⟨hJ, r, hr, hmap, hl, he, rfl⟩ := hasStripSign_const o h
  obtain ⟨-, r', hr', hmap', hl', -, rfl⟩ := hasStripSign_const o h'
  have hm : ∀ p ∈ strip, r'.map p = r.map (p.1, p.2 - 0) := fun p hp => by
    rw [hmap' p hp, sub_zero, Prod.mk.eta, hmap p hp]
  have hs := o.sign_reframe φ J r (r', 0) (emptyBorder d) hJ hr hr' hm
    (fun ξ hξ => Orientation.operator_reframe (isSmoothlyOver_of_isOver hr)
      (isSmoothlyOver_of_isOver hr') hm hac hl hl' hξ) he
  rw [show (emptyBorder d).transport (r.reframe r' 0) (r'.reframe r (-0)) = emptyBorder d from
    (eq_noBorder rfl rfl).trans (eq_noBorder rfl rfl).symm] at hs
  exact hs.symm

/-- Value: a constant strip of a constant family whose operator is invertible has the sign `1`,
and no other, in every dimension. -/
theorem hasStripSign_static_iff (o : CoherentOrientation 𝒥 Tα Tβ) {x : ↥(Tα ∩ Tβ)}
    {φ : WhitneyClass Tα Tβ (x : X) x} (hJ : J ∈ 𝒥)
    (hac : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hu : u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) (fun s _ => J s) Tα Tβ (x : X) x φ)
    {r : StripRep d X} (hr : r.IsOver φ)
    (hmap : ∀ p ∈ strip, r.map p = diskExtension u (stripPoint p)) (hl : r.IsLinearization J)
    (hst : ∀ p : ℝ × ℝ, ∀ t : ℝ, r.map p = r.map (p.1, t) ∧ r.frame p = r.frame (p.1, t) ∧
      r.coframe p = r.coframe (p.1, t) ∧ r.potential p = r.potential (p.1, t))
    (he : (emptyBorder d).IsFraming (r.operator J) (stripSections d) (stripTargets d)
      (stripForms d)) (ε : ℤ) :
    HasStripSign o J (fun s _ => J s) T φ u ε ↔ ε = 1 := by
  have hone : o.sign φ J r (emptyBorder d) = 1 := by
    exact sign_noBorder o hJ hr hst he
  have key : HasStripSign o J (fun s _ => J s) T φ u 1 := by
    refine ⟨hJ, hu, r, emptyBorder d, 1, hr, hmap, hl, he, he, ?_, by rw [hone, mul_one]⟩
    have hlin : IsLinearMap ℝ fun v : sectionSubmodule d => r.operator J v :=
      isLinearMap_operator r J
    show TransportSign (fun _ : ℝ => r.operator J) _ _ _ _ _ 1
    refine ⟨fun _ _ => IsLinearOn.of_isLinearMap (T0 := targetSubmodule d) hlin, 0, ![0, 1],
      fun _ => emptyBorder d, rfl, rfl, Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i; simp,
      fun _ _ _ => he, fun _ _ _ _ => ⟨continuousOn_const, fun q _ => continuousOn_const⟩, ?_⟩
    have h1 : relSign (r.operator J) (stripSections d) (stripTargets d) (stripForms d)
        (emptyBorder d) (emptyBorder d) = 1 :=
      relSign_self he (sectionSubmodule d).zero_mem (targetSubmodule d).zero_mem hlin.map_zero
    show _ * _ * _ = (1 : ℤ)
    erw [h1]
    simp
  exact ⟨fun h => hasStripSign_const_unique o hac h key, fun h => h ▸ key⟩

end Positive

section Crossing

open HeegaardFloer.PlaneModel
open FloerAnalysis.Orientation (realAxis imaginaryAxis crossingClass crossingRep
  isSmoothlyOver_crossingRep isLinearization_crossingRep isFraming_crossingRep crossingRep_static)

/-- Value in dimension one: where two lines cross, the constant strip of the standard structure
has the sign `1` and no other in every system. -/
theorem hasStripSign_crossing_iff
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))}
    (o : CoherentOrientation 𝒥 realAxis imaginaryAxis)
    (hJ : (standardStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)) ∈ 𝒥) (T : ℝ)
    (ε : ℤ) :
    HasStripSign (x := ⟨0, Complex.zero_im, Complex.zero_re⟩)
      (y := ⟨0, Complex.zero_im, Complex.zero_re⟩) o standardStructure
      (fun s _ => standardStructure s) T crossingClass (ContinuousMap.const _ 0) ε ↔ ε = 1 := by
  have hac := isAlmostComplexPath_standardStructure
  refine hasStripSign_static_iff o hJ hac ⟨⟨fun s hs t p v => hac.1 s hs p v, ?_⟩,
    FloerAnalysis.Orientation.isWhitneyDisk_crossing, rfl, ?_, ?_⟩
    isSmoothlyOver_crossingRep.1 (fun p _ => ?_) isLinearization_crossingRep crossingRep_static
    isFraming_crossingRep ε
  · exact hac.2.comp (f := fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) =>
      (a.1.1, a.2))
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd).contMDiffOn
      fun a ha => ⟨ha.1.1, mem_univ _⟩
  · exact (contMDiffOn_const (c := (0 : Fin 1 → ℂ))).congr fun z hz => by
      unfold diskExtension; split <;> simp
  · intro z hz
    have hd : diskExtension (ContinuousMap.const (Metric.closedBall (0 : ℂ) 1) (0 : Fin 1 → ℂ)) =
        fun _ => 0 := funext fun w => by unfold diskExtension; split <;> simp
    rw [hd]
    simp only [mfderiv_const]
    exact (map_zero _).symm
  · simp [crossingRep, diskExtension]

end Crossing

section Bigon

open HeegaardFloer.PlaneModel
open FloerAnalysis.Orientation (bigonStart bigonEnd existsUnique_sign_bigon)

/-- Value and non-example in dimension one: between the line and the circle, whose two crossings
are joined by the bigon, the identity carries a system to itself with signs `ε` exactly when `ε`
is the same at the two crossings. -/
theorem carriesOrientation_bigon_iff
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))}
    (o : CoherentOrientation 𝒥 realAxisTorus puncturedCircleTorus)
    (hJ : (standardStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)) ∈ 𝒥)
    (ε : ↥(realAxisTorus ∩ puncturedCircleTorus) → ℤˣ) :
    CarriesOrientation univ id (fun _ => standardStructure) standardStructure o o ε ↔
      ε bigonStart = ε bigonEnd := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨σ, ⟨-, -, u, -, r, b, hr, -, -, -, -, hb, -⟩, -⟩ := existsUnique_sign_bigon o hJ
    exact signs_eq_of_carriesOrientation_refl h _ hr.1 hb
  · have hall : ∀ z, z = bigonStart ∨ z = bigonEnd := fun z => by
      have := (Set.ext_iff.1 realAxisTorus_inter_puncturedCircleTorus z.1).1 z.2
      exact Or.imp (fun e => Subtype.ext e) (fun e => Subtype.ext e) this
    have hc : ∀ x y, ε x * ε y = 1 := fun x y => by
      rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl <;>
        simp [h, Int.units_mul_self]
    have h1 := carriesOrientation_refl o hJ isAlmostComplexPath_standardStructure
    refine ⟨h1.1, h1.2.1, fun x y x' y' hx hy φ φ' e r r' f b σ a1 a2 a3 a4 a5 a6 a7 => ?_⟩
    rw [h1.2.2 x y x' y' hx hy φ φ' e r r' f b σ a1 a2 a3 a4 a5 a6 a7, hc]
    simp

end Bigon

section Count

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- Strips without signs add nothing: with the incoming path outside the set of the system the
count is zero. -/
theorem signedStripCount_eq_zero_of_notMem {d : ℕ} (a b : Fin d → Set S) (z : S)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (o : CoherentOrientation 𝒥 (torus a) (torus b))
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} (hJ : J ∉ 𝒥)
    (K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (T : ℝ)
    (x y : ↥(torus a ∩ torus b)) (n : ℤ) : signedStripCount z o J K T x y n = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  split_ifs
  · refine finsum_mem_eq_zero_of_forall_eq_zero fun u _ => ?_
    exact finsum_mem_eq_zero_of_forall_eq_zero fun ε hε => absurd hε.1 hJ
  · rfl

/-- Positivity: where the structures of the family are the complex structure on an open set that
holds the divisors of marked points in every region, no strip has negative multiplicity, so the
count is zero at negative `n`. -/
theorem signedStripCount_eq_zero_of_neg {d : ℕ} (a b : Fin d → Set S) {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k)) (hB : MeetsEveryRegion a b B)
    (hV : IsOpen V) (hBV : SymmetricProductSpace.mk '' {p : Fin d → S | ∃ k, p k ∈ B} ⊆ V)
    {z : S} (hz : z ∈ offCurves a b)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (o : CoherentOrientation 𝒥 (torus a) (torus b))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    {K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ∀ x ∈ V, ∀ v : Fin d → ℂ, K s t x v = Complex.I • v)
    (T : ℝ) (x y : ↥(torus a ∩ torus b)) {n : ℤ} (hn : n < 0) :
    signedStripCount z o J K T x y n = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  split_ifs with hφ
  · refine finsum_mem_eq_zero_of_forall_eq_zero fun u hu => absurd hn ?_
    obtain ⟨-, hW, hWφ, hsm, heq⟩ := hu
    obtain ⟨f, hf, hpos⟩ := exists_nonneg_isDomain_of_field ha hb hB hV hBV
      (fun w hw x hx v => hK _ (MultiplicityPositive.stripCoordinate_mem_Icc hw) _ x hx v)
      hW hWφ hsm fun w hw _ => heq w hw
    rw [← (hφ.2 (f z)).1 ((hf z hz (f z)).2 rfl)]
    exact not_lt.2 (hpos z hz)
  · rfl

/-- Value in every dimension: where the strips of index zero and multiplicity `n` are one strip
with the sign `ε` and no other, for instance the constant strip of a constant family, `ε` is
counted. -/
theorem signedStripCount_single {d : ℕ} (a b : Fin d → Set S) (z : S)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (o : CoherentOrientation 𝒥 (torus a) (torus b))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (T : ℝ)
    (x y : ↥(torus a ∩ torus b)) (n : ℤ)
    (φ₀ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y)
    (hφ₀ : (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ₀ μ ↔ μ = 0) ∧
      ∀ m, HasClassMultiplicity SymmetricProductSpace.mk a b z φ₀ m ↔ m = n)
    {u₀ : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu₀ : continuationModuli 𝓘(ℝ, Fin d → ℂ) K (torus a) (torus b)
      (x : SymmetricProductSpace S d) y φ₀ = {u₀})
    (hother : ∀ φ, φ ≠ φ₀ → continuationModuli 𝓘(ℝ, Fin d → ℂ) K (torus a) (torus b)
      (x : SymmetricProductSpace S d) y φ = ∅)
    {ε : ℤ} (hε : ∀ ε', HasStripSign o J K T φ₀ u₀ ε' ↔ ε' = ε) :
    signedStripCount z o J K T x y n = ε := by
  unfold signedStripCount
  rw [finsum_eq_single _ φ₀ fun φ hφ => by simp [hother φ hφ], if_pos hφ₀, hu₀,
    finsum_mem_singleton, stripSign,
    show {ε' : ℤ | HasStripSign o J K T φ₀ u₀ ε'} = {ε} from Set.ext hε, finsum_mem_singleton]

/-- A change of the orientations at the generators multiplies the count by its signs at the two
ends: turning one of two different ends turns every count between them. -/
theorem signedStripCount_changeAtGenerators {d : ℕ} (a b : Fin d → Set S) (z : S)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (o : CoherentOrientation 𝒥 (torus a) (torus b))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (T : ℝ)
    (η : ↥(torus a ∩ torus b) → ℤˣ) (x y : ↥(torus a ∩ torus b)) (n : ℤ) :
    signedStripCount z (FloerAnalysis.Orientation.changeAtGenerators o η) J K T x y n =
      (η x * η y : ℤˣ) * signedStripCount z o J K T x y n := by
  set c : ℤ := ((η x * η y : ℤˣ) : ℤ)
  have hcc : c * c = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hs : ∀ φ u, stripSign (FloerAnalysis.Orientation.changeAtGenerators o η) J K T
      (x := x) (y := y) φ u = c * stripSign o J K T φ u := fun φ u => by
    have himg : {e : ℤ | HasStripSign (FloerAnalysis.Orientation.changeAtGenerators o η) J K T
        (x := x) (y := y) φ u e} = (fun e => c * e) '' {e | HasStripSign o J K T φ u e} := by
      refine Set.ext fun e => ⟨?_, fun ⟨e', he', h⟩ => h ▸ hasStripSign_changeAtGenerators η he'⟩
      rintro ⟨hJ, hu, r, f, σ, h1, h2, h3, h4, h5, h6, rfl⟩
      refine ⟨σ * o.sign φ J r f, ⟨hJ, hu, r, f, σ, h1, h2, h3, h4, h5, h6, rfl⟩, ?_⟩
      show c * (σ * o.sign φ J r f) = σ * (((η x * η y : ℤˣ) : ℤ) * o.sign φ J r f)
      ring
    show ∑ᶠ e ∈ _, e = c * ∑ᶠ e ∈ _, e
    rw [himg, finsum_mem_image, mul_finsum_mem]
    intro e₁ _ e₂ _ he
    exact Int.eq_of_mul_eq_mul_left (fun h0 => by simp [h0] at hcc) he
  unfold signedStripCount
  rw [mul_finsum]
  refine finsum_congr fun φ => ?_
  split_ifs
  · rw [mul_finsum_mem]
    exact finsum_mem_congr rfl fun u _ => hs φ u
  · rw [mul_zero]

variable (a b : Fin 0 → Set S) (z : S)

/-- Value: on the zero-fold symmetric product a family counts one strip at multiplicity zero,
with the sign `1`, and none elsewhere. -/
theorem signedStripCount_point
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0))}
    (o : CoherentOrientation 𝒥 (torus a) (torus b))
    {J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0)} (hJ : J ∈ 𝒥)
    (K : StripFamily 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0)) (T : ℝ)
    (x y : ↥(torus a ∩ torus b)) (n : ℤ) :
    signedStripCount z o J K T x y n = if n = 0 then 1 else 0 :=
  PointStrips.signedStripCount_point a b z o hJ K T x y n

end Count

section Torus

open Metric
open FloerAnalysis.DeformationSanity (crossingPi crossingPi_mem eq_crossingPi
  eq_const_of_mem_continuationModuli)
open HeegaardFloer (AngleTorus)
open FloerAnalysis.Orientation (isLinearMap_operator eq_noBorder sign_noBorder lead)

/-- Value in dimension one: for the diagram of genus one of the three-sphere and the family that
stays at the complex structure the count from the crossing to itself is `1` at multiplicity zero
and `0` at the others, for every system. -/
theorem signedStripCount_torus
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))}
    (o : CoherentOrientation 𝒥 (torus (TorusModel.meridian (Circle.exp Real.pi)))
      (torus (TorusModel.longitude (Circle.exp Real.pi))))
    (hJ : complexStructurePath (SymmetricProductSpace AngleTorus 1) ∈ 𝒥) (T : ℝ)
    (x y : ↥(torus (TorusModel.meridian (Circle.exp Real.pi)) ∩
      torus (TorusModel.longitude (Circle.exp Real.pi)))) (n : ℤ) :
    signedStripCount (AngleTorus.mk 1 (Circle.exp (-(Real.pi / 2)))) o (complexStructurePath _)
      (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s) T x y n =
      if n = 0 then 1 else 0 := by
  obtain rfl : x = ⟨crossingPi, crossingPi_mem⟩ := Subtype.ext (eq_crossingPi x.2)
  obtain rfl : y = ⟨crossingPi, crossingPi_mem⟩ := Subtype.ext (eq_crossingPi y.2)
  let a := TorusModel.meridian (Circle.exp Real.pi)
  let b := TorusModel.longitude (Circle.exp Real.pi)
  let z := AngleTorus.mk 1 (Circle.exp (-(Real.pi / 2)))
  have hza : ∀ k, z ∉ a k := fun k h => by
    have h' : ((Circle.exp (-(Real.pi / 2)) : Circle) : ℂ).im =
        ((Circle.exp Real.pi : Circle) : ℂ).im :=
      congrArg (fun u : Circle => (u : ℂ).im) h
    simp [Circle.coe_exp] at h'
  have h1 : (1 : Circle) ≠ Circle.exp Real.pi := fun h => by
    have := congrArg (fun u : Circle => (u : ℂ).re) h
    simp [Circle.coe_exp] at this
    norm_num at this
  have hzb : ∀ k, z ∉ b k := fun k h => h1 h
  set c : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1) :=
    ContinuousMap.const _ crossingPi
  have hW : IsWhitneyDisk (torus a) (torus b) crossingPi crossingPi c :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => crossingPi_mem.1,
      fun _ _ _ => crossingPi_mem.2⟩
  have h0 : HasClassMultiplicity SymmetricProductSpace.mk a b z (Quot.mk _ ⟨c, hW⟩) 0 := by
    refine ⟨c, hW, rfl, ∅, 0, fun ζ hζ => ⟨?_, fun h => absurd h (by simp)⟩,
      fun ζ h => absurd h (by simp), by simp⟩
    rintro ⟨p, hp, k, hk⟩
    have hcz : diskExtension c ζ = crossingPi := by simp [c, diskExtension, dif_pos hζ]
    rw [hcz] at hp
    rw [TorusModel.mk_injective hp] at hk
    exact absurd (congrArg Prod.fst hk).symm h1
  have hmult : ∀ m, HasClassMultiplicity SymmetricProductSpace.mk a b z
      (Quot.mk _ ⟨c, hW⟩) m ↔ m = 0 := fun m =>
    ⟨fun h => DiagramClasses.hasClassMultiplicity_unique (a := a) (b := b) hza hzb h h0,
      fun h => h ▸ h0⟩
  have hev : ∀ ζ ∈ ball (0 : ℂ) 1, diskExtension c ζ = crossingPi := fun ζ hζ => by
    simp [c, diskExtension, dif_pos (ball_subset_closedBall hζ)]
  have hac : IsAlmostComplexPath 𝓘(ℝ, Fin 1 → ℂ)
      (complexStructurePath (SymmetricProductSpace AngleTorus 1)) :=
    ComplexStructurePath.isAlmostComplexPath_smul_I
  have hmem : c ∈ continuationModuli 𝓘(ℝ, Fin 1 → ℂ)
      (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
      (torus a) (torus b) crossingPi crossingPi (Quot.mk _ ⟨c, hW⟩) := by
    refine ⟨(ContinuationSanity.isAlmostComplexFamily_const_iff _).2 hac, hW, rfl,
      contMDiffOn_const.congr hev, fun ζ hζ => ?_⟩
    rw [(Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hζ) hev).mfderiv_eq, mfderiv_const]
    exact (map_zero _).symm
  have hone : ∀ φ u, u ∈ continuationModuli 𝓘(ℝ, Fin 1 → ℂ)
      (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
      (torus a) (torus b) crossingPi crossingPi φ → u = c ∧ φ = Quot.mk _ ⟨c, hW⟩ :=
    fun φ u hu => by
    obtain rfl := eq_const_of_mem_continuationModuli hu
    exact ⟨rfl, hu.2.2.1.symm⟩
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl]
    obtain ⟨r, hr, hmap, hl, hst, hb⟩ := exists_static_stripRep_point ⟨Real.pi, Real.pi⟩ hW
    refine signedStripCount_single a b z o _ _ T ⟨crossingPi, crossingPi_mem⟩
      ⟨crossingPi, crossingPi_mem⟩ 0 (Quot.mk _ ⟨c, hW⟩)
      ⟨TorusModel.isMaslovIndex_iff crossingPi_mem crossingPi_mem _, hmult⟩
      (Set.eq_singleton_iff_unique_mem.2 ⟨hmem, fun u hu => (hone _ u hu).1⟩)
      (fun φ hφ => Set.eq_empty_of_forall_notMem fun u hu => hφ (hone φ u hu).2) fun e => ?_
    refine hasStripSign_static_iff o hJ hac hmem hr (fun p _ => ?_) hl hst hb e
    rw [hmap]
    unfold diskExtension
    split <;> rfl
  · rw [if_neg hn]
    refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
    split_ifs with hφ
    · refine finsum_mem_eq_zero_of_forall_eq_zero fun u hu => absurd ?_ hn
      exact (((hφ.2 0).1 ((hone φ u hu).2 ▸ h0))).symm
    · rfl

/-- Example with one dimension more: a point and the crossing of the torus that is appended to it
have representatives that correspond, whose operators split off, and the extended empty border
frames the operator at the crossing with the sign `1` in every system.  So where a system of the
point is carried to one of the torus, the carrying compares the two signs, both `1`. -/
theorem exists_splitOff_crossing
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))}
    (o : CoherentOrientation 𝒥 (torus (TorusModel.meridian (Circle.exp Real.pi)))
      (torus (TorusModel.longitude (Circle.exp Real.pi))))
    (hJ : complexStructurePath (SymmetricProductSpace AngleTorus 1) ∈ 𝒥)
    (J₀ : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (Fin 0 → ℂ))
    (x : ↥((univ : Set (Fin 0 → ℂ)) ∩ univ)) :
    ∃ (φ : WhitneyClass (univ : Set (Fin 0 → ℂ)) univ (x : Fin 0 → ℂ) x)
      (φ' : WhitneyClass (torus (TorusModel.meridian (Circle.exp Real.pi)))
        (torus (TorusModel.longitude (Circle.exp Real.pi))) crossingPi crossingPi)
      (e : Fin 0 ↪ Fin 1) (r : StripRep 0 (Fin 0 → ℂ))
      (r' : StripRep 1 (SymmetricProductSpace AngleTorus 1)),
      r.IsOver φ ∧ r'.IsOver φ' ∧ IsImageRep univ (fun _ => crossingPi) e r r' ∧
      IsSplitOff e (r.operator J₀) (r'.operator (complexStructurePath _)) ∧
      (extendBorder e (emptyBorder 0)).IsFraming (r'.operator (complexStructurePath _))
        (stripSections 1) (stripTargets 1) (stripForms 1) ∧
      o.sign (x := ⟨crossingPi, crossingPi_mem⟩) (y := ⟨crossingPi, crossingPi_mem⟩) φ'
        (complexStructurePath _) r' (extendBorder e (emptyBorder 0)) = 1 ∧
      ∀ (o₀ : CoherentOrientation univ (univ : Set (Fin 0 → ℂ)) univ)
        (ε : ↥((univ : Set (Fin 0 → ℂ)) ∩ univ) → ℤˣ),
        CarriesOrientation univ (fun _ => crossingPi) (fun _ => J₀) (complexStructurePath _)
            o₀ o ε →
          o₀.sign φ J₀ r (emptyBorder 0) = 1 := by
  obtain ⟨φ, r, -, hr, -⟩ := PointOrientation.exists_isFraming_zeroDim (Tα := (univ : Set _))
    (Tβ := univ) rfl x J₀
  have hW : IsWhitneyDisk (torus (TorusModel.meridian (Circle.exp Real.pi)))
      (torus (TorusModel.longitude (Circle.exp Real.pi))) crossingPi crossingPi
      (ContinuousMap.const (closedBall (0 : ℂ) 1) crossingPi) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => crossingPi_mem.1,
      fun _ _ _ => crossingPi_mem.2⟩
  obtain ⟨r', hr', hmap, -, hst, hb⟩ := exists_static_stripRep_point ⟨Real.pi, Real.pi⟩ hW
  let e : Fin 0 ↪ Fin 1 := Function.Embedding.ofIsEmpty
  have hlin := isLinearMap_operator r' (complexStructurePath (SymmetricProductSpace AngleTorus 1))
  have hz : ∀ v : Fin 0 → ℂ, extendCoord e v = 0 := fun v => funext fun i =>
    Function.extend_apply' v (0 : Fin 1 → ℂ) i fun ⟨k, _⟩ => k.elim0
  have he0 : (emptyBorder 0).IsFraming (r.operator J₀) (stripSections 0) (stripTargets 0)
      (stripForms 0) := by
    rw [operator_eq, show emptyBorder 0 = PointOrientation.emptyBorder from rfl]
    exact isFraming_empty
  have hσ : TransportSign (fun _ : ℝ => r.operator J₀) (stripSections 0) (stripTargets 0)
      (stripForms 0) (emptyBorder 0) (emptyBorder 0)
      (relSign nullOperator (stripSections 0) (stripTargets 0) (stripForms 0)
        (emptyBorder 0) (emptyBorder 0)) := by
    simp only [operator_eq]
    exact transportSign_null (operator_eq r J₀ ▸ he0)
  have hext : extendBorder e (emptyBorder 0) = emptyBorder 1 :=
    (eq_noBorder (b := extendBorder e (emptyBorder 0)) rfl rfl).trans (eq_noBorder rfl rfl).symm
  have hf : (emptyBorder 1).IsFraming (r'.operator (complexStructurePath _))
      (stripSections 1) (stripTargets 1) (stripForms 1) :=
    (eq_noBorder (b := emptyBorder 1) rfl rfl).symm ▸ hb
  have him : IsImageRep univ (fun _ => crossingPi) e r r' :=
    fun p _ => ⟨trivial, hmap p, fun v => by
      obtain rfl : v = 0 := Subsingleton.elim _ _
      rw [hz]
      refine (map_zero _).trans ?_
      show (0 : Fin 1 → ℂ) = (mfderiv 𝓘(ℝ, Fin 0 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (fun _ => crossingPi)
        (r.map p)
        (r.frame p 0) : Fin 1 → ℂ)
      rw [mfderiv_const]
      rfl⟩
  have hsp : IsSplitOff e (r.operator J₀) (r'.operator (complexStructurePath _)) :=
    ⟨fun ξ _ => by
      rw [show extendCoord e ∘ ξ = 0 from funext fun p => hz _,
        show extendCoord e ∘ r.operator J₀ ξ = 0 from funext fun p => hz _]
      exact hlin.map_zero,
    fun _ _ => Subsingleton.elim _ _, fun ξ _ _ c => by
      rw [FloerAnalysis.Orientation.operator_eq_fieldOperator,
        ← FloerAnalysis.Orientation.fieldOperator_stripShift]
      congr 1 <;> funext p
      · show _ = lead r' _ (p.1, p.2 - c)
        unfold lead
        rw [← (hst p (p.2 - c)).1, ← (hst p (p.2 - c)).2.1, ← (hst p (p.2 - c)).2.2.1]
      · exact (hst p (p.2 - c)).2.2.2⟩
  let φ' : WhitneyClass (torus (TorusModel.meridian (Circle.exp Real.pi)))
      (torus (TorusModel.longitude (Circle.exp Real.pi))) crossingPi crossingPi := Quot.mk _ ⟨_, hW⟩
  refine ⟨φ, φ', e, r, r', hr, hr', him, hsp, hext ▸ hf, ?_⟩
  have h1 : o.sign (x := ⟨crossingPi, crossingPi_mem⟩) (y := ⟨crossingPi, crossingPi_mem⟩) φ'
      (complexStructurePath _) r' (extendBorder e (emptyBorder 0)) = 1 := by
    rw [hext, eq_noBorder (b := emptyBorder 1) rfl rfl]
    exact sign_noBorder o hJ hr' hst hb
  refine ⟨h1, fun o₀ ε h => ?_⟩
  have key := h.2.2 x x ⟨crossingPi, crossingPi_mem⟩ ⟨crossingPi, crossingPi_mem⟩ rfl rfl φ _ e r r'
    (emptyBorder 0) (emptyBorder 0) _ hr hr' him hsp he0 hσ (hext ▸ hf)
  rw [h1, Int.units_mul_self, Units.val_one, one_mul,
    show relSign nullOperator (stripSections 0) (stripTargets 0) (stripForms 0) (emptyBorder 0)
      (emptyBorder 0) = 1 from relSign_self_null (operator_eq r J₀ ▸ he0), one_mul] at key
  exact key.symm

/-- Value one dimension up: where a system of the point is carried to one of the torus by the
crossing, some representative of the point has the sign `1`, as the crossing has. -/
theorem sign_eq_one_of_carried_crossing
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))}
    (o : CoherentOrientation 𝒥 (torus (TorusModel.meridian (Circle.exp Real.pi)))
      (torus (TorusModel.longitude (Circle.exp Real.pi))))
    (hJ : complexStructurePath (SymmetricProductSpace AngleTorus 1) ∈ 𝒥)
    (J₀ : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (Fin 0 → ℂ))
    (x : ↥((univ : Set (Fin 0 → ℂ)) ∩ univ))
    (o₀ : CoherentOrientation univ (univ : Set (Fin 0 → ℂ)) univ)
    (ε : ↥((univ : Set (Fin 0 → ℂ)) ∩ univ) → ℤˣ)
    (h : CarriesOrientation univ (fun _ => crossingPi) (fun _ => J₀) (complexStructurePath _)
      o₀ o ε) :
    ∃ φ r, r.IsOver φ ∧ o₀.sign (x := x) (y := x) φ J₀ r (emptyBorder 0) = 1 := by
  obtain ⟨φ, -, -, r, -, hr, -, -, -, -, -, h1⟩ := exists_splitOff_crossing o hJ J₀ x
  exact ⟨φ, r, hr, h1 o₀ ε h⟩

/-- Example one dimension up: every system of a point is carried to every system of the torus by
the map to the crossing, for every sign at the point; with the witness that splits off this fixes
the orientation of the added crossing as positive. -/
theorem carriesOrientation_to_crossing
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))}
    (o : CoherentOrientation 𝒥 (torus (TorusModel.meridian (Circle.exp Real.pi)))
      (torus (TorusModel.longitude (Circle.exp Real.pi))))
    (hJ : complexStructurePath (SymmetricProductSpace AngleTorus 1) ∈ 𝒥)
    (J₀ : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (Fin 0 → ℂ))
    (o₀ : CoherentOrientation univ (univ : Set (Fin 0 → ℂ)) univ)
    (ε : ↥((univ : Set (Fin 0 → ℂ)) ∩ univ) → ℤˣ) :
    CarriesOrientation univ (fun _ => crossingPi) (fun _ => J₀) (complexStructurePath _) o₀ o ε :=
  carriesOrientation_crossing o₀ o _ _ (mem_univ J₀) hJ
    ComplexStructurePath.isAlmostComplexPath_smul_I (fun _ _ _ => rfl) ε

end Torus

section Split

variable {d d' : ℕ} {e : Fin d ↪ Fin d'} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {X' : Type*} [TopologicalSpace X']
  [ChartedSpace (Fin d' → ℂ) X'] [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ X']
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X'}
  {r : StripRep d X} {r' : StripRep d' X'} {b c : StripBorder d}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ X'] in
/-- The operator split off is invertible: where one extended border frames, every right-hand side
that vanishes along `e` is the image of exactly one section that vanishes there, and the extended
borders that frame are those of the framings. -/
theorem splitOff_invertible (h : IsSplitOff e (r.operator J) (r'.operator J'))
    (hb : (extendBorder e b).IsFraming (r'.operator J') (stripSections d') (stripTargets d')
      (stripForms d')) :
    (∀ g ∈ stripTargets d', restrictCoord e ∘ g = 0 →
      ∃! w, w ∈ stripSections d' ∧ restrictCoord e ∘ w = 0 ∧ r'.operator J' w = g) ∧
    ((extendBorder e c).IsFraming (r'.operator J') (stripSections d') (stripTargets d')
        (stripForms d') ↔
      c.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :=
  ⟨fun _ hg h0 => FloerTheory.OrientationTransport.existsUnique_complement h
      (FloerAnalysis.Orientation.isLinearMap_operator r' J') hb hg h0,
    FloerTheory.OrientationTransport.isFraming_extendBorder_iff h
      (FloerAnalysis.Orientation.isLinearMap_operator r' J') hb c⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- It adds no sign: the signs of two extended borders differ by the relative sign of the borders,
so carrying at one framing gives carrying at all. -/
theorem sign_extendBorder_eq {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X')} {Tα' Tβ' : Set X'}
    (o' : CoherentOrientation 𝒥' Tα' Tβ') {x y : ↥(Tα' ∩ Tβ')}
    (φ' : WhitneyClass Tα' Tβ' (x : X') y) (hJ' : J' ∈ 𝒥') (hr' : r'.IsOver φ')
    (h : IsSplitOff e (r.operator J) (r'.operator J'))
    (hb : (extendBorder e b).IsFraming (r'.operator J') (stripSections d') (stripTargets d')
      (stripForms d'))
    (hc : c.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    o'.sign φ' J' r' (extendBorder e c) = o'.sign φ' J' r' (extendBorder e b) *
      relSign (r.operator J) (stripSections d) (stripTargets d) (stripForms d) b c :=
  FloerTheory.OrientationTransport.sign_extendBorder o' φ' hJ' hr' h hb hc

/-- Structures away from the image of a strip do not change its sign. -/
theorem hasStripSign_congr {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}
    {o : CoherentOrientation 𝒥 Tα Tβ} {K K' : StripFamily 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}
    {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
    {u : C(Metric.closedBall (0 : ℂ) 1, X)} {U : Set X} (hU : IsOpen U) (hu : ∀ z, u z ∈ U)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ∀ q ∈ U, K s t q = K' s t q)
    (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K)
    (hK' : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K') (ε : ℤ) :
    HasStripSign o J K T φ u ε ↔ HasStripSign o J K' T φ u ε :=
  FloerTheory.TriangleSystems.hasStripSign_iff_of_eqOn hU hu h hK hK' ε

end Split

section Varying

open HeegaardFloer.PlaneModel
open FloerAnalysis.Orientation (realAxis imaginaryAxis crossingClass)

/-- Value for a family that is not constant: at the crossing of two lines the constant strip has
the sign `1` for the shear that grows with time away from the crossing. -/
theorem hasStripSign_growingShear {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))}
    (o : CoherentOrientation 𝒥 realAxis imaginaryAxis)
    (hJ : (standardStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)) ∈ 𝒥) (T : ℝ) :
    (∀ s, shearFamily s 1 (fun _ => 1) ≠ shearFamily s 0 (fun _ => 1)) ∧
      HasStripSign (x := ⟨0, Complex.zero_im, Complex.zero_re⟩)
        (y := ⟨0, Complex.zero_im, Complex.zero_re⟩) o standardStructure shearFamily T
        crossingClass (ContinuousMap.const _ 0) 1 :=
  ⟨shearFamily_ne, hasStripSign_shearFamily o hJ T⟩

open FloerTheory.ContactIndependence TwistedBigon in
/-- Values at two different crossings: the twisted bigon of a family that is the standard path
before the time `-1` and after `1` and differs from it at the time `0` has, for every system with
that path, the sign `1` or `-1`, and for each of the two some system gives exactly it. -/
theorem hasStripSign_twistedBigon :
    startPoint ≠ endPoint ∧ (∀ s t, 1 ≤ |t| → family s t = standardPath s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, family s 0 ≠ standardPath s) ∧
      (∀ {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ))}
        (o : CoherentOrientation 𝒥 realPlane twistedCylinder), standardPath ∈ 𝒥 →
        ∃ ε, HasStripSign (x := startPoint) (y := endPoint) o standardPath family 1 discClass disk
          ε ∧ (ε = 1 ∨ ε = -1)) ∧
      ∀ ε : ℤˣ, ∃ o : CoherentOrientation ({standardPath} : Set (EndomorphismPath
        𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ))) realPlane twistedCylinder,
        HasStripSign (x := startPoint) (y := endPoint) o standardPath family 1 discClass disk ε :=
  ⟨startPoint_ne_endPoint, fun s _ ht => family_of_le s ht,
    fun s hs h => family_ne ((re_bigonStrip (p := (s, 0)) ⟨hs, mem_univ _⟩).1 rfl) (congrFun h _),
    fun o hJ => exists_hasStripSign o hJ, exists_orientation_hasStripSign⟩

end Varying

section Unique

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {om : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram om}
  {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}
  {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct} {T : ℝ}
  {o : D.Orientations} {x y : D.Generator}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y}
  {u : C(Metric.closedBall (0 : ℂ) 1, D.SymProduct)}

/-- A strip of a family of a diagram has one sign at most, whatever linearisation and framing
compute it. -/
theorem hasStripSign_eq
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
      J₀ J₁ T K) {ε ε' : ℤ} (h : HasStripSign o J₀ K T φ u ε) (h' : HasStripSign o J₀ K T φ u ε') :
    ε = ε' :=
  hasStripSign_unique hK h h'

/-- Whether the family is constant or not, a strip with invertible linearisation has exactly one
sign, and it is `1` or `-1`. -/
theorem existsUnique_sign
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
      J₀ J₁ T K)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J₀)
    (hu : u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) y φ)
    {r : StripRep (D.genus + 1 - 1) D.SymProduct} (hr : r.IsOver φ)
    (hm : ∀ p ∈ strip, r.map p = diskExtension u (stripPoint p))
    (hl : IsFamilyLinearization r K)
    (he : (emptyBorder _).IsFraming (familyOperator r K) (stripSections _) (stripTargets _)
      (stripForms _)) :
    (∃! ε, HasStripSign o J₀ K T φ u ε) ∧
      ∀ ε, HasStripSign o J₀ K T φ u ε → ε = 1 ∨ ε = -1 :=
  FloerTheory.OrientationTransport.existsUnique_hasStripSign hK hJ hu hr hm hl he

/-- So the sign summed for such a strip is the sign that it has. -/
theorem stripSign_eq
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
      J₀ J₁ T K) {ε : ℤ} (h : HasStripSign o J₀ K T φ u ε) : stripSign o J₀ K T φ u = ε := by
  show ∑ᶠ ε' ∈ {ε' : ℤ | HasStripSign o J₀ K T φ u ε'}, ε' = ε
  rw [show {ε' : ℤ | HasStripSign o J₀ K T φ u ε'} = {ε} from
    Set.ext fun ε' => ⟨fun h' => hasStripSign_unique hK h' h, fun e => e ▸ h⟩,
    finsum_mem_singleton]

end Unique

section Reduction

/-- A sum of odd numbers over a finite disjoint union is its cardinality modulo two. -/
theorem finsum_parity {ι U : Type*} (P : ι → Prop) [DecidablePred P] (M : ι → Set U)
    (w : ι → U → ℤ) (hdis : ∀ i j u, u ∈ M i → u ∈ M j → i = j)
    (hfin : {u | ∃ i, P i ∧ u ∈ M i}.Finite)
    (hw : ∀ i, P i → ∀ u ∈ M i, ((w i u : ℤ) : ZMod 2) = 1) :
    ((∑ᶠ i, if P i then ∑ᶠ u ∈ M i, w i u else 0 : ℤ) : ZMod 2) =
      ({u | ∃ i, P i ∧ u ∈ M i}.ncard : ZMod 2) := by
  classical
  set T := {u | ∃ i, P i ∧ u ∈ M i} with hT
  set W := {i | P i ∧ (M i).Nonempty} with hW
  have hWfin : W.Finite := by
    refine (hfin.biUnion fun u _ => ?_).subset
      (fun i ⟨hP, u, hu⟩ => mem_biUnion (show u ∈ T from ⟨i, hP, hu⟩)
        (show i ∈ {j | u ∈ M j} from hu))
    exact Set.Subsingleton.finite fun i hi j hj => hdis i j u hi hj
  have hMfin : ∀ i ∈ W, (M i).Finite := fun i hi => hfin.subset fun u hu => ⟨i, hi.1, hu⟩
  have h1 : (∑ᶠ i, if P i then ∑ᶠ u ∈ M i, w i u else 0) = ∑ᶠ i ∈ W, ∑ᶠ u ∈ M i, w i u := by
    refine finsum_congr fun i => ?_
    by_cases hi : i ∈ W
    · rw [finsum_eq_if, if_pos hi, if_pos hi.1]
    · rw [finsum_eq_if, if_neg hi]
      split_ifs with hP
      · exact finsum_mem_eq_zero_of_forall_eq_zero fun u hu => absurd ⟨hP, u, hu⟩ hi
      · rfl
  have hTW : (⋃ i ∈ W, M i) = T := by
    ext u
    simp only [mem_iUnion, hW, hT, mem_ofPred_eq]
    exact ⟨fun ⟨i, h, hu⟩ => ⟨i, h.1, hu⟩, fun ⟨i, h, hu⟩ => ⟨i, ⟨h, u, hu⟩, hu⟩⟩
  rw [h1, finsum_mem_eq_finite_toFinset_sum _ hWfin, Int.cast_sum]
  calc ∑ i ∈ hWfin.toFinset, ((∑ᶠ u ∈ M i, w i u : ℤ) : ZMod 2)
      = ∑ i ∈ hWfin.toFinset, ((M i).ncard : ZMod 2) := Finset.sum_congr rfl fun i hi => by
        rw [Set.Finite.mem_toFinset] at hi
        rw [finsum_mem_eq_finite_toFinset_sum _ (hMfin i hi), Int.cast_sum,
          Finset.sum_congr rfl fun u hu => hw i hi.1 u ((hMfin i hi).mem_toFinset.1 hu),
          Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card _ (hMfin i hi)]
    _ = ((⋃ i ∈ W, M i).ncard : ZMod 2) := by
        rw [← Nat.cast_sum, ← finsum_mem_eq_finite_toFinset_sum _ hWfin,
          hWfin.ncard_biUnion hMfin fun i _ j _ hne =>
            Set.disjoint_left.2 fun u hu hu' => hne (hdis i j u hu hu')]
    _ = _ := by rw [hTW]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}

/-- Where the strips counted are finitely many and each has a sign, the signed count is the count
of the continuation map modulo two. -/
theorem signedStripCount_mod_two (z : S) (o : CoherentOrientation 𝒥 (torus a) (torus b))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (T : ℝ)
    (x y : ↥(torus a ∩ torus b)) (n : ℤ)
    (hfin : {u | ∃ φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y,
      ((∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ ↔ μ = 0) ∧
        ∀ m, HasClassMultiplicity SymmetricProductSpace.mk a b z φ m ↔ m = n) ∧
        u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K (torus a) (torus b)
          (x : SymmetricProductSpace S d) y φ}.Finite)
    (hsign : ∀ φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y,
      ((∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ ↔ μ = 0) ∧
        ∀ m, HasClassMultiplicity SymmetricProductSpace.mk a b z φ m ↔ m = n) →
      ∀ u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K (torus a) (torus b)
          (x : SymmetricProductSpace S d) y φ,
        ∃ σ : ℤˣ, {ε : ℤ | HasStripSign o J K T φ u ε} = {(σ : ℤ)}) :
    (signedStripCount z o J K T x y n : ZMod 2) =
      continuationCount a b z K (x : SymmetricProductSpace S d) y n := by
  classical
  have h := finsum_parity (fun φ : WhitneyClass (torus a) (torus b)
      (x : SymmetricProductSpace S d) y =>
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ ↔ μ = 0) ∧
        ∀ m, HasClassMultiplicity SymmetricProductSpace.mk a b z φ m ↔ m = n)
    (fun φ => continuationModuli 𝓘(ℝ, Fin d → ℂ) K (torus a) (torus b)
      (x : SymmetricProductSpace S d) y φ)
    (fun φ u => stripSign o J K T φ u)
    (fun φ φ' u ⟨_, _, h1, _⟩ ⟨_, _, h2, _⟩ => h1.symm.trans h2) hfin fun φ hφ u hu => by
      obtain ⟨σ, hσ⟩ := hsign φ hφ u hu
      rw [stripSign, hσ, finsum_mem_singleton]
      rcases Int.units_eq_one_or σ with rfl | rfl <;> decide
  refine (Eq.trans ?_ h).trans ?_
  · unfold signedStripCount
    congr 1
  · unfold continuationCount
    simp only [and_assoc]

end Reduction

end FarFloer.ContactIndependence.OrientationTransportSanity

end
