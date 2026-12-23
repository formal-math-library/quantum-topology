import Canon.AlgebraicTopology.Spectrum.Symmetric.StableModelStructure
import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelCofibration.Sanity

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra OnePoint
  unitInterval

namespace SSet.SymmetricSpectrum

namespace StableModelStructureSanity

open LevelCofibrationSanity

/-- Identities are stable equivalences. -/
lemma isStableEquivalence_id' (X : SSet.SymmetricSpectrum.{u}) : IsStableEquivalence (𝟙 X) :=
  fun _ _ _ => ⟨fun a => ⟨a, by rw [Category.id_comp]⟩,
    fun b b' h => by simpa only [Category.id_comp] using h⟩

/-- Maps into the trivial spectrum are unique. -/
lemma toTrivial_ext {X : SSet.SymmetricSpectrum.{u}} (f g : X ⟶ trivial.{u}) : f = g :=
  Hom.ext (funext fun _ => toUnit_unique _ _)

/-- Agreement: `X` is stably fibrant iff the levelwise map `Xₙ → ∗` (`toTrivialSSet`) is a stable fibration; the map goes out of
`X`, not into it.
Catalogue: ht-def-fibration-in-the-stable-model-structure-on-symmetric-spectra. -/
theorem isStablyFibrant_iff_toTrivialSSet (X : SSet.SymmetricSpectrum.{u}) :
    IsStablyFibrant X ↔ stableFibrations (toTrivialSSet X) :=
  Iff.rfl

end StableModelStructureSanity

open LevelCofibrationSanity StableModelStructureSanity

/-- Degenerate case: the identity of a symmetric spectrum is a stable trivial cofibration.
Catalogue: ht-def-cofibration-in-the-stable-model-structure-on-symmetric-spect. -/
theorem stableTrivialCofibrations_id (X : SSet.SymmetricSpectrum.{u}) :
    stableTrivialCofibrations (𝟙 X) :=
  ⟨MorphismProperty.llp_of_isIso _ _, isStableEquivalence_id' X⟩

/-- Characterisation: stable trivial cofibrations lift against stable fibrations (HSS 3.4.3
defines the stable fibrations by lifting against exactly this class).
Catalogue: ht-def-cofibration-in-the-stable-model-structure-on-symmetric-spect. -/
theorem stableTrivialCofibrations_le_llp_stableFibrations :
    stableTrivialCofibrations.{u} ≤ stableFibrations.llp :=
  MorphismProperty.le_llp_rlp _

/-- Non-instance: `E → ∗` is not a stable trivial cofibration, `E` levelwise the codiscrete
simplicial set on `{0, 1}` (a level equivalence, but not a stable cofibration).
Catalogue: ht-def-cofibration-in-the-stable-model-structure-on-symmetric-spect. -/
theorem not_stableTrivialCofibrations_toTrivialSSet_codiscreteSpectrum :
    ¬ stableTrivialCofibrations (toTrivialSSet codiscreteSpectrum.{u}) :=
  fun h => not_stableCofibrations_toTrivialSSet_codiscreteSpectrum h.1

/-- Characterisation: `A` is stably cofibrant iff every map from `A` to the target of a level
trivial fibration lifts along it.
Catalogue: ht-def-cofibration-in-the-stable-model-structure-on-symmetric-spect. -/
theorem isStablyCofibrant_iff_lift (A : SSet.SymmetricSpectrum.{u}) :
    IsStablyCofibrant A ↔ ∀ ⦃E B : SSet.SymmetricSpectrum.{u}⦄ (p : E ⟶ B),
      levelTrivialFibrations p → ∀ g : A ⟶ B, ∃ h : A ⟶ E, h ≫ p = g :=
  isProjective_iff_lift A

/-- Agreement: `X` is stably cofibrant (HSS) iff it is projective (Schwede), the LevelCofibration
declaration with the same defining clause.
Catalogue: ht-def-cofibration-in-the-stable-model-structure-on-symmetric-spect. -/
theorem isStablyCofibrant_iff_isProjective (X : SSet.SymmetricSpectrum.{u}) :
    IsStablyCofibrant X ↔ IsProjective X :=
  Iff.rfl

/-- Degenerate case: the trivial spectrum `∗` is stably cofibrant.
Catalogue: ht-def-cofibration-in-the-stable-model-structure-on-symmetric-spect. -/
theorem isStablyCofibrant_trivial : IsStablyCofibrant trivial.{u} :=
  isProjective_trivial

/-- Degenerate case: the identity of a symmetric spectrum is a stable trivial fibration.
Catalogue: ht-def-fibration-in-the-stable-model-structure-on-symmetric-spectra. -/
theorem stableTrivialFibrations_id (X : SSet.SymmetricSpectrum.{u}) :
    stableTrivialFibrations (𝟙 X) :=
  ⟨MorphismProperty.rlp_of_isIso _ _, isStableEquivalence_id' X⟩

/-- Characterisation: a stable trivial fibration is a stable equivalence with the right lifting
property against every stable trivial cofibration.
Catalogue: ht-def-fibration-in-the-stable-model-structure-on-symmetric-spectra. -/
theorem stableTrivialFibrations_le :
    stableTrivialFibrations.{u} ≤
      stableTrivialCofibrations.rlp ⊓ fun _ _ f => IsStableEquivalence f :=
  fun _ _ _ h => ⟨h.1, h.2⟩

/-- Characterisation: a level trivial fibration that is a stable equivalence is a stable trivial
fibration (a stable trivial cofibration is a stable cofibration, so it lifts against every level
trivial fibration).
Catalogue: ht-def-fibration-in-the-stable-model-structure-on-symmetric-spectra. -/
theorem levelTrivialFibrations_inf_le_stableTrivialFibrations :
    (levelTrivialFibrations.{u} ⊓ fun _ _ f => IsStableEquivalence f) ≤
      stableTrivialFibrations :=
  fun _ _ _ hp => ⟨fun _ _ _ hi => hi.1 _ hp.1, hp.2⟩

/-- Characterisation: `X` is stably fibrant iff every map into `X` extends along every stable
trivial cofibration.
Catalogue: ht-def-fibration-in-the-stable-model-structure-on-symmetric-spectra. -/
theorem isStablyFibrant_iff_extend (X : SSet.SymmetricSpectrum.{u}) :
    IsStablyFibrant X ↔ ∀ ⦃A B : SSet.SymmetricSpectrum.{u}⦄ (i : A ⟶ B),
      stableTrivialCofibrations i → ∀ g : A ⟶ X, ∃ h : B ⟶ X, i ≫ h = g := by
  rw [isStablyFibrant_iff_toTrivialSSet]
  constructor
  · intro hX A B i hi g
    have := hX i hi
    have sq : CommSq g i (toTrivialSSet X) (toTrivialSSet B) := ⟨toTrivial_ext _ _⟩
    exact ⟨sq.lift, sq.fac_left⟩
  · intro h A B i hi
    refine ⟨fun {f g} _ => ?_⟩
    obtain ⟨l, hl⟩ := h i hi f
    exact ⟨⟨⟨l, hl, toTrivial_ext _ _⟩⟩⟩

/-- Degenerate case: the trivial spectrum `∗` is stably fibrant.
Catalogue: ht-def-fibration-in-the-stable-model-structure-on-symmetric-spectra. -/
theorem isStablyFibrant_trivial : IsStablyFibrant trivial.{u} := by
  rw [isStablyFibrant_iff_toTrivialSSet]
  have : IsIso (toTrivialSSet trivial.{u}) := by
    rw [toTrivial_ext (toTrivialSSet trivial.{u}) (𝟙 _)]
    infer_instance
  exact MorphismProperty.rlp_of_isIso _ _

end SSet.SymmetricSpectrum

namespace SymmetricSpectrum

namespace StableModelStructureSanity

open LevelCofibrationSanity

/-- A continuous map between subsingleton spaces with inhabited domain is a weak homotopy
equivalence. -/
lemma isWeakHomotopyEquiv_of_subsingleton {A P : Type*} [TopologicalSpace A] [TopologicalSpace P]
    (hA : ∀ a a' : A, a = a') (hP : ∀ p p' : P, p = p') (g : C(A, P)) (a : A) :
    g.IsWeakHomotopyEquiv := by
  refine ⟨⟨fun x y _ => ?_, fun q => ⟨ZerothHomotopy.mk a, ?_⟩⟩, fun n x => ⟨fun p q _ => ?_,
    fun q => ?_⟩⟩
  · induction x with | mk x => induction y with | mk y => rw [hA x y]
  · induction q with | mk q => exact congrArg ZerothHomotopy.mk (hP _ _)
  · induction p using Quotient.inductionOn with | h p =>
    induction q using Quotient.inductionOn with | h q =>
    exact congrArg _ (Subtype.ext (ContinuousMap.ext fun _ => hA _ _))
  · induction q using Quotient.inductionOn with | h r =>
    exact ⟨Quotient.mk _ ⟨ContinuousMap.const _ x, fun _ _ => rfl⟩,
      congrArg _ (Subtype.ext (ContinuousMap.ext fun _ => hP _ _))⟩

/-- A commutative square of subsingleton spaces with inhabited corner is a homotopy
pullback. -/
lemma isHomotopyPullback_of_subsingleton {A B C D : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D] (t : C(A, B)) (l : C(A, C))
    (r : C(B, D)) (b : C(C, D)) (w : r.comp t = b.comp l) (hA : ∀ a a' : A, a = a')
    (hB : ∀ x x' : B, x = x') (hC : ∀ y y' : C, y = y') (hD : ∀ z z' : D, z = z') (a : A) :
    ContinuousMap.IsHomotopyPullback t l r b :=
  ⟨w, isWeakHomotopyEquiv_of_subsingleton hA (fun _ _ => Subtype.ext (Prod.ext
    (ContinuousMap.ext fun _ => hD _ _) (Prod.ext (hB _ _) (hC _ _)))) _ a⟩

/-- The positive levels of a `levelZero` spectrum are points. -/
lemma levelZeroX_eq {Z : Type} {m : ℕ} (hm : 0 < m) (a b : LevelZeroX Z m) : a = b := by
  cases m with
  | zero => omega
  | succ m => rfl

/-- `S⁰_{≤0}`, level `0` the discrete space `{false, true}` based at `false`, every higher
level a point. -/
def boolSpectrum : SymmetricSpectrum.{0} := levelZero Bool false

end StableModelStructureSanity

open LevelCofibrationSanity StableModelStructureSanity

/-- Characterisation: the square (4.9) commutes, i.e. `λ̃` is natural at level `n`:
`Ω(sh f)ₙ ∘ λ̃ₙ = λ̃ₙ ∘ fₙ`, because `f` is equivariant and commutes with the structure maps.
Catalogue: ht-def-stable-fibration. -/
theorem adjointSuspensionToShiftMap_naturality {X Y : SymmetricSpectrum.{u}} (f : X ⟶ Y)
    (n : ℕ) : (loopShiftMap f n).comp (X.adjointSuspensionToShiftMap n) =
      (Y.adjointSuspensionToShiftMap n).comp (Hom.app f n) :=
  ContinuousMap.ext fun x => Subtype.ext <| ContinuousMap.ext fun t => by
    have hc : ∀ {a b : ℕ} (h : a = b) (z : X.X a),
        Hom.app f b (X.levelCast h z) = Y.levelCast h (Hom.app f a z) := by
      rintro a b rfl z; rfl
    change Hom.app f (1 + n) (X.shuffleHomeo n 1 (X.σ n x t)) =
      Y.shuffleHomeo n 1 (Y.σ n (Hom.app f n x) t)
    simp only [shuffleHomeo, Homeomorph.trans_apply, hc, f.act, f.σ]

/-- Degenerate case: the identity of the trivial spectrum `∗` is a stable fibration.
Catalogue: ht-def-stable-fibration. -/
theorem homotopyCartesianStableFibrations_id_trivialSpectrum :
    homotopyCartesianStableFibrations (𝟙 trivialSpectrum.{u}) :=
  ⟨levelFibrations_id _, fun n => isHomotopyPullback_of_subsingleton _ _ _ _
    (adjointSuspensionToShiftMap_naturality _ n) (fun _ _ => rfl)
    (fun _ _ => Subtype.ext (ContinuousMap.ext fun _ => rfl)) (fun _ _ => rfl)
    (fun _ _ => Subtype.ext (ContinuousMap.ext fun _ => rfl)) PUnit.unit⟩

/-- Non-instance: `S⁰_{≤0} → ∗` is not a stable fibration: in level `0` the square compares the
two-point space with the homotopy pullback of points, a point.
Catalogue: ht-def-stable-fibration. -/
theorem not_homotopyCartesianStableFibrations_boolSpectrum :
    ¬ homotopyCartesianStableFibrations (toTrivialSpectrum boolSpectrum) := by
  rintro ⟨-, h⟩
  have key := (h 0).2.1.1 (a₁ := ZerothHomotopy.mk (show boolSpectrum.X 0 from false))
    (a₂ := ZerothHomotopy.mk (show boolSpectrum.X 0 from true))
    (congrArg ZerothHomotopy.mk (Subtype.ext (Prod.ext
      (ContinuousMap.ext fun _ => Subtype.ext (ContinuousMap.ext fun _ => rfl))
      (Prod.ext (Subtype.ext (ContinuousMap.ext fun _ =>
        levelZeroX_eq (Z := Bool) (m := 1 + 0) (by omega) _ _)) rfl))))
  obtain ⟨γ⟩ := Quotient.exact key
  have : TotallyDisconnectedSpace (boolSpectrum.X 0) :=
    inferInstanceAs (TotallyDisconnectedSpace Bool)
  have := apply_eq_of_totallyDisconnected γ.toContinuousMap 0 1
  simp only [Path.coe_toContinuousMap, Path.source, Path.target] at this
  exact Bool.false_ne_true this

open SSet.modelCategoryQuillen in
/-- Non-instance of the unpositive clause: `S⁰_{≤0} → ∗` is a positive stable fibration (level `0`
is unconstrained), though not a stable fibration.
Catalogue: ht-def-stable-fibration. -/
theorem positiveStableFibrations_boolSpectrum :
    positiveStableFibrations (toTrivialSpectrum boolSpectrum) := by
  refine ⟨fun n hn => ?_, fun n hn => isHomotopyPullback_of_subsingleton _ _ _ _
    (adjointSuspensionToShiftMap_naturality _ n) (levelZeroX_eq hn)
    (fun _ _ => Subtype.ext (ContinuousMap.ext fun _ => levelZeroX_eq (by omega) _ _))
    (fun _ _ => rfl)
    (fun _ _ => Subtype.ext (ContinuousMap.ext fun _ => rfl)) (boolSpectrum.base n)⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hb : Function.Bijective (Hom.app (toTrivialSpectrum boolSpectrum) (m + 1)) :=
    ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, rfl⟩⟩
  have : TotallyDisconnectedSpace (trivialSpectrum.{0}.X (m + 1)) :=
    inferInstanceAs (TotallyDisconnectedSpace PUnit)
  have := isIso_toSSet_map (Y := TopCat.of (trivialSpectrum.{0}.X (m + 1)))
    (TopCat.ofHom (Hom.app (toTrivialSpectrum boolSpectrum) (m + 1))) hb
  exact (inferInstance : Fibration
    (TopCat.toSSet.map (TopCat.ofHom (Hom.app (toTrivialSpectrum boolSpectrum) (m + 1)))))

/-- Characterisation: every stable fibration is a positive stable fibration.
Catalogue: ht-def-stable-fibration. -/
theorem homotopyCartesianStableFibrations_le_positiveStableFibrations :
    homotopyCartesianStableFibrations.{u} ≤ positiveStableFibrations :=
  fun _ _ _ h => ⟨fun n _ => h.1 n, fun n _ => h.2 n⟩

end SymmetricSpectrum
