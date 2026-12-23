import Canon.AlgebraicTopology.StableHomotopy.HermitianLine
import Canon.AlgebraicTopology.StableHomotopy.RealStructure.Sanity
import Canon.AlgebraicTopology.StableHomotopy.SuperLine.Sanity

/-!
# Tests for flat and positive definite Hermitian super lines

Flat Hermitian lines need a real structure, which the point does not have; the positive definite
lines are a summand of the Hermitian ones, unique up to a unique isomorphism over them, with
`π_0 ≅ ℤ`; the point has none.
-/

noncomputable section

namespace GSpectrum

open CategoryTheory

variable {J F : SequentialSpectrum.{0}}
  {ev : BorelHomotopyClasses ((trivial ℤˣ).obj F) (deltaTwist (gammaTwist ((trivial ℤˣ).obj J)))}

/-- The point spectrum, which is no `I_{ℤ(1)}`, has no flat Hermitian lines. -/
theorem FlatHermitianLines.isEmpty_point :
    IsEmpty (FlatHermitianLines SequentialSpectrum.point.{0}) :=
  ⟨fun L => SequentialSpectrum.not_isAndersonDual_point 0 L.isFlatHermitian.1⟩

/-- Two spectra of flat Hermitian lines for the same `ν'₀` are related by one map over their
counits. -/
theorem FlatHermitianLines.existsUnique_map (L : FlatHermitianLines J)
    (K : SequentialSpectrum.{0})
    (c : BorelHomotopyClasses ((trivial ℤˣ).obj K) (hermitianTwist L.units)) :
    ∃! f : SequentialSpectrum.HomotopyClasses K L.spectrum,
      (Action.trivialHomotopyFunctor ℤˣ).map f ≫ L.counit = c :=
  (L.isFlatHermitian.2.2.2 K).existsUnique c

/-- The spectrum under flat Hermitian lines is an `I_{ℂˣ}` on which the involution is complex
conjugation of `ℂˣ`: it is neither `Hℂ` nor a trivial involution. -/
theorem FlatHermitianLines.exists_isCharacterConjugation (L : FlatHermitianLines J) :
    ∃ ε : L.units.toSequentialSpectrum.homotopyGroup 0 →* ℂˣ,
      L.units.toSequentialSpectrum.IsBrownComenetzDual ε ∧ IsCharacterConjugation ε L.units := by
  obtain ⟨-, ⟨S, hS⟩, -⟩ := L.isFlatHermitian
  obtain ⟨-, ε, -, hε, -⟩ := S.exists_isCharacterConjugation
  rw [← hS]
  exact ⟨ε, hε.1, hε⟩

/-- The units of flat Hermitian lines are the cofibre of the inclusion `I_{ℤ(1)}^γ → Hℂ` of `ℤ(1)`
in `ℂ` with complex conjugation. -/
theorem FlatHermitianLines.exists_isCofiberMap (L : FlatHermitianLines J) :
    ∃ (C : GSpectrum.{0} ℤˣ) (i : gammaTwist ((trivial ℤˣ).obj J) ⟶ C)
      (exp : BorelHomotopyClasses C L.units),
      IsRealExponentialInclusion J 0 i ∧ IsCofiberMap i exp := by
  obtain ⟨-, ⟨S, hS⟩, -⟩ := L.isFlatHermitian
  rw [← hS]
  exact ⟨S.complex, S.incl, S.exp, S.isSequence⟩

/-- The units of flat Hermitian lines are not `Hℂ`: `π_0 = ℂˣ` has an element of order two. -/
theorem FlatHermitianLines.exists_order_two (L : FlatHermitianLines J) :
    ∃ z : L.units.toSequentialSpectrum.homotopyGroup 0, z ≠ 1 ∧ z * z = 1 := by
  obtain ⟨ε, hε, -⟩ := L.exists_isCharacterConjugation
  obtain ⟨z, hz⟩ := hε.bijective_character.2 (-1)
  refine ⟨z, fun h => ?_, hε.bijective_character.1 (by rw [map_mul, hz, map_one]; simp)⟩
  rw [h, map_one] at hz
  exact one_ne_zero (add_self_eq_zero.1 (eq_neg_iff_add_eq_zero.1 (congrArg Units.val hz)))

/-- Every `Ω`-spectrum of homotopy fixed points of `ν'₀ ∧ S^{σ-1}`, for the cofibre of some fixed
real exponential sequence, is a spectrum of flat Hermitian lines. -/
theorem FlatHermitianLines.exists_model (S : FixedRealStructure J) {K : SequentialSpectrum.{0}}
    (c : BorelHomotopyClasses ((trivial ℤˣ).obj K) (hermitianTwist S.units)) (hK : K.HasLoopSpaces)
    (hc : IsHomotopyFixedPointSpectrum c) :
    ∃ L : FlatHermitianLines J, L.units = S.units ∧ L.spectrum = K :=
  ⟨⟨S.units, K, c, S.isSequence.1.1, ⟨S, rfl⟩, hK, hc⟩, rfl, rfl⟩

/-- Homotopy fixed points may be moved along an isomorphism of the homotopy category. -/
theorem IsHomotopyFixedPointSpectrum.of_iso {X : GSpectrum.{0} ℤˣ} {K K' : SequentialSpectrum.{0}}
    {c : BorelHomotopyClasses ((trivial ℤˣ).obj K) X} (h : IsHomotopyFixedPointSpectrum c)
    (e : SequentialSpectrum.toHomotopyCategory.obj K' ≅ SequentialSpectrum.toHomotopyCategory.obj K) :
    IsHomotopyFixedPointSpectrum (F := K')
      ((Action.trivialHomotopyFunctor ℤˣ).map e.hom ≫ c) := fun A => by
  have he : Function.Bijective fun f : SequentialSpectrum.HomotopyClasses A K' => f ≫ e.hom :=
    ⟨fun a b hab => (cancel_mono e.hom).1 hab, fun b => ⟨b ≫ e.inv, by simp⟩⟩
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp ((h A).comp he)
  exact (congrArg (· ≫ c) ((Action.trivialHomotopyFunctor ℤˣ).map_comp f e.hom)).trans
    (Category.assoc _ _ _)

/-- Every fixed real structure has flat Hermitian lines. -/
theorem FlatHermitianLines.exists_units_eq (S : FixedRealStructure J) :
    ∃ L : FlatHermitianLines J, L.units = S.units := by
  obtain ⟨K, c, hc⟩ := exists_isHomotopyFixedPointSpectrum_of_finite (hermitianTwist S.units)
  obtain ⟨K', hK, ⟨e⟩⟩ := SequentialSpectrum.exists_hasLoopSpaces_iso K
  obtain ⟨L, hL, -⟩ := FlatHermitianLines.exists_model S _ hK (hc.of_iso e.symm)
  exact ⟨L, hL⟩

/-- The twist acts on homotopy groups by the inverse of the involution. -/
theorem homotopyGroupMap_hermitianTwist (U : GSpectrum.{0} ℤˣ) (k : ℤ)
    (w : U.toSequentialSpectrum.homotopyGroup k) :
    SequentialSpectrum.Hom.homotopyGroupMap ((hermitianTwist U).actMap (-1)) k
        (SequentialSpectrum.Hom.homotopyGroupMap U.toSequentialSpectrum.loopUnit k w) =
      (SequentialSpectrum.Hom.homotopyGroupMap U.toSequentialSpectrum.loopUnit k
        (SequentialSpectrum.Hom.homotopyGroupMap (U.actMap (-1)) k w))⁻¹ :=
  homotopyGroupMap_actHom_deltaTwist U k w

/-- The twist is by `σ - 1`, the opposite of `γ = 1 - σ`: it undoes the twist by `γ`. -/
theorem nonempty_iso_hermitianTwist_gammaTwist (X : GSpectrum.{0} ℤˣ) :
    Nonempty ((toBorelHomotopyCategory ℤˣ).obj (hermitianTwist (gammaTwist X)) ≅
      (toBorelHomotopyCategory ℤˣ).obj X) :=
  nonempty_iso_deltaTwist_gammaTwist X

/-- The sign of the twist: when the real structure on the units is the twist `X ∧ S^{1-σ}` of a
spectrum `X` with involution, the twist by `σ - 1` undoes it and the flat Hermitian lines are
homotopy fixed points of `X` itself. -/
theorem FlatHermitianLines.exists_isHomotopyFixedPointSpectrum (L : FlatHermitianLines J)
    {X : GSpectrum.{0} ℤˣ} (h : L.units = gammaTwist X) :
    ∃ c : BorelHomotopyClasses ((trivial ℤˣ).obj L.spectrum) X,
      IsHomotopyFixedPointSpectrum c := by
  revert h
  obtain ⟨U, K, ev, -, -, -, hev⟩ := L
  rintro (rfl : U = gammaTwist X)
  obtain ⟨e⟩ := nonempty_iso_hermitianTwist_gammaTwist X
  refine ⟨ev ≫ e.hom, fun A => ?_⟩
  have he : Function.Bijective fun g : BorelHomotopyClasses ((trivial ℤˣ).obj A)
      (hermitianTwist (gammaTwist X)) => g ≫ e.hom :=
    ⟨fun a b hab => (cancel_mono e.hom).1 hab, fun b => ⟨b ≫ e.inv, by simp⟩⟩
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp (he.comp (hev A))
  exact Category.assoc _ _ _

/-- A class of `π_0` of flat lines is fixed by the Hermitian involution exactly when it is unitary:
the flat Hermitian lines are the unit circle of `ℂˣ`. -/
theorem FlatHermitianLines.exists_fixed_iff (L : FlatHermitianLines J) :
    ∃ ε : L.units.toSequentialSpectrum.homotopyGroup 0 →* ℂˣ, Function.Bijective ε ∧ ∀ w,
      SequentialSpectrum.Hom.homotopyGroupMap ((hermitianTwist L.units).actMap (-1)) 0
          (SequentialSpectrum.Hom.homotopyGroupMap L.units.toSequentialSpectrum.loopUnit 0 w) =
        SequentialSpectrum.Hom.homotopyGroupMap L.units.toSequentialSpectrum.loopUnit 0 w ↔
      (ε w : ℂ) * starRingEnd ℂ (ε w : ℂ) = 1 := by
  obtain ⟨ε₀, h₀, hI, e, he⟩ := L.exists_isCharacterConjugation
  refine ⟨ε₀.comp (SequentialSpectrum.homotopyGroupMulEquivOfIso e 0).toMonoidHom,
    h₀.bijective_character.comp (MulEquiv.bijective _), fun w => ?_⟩
  rw [homotopyGroupMap_hermitianTwist, ← he w]
  have hinj := (L.units.toSequentialSpectrum.weakEquivalences_loopUnit 0).1
  set y := SequentialSpectrum.Hom.homotopyGroupMap (L.units.actMap (-1)) 0 w
  have hb := (h₀.bijective_character.comp
    (SequentialSpectrum.homotopyGroupMulEquivOfIso e 0).bijective).1
  rw [← map_inv]
  refine hinj.eq_iff.trans ?_
  rw [inv_eq_iff_mul_eq_one]
  constructor
  · intro h
    rw [← Units.val_mul, ← map_mul, mul_comm w y, h, map_one, Units.val_one]
  · intro h
    refine hb (Units.ext ?_)
    simpa [mul_comm] using h

/-- The point is no spectrum of flat Hermitian fixed points of the twisted sphere. -/
theorem not_isHermitianFixedPoints_point
    (ev : BorelHomotopyClasses ((trivial ℤˣ).obj SequentialSpectrum.point.{0})
      (hermitianTwist (gammaTwist ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0})))) :
    ¬ IsHermitianFixedPoints ev := fun h => by
  obtain ⟨f, hf, -⟩ := existsUnique_isPullbackToHermitian SequentialSpectrum.sphereSpectrum.{0} ev h.2
  obtain ⟨r, hr⟩ := GSpectrum.exists_retraction _ ev hf
  have hs : Subsingleton (SequentialSpectrum.point.{0}.homotopyGroup 0) := inferInstance
  let F := SequentialSpectrum.hoHomotopyGroupCommGrp.{0} 0
  have key : ∀ a, (F.map r).hom ((F.map f).hom a) = a := fun a => by
    have h1 := congrArg (fun φ => (F.map φ).hom a) hr
    rw [Functor.map_comp, CategoryTheory.Functor.map_id] at h1
    exact h1
  exact not_subsingleton (SequentialSpectrum.sphereSpectrum.{0}.homotopyGroup 0)
    ⟨fun a b => (key a).symm.trans ((congrArg (F.map r).hom (hs.elim _ _)).trans (key b))⟩

/-- The image of the pullback map is a summand of the Hermitian lines. -/
theorem IsPullbackImage.exists_retraction {P : SequentialSpectrum.{0}}
    {incl : SequentialSpectrum.HomotopyClasses P F} (h : IsPullbackImage ev incl) :
    ∃ r, incl ≫ r = 𝟙 _ := by
  obtain ⟨f, hf, e, he⟩ := h
  obtain ⟨r, hr⟩ := GSpectrum.exists_retraction J ev hf
  refine ⟨r ≫ e.hom, ?_⟩
  rw [he, Category.assoc] at hr
  calc incl ≫ r ≫ e.hom = e.inv ≫ (e.hom ≫ incl ≫ r) ≫ e.hom := by simp
    _ = 𝟙 _ := by rw [hr]; simp

/-- The positive definite lines are a summand of the Hermitian lines. -/
theorem PositiveHermitianLines.exists_retraction (P : PositiveHermitianLines ev) :
    ∃ r, P.incl ≫ r = 𝟙 _ :=
  IsPullbackImage.exists_retraction P.isImage.2.2

/-- The point, which is no `I_{ℤ(1)}`, has no positive definite lines. -/
theorem PositiveHermitianLines.isEmpty_point {F : SequentialSpectrum.{0}}
    (ev : BorelHomotopyClasses ((trivial ℤˣ).obj F)
      (deltaTwist (gammaTwist ((trivial ℤˣ).obj SequentialSpectrum.point.{0})))) :
    IsEmpty (PositiveHermitianLines ev) :=
  ⟨fun P => SequentialSpectrum.not_isAndersonDual_point 0 P.isImage.1⟩

/-- An `I_{ℤ(1)}` that is an `Ω`-spectrum is, with the pullback map, a model of the positive
definite lines inside every model of the Hermitian ones. -/
theorem PositiveHermitianLines.exists_model (hJ : J.IsAndersonDual 0) (hL : J.HasLoopSpaces)
    (h : IsHomotopyFixedPointSpectrum ev) :
    ∃ P : PositiveHermitianLines ev, P.spectrum = J ∧ IsPullbackImage ev P.incl := by
  obtain ⟨f, hf, -⟩ := existsUnique_isPullbackToHermitian J ev h
  exact ⟨⟨J, f, hJ, hL, f, hf, Iso.refl _, (Category.id_comp f).symm⟩, rfl,
    f, hf, Iso.refl _, (Category.id_comp f).symm⟩

/-- **The positive definite Hermitian lines exist**, by Serre's theorem that the positive stable
stems are torsion groups: the Anderson dual of the sphere spectrum is isomorphic to an
`Ω`-spectrum `J`, the Hermitian lines of `J` exist, and they contain the positive definite ones. -/
theorem PositiveHermitianLines.exists_nonempty
    (hS : ∀ j : ℕ, 0 < j → IsMulTorsion (SequentialSpectrum.sphereSpectrum.{0}.homotopyGroup j)) :
    ∃ (J F : SequentialSpectrum.{0}) (ev : BorelHomotopyClasses ((trivial ℤˣ).obj F)
        (deltaTwist (gammaTwist ((trivial ℤˣ).obj J)))),
      Nonempty (SequentialSpectrum.toHomotopyCategory.obj FurtherNotions.TheorySpaces.andersonDual ≅
        SequentialSpectrum.toHomotopyCategory.obj J) ∧ IsHomotopyFixedPointSpectrum ev ∧
        Nonempty (PositiveHermitianLines ev) := by
  obtain ⟨J, e, ⟨S⟩⟩ := SuperLineSpectra.exists_nonempty hS
  obtain ⟨P, -⟩ := PositiveHermitianLines.exists_model S.isSuperLines.1 S.isSuperLines.2.1
    S.isSuperLines.2.2.2.1
  exact ⟨J, S.hermitian, S.hermitianCounit, e, S.isSuperLines.2.2.2.1, ⟨P⟩⟩

/-- **The flat Hermitian lines exist**, by Serre's theorem, for a spectrum `J` that is isomorphic to
the Anderson dual of the sphere spectrum. -/
theorem FlatHermitianLines.exists_nonempty
    (hS : ∀ j : ℕ, 0 < j → IsMulTorsion (SequentialSpectrum.sphereSpectrum.{0}.homotopyGroup j)) :
    ∃ J : SequentialSpectrum.{0},
      Nonempty (SequentialSpectrum.toHomotopyCategory.obj FurtherNotions.TheorySpaces.andersonDual ≅
        SequentialSpectrum.toHomotopyCategory.obj J) ∧ Nonempty (FlatHermitianLines J) := by
  obtain ⟨J, e, ⟨S⟩⟩ := FixedRealStructure.exists_model
    (FurtherNotions.AndersonSpectrumSanity.isAndersonDual_suspension hS 0)
  exact ⟨J, e, ⟨(FlatHermitianLines.exists_units_eq S).choose⟩⟩

/-- The positive definite lines have `π_0 = ℤ(1) ≅ ℤ`, as the complex lines do. -/
theorem PositiveHermitianLines.nonempty_mulEquiv_int (P : PositiveHermitianLines ev) :
    Nonempty (P.spectrum.homotopyGroup 0 ≃* Multiplicative ℤ) := by
  obtain ⟨hJ, -, f, -, e, -⟩ := P.isImage
  exact (hJ.of_iso e).nonempty_mulEquiv_int

/-- The inclusion restricts to the pullback map along an equivalence with the complex lines. -/
theorem PositiveHermitianLines.exists_iso_comp_incl (P : PositiveHermitianLines ev)
    {f : SequentialSpectrum.HomotopyClasses J F} (hf : IsPullbackToHermitian ev f) :
    ∃ e : SequentialSpectrum.toHomotopyCategory.obj J ≅
      SequentialSpectrum.toHomotopyCategory.obj P.spectrum, e.hom ≫ P.incl = f := by
  obtain ⟨-, -, g, hg, e, he⟩ := P.isImage
  obtain ⟨u, -, hu⟩ := existsUnique_isPullbackToHermitian J ev hf.1
  exact ⟨e, he.symm.trans ((hu g hg).trans (hu f hf).symm)⟩

/-- Two models of the positive definite lines are equivalent by exactly one map over the Hermitian
lines. -/
theorem PositiveHermitianLines.existsUnique_iso (P P' : PositiveHermitianLines ev) :
    ∃! e : SequentialSpectrum.toHomotopyCategory.obj P.spectrum ≅
      SequentialSpectrum.toHomotopyCategory.obj P'.spectrum, e.hom ≫ P'.incl = P.incl := by
  obtain ⟨-, -, f, hf, e, he⟩ := P.isImage
  obtain ⟨e', he'⟩ := P'.exists_iso_comp_incl hf
  obtain ⟨r, hr⟩ := P'.exists_retraction
  refine ⟨e.symm ≪≫ e', ?_, fun d hd => Iso.ext ?_⟩
  · simp [he', he]
  · have h1 : (e.symm ≪≫ e').hom ≫ P'.incl = P.incl := by simp [he', he]
    calc d.hom = (d.hom ≫ P'.incl) ≫ r := by rw [Category.assoc, hr, Category.comp_id]
      _ = ((e.symm ≪≫ e').hom ≫ P'.incl) ≫ r := by rw [hd, h1]
      _ = (e.symm ≪≫ e').hom := by rw [Category.assoc, hr, Category.comp_id]

/-- A spectrum whose first space is not its loop space is no spectrum of flat Hermitian lines. -/
theorem FlatHermitianLines.hasLoopSpaces (L : FlatHermitianLines J)
    (n : ℕ) : Nonempty (ContinuousMap.HomotopyEquiv (L.spectrum.space n)
      (Path (L.spectrum.base (n + 1)) (L.spectrum.base (n + 1)))) :=
  ⟨(L.isFlatHermitian.2.2.1 n).choose⟩

end GSpectrum

end
