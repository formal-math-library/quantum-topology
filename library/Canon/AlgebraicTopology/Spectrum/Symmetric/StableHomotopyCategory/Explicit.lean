import Canon.AlgebraicTopology.Spectrum.Symmetric.StableHomotopyCategory

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

universe w v v' u u'

namespace SSet.SymmetricSpectrum

variable {A X Y : SSet.SymmetricSpectrum.{u}}

/-- A fixed choice, for every symmetric spectrum `Y`, of a stable equivalence `p_Y : Y → ωY` whose
target is an injective Ω-spectrum, with `ωY = Y` and `p_Y = Id` when `Y` already is one
(Propositions I.4.39 and I.4.10 provide one).
See more: Schwede, Symmetric spectra, Definition 1.1.
Catalogue: ht-def-stable-homotopy-category-2. -/
structure InjectiveOmegaReplacement where
  /-- The replacement `ωY`. -/
  obj : SSet.SymmetricSpectrum.{u} → SSet.SymmetricSpectrum.{u}
  /-- The map `p_Y : Y → ωY`. -/
  p (Y : SSet.SymmetricSpectrum.{u}) : Y ⟶ obj Y
  /-- `ωY` is injective. -/
  isInjective (Y : SSet.SymmetricSpectrum.{u}) : IsInjective (obj Y)
  /-- `ωY` is an Ω-spectrum. -/
  isOmegaSpectrum (Y : SSet.SymmetricSpectrum.{u}) : IsOmegaSpectrum (obj Y)
  /-- `p_Y : Y → ωY` is a stable equivalence. -/
  isStableEquivalence (Y : SSet.SymmetricSpectrum.{u}) : IsStableEquivalence (p Y)
  /-- `ωY = Y` for an injective Ω-spectrum `Y`. -/
  obj_eq (Y : SSet.SymmetricSpectrum.{u}) : IsInjective Y → IsOmegaSpectrum Y → obj Y = Y
  /-- `p_Y = Id` for an injective Ω-spectrum `Y`. -/
  p_eq (Y : SSet.SymmetricSpectrum.{u}) (hi : IsInjective Y) (ho : IsOmegaSpectrum Y) :
    p Y = eqToHom (obj_eq Y hi ho).symm

namespace InjectiveOmegaReplacement

variable (ω : InjectiveOmegaReplacement.{u})

/-- For `g : Y → ωZ`, a map `ḡ : ωY → ωZ` with `ḡ ∘ p_Y` homotopic to `g`, chosen from the
stable equivalence `p_Y` tested against the injective Ω-spectrum `ωZ` (unique up to homotopy).
See more: Schwede, Symmetric spectra, Definition 1.1.
Catalogue: ht-def-stable-homotopy-category-2. -/
noncomputable def extend {Y Z : SSet.SymmetricSpectrum.{u}} (g : Y ⟶ ω.obj Z) :
    {b : ω.obj Y ⟶ ω.obj Z //
      (Quot.mk _ (ω.p Y ≫ b) : HomotopyClasses Y (ω.obj Z)) = Quot.mk _ g} :=
  ⟨_, ((ω.isStableEquivalence Y _ (ω.isInjective Z) (ω.isOmegaSpectrum Z)).1 g).choose_spec⟩

/-- Composition `[g] ∘ [f] = [ḡ ∘ f]` of `[f] ∈ [X, ωY]` and `[g] ∈ [Y, ωZ]`.
See more: Schwede, Symmetric spectra, Definition 1.1.
Catalogue: ht-def-stable-homotopy-category-2. -/
noncomputable def homComp {X Y Z : SSet.SymmetricSpectrum.{u}} :
    HomotopyClasses X (ω.obj Y) → HomotopyClasses Y (ω.obj Z) → HomotopyClasses X (ω.obj Z) :=
  Quot.lift₂ (fun f g => Quot.mk _ (f ≫ (ω.extend g).1))
    (fun f g g' ⟨H⟩ => congrArg (HomotopyClasses.precomp f)
      ((ω.isStableEquivalence Y _ (ω.isInjective Z) (ω.isOmegaSpectrum Z)).2 _ _
        ((ω.extend g).2.trans ((Quot.sound ⟨H⟩).trans (ω.extend g').2.symm))))
    (fun _ _ _ ⟨H⟩ => Quot.sound ⟨H.postcomp _⟩)

/-- The stable homotopy category `SHC`: its objects are all symmetric spectra of simplicial sets.
See more: Schwede, Symmetric spectra, Definition 1.1.
Catalogue: ht-def-stable-homotopy-category-2. -/
def StableHomotopyCategory (_ω : InjectiveOmegaReplacement.{u}) : Type (u + 1) :=
  SSet.SymmetricSpectrum.{u}

/-- `SHC(X, Y) = [X, ωY]`, identity `[p_X]`, composition `[g] ∘ [f] = [ḡ ∘ f]`.
See more: Schwede, Symmetric spectra, Definition 1.1.
Catalogue: ht-def-stable-homotopy-category-2. -/
noncomputable instance : Category ω.StableHomotopyCategory where
  Hom X Y := HomotopyClasses X (ω.obj Y)
  id X := Quot.mk _ (ω.p X)
  comp := ω.homComp
  id_comp := by
    intro X Y g
    obtain ⟨g, rfl⟩ := Quot.exists_rep g
    exact (ω.extend g).2
  comp_id := by
    intro X Y f
    obtain ⟨f, rfl⟩ := Quot.exists_rep f
    have e := (ω.isStableEquivalence Y _ (ω.isInjective Y) (ω.isOmegaSpectrum Y)).2
      (ω.extend (ω.p Y)).1 (𝟙 _)
        ((ω.extend (ω.p Y)).2.trans (congrArg (Quot.mk _) (Category.comp_id (ω.p Y))).symm)
    have e2 : (Quot.mk _ (f ≫ (ω.extend (ω.p Y)).1) : HomotopyClasses X (ω.obj Y)) =
      Quot.mk _ (f ≫ 𝟙 _) := congrArg (HomotopyClasses.precomp f) e
    exact e2.trans (congrArg (Quot.mk _) (Category.comp_id f))
  assoc := by
    intro X Y Z W f g h
    obtain ⟨f, rfl⟩ := Quot.exists_rep f
    obtain ⟨g, rfl⟩ := Quot.exists_rep g
    obtain ⟨h, rfl⟩ := Quot.exists_rep h
    have e1 : (Quot.mk _ (ω.p Y ≫ (ω.extend g).1 ≫ (ω.extend h).1) : HomotopyClasses Y (ω.obj W))
        = Quot.mk _ (g ≫ (ω.extend h).1) :=
      (congrArg (Quot.mk _) (Category.assoc (ω.p Y) (ω.extend g).1 (ω.extend h).1).symm).trans
        (congrArg (HomotopyClasses.postcomp (ω.extend h).1) (ω.extend g).2)
    have e := (ω.isStableEquivalence Y _ (ω.isInjective W) (ω.isOmegaSpectrum W)).2 _
      (ω.extend (g ≫ (ω.extend h).1)).1 (e1.trans (ω.extend _).2.symm)
    have e3 : (Quot.mk _ (f ≫ (ω.extend g).1 ≫ (ω.extend h).1) : HomotopyClasses X (ω.obj W)) =
      Quot.mk _ (f ≫ (ω.extend (g ≫ (ω.extend h).1)).1) := congrArg (HomotopyClasses.precomp f) e
    exact (congrArg (Quot.mk _) (Category.assoc _ _ _)).trans e3

/-- The localization functor `γ : Sp → SHC`, the identity on objects, `γ(φ) = [p_Y ∘ φ]`.
See more: Schwede, Symmetric spectra, p. 218, unnumbered paragraph preceding Theorem 1.6.
Catalogue: ht-def-the-localization-functor-to-the-stable-homotopy-category. -/
noncomputable def localizationFunctor : SSet.SymmetricSpectrum.{u} ⥤ ω.StableHomotopyCategory where
  obj X := X
  map {X Y} φ := (Quot.mk _ (φ ≫ ω.p Y) : HomotopyClasses X (ω.obj Y))
  map_id X := congrArg (Quot.mk _) (Category.id_comp (ω.p X))
  map_comp {X Y Z} φ ψ := by
    change (Quot.mk _ ((φ ≫ ψ) ≫ ω.p Z) : HomotopyClasses X (ω.obj Z)) =
      Quot.mk _ ((φ ≫ ω.p Y) ≫ (ω.extend (ψ ≫ ω.p Z)).1)
    rw [Category.assoc, Category.assoc]
    exact (congrArg (HomotopyClasses.precomp φ) (ω.extend (ψ ≫ ω.p Z)).2).symm

end InjectiveOmegaReplacement

end SSet.SymmetricSpectrum
