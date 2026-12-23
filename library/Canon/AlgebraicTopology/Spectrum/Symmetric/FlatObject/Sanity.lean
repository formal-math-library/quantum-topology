import Canon.AlgebraicTopology.Spectrum.Symmetric.FlatObject

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace SSet.SymmetricSpectrum.FlatSanity

/-- The one-point symmetric spectrum `∗`, every level the point. -/
def pt : SymmetricSpectrum.{u} where
  X _ := 𝟙_ SSet.{u}
  base _ := 𝟙 _
  act _ := 1
  act_base _ _ := toUnit_unique _ _
  σ _ := toUnit _
  σ_base _ := toUnit_unique _ _
  σ_boundary _ := toUnit_unique _ _
  equivariant _ _ _ _ _ _ _ := rfl

/-- The map `X → ∗`. -/
def toPt (X : SymmetricSpectrum.{u}) : X ⟶ pt.{u} where
  app _ := toUnit _
  base _ := toUnit_unique _ _
  act _ _ := toUnit_unique _ _
  σ _ := toUnit_unique _ _

/-- The basepoint map `∗ → X`. -/
def fromPt (X : SymmetricSpectrum.{u}) : pt.{u} ⟶ X where
  app n := X.base n
  base _ := Category.id_comp _
  act n γ := (Category.id_comp _).trans (X.act_base n γ).symm
  σ n := (X.σ_base n).symm

/-- `∗ ∧ X` is initial: every bimorphism `(∗, X) → Z` is the constant one. -/
theorem smash_pt_left_hom_subsingleton (X : SymmetricSpectrum.{u})
    [(bimorphisms pt.{u} X).IsCorepresentable] (Z : SymmetricSpectrum.{u}) :
    Subsingleton (smash pt.{u} X ⟶ Z) := by
  have hb : ∀ b b' : Bimorphism pt.{u} X Z, b = b' := by
    rintro ⟨b, hb, -, -, -, -⟩ ⟨b', hb', -, -, -, -⟩
    congr 1
    funext p q k h
    have e1 : b p q k h = toUnit _ ≫ Z.base k := (Category.id_comp _).symm.trans
      ((eq_whisker (id_whiskerRight (pt.{u}.X p) (X.X q)).symm _).trans (hb p q k h))
    have e2 : b' p q k h = toUnit _ ≫ Z.base k := (Category.id_comp _).symm.trans
      ((eq_whisker (id_whiskerRight (pt.{u}.X p) (X.X q)).symm _).trans (hb' p q k h))
    rw [e1, e2]
  exact ⟨fun f g => (bimorphisms pt.{u} X).corepresentableBy.homEquiv.injective (hb _ _)⟩

/-- Every level of `∗ ∧ X` is a point, so every map out of it is a monomorphism. -/
theorem mono_of_smash_pt (X : SymmetricSpectrum.{u}) [(bimorphisms pt.{u} X).IsCorepresentable]
    (n : ℕ) {W : SSet.{u}} (m : (smash pt.{u} X).X n ⟶ W) : Mono m := by
  have := smash_pt_left_hom_subsingleton X (smash pt.{u} X)
  have e : toPt (smash pt.{u} X) ≫ fromPt (smash pt.{u} X) = 𝟙 _ := Subsingleton.elim _ _
  have e' : Hom.app (toPt (smash pt.{u} X)) n ≫ Hom.app (fromPt (smash pt.{u} X)) n = 𝟙 _ :=
    congrArg (fun φ => Hom.app φ n) e
  refine ⟨fun g h _ => ?_⟩
  rw [← Category.comp_id g, ← Category.comp_id h, ← e', ← Category.assoc, ← Category.assoc]
  exact congrArg (fun φ => φ ≫ Hom.app (fromPt (smash pt.{u} X)) n)
    (toUnit_unique (C := SSet.{u}) (g ≫ Hom.app (toPt _) n) (h ≫ Hom.app (toPt _) n))

/-- Degenerate case: the one-point symmetric spectrum `∗` is flat (`∗ ∧ −` is constant at the
initial spectrum). Catalogue: ht-def-flat-symmetric-spectrum. -/
theorem isFlat_pt : IsFlat pt.{u} := by
  intro X Y f _ _
  intros
  exact mono_of_smash_pt X _ _

/-- Characterisation (easy half): if `A` is flat and `f` is a level cofibration, then `A ∧ f` is a
monomorphism of symmetric spectra. Catalogue: ht-def-flat-symmetric-spectrum. -/
theorem IsFlat.mono_smashWhiskerLeft {A : SymmetricSpectrum.{u}} (hA : IsFlat A)
    {X Y : SymmetricSpectrum.{u}} (f : X ⟶ Y) [(bimorphisms A X).IsCorepresentable]
    [(bimorphisms A Y).IsCorepresentable] (hf : ∀ n, Mono (Hom.app f n)) :
    Mono (smashWhiskerLeft A f) := by
  refine ⟨fun g h e => Hom.ext (funext fun n => ?_)⟩
  have := hA f hf n
  exact (cancel_mono (Hom.app (smashWhiskerLeft A f) n)).1 (congrArg (fun φ => Hom.app φ n) e)

/-- Bimorphisms with the same components are equal. -/
theorem bimorphism_ext {A X Z : SymmetricSpectrum.{u}} {b b' : Bimorphism A X Z}
    (h : ∀ p q k hk, b.b p q k hk = b'.b p q k hk) : b = b' := by
  cases b
  cases b'
  congr 1
  funext p q k hk
  exact h p q k hk

/-- The universal bimorphism `i_{A,X}` is `homEquiv (𝟙 (A ∧ X))`, so
`homEquiv v = i_{A,X} ∘ v`. -/
theorem homEquiv_eq_comp (A X : SymmetricSpectrum.{u}) [(bimorphisms A X).IsCorepresentable]
    {Z : SymmetricSpectrum.{u}} (v : smash A X ⟶ Z) :
    (bimorphisms A X).corepresentableBy.homEquiv v = (smashBimorphism A X).comp v :=
  (bimorphisms A X).corepresentableBy.homEquiv_eq v

/-- `A ∧ f` corepresents the bimorphism `i_{A,Y} ∘ (A ∧ f)`. -/
theorem homEquiv_smashWhiskerLeft (A : SymmetricSpectrum.{u}) {X Y : SymmetricSpectrum.{u}}
    (f : X ⟶ Y) [(bimorphisms A X).IsCorepresentable] [(bimorphisms A Y).IsCorepresentable] :
    (bimorphisms A X).corepresentableBy.homEquiv (smashWhiskerLeft A f) =
      (smashBimorphism A Y).precompRight f :=
  Equiv.apply_symm_apply _ _

/-- `A ∧ −` preserves identities: `A ∧ 𝟙_X = 𝟙_{A ∧ X}`.
Catalogue: ht-def-flat-symmetric-spectrum. -/
theorem smashWhiskerLeft_id (A X : SymmetricSpectrum.{u}) [(bimorphisms A X).IsCorepresentable] :
    smashWhiskerLeft A (𝟙 X) = 𝟙 (smash A X) := by
  apply (bimorphisms A X).corepresentableBy.homEquiv.injective
  rw [homEquiv_smashWhiskerLeft, homEquiv_eq_comp]
  refine bimorphism_ext fun p q k hk => ?_
  dsimp only [Bimorphism.precompRight, Bimorphism.comp]
  exact (eq_whisker (whiskerLeft_id (A.X p) (X.X q)) _).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- `A ∧ −` preserves composition: `A ∧ (f ≫ g) = (A ∧ f) ≫ (A ∧ g)`.
Catalogue: ht-def-flat-symmetric-spectrum. -/
theorem smashWhiskerLeft_comp (A : SymmetricSpectrum.{u}) {X Y Z : SymmetricSpectrum.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) [(bimorphisms A X).IsCorepresentable]
    [(bimorphisms A Y).IsCorepresentable] [(bimorphisms A Z).IsCorepresentable] :
    smashWhiskerLeft A (f ≫ g) = smashWhiskerLeft A f ≫ smashWhiskerLeft A g := by
  have hg : (smashBimorphism A Y).comp (smashWhiskerLeft A g) =
      (smashBimorphism A Z).precompRight g := by
    rw [← homEquiv_eq_comp, homEquiv_smashWhiskerLeft]
  apply (bimorphisms A X).corepresentableBy.homEquiv.injective
  refine (homEquiv_smashWhiskerLeft A (f ≫ g)).trans
    (Eq.trans ?_ ((bimorphisms A X).corepresentableBy.homEquiv_comp _ _).symm)
  change _ = Bimorphism.comp ((bimorphisms A X).corepresentableBy.homEquiv
    (smashWhiskerLeft A f)) (smashWhiskerLeft A g)
  rw [homEquiv_smashWhiskerLeft]
  refine bimorphism_ext fun p q k hk => ?_
  have h' := congrArg (fun b => Bimorphism.b b p q k hk) hg
  dsimp only [Bimorphism.precompRight, Bimorphism.comp] at h' ⊢
  rw [Category.assoc, h']
  exact (eq_whisker (whiskerLeft_comp (A.X p) (Hom.app f q) (Hom.app g q)) _).trans
    (Category.assoc _ _ _)

/-- The constant bimorphism `(∗, X) → Z`, every component the basepoint of `Z`. -/
def constBimorphism (X Z : SymmetricSpectrum.{u}) : Bimorphism pt.{u} X Z where
  b _ _ k _ := toUnit _ ≫ Z.base k
  base_left _ _ _ _ := comp_toUnit_assoc _ _
  base_right _ _ _ _ := comp_toUnit_assoc _ _
  equivariant _ _ k _ _ _ := by
    rw [comp_toUnit_assoc, Category.assoc, Z.act_base]
  σ_right p q := by
    rw [comp_toUnit_assoc, comp_whiskerRight, Category.assoc, Z.σ_base, comp_toUnit_assoc,
      comp_toUnit_assoc]
  σ_left p q := by
    rw [comp_whiskerRight, Category.assoc, Z.σ_base, comp_toUnit_assoc, Category.assoc,
      Z.act_base]
    simp only [comp_toUnit_assoc]

/-- Every bimorphism `(∗, X) → Z` is the constant one. -/
theorem bimorphism_pt_eq {X Z : SymmetricSpectrum.{u}} (b : Bimorphism pt.{u} X Z) :
    b = constBimorphism X Z :=
  bimorphism_ext fun p q k hk => (Category.id_comp _).symm.trans
    ((eq_whisker (id_whiskerRight (pt.{u}.X p) (X.X q)).symm _).trans (b.base_left p q k hk))

/-- Every map `∗ → Z` is the basepoint map. -/
theorem hom_pt_eq {Z : SymmetricSpectrum.{u}} (g : pt.{u} ⟶ Z) : g = fromPt Z :=
  Hom.ext (funext fun n => (Category.id_comp _).symm.trans (Hom.base g n))

/-- The smash product `∗ ∧ X` exists for every `X`, and is `∗`: maps `∗ → Z` and bimorphisms
`(∗, X) → Z` are both the constant ones. This is the case `A = ∗` of the existence of all smash
products, on which `IsFlat` is conditional. Catalogue: ht-def-flat-symmetric-spectrum. -/
theorem isCorepresentable_bimorphisms_pt (X : SymmetricSpectrum.{u}) :
    (bimorphisms pt.{u} X).IsCorepresentable :=
  Functor.CorepresentableBy.isCorepresentable (X := pt.{u})
    { homEquiv := fun {Z} =>
        { toFun := fun _ => constBimorphism X Z
          invFun := fun _ => fromPt Z
          left_inv := fun g => (hom_pt_eq g).symm
          right_inv := fun b => (bimorphism_pt_eq b).symm }
      homEquiv_comp := fun _ _ => (bimorphism_pt_eq _).symm }

/-- `isCorepresentable_bimorphisms_pt` as an instance. -/
instance instIsCorepresentableBimorphismsPt (X : SymmetricSpectrum.{u}) :
    (bimorphisms pt.{u} X).IsCorepresentable :=
  isCorepresentable_bimorphisms_pt X

/-- `∗` is flat without condition: for EVERY level cofibration `f : X → Y` (the smash products
`∗ ∧ X`, `∗ ∧ Y` given by `isCorepresentable_bimorphisms_pt`) every `(∗ ∧ f)ₙ` is a monomorphism.
The hypothesis on `f` is unused: every level of `∗ ∧ X` is a point.
Catalogue: ht-def-flat-symmetric-spectrum. -/
theorem pt_smash_levelCofibration :
    ∀ ⦃X Y : SymmetricSpectrum.{u}⦄ (f : X ⟶ Y), (∀ n, Mono (Hom.app f n)) →
      ∀ n, Mono (Hom.app (smashWhiskerLeft pt.{u} f) n) :=
  fun X _ _ _ n => mono_of_smash_pt X n _

/-- The value at the edge: `∗ ∧ X ≅ ∗` for every `X`.
Catalogue: ht-def-flat-symmetric-spectrum. -/
theorem nonempty_smash_pt_iso (X : SymmetricSpectrum.{u}) :
    Nonempty (smash pt.{u} X ≅ pt.{u}) := by
  refine ⟨⟨toPt _, fromPt _, ?_, ?_⟩⟩
  · have := smash_pt_left_hom_subsingleton X (smash pt.{u} X)
    exact Subsingleton.elim _ _
  · exact (hom_pt_eq _).trans (hom_pt_eq _).symm

end SSet.SymmetricSpectrum.FlatSanity
