import Canon.FurtherNotions.UnorientedPresentation
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Free
import Canon.Lemmas.Bicategory.FreeSymmetric.FreeModel
import Canon.Lemmas.Bicategory.WhiskerCancel
import Canon.Lemmas.FurtherNotions.ParagraphValues
import Canon.Lemmas.FurtherNotions.TurnedZigzag

/-!
# Tests for the presentation of `Bord₂` with two cusps and four symmetry generators

* The ten generators are counted, and determined by their sources and targets. The relations are
  counted as well: of each relation one keeps the source, the target and the numbers of generators
  on the two sides, and finds ten and seven, together seventeen.
* An integer for every generator gives an integer for every paragraph. The integers respected by
  the relations form a family with two parameters, which contains the Euler characteristic. They are
  the values of models of the presentation, so in a free symmetric monoidal bicategory a sphere is
  not the empty surface, a disc not a torus with a disc removed, and the saddles are not inverse to
  each other.
* Under every model the elbows are adjoint to each other on both sides, the cusps are inverse to
  each other and so are the two symmetry generators of an elbow, the symmetry generators agree after
  a cosaddle, and the turned zig-zag has no coherence automorphism but the identity.
* The presentation has the same models as `Bordism.bordTwoUnorientedComputad`, in which there are
  two further cusps, at the second zig-zag, and no inverses of the symmetry generators.
-/

namespace FurtherNotions.UnorientedBordism

open CategoryTheory CategoryTheory.Bicategory Bordism Bordism.BordTwo
open IntegerModel (GModel GCell₁ val cell intSym)

/-! ### Generators -/

/-- The place of a generator in the list of the ten generators. -/
def Generator.index : {a b : FreeMonoidalCategory PUnit.{2}} →
    {f g : BinarySentence BordTwoGen₁ a b} → Generator f g → Fin 10
  | _, _, _, _, .birth => 0
  | _, _, _, _, .death => 1
  | _, _, _, _, .saddle => 2
  | _, _, _, _, .cosaddle => 3
  | _, _, _, _, .cusp => 4
  | _, _, _, _, .cuspInv => 5
  | _, _, _, _, .symmetryR => 6
  | _, _, _, _, .symmetryRInv => 7
  | _, _, _, _, .symmetryL => 8
  | _, _, _, _, .symmetryLInv => 9

/-- There are exactly ten generating 2-morphisms. -/
theorem Generator.bijective_index :
    Function.Bijective fun x : Σ (a b : FreeMonoidalCategory PUnit.{2})
      (f g : BinarySentence BordTwoGen₁ a b), Generator f g => x.2.2.2.2.index := by
  refine ⟨?_, fun i => ?_⟩
  · rintro ⟨_, _, _, _, e⟩ ⟨_, _, _, _, e'⟩ h
    cases e <;> cases e' <;> first | rfl | exact absurd h (by simp [Generator.index])
  · fin_cases i
    exacts [⟨⟨_, _, _, _, .birth⟩, rfl⟩, ⟨⟨_, _, _, _, .death⟩, rfl⟩, ⟨⟨_, _, _, _, .saddle⟩, rfl⟩,
      ⟨⟨_, _, _, _, .cosaddle⟩, rfl⟩, ⟨⟨_, _, _, _, .cusp⟩, rfl⟩, ⟨⟨_, _, _, _, .cuspInv⟩, rfl⟩,
      ⟨⟨_, _, _, _, .symmetryR⟩, rfl⟩, ⟨⟨_, _, _, _, .symmetryRInv⟩, rfl⟩,
      ⟨⟨_, _, _, _, .symmetryL⟩, rfl⟩, ⟨⟨_, _, _, _, .symmetryLInv⟩, rfl⟩]

/-- The discs are determined by their sources and targets: the birth is the only generator out of
`id₁` and the death the only one into `id₁`. -/
theorem Generator.disc_unique :
    (∀ (g : BinarySentence BordTwoGen₁ .unit .unit) (e : Generator (.id .unit) g),
      (⟨g, e⟩ : Σ g, Generator (.id .unit) g) = ⟨leftElbow.comp rightElbow, .birth⟩) ∧
    ∀ (f : BinarySentence BordTwoGen₁ .unit .unit) (e : Generator f (.id .unit)),
      (⟨f, e⟩ : Σ f, Generator f (.id .unit)) = ⟨leftElbow.comp rightElbow, .death⟩ :=
  ⟨fun _ e => by cases e; rfl, fun _ e => by cases e; rfl⟩

/-- The saddles are determined by their sources and targets: the saddle is the only generator into
`id_{pt ⊗ pt}` and the cosaddle the only one out of it. -/
theorem Generator.saddle_unique :
    (∀ (f : BinarySentence BordTwoGen₁ (pt.tensor pt) (pt.tensor pt))
      (e : Generator f (.id (pt.tensor pt))),
      (⟨f, e⟩ : Σ f, Generator f (.id (pt.tensor pt))) = ⟨rightElbow.comp leftElbow, .saddle⟩) ∧
    ∀ (g : BinarySentence BordTwoGen₁ (pt.tensor pt) (pt.tensor pt))
      (e : Generator (.id (pt.tensor pt)) g),
      (⟨g, e⟩ : Σ g, Generator (.id (pt.tensor pt)) g) = ⟨rightElbow.comp leftElbow, .cosaddle⟩ :=
  ⟨fun _ e => by cases e; rfl, fun _ e => by cases e; rfl⟩

/-- The two cusps are the only generators into and out of the identity of the point: one comes from
the zig-zag `z`, the other goes to it. -/
theorem Generator.cusp_unique :
    (∀ (f : BinarySentence BordTwoGen₁ pt pt) (e : Generator f (.id pt)),
      (⟨f, e⟩ : Σ f, Generator f (.id pt)) = ⟨zigzagOne, .cusp⟩) ∧
    ∀ (g : BinarySentence BordTwoGen₁ pt pt) (e : Generator (.id pt) g),
      (⟨g, e⟩ : Σ g, Generator (.id pt) g) = ⟨zigzagOne, .cuspInv⟩ :=
  ⟨fun _ e => by cases e; rfl, fun _ e => by cases e; rfl⟩

/-- The symmetry generators are the only generators into and out of the elbows: for each elbow there
is one from the elbow turned by `β` and one to it. -/
theorem Generator.symmetry_unique :
    (∀ (f : BinarySentence BordTwoGen₁ .unit (pt.tensor pt)) (e : Generator f rightElbow),
      (⟨f, e⟩ : Σ f, Generator f rightElbow) = ⟨swap.comp rightElbow, .symmetryR⟩) ∧
    (∀ (g : BinarySentence BordTwoGen₁ .unit (pt.tensor pt)) (e : Generator rightElbow g),
      (⟨g, e⟩ : Σ g, Generator rightElbow g) = ⟨swap.comp rightElbow, .symmetryRInv⟩) ∧
    (∀ (f : BinarySentence BordTwoGen₁ (pt.tensor pt) .unit) (e : Generator f leftElbow),
      (⟨f, e⟩ : Σ f, Generator f leftElbow) = ⟨leftElbow.comp swap, .symmetryL⟩) ∧
    ∀ (g : BinarySentence BordTwoGen₁ (pt.tensor pt) .unit) (e : Generator leftElbow g),
      (⟨g, e⟩ : Σ g, Generator leftElbow g) = ⟨leftElbow.comp swap, .symmetryLInv⟩ :=
  ⟨fun _ e => by cases e; rfl, fun _ e => by cases e; rfl, fun _ e => by cases e; rfl,
    fun _ e => by cases e; rfl⟩

/-! ### The number of relations -/

/-- A source and a target, and two lists of ten integers: what is kept of a relation in order to
count the relations. -/
abbrev Outline : Type 1 :=
  (Σ a b : FreeMonoidalCategory PUnit.{2},
    BinarySentence BordTwoGen₁ a b × BinarySentence BordTwoGen₁ a b) × (Fin 10 → ℤ) × (Fin 10 → ℤ)

/-- How often each generator occurs in a paragraph. -/
def count {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b}
    (p : Paragraph @Generator f g) (i : Fin 10) : ℤ :=
  p.weight fun e => if e.index = i then 1 else 0

/-- What remains of a family of relations if of each relation one keeps only the source, the target
and how often each generator occurs on the two sides. -/
def outline (r : ∀ {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b},
    Paragraph @Generator f g → Paragraph @Generator f g → Prop) : Set Outline :=
  {x | ∃ (a b : FreeMonoidalCategory PUnit.{2}) (f g : BinarySentence BordTwoGen₁ a b)
    (p q : Paragraph @Generator f g), r p q ∧ x = (⟨a, b, f, g⟩, count p, count q)}

/-- The list of what remains of the Morse relations and the relations of the cusps. -/
def morseCuspOutline : Fin 10 → Outline :=
  ![(⟨_, _, rightElbow, rightElbow⟩, ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0], 0),
    (⟨_, _, leftElbow, leftElbow⟩, ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0], 0),
    (⟨_, _, leftElbow, leftElbow⟩, ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0], 0),
    (⟨_, _, rightElbow, rightElbow⟩, ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0], 0),
    (⟨_, _, .id pt, .id pt⟩, ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0], 0),
    (⟨_, _, zigzagOne, zigzagOne⟩, ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0], 0),
    (⟨_, _, leftElbow.comp ((BinarySentence.id pt).tensor (.id pt)),
      leftElbow.comp ((BinarySentence.id pt).tensor (.id pt))⟩, ![0, 0, 0, 0, 1, 1, 0, 1, 0, 1], 0),
    (⟨_, _, ((BinarySentence.id pt).tensor (.id pt)).comp rightElbow,
      ((BinarySentence.id pt).tensor (.id pt)).comp rightElbow⟩,
      ![0, 0, 0, 0, 1, 1, 0, 1, 0, 1], 0),
    (⟨_, _, (((BinarySentence.id (pt.tensor pt)).tensor (.id pt)).comp lowerCup).comp (.id pt),
      ((lastSlot (.id (pt.tensor pt))).comp upperCup).comp (.id pt)⟩,
      ![0, 0, 0, 1, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 1, 0, 1, 0, 1]),
    (⟨_, _, (BinarySentence.id pt).comp
        (upperCap.comp ((BinarySentence.id (pt.tensor pt)).tensor (.id pt))),
      (BinarySentence.id pt).comp (lowerCap.comp (onLast (.id (pt.tensor pt))))⟩,
      ![0, 0, 0, 1, 1, 0, 1, 0, 1, 0], ![0, 0, 1, 0, 0, 1, 0, 0, 0, 0])]

/-- The list of what remains of the relations of the symmetry generators. -/
def symmetryOutline : Fin 7 → Outline :=
  ![(⟨_, _, rightElbow, rightElbow⟩, ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0], 0),
    (⟨_, _, swap.comp rightElbow, swap.comp rightElbow⟩, ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0], 0),
    (⟨_, _, leftElbow, leftElbow⟩, ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1], 0),
    (⟨_, _, leftElbow.comp swap, leftElbow.comp swap⟩, ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1], 0),
    (⟨_, _, swap.comp (swap.comp rightElbow), rightElbow⟩, ![0, 0, 0, 0, 0, 0, 2, 0, 0, 0], 0),
    (⟨_, _, (leftElbow.comp swap).comp swap, leftElbow⟩, ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0], 0),
    (⟨_, _, (leftElbow.comp swap).comp rightElbow, .id .unit⟩, ![0, 1, 0, 0, 0, 0, 0, 0, 1, 0],
      ![0, 1, 0, 0, 0, 0, 1, 0, 0, 0])]

section Lists

attribute [local simp] morseCuspOutline symmetryOutline count Generator.index funext_iff
  Fin.forall_fin_succ Paragraph.weight_append Paragraph.weight Paragraph.Atom.weight
  Paragraph.ofSym Paragraph.ofSymInv Paragraph.idCell Paragraph.weight_of_isCoherence

/-- What remains of the Morse relations and the relations of the cusps: in a Morse relation a disc
meets a saddle, in a swallowtail relation the two cusps meet one symmetry generator of each elbow,
and in a cusp flip relation a cosaddle and a cusp are exchanged for a saddle and a cusp. -/
theorem outline_morseCuspRelation : outline @MorseCuspRelation = Set.range morseCuspOutline := by
  obtain ⟨⟨φ₁, h₁⟩, φ₂, h₂⟩ := exists_isCoherence_swallowtail (G₂ := @Generator)
  obtain ⟨⟨φ₃, h₃⟩, φ₄, h₄⟩ := exists_isCoherence_cuspFlipCup (G₂ := @Generator)
  obtain ⟨⟨φ₅, h₅⟩, φ₆, h₆⟩ := exists_isCoherence_cuspFlipCap (G₂ := @Generator)
  ext x
  constructor
  · rintro ⟨a, b, f, g, p, q, h, rfl⟩
    cases h
    exacts [⟨0, by simp [*]⟩, ⟨1, by simp [*]⟩, ⟨2, by simp [*]⟩, ⟨3, by simp [*]⟩,
      ⟨4, by simp [*]⟩, ⟨5, by simp [*]⟩, ⟨6, by simp [*]⟩, ⟨7, by simp [*]⟩,
      ⟨8, by simp [*]⟩, ⟨9, by simp [*]⟩]
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨_, _, _, _, _, _, .birthSaddle, by simp [*]⟩
    · exact ⟨_, _, _, _, _, _, .saddleBirth, by simp [*]⟩
    · exact ⟨_, _, _, _, _, _, .cosaddleDeath, by simp [*]⟩
    · exact ⟨_, _, _, _, _, _, .deathCosaddle, by simp [*]⟩
    · exact ⟨_, _, _, _, _, _, .cuspCuspInv, by simp [*]⟩
    · exact ⟨_, _, _, _, _, _, .cuspInvCusp, by simp [*]⟩
    · exact ⟨_, _, _, _, _, _, .swallowtailL φ₁ h₁, by simp [*]⟩
    · exact ⟨_, _, _, _, _, _, .swallowtailR φ₂ h₂, by simp [*]⟩
    · exact ⟨_, _, _, _, _, _, .cuspFlipCup φ₃ φ₄ h₃ h₄, by simp [*]⟩
    · exact ⟨_, _, _, _, _, _, .cuspFlipCap φ₅ φ₆ h₅ h₆, by simp [*]⟩

/-- What remains of the relations of the symmetry generators: for each elbow the two symmetry
generators meet in both orders, and one of them is applied twice; under a death the symmetry
generator of one elbow is exchanged for that of the other. -/
theorem outline_symmetryRelation : outline @SymmetryRelation = Set.range symmetryOutline := by
  ext x
  constructor
  · rintro ⟨a, b, f, g, p, q, h, rfl⟩
    cases h
    exacts [⟨0, by simp [*]⟩, ⟨1, by simp [*]⟩, ⟨2, by simp [*]⟩, ⟨3, by simp [*]⟩,
      ⟨4, by simp [*]⟩, ⟨5, by simp [*]⟩, ⟨6, by simp [*]⟩]
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨_, _, _, _, _, _, .symmetryRSymmetryRInv, by simp [*]⟩
    · exact ⟨_, _, _, _, _, _, .symmetryRInvSymmetryR, by simp [*]⟩
    · exact ⟨_, _, _, _, _, _, .symmetryLSymmetryLInv, by simp [*]⟩
    · exact ⟨_, _, _, _, _, _, .symmetryLInvSymmetryL, by simp [*]⟩
    · exact ⟨_, _, _, _, _, _, .squareR, by simp [*]⟩
    · exact ⟨_, _, _, _, _, _, .squareL, by simp [*]⟩
    · exact ⟨_, _, _, _, _, _, .deathSymmetry, by simp [*]⟩

end Lists

/-- Four numbers which tell the entries of the two lists apart. -/
noncomputable def Outline.key (x : Outline) : (ℕ × ℕ × ℕ) × ℤ :=
  ((sizeOf x.1.1, sizeOf x.1.2.1, sizeOf x.1.2.2.1), x.2.1 0 + 2 * (x.2.1 7 + x.2.1 9))

/-- The entries of the two lists are different from each other. -/
theorem injective_outline : Function.Injective (Sum.elim morseCuspOutline symmetryOutline) :=
  Function.Injective.of_comp (f := Outline.key) (by decide)

/-- The presentation has seventeen relations: ten of the Morse generators and the cusps, and seven
of the symmetry generators. -/
theorem ncard_outline :
    (outline @MorseCuspRelation).ncard = 10 ∧ (outline @SymmetryRelation).ncard = 7 ∧
      (outline presentation.rel).ncard = 17 := by
  have key : ∀ {n : ℕ} {F : Fin n → Outline}, Function.Injective F → (Set.range F).ncard = n :=
    fun {n} F hF => by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hF, Set.ncard_univ, Nat.card_fin]
  have h : outline presentation.rel =
      Set.range (Sum.elim morseCuspOutline symmetryOutline ∘ finSumFinEquiv.symm) := by
    rw [Set.range_comp, finSumFinEquiv.symm.range_eq_univ, Set.image_univ, Set.Sum.elim_range,
      ← outline_morseCuspRelation, ← outline_symmetryRelation]
    ext x
    constructor
    · rintro ⟨a, b, f, g, p, q, h | h, rfl⟩
      exacts [.inl ⟨a, b, f, g, p, q, h, rfl⟩, .inr ⟨a, b, f, g, p, q, h, rfl⟩]
    · rintro (⟨a, b, f, g, p, q, h, rfl⟩ | ⟨a, b, f, g, p, q, h, rfl⟩)
      exacts [⟨a, b, f, g, p, q, .inl h, rfl⟩, ⟨a, b, f, g, p, q, .inr h, rfl⟩]
  rw [h, outline_morseCuspRelation, outline_symmetryRelation]
  exact ⟨key (injective_outline.comp Sum.inl_injective),
    key (injective_outline.comp Sum.inr_injective),
    key (injective_outline.comp finSumFinEquiv.symm.injective)⟩

/-- Among the relations of `r` there is one between endomorphisms of `f`. -/
def HasLoop (r : ∀ {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b},
    Paragraph @Generator f g → Paragraph @Generator f g → Prop)
    {a b : FreeMonoidalCategory PUnit.{2}} (f : BinarySentence BordTwoGen₁ a b) : Prop :=
  ∃ p q : Paragraph @Generator f f, r p q

/-- The two cusps, and the two symmetry generators of each elbow, are required to be inverse to each
other in both orders: there is a relation between endomorphisms of the source and one between
endomorphisms of the target. -/
theorem exists_rel_inverse :
    (HasLoop @MorseCuspRelation zigzagOne ∧ HasLoop @MorseCuspRelation (.id pt)) ∧
    (HasLoop @SymmetryRelation (swap.comp rightElbow) ∧ HasLoop @SymmetryRelation rightElbow) ∧
    HasLoop @SymmetryRelation (leftElbow.comp swap) ∧ HasLoop @SymmetryRelation leftElbow :=
  ⟨⟨⟨_, _, .cuspInvCusp⟩, _, _, .cuspCuspInv⟩,
    ⟨⟨_, _, .symmetryRInvSymmetryR⟩, _, _, .symmetryRSymmetryRInv⟩,
    ⟨_, _, .symmetryLInvSymmetryL⟩, _, _, .symmetryLSymmetryLInv⟩

/-! ### Weights and models in the integers -/

/-- The point in the symmetric monoidal bicategory of integers: the object `0`. -/
def intObj : PUnit.{2} → GModel.{1} := fun _ => ⟨0⟩

/-- The elbows in the symmetric monoidal bicategory of integers: the right elbow has degree `1`,
the left elbow degree `-1`. -/
def intHom : {a b : FreeMonoidalCategory PUnit.{2}} → BordTwoGen₁ a b →
    (intSym.{1}.evalWord intObj a ⟶ intSym.{1}.evalWord intObj b)
  | _, _, .left => GCell₁.mk (by decide) 1
  | _, _, .right => GCell₁.mk (by decide) (-1)

/-- Weights of the ten generators, for two integers `e` and `t`. For `e = 1`, `t = 0` the weight of
a generator is the Euler characteristic of its surface relative to its source: `1` for the two
discs, `-1` for the two saddles, `0` for the cusps and the symmetry generators. -/
def intWeight (e t : ℤ) : {a b : FreeMonoidalCategory PUnit.{2}} →
    {f g : BinarySentence BordTwoGen₁ a b} → Generator f g → ℤ
  | _, _, _, _, .birth => e + t
  | _, _, _, _, .death => e - t
  | _, _, _, _, .saddle => -e - t
  | _, _, _, _, .cosaddle => -e + t
  | _, _, _, _, .cusp => -t
  | _, _, _, _, .cuspInv => t
  | _, _, _, _, _ => 0

/-- The 2-cell of integers for a generating 2-morphism: its value is the weight `intWeight e t`. -/
def intCell (e t : ℤ) {a b : FreeMonoidalCategory PUnit.{2}}
    {f g : BinarySentence BordTwoGen₁ a b} (x : Generator f g) :
    intSym.{1}.evalSentence intObj intHom f ⟶ intSym.{1}.evalSentence intObj intHom g :=
  cell (by cases x <;> rfl) (intWeight e t x)

/-- Weights are respected by the seventeen relations exactly when the saddle and the cosaddle have
the opposite weights of the birth and the death, the cusps have opposite weights, twice the weight
of the cusp is the weight of the death minus that of the birth, and the symmetry generators have
weight `0`. So the respected weights form a family with two integer parameters. -/
theorem weight_rel_iff
    (w : ∀ {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b},
      Generator f g → ℤ) :
    (∀ {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b}
      (p q : Paragraph @Generator f g), presentation.rel p q → p.weight w = q.weight w) ↔
      w .saddle = -w .birth ∧ w .cosaddle = -w .death ∧ w .cuspInv = -w .cusp ∧
        2 * w .cusp = w .death - w .birth ∧ w .symmetryR = 0 ∧ w .symmetryRInv = 0 ∧
        w .symmetryL = 0 ∧ w .symmetryLInv = 0 := by
  constructor
  · intro hw
    obtain ⟨⟨φ, hφ⟩, ψ, hψ⟩ := exists_isCoherence_cuspFlipCup (G₂ := @Generator)
    have h₁ := hw _ _ (.inl .birthSaddle)
    have h₂ := hw _ _ (.inl .cosaddleDeath)
    have h₃ := hw _ _ (.inl .cuspCuspInv)
    have h₄ := hw _ _ (.inl (.cuspFlipCup φ ψ hφ hψ))
    have h₅ := hw _ _ (.inr .squareR)
    have h₆ := hw _ _ (.inr .squareL)
    have h₇ := hw _ _ (.inr .symmetryRSymmetryRInv)
    have h₈ := hw _ _ (.inr .symmetryLSymmetryLInv)
    simp only [Paragraph.weight_append, Paragraph.weight, Paragraph.Atom.weight, Paragraph.ofSym,
      Paragraph.ofSymInv, Paragraph.weight_of_isCoherence, Paragraph.idCell, hφ, hψ]
      at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ a b f g p q h
    rcases h with h | h <;> cases h <;>
      simp only [Paragraph.weight_append, Paragraph.weight, Paragraph.Atom.weight,
        Paragraph.weight_of_isCoherence, Paragraph.ofSym, Paragraph.ofSymInv,
        Paragraph.idCell, *] <;>
      omega

/-- An integer for each generator. -/
abbrev Weights : Type 1 :=
  ∀ ⦃a b : FreeMonoidalCategory PUnit.{2}⦄ ⦃f g : BinarySentence BordTwoGen₁ a b⦄,
    Generator f g → ℤ

/-- The two sides of every relation of `r` between 1-morphisms from `a` to `b` have the same
weight. -/
def Respects (w : Weights)
    (r : ∀ {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b},
      Paragraph @Generator f g → Paragraph @Generator f g → Prop)
    (a b : FreeMonoidalCategory PUnit.{2}) : Prop :=
  ∀ {f g : BinarySentence BordTwoGen₁ a b} (p q : Paragraph @Generator f g),
    r p q → p.weight (fun {a b f g} => @w a b f g) = q.weight (fun {a b f g} => @w a b f g)

/-- The Morse relations and the swallowtail relation of each elbow. For the weights they say: the
saddle has the opposite weight of the birth, the cosaddle that of the death, and the weights of the
two cusps and of the two generators which turn the elbows cancel. -/
theorem respects_elbow_iff (w : Weights) :
    (Respects w @MorseCuspRelation .unit (pt.tensor pt) ↔
      w .saddle = -w .birth ∧ w .cosaddle = -w .death ∧
        w .cusp + w .cuspInv + w .symmetryRInv + w .symmetryLInv = 0) ∧
    (Respects w @MorseCuspRelation (pt.tensor pt) .unit ↔
      w .saddle = -w .birth ∧ w .cosaddle = -w .death ∧
        w .cusp + w .cuspInv + w .symmetryRInv + w .symmetryLInv = 0) := by
  obtain ⟨⟨φ₁, h₁⟩, φ₂, h₂⟩ := exists_isCoherence_swallowtail (G₂ := @Generator)
  refine ⟨⟨fun hw => ?_, fun hw f g p q h => ?_⟩, ⟨fun hw => ?_, fun hw f g p q h => ?_⟩⟩
  · have k₁ := hw _ _ .birthSaddle
    have k₂ := hw _ _ .deathCosaddle
    have k₃ := hw _ _ (.swallowtailR φ₂ h₂)
    simp only [Paragraph.weight_append, Paragraph.weight, Paragraph.Atom.weight, Paragraph.ofSym,
      Paragraph.ofSymInv, Paragraph.weight_of_isCoherence, Paragraph.idCell, h₂] at k₁ k₂ k₃
    omega
  rotate_left
  · have k₁ := hw _ _ .saddleBirth
    have k₂ := hw _ _ .cosaddleDeath
    have k₃ := hw _ _ (.swallowtailL φ₁ h₁)
    simp only [Paragraph.weight_append, Paragraph.weight, Paragraph.Atom.weight, Paragraph.ofSym,
      Paragraph.ofSymInv, Paragraph.weight_of_isCoherence, Paragraph.idCell, h₁] at k₁ k₂ k₃
    omega
  all_goals
    cases h <;>
    simp only [Paragraph.weight_append, Paragraph.weight, Paragraph.Atom.weight,
      Paragraph.weight_of_isCoherence, Paragraph.ofSym, Paragraph.ofSymInv, Paragraph.idCell, *] <;>
    omega

/-- The cusp inversion relations at the point and the two cusp flip relations. For the weights they
say: the weights of the cusps cancel; and a cosaddle and a cusp have the weight of a saddle and a
cusp, where one of the cusps is turned. -/
theorem respects_cusp_iff (w : Weights) :
    (Respects w @MorseCuspRelation pt pt ↔ w .cuspInv = -w .cusp) ∧
    (Respects w @MorseCuspRelation pt ((pt.tensor pt).tensor pt) ↔
      w .cosaddle + w .cusp = w .saddle + w .cuspInv + w .symmetryRInv + w .symmetryLInv) ∧
    (Respects w @MorseCuspRelation ((pt.tensor pt).tensor pt) pt ↔
      w .cosaddle + w .cusp + w .symmetryR + w .symmetryL = w .saddle + w .cuspInv) := by
  obtain ⟨⟨φ₃, h₃⟩, φ₄, h₄⟩ := exists_isCoherence_cuspFlipCup (G₂ := @Generator)
  obtain ⟨⟨φ₅, h₅⟩, φ₆, h₆⟩ := exists_isCoherence_cuspFlipCap (G₂ := @Generator)
  refine ⟨⟨fun hw => ?_, fun hw f g p q h => ?_⟩, ⟨fun hw => ?_, fun hw f g p q h => ?_⟩,
    ⟨fun hw => ?_, fun hw f g p q h => ?_⟩⟩
  · have k := hw _ _ .cuspCuspInv
    simp only [Paragraph.weight_append, Paragraph.weight, Paragraph.Atom.weight] at k
    omega
  rotate_left
  · have k := hw _ _ (.cuspFlipCup φ₃ φ₄ h₃ h₄)
    simp only [Paragraph.weight_append, Paragraph.weight, Paragraph.Atom.weight,
      Paragraph.weight_of_isCoherence, Paragraph.idCell, h₃, h₄] at k
    omega
  rotate_left
  · have k := hw _ _ (.cuspFlipCap φ₅ φ₆ h₅ h₆)
    simp only [Paragraph.weight_append, Paragraph.weight, Paragraph.Atom.weight,
      Paragraph.weight_of_isCoherence, Paragraph.idCell, h₅, h₆] at k
    omega
  all_goals
    cases h <;>
    simp only [Paragraph.weight_append, Paragraph.weight, Paragraph.Atom.weight,
      Paragraph.weight_of_isCoherence, Paragraph.ofSym, Paragraph.idCell, *] <;>
    omega

/-- The relations of the symmetry generators. For the weights they say: at each elbow the two
symmetry generators have weight `0`, and at the unit object the symmetry generators of the two
elbows have the same weight. -/
theorem respects_symmetry_iff (w : Weights) :
    (Respects w @SymmetryRelation .unit (pt.tensor pt) ↔
      w .symmetryR = 0 ∧ w .symmetryRInv = 0) ∧
    (Respects w @SymmetryRelation (pt.tensor pt) .unit ↔
      w .symmetryL = 0 ∧ w .symmetryLInv = 0) ∧
    (Respects w @SymmetryRelation .unit .unit ↔ w .symmetryL = w .symmetryR) := by
  refine ⟨⟨fun hw => ?_, fun hw f g p q h => ?_⟩, ⟨fun hw => ?_, fun hw f g p q h => ?_⟩,
    ⟨fun hw => ?_, fun hw f g p q h => ?_⟩⟩
  · have k₁ := hw _ _ .symmetryRSymmetryRInv
    have k₂ := hw _ _ .squareR
    simp only [Paragraph.weight_append, Paragraph.weight, Paragraph.Atom.weight, Paragraph.ofSym,
      Paragraph.ofSymInv] at k₁ k₂
    omega
  rotate_left
  · have k₁ := hw _ _ .symmetryLSymmetryLInv
    have k₂ := hw _ _ .squareL
    simp only [Paragraph.weight_append, Paragraph.weight, Paragraph.Atom.weight, Paragraph.ofSym,
      Paragraph.ofSymInv] at k₁ k₂
    omega
  rotate_left
  · have k := hw _ _ .deathSymmetry
    simp only [Paragraph.weight_append, Paragraph.weight, Paragraph.Atom.weight, Paragraph.ofSym]
      at k
    omega
  all_goals
    cases h <;>
    simp only [Paragraph.weight_append, Paragraph.weight, Paragraph.Atom.weight, Paragraph.ofSym,
      Paragraph.ofSymInv, *] <;>
    omega

/-- The model of the presentation in the symmetric monoidal bicategory of integers with parameters
`e` and `t`: the point goes to `0`, the elbows to the 1-cells of degrees `1` and `-1`, and a
generating 2-morphism to the 2-cell whose value is its weight `intWeight e t`. -/
def intModel (e t : ℤ) : presentation.Model intSym.{1} where
  obj := intObj
  hom := intHom
  hom₂ := intCell e t
  rel_eq p q h := by
    have hw := (weight_rel_iff (intWeight e t)).2
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [intWeight] <;> omega) p q h
    exact IntegerModel.hom₂_ext
      ((IntegerModel.val_evalParagraph intObj _ _ (fun _ => rfl) intHom (intCell e t) p).trans
        (hw.trans
          (IntegerModel.val_evalParagraph intObj _ _ (fun _ => rfl) intHom (intCell e t) q).symm))

/-- In a free symmetric monoidal bicategory on the presentation, two paragraphs with the same value
have the same weights. -/
theorem exists_model_weight_eq {F : SymMonBicat.{1, 1, 1}} (h : presentation.IsFree F) :
    ∃ κ : presentation.Model F, ∀ {a b : FreeMonoidalCategory PUnit.{2}}
      {f g : BinarySentence BordTwoGen₁ a b} (p q : Paragraph @Generator f g),
      κ.paragraph p = κ.paragraph q →
        ∀ e t : ℤ, p.weight (intWeight e t) = q.weight (intWeight e t) := by
  obtain ⟨κ, -, -, -, hκ⟩ := h.exists_model
  refine ⟨κ, fun p q hpq e t => ?_⟩
  exact (IntegerModel.val_model_paragraph (intModel e t) p).symm.trans
    ((congrArg val ((hκ p q).1 hpq _ (intModel e t))).trans
      (IntegerModel.val_model_paragraph (intModel e t) q))

/-- A birth followed by a death: a 2-morphism `id₁ ⇒ id₁` whose surface is a sphere. -/
def sphere : Paragraph @Generator (.id .unit) (.id .unit) :=
  (gen .death).append (gen .birth)

/-- A birth followed by a cosaddle and then a saddle between the two strands of the circle
`L ∘ R`: a 2-morphism `id₁ ⇒ L ∘ R` whose surface is a torus with a disc removed. -/
def birthHandle : Paragraph @Generator (.id .unit) (leftElbow.comp rightElbow) :=
  (Paragraph.whiskerLeft leftElbow (.ofSym (.leftUnitComp rightElbow))).append <|
    (Paragraph.whiskerLeft leftElbow
      (((gen .saddle).append (gen .cosaddle)).whiskerRight rightElbow)).append <|
    (Paragraph.whiskerLeft leftElbow (.ofSymInv (.leftUnitComp rightElbow))).append <|
    gen .birth

/-- In a free symmetric monoidal bicategory on the presentation, surfaces with different Euler
characteristics are different: a sphere is not the empty surface, a torus with a disc removed is not
a disc, and the saddles are not inverse to each other in either order. -/
theorem exists_model_ne {F : SymMonBicat.{1, 1, 1}} (h : presentation.IsFree F) :
    ∃ κ : presentation.Model F,
      κ.paragraph sphere ≠ κ.paragraph (.idCell (.id .unit)) ∧
      κ.paragraph birthHandle ≠ κ.paragraph (gen .birth) ∧
      κ.paragraph ((gen .saddle).append (gen .cosaddle)) ≠
        κ.paragraph (.idCell (.id (pt.tensor pt))) ∧
      κ.paragraph ((gen .cosaddle).append (gen .saddle)) ≠
        κ.paragraph (.idCell (rightElbow.comp leftElbow)) := by
  obtain ⟨κ, hκ⟩ := exists_model_weight_eq h
  refine ⟨κ, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
  · have := hκ _ _ e 1 0
    simp only [sphere, birthHandle, Paragraph.weight_append, Paragraph.weight,
      Paragraph.Atom.weight, intWeight, Paragraph.ofSym, Paragraph.ofSymInv] at this
    omega

/-! ### Models -/

/-- Under every model the values of the two cusps are inverse to each other. -/
def cuspIso {N : SymMonBicat.{1, 1, 1}} (κ : presentation.Model N) :
    κ.sentence zigzagOne ≅ κ.sentence (.id pt) where
  hom := κ.hom₂ .cusp
  inv := κ.hom₂ .cuspInv
  hom_inv_id := κ.rel_eq _ _ (.inl .cuspInvCusp)
  inv_hom_id := κ.rel_eq _ _ (.inl .cuspCuspInv)

/-- Under every model the values of the two symmetry generators of the right elbow are inverse to
each other. -/
def symmetryRIso {N : SymMonBicat.{1, 1, 1}} (κ : presentation.Model N) :
    κ.sentence (swap.comp rightElbow) ≅ κ.sentence rightElbow where
  hom := κ.hom₂ .symmetryR
  inv := κ.hom₂ .symmetryRInv
  hom_inv_id := κ.rel_eq _ _ (.inr .symmetryRInvSymmetryR)
  inv_hom_id := κ.rel_eq _ _ (.inr .symmetryRSymmetryRInv)

/-- Under every model the values of the two symmetry generators of the left elbow are inverse to
each other. -/
def symmetryLIso {N : SymMonBicat.{1, 1, 1}} (κ : presentation.Model N) :
    κ.sentence (leftElbow.comp swap) ≅ κ.sentence leftElbow where
  hom := κ.hom₂ .symmetryL
  inv := κ.hom₂ .symmetryLInv
  hom_inv_id := κ.rel_eq _ _ (.inr .symmetryLInvSymmetryL)
  inv_hom_id := κ.rel_eq _ _ (.inr .symmetryLSymmetryLInv)

/-- Under every model the value of the right elbow is left adjoint to the value of the left elbow:
the unit is the value of the birth and the counit the value of the saddle. -/
def adjunctionBirthSaddle {N : SymMonBicat.{1, 1, 1}} (κ : presentation.Model N) :
    Bicategory.Adjunction (κ.hom .left) (κ.hom .right) where
  unit := κ.hom₂ .birth
  counit := κ.hom₂ .saddle
  left_triangle := leftZigzag_eq_of_pasting _ _ (κ.rel_eq _ _ (.inl .birthSaddle))
  right_triangle := rightZigzag_eq_of_pasting _ _ (κ.rel_eq _ _ (.inl .saddleBirth))

/-- Under every model the value of the left elbow is left adjoint to the value of the right elbow:
the unit is the value of the cosaddle and the counit the value of the death. So the two elbows are
adjoint to each other on both sides. -/
def adjunctionCosaddleDeath {N : SymMonBicat.{1, 1, 1}} (κ : presentation.Model N) :
    Bicategory.Adjunction (κ.hom .right) (κ.hom .left) where
  unit := κ.hom₂ .cosaddle
  counit := κ.hom₂ .death
  left_triangle := leftZigzag_eq_of_pasting _ _ (κ.rel_eq _ _ (.inl .cosaddleDeath))
  right_triangle := rightZigzag_eq_of_pasting _ _ (κ.rel_eq _ _ (.inl .deathCosaddle))

/-- A cosaddle after the crossing `β`, and then the symmetry generator of the right elbow. -/
def cosaddleSymmetryR : Paragraph @Generator swap (rightElbow.comp leftElbow) :=
  ((gen .symmetryR).whiskerRight leftElbow).append <|
    (Paragraph.ofSymInv (.assocComp swap rightElbow leftElbow)).append <|
    (Paragraph.whiskerLeft swap (gen .cosaddle)).append <| .ofSymInv (.rightUnitComp swap)

/-- A cosaddle before the crossing `β`, and then the symmetry generator of the left elbow. -/
def cosaddleSymmetryL : Paragraph @Generator swap (rightElbow.comp leftElbow) :=
  (Paragraph.whiskerLeft rightElbow (gen .symmetryL)).append <|
    (Paragraph.ofSym (.assocComp rightElbow leftElbow swap)).append <|
    ((gen .cosaddle).whiskerRight swap).append <| .ofSymInv (.leftUnitComp swap)

/-- The symmetry generators of the two elbows agree under the death by a relation; under every model
they therefore agree after the cosaddle. -/
theorem paragraph_cosaddleSymmetry {N : SymMonBicat.{1, 1, 1}} (κ : presentation.Model N) :
    κ.paragraph cosaddleSymmetryR = κ.paragraph cosaddleSymmetryL :=
  (unit_pasting_iff _ _ _).2 (unit_pasting_of_counit_pasting (adjunctionCosaddleDeath κ) _ _
    ((counit_pasting_iff _ _ _).1 (κ.rel_eq _ _ (.inr .deathSymmetry))))

/-! ### Comparison with the presentation with four cusps -/

section Comparison

variable {N : SymMonBicat.{1, 1, 1}} {o : PUnit.{2} → N.carrier}
  {m : ∀ {a b : FreeMonoidalCategory PUnit.{2}}, BordTwoGen₁ a b →
    (N.evalWord o a ⟶ N.evalWord o b)}
  (t : ∀ {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b},
    Generator f g → (N.evalSentence o m f ⟶ N.evalSentence o m g))

/-- Values of the generators of `Bordism.bordTwoUnorientedComputad`, from values `t` of those of
`presentation` and values `x`, `y` of the two cusps at the second zig-zag. -/
def oldValue (x : N.evalSentence o m zigzagTwo ⟶ N.evalSentence o m (.id pt))
    (y : N.evalSentence o m (.id pt) ⟶ N.evalSentence o m zigzagTwo) :
    {a b : FreeMonoidalCategory PUnit.{2}} → {f g : BinarySentence BordTwoGen₁ a b} →
    BordTwoUnorientedGen₂ f g → (N.evalSentence o m f ⟶ N.evalSentence o m g)
  | _, _, _, _, .birth => t .birth
  | _, _, _, _, .death => t .death
  | _, _, _, _, .saddle => t .saddle
  | _, _, _, _, .cosaddle => t .cosaddle
  | _, _, _, _, .cusp₁ => t .cusp
  | _, _, _, _, .cusp₁Inv => t .cuspInv
  | _, _, _, _, .cusp₂ => x
  | _, _, _, _, .cusp₂Inv => y
  | _, _, _, _, .symmetryR => t .symmetryR
  | _, _, _, _, .symmetryL => t .symmetryL

/-- The paragraph which turns both elbows of the first zig-zag. -/
abbrev twist : Paragraph @Generator zigzagOne zigzagOneTwisted :=
  Paragraph.whiskerLeft _ (.hcomp ((gen .symmetryLInv).tensor (.idCell (.id pt)))
    (.whiskerLeft _ (.whiskerRight (.tensor (.idCell (.id pt)) (gen .symmetryRInv)) _)))

/-- The values of the two symmetry generators of each elbow are inverse to each other. -/
structure SymmetriesInverse : Prop where
  inv_right : t .symmetryRInv ≫ t .symmetryR = 𝟙 _
  right_inv : t .symmetryR ≫ t .symmetryRInv = 𝟙 _
  inv_left : t .symmetryLInv ≫ t .symmetryL = 𝟙 _
  left_inv : t .symmetryL ≫ t .symmetryLInv = 𝟙 _

/-- The turned cusp and its inverse are inverse to each other if the cusps are and the symmetry
generators of each elbow are. -/
def turnedCuspIso (c₁ : t .cuspInv ≫ t .cusp = 𝟙 _) (c₂ : t .cusp ≫ t .cuspInv = 𝟙 _)
    (hs : SymmetriesInverse t) :
    N.evalSentence o m (.id pt) ≅ N.evalSentence o m zigzagOneTwisted where
  hom := N.evalParagraph o m t turnedCuspInv
  inv := N.evalParagraph o m t turnedCusp
  hom_inv_id := by
    have u : N.evalParagraph o m t twist ≫
        N.evalParagraph o m t (zigzagOneUntwist (gen .symmetryL) (gen .symmetryR)) = 𝟙 _ :=
      hcomp_comp_hcomp_eq_id (hcomp_comp_hcomp_eq_id (hcomp_comp_hcomp_eq_id
        (hcomp_comp_hcomp_eq_id (Category.comp_id _)
          (tensorMap₂_comp_tensorMap₂_eq_id _ (Category.comp_id _) hs.inv_right))
            (Category.comp_id _)) (tensorMap₂_comp_tensorMap₂_eq_id _ hs.inv_left
              (Category.comp_id _))) (Category.comp_id _)
    rw [N.evalParagraph_append, N.evalParagraph_append, Category.assoc,
      ← Category.assoc (N.evalParagraph o m t twist), u, Category.id_comp]
    exact c₁
  inv_hom_id := by
    have u : N.evalParagraph o m t (zigzagOneUntwist (gen .symmetryL) (gen .symmetryR)) ≫
        N.evalParagraph o m t twist = 𝟙 _ :=
      hcomp_comp_hcomp_eq_id (hcomp_comp_hcomp_eq_id (hcomp_comp_hcomp_eq_id
        (hcomp_comp_hcomp_eq_id (Category.comp_id _)
          (tensorMap₂_comp_tensorMap₂_eq_id _ (Category.comp_id _) hs.right_inv))
            (Category.comp_id _)) (tensorMap₂_comp_tensorMap₂_eq_id _ hs.left_inv
              (Category.comp_id _))) (Category.comp_id _)
    have c : N.evalParagraph o m t (gen .cusp) ≫ N.evalParagraph o m t (gen .cuspInv) = 𝟙 _ := c₂
    rw [N.evalParagraph_append, N.evalParagraph_append, Category.assoc,
      ← Category.assoc (N.evalParagraph o m t (gen .cusp)), c, Category.id_comp, u]

/-- The values `t` satisfy the relations of the presentation. -/
abbrev IsModel : Prop :=
  ∀ {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b}
    (p q : Paragraph @Generator f g), presentation.rel p q →
      N.evalParagraph o m t p = N.evalParagraph o m t q

/-- The values `s` satisfy the relations of `Bordism.bordTwoUnorientedComputad`. -/
abbrev IsOldModel
    (s : ∀ {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b},
      BordTwoUnorientedGen₂ f g → (N.evalSentence o m f ⟶ N.evalSentence o m g)) : Prop :=
  ∀ {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b}
    (p q : Paragraph @BordTwoUnorientedGen₂ f g), bordTwoUnorientedComputad.rel p q →
      N.evalParagraph o m s p = N.evalParagraph o m s q

/-- The values `t` and `s` agree at the eight generators which the two presentations share. -/
abbrev Agree
    (s : ∀ {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b},
      BordTwoUnorientedGen₂ f g → (N.evalSentence o m f ⟶ N.evalSentence o m g)) : Prop :=
  s .birth = t .birth ∧ s .death = t .death ∧ s .saddle = t .saddle ∧ s .cosaddle = t .cosaddle ∧
    s .cusp₁ = t .cusp ∧ s .cusp₁Inv = t .cuspInv ∧ s .symmetryR = t .symmetryR ∧
    s .symmetryL = t .symmetryL

/-- Values which agree with `t` are given by `t` and the two cusps at the second zig-zag. -/
theorem eq_oldValue
    (s : ∀ {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b},
      BordTwoUnorientedGen₂ f g → (N.evalSentence o m f ⟶ N.evalSentence o m g))
    (h : Agree t s) : @s = @oldValue N o m t (s .cusp₂) (s .cusp₂Inv) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  funext a b f g e
  cases e <;> first | rfl | assumption

variable {t}

/-- Under the relations the turned cusp and its inverse are inverse to each other. -/
def IsModel.turnedCuspIso (h : IsModel t) :
    N.evalSentence o m (.id pt) ≅ N.evalSentence o m zigzagOneTwisted :=
  UnorientedBordism.turnedCuspIso t (h _ _ (.inl .cuspCuspInv)) (h _ _ (.inl .cuspInvCusp))
    ⟨h _ _ (.inr .symmetryRSymmetryRInv), h _ _ (.inr .symmetryRInvSymmetryR),
      h _ _ (.inr .symmetryLSymmetryLInv), h _ _ (.inr .symmetryLInvSymmetryL)⟩

/-- The second cusp, as an isomorphism: the turned cusp, before it a coherence paragraph `χ` from
the second zig-zag. -/
def IsModel.secondCusp (h : IsModel t) {χ : Paragraph @Generator zigzagTwo zigzagOneTwisted}
    {χ' : Paragraph @Generator zigzagOneTwisted zigzagTwo}
    (hχ : N.evalParagraph o m t χ ≫ N.evalParagraph o m t χ' = 𝟙 _ ∧
      N.evalParagraph o m t χ' ≫ N.evalParagraph o m t χ = 𝟙 _) :
    N.evalSentence o m (.id pt) ≅ N.evalSentence o m zigzagTwo :=
  h.turnedCuspIso ≪≫ ⟨N.evalParagraph o m t χ', N.evalParagraph o m t χ, hχ.2, hχ.1⟩

/-- By the swallowtail relation the cusps are an adjoint equivalence, so the turned zig-zag has no
coherence automorphism but the identity: the relations do not depend on the choice of coherence
paragraphs. -/
theorem IsModel.evalParagraph_turned (h : IsModel t)
    (θ : Paragraph @Generator zigzagOneTwisted zigzagOneTwisted) (hθ : θ.IsCoherence) :
    N.evalParagraph o m t θ = 𝟙 _ := by
  obtain ⟨φ, hφ⟩ := (exists_isCoherence_swallowtail (G₂ := @Generator)).1
  have h₁ := h _ _ (.inl (.swallowtailL φ hφ))
  have h₂ := h _ _ (.inl (.swallowtailL
    (φ.append (.whiskerLeft leftElbow (.tensor (.idCell (.id pt)) θ)))
    ((Paragraph.isCoherence_append _ _).2 ⟨hφ, trivial, trivial, hθ⟩)))
  obtain ⟨χ, hχ⟩ := CoherenceQuotient.exists_isCoherence_zigzagTwo_braid
    (G₂ := @Generator) leftElbow rightElbow
  obtain ⟨χ', -, hχ'⟩ := exists_isCoherence_inverse.{1, 1, 1, 1} χ hχ
  replace hχ' := hχ' N o m t
  have c₁ : t .cuspInv ≫ t .cusp = 𝟙 _ := h _ _ (.inl .cuspCuspInv)
  have c₂ : t .cusp ≫ t .cuspInv = 𝟙 _ := h _ _ (.inl .cuspInvCusp)
  have i₁ : IsIso (t .cusp) := ⟨t .cuspInv, c₂, c₁⟩
  have i₂ : IsIso (tensorMap₂ N.monoidal.tensor (t .cusp) (𝟙 (𝟙 (N.evalWord o pt)))) :=
    isIso_tensorMap₂ _ _ _
  have i₃ : IsIso (N.evalParagraph o m t φ) := N.isIso_evalParagraph_of_isCoherence o m t φ hφ
  have e₀ : N.evalParagraph o m t (θ.append turnedCuspInv) =
      N.evalParagraph o m t turnedCuspInv ≫ N.evalParagraph o m t θ :=
    N.evalParagraph_append o m t _ _
  have h₃ := h₂.trans h₁.symm
  rw [N.evalParagraph_append_append, N.evalParagraph_append_append, N.evalParagraph_append,
    ← Category.assoc, ← evalParagraph_whiskerLeft_tensor_append] at h₃
  have h₄ := whiskerRight_eq_of_pasting_eq (m .right) (N.evalParagraph o m t φ) i₃
    (tensorMap₂ N.monoidal.tensor (t .cusp) (𝟙 (𝟙 (N.evalWord o pt)))) i₂ h₃
  have h₅ := N.whiskerRight_eq_of_tensor_whiskerRight_eq (A := N.evalWord o pt)
    (m .left) (m .right) h₄
  have h₆ := eq_of_whiskerRight_eq_of_iso (h.secondCusp hχ') h₅
  rw [← Category.id_comp (N.evalParagraph o m t θ), ← h.turnedCuspIso.inv_hom_id, Category.assoc]
  refine (congrArg (_ ≫ ·) e₀.symm).trans ?_
  exact congrArg (_ ≫ ·) h₆

/-- Values which satisfy the relations of the presentation extend to values which satisfy those of
`Bordism.bordTwoUnorientedComputad`: the second cusp is the turned cusp. -/
theorem IsModel.exists_isOldModel (h : IsModel t) : ∃ x y, IsOldModel (oldValue t x y) := by
  obtain ⟨χ, hχ⟩ := CoherenceQuotient.exists_isCoherence_zigzagTwo_braid
    (G₂ := @Generator) leftElbow rightElbow
  obtain ⟨χ', hχ', ic⟩ := exists_isCoherence_inverse.{1, 1, 1, 1} χ hχ
  replace ic := ic N o m t
  have hx : N.evalParagraph o m t (turnedCusp.append χ) =
      N.evalParagraph o m t χ ≫ N.evalParagraph o m t turnedCusp := N.evalParagraph_append o m t _ _
  have hy : N.evalParagraph o m t (χ'.append turnedCuspInv) =
      N.evalParagraph o m t turnedCuspInv ≫ N.evalParagraph o m t χ' :=
    N.evalParagraph_append o m t _ _
  let x := N.evalParagraph o m t (turnedCusp.append χ)
  let y := N.evalParagraph o m t (χ'.append turnedCuspInv)
  refine ⟨x, y, fun {a b f g} p q hpq => ?_⟩
  rcases hpq with hpq | hpq
  · cases hpq with
    | birthSaddle => exact h _ _ (.inl .birthSaddle)
    | saddleBirth => exact h _ _ (.inl .saddleBirth)
    | cosaddleDeath => exact h _ _ (.inl .cosaddleDeath)
    | deathCosaddle => exact h _ _ (.inl .deathCosaddle)
    | cuspInv₁ => exact h _ _ (.inl .cuspCuspInv)
    | invCusp₁ => exact h _ _ (.inl .cuspInvCusp)
    | cuspInv₂ => exact (congrArg₂ (· ≫ ·) hy hx).trans (h.secondCusp ic).hom_inv_id
    | invCusp₂ => exact (congrArg₂ (· ≫ ·) hx hy).trans (h.secondCusp ic).inv_hom_id
    | swallowtailL φ hφ =>
      obtain ⟨ψ, hψ, e⟩ := exists_isCoherence_of_family.{1, 1, 1, 1} @Generator φ hφ
      have k := h _ _ (.inl (.swallowtailL
        (ψ.append (.whiskerLeft leftElbow (.tensor (.idCell (.id pt)) χ')))
        ((Paragraph.isCoherence_append _ _).2 ⟨hψ, trivial, trivial, hχ'⟩)))
      rw [N.evalParagraph_append_append, N.evalParagraph_append, ← Category.assoc,
        ← evalParagraph_whiskerLeft_tensor_append, e N o m (oldValue t x y) t] at k
      exact (N.evalParagraph_append_append _ _ _ _ _ _).trans k
    | swallowtailR φ hφ =>
      obtain ⟨ψ, hψ, e⟩ := exists_isCoherence_of_family.{1, 1, 1, 1} @Generator φ hφ
      have k := h _ _ (.inl (.swallowtailR
        (ψ.append (.whiskerRight (.tensor χ' (.idCell (.id pt))) rightElbow))
        ((Paragraph.isCoherence_append _ _).2 ⟨hψ, ⟨hχ', trivial⟩, trivial⟩)))
      rw [N.evalParagraph_append_append, N.evalParagraph_append, ← Category.assoc,
        ← evalParagraph_whiskerRight_append_tensor, e N o m (oldValue t x y) t] at k
      exact (N.evalParagraph_append_append _ _ _ _ _ _).trans k
    | cuspFlipCup φ ψ hφ hψ =>
      obtain ⟨φ', hφ', eφ⟩ := exists_isCoherence_of_family.{1, 1, 1, 1} @Generator φ hφ
      obtain ⟨ψ', hψ', eψ⟩ := exists_isCoherence_of_family.{1, 1, 1, 1} @Generator ψ hψ
      have k := h _ _ (.inl (.cuspFlipCup φ' (ψ'.append (.whiskerLeft _ χ')) hφ'
        ((Paragraph.isCoherence_append _ _).2 ⟨hψ', trivial, hχ'⟩)))
      rw [N.evalParagraph_append_append, N.evalParagraph_append_append,
        N.evalParagraph_append o m t ψ', ← Category.assoc, ← evalParagraph_whiskerLeft_append,
        eφ N o m (oldValue t x y) t, eψ N o m (oldValue t x y) t] at k
      refine (N.evalParagraph_append_append _ _ _ _ _ _).trans (Eq.trans ?_
        (N.evalParagraph_append_append _ _ _ _ _ _).symm)
      exact k
    | cuspFlipCap φ ψ hφ hψ =>
      obtain ⟨φ', hφ', eφ⟩ := exists_isCoherence_of_family.{1, 1, 1, 1} @Generator φ hφ
      obtain ⟨ψ', hψ', eψ⟩ := exists_isCoherence_of_family.{1, 1, 1, 1} @Generator ψ hψ
      have k := h _ _ (.inl (.cuspFlipCap ((χ.whiskerRight _).append φ') ψ'
        ((Paragraph.isCoherence_append _ _).2 ⟨⟨hχ, trivial⟩, hφ'⟩) hψ'))
      rw [N.evalParagraph_append_append, N.evalParagraph_append_append,
        N.evalParagraph_append o m t _ φ', ← Category.assoc, Category.assoc,
        ← evalParagraph_whiskerRight_append, eφ N o m (oldValue t x y) t,
        eψ N o m (oldValue t x y) t] at k
      refine (N.evalParagraph_append_append _ _ _ _ _ _).trans (Eq.trans ?_
        (N.evalParagraph_append_append _ _ _ _ _ _).symm)
      exact k
  · cases hpq with
    | squareR => exact h _ _ (.inr .squareR)
    | squareL => exact h _ _ (.inr .squareL)
    | deathSymmetry => exact h _ _ (.inr .deathSymmetry)
    | symmetryCosaddle => exact (unit_pasting_iff _ _ _).2 (unit_pasting_of_counit_pasting
        ⟨t .cosaddle, t .death, leftZigzag_eq_of_pasting _ _ (h _ _ (.inl .cosaddleDeath)),
          rightZigzag_eq_of_pasting _ _ (h _ _ (.inl .deathCosaddle))⟩ _ _
        ((counit_pasting_iff _ _ _).1 (h _ _ (.inr .deathSymmetry))))
    | cuspSymmetry φ hφ =>
      obtain ⟨φ', hφ', e⟩ := exists_isCoherence_of_family.{1, 1, 1, 1} @Generator φ hφ
      have k := h.evalParagraph_turned (φ'.append χ')
        ((Paragraph.isCoherence_append _ _).2 ⟨hφ', hχ'⟩)
      rw [N.evalParagraph_append] at k
      have k' : N.evalParagraph o m t χ = N.evalParagraph o m (oldValue t x y) φ := by
        rw [← e N o m (oldValue t x y) t, ← Category.comp_id (N.evalParagraph o m t χ), ← k,
          ← Category.assoc, ic.1, Category.id_comp]
      refine Eq.trans ?_ (N.evalParagraph_append_append _ _ _ _ _ _).symm
      refine hx.trans ((congrArg₂ (· ≫ ·) k' (N.evalParagraph_append o m t _ _)).trans ?_)
      exact (Category.assoc _ _ _).symm

/-- In values which satisfy the relations of `Bordism.bordTwoUnorientedComputad` the second cusp is
the turned cusp, before it a coherence paragraph from the second zig-zag. -/
theorem IsOldModel.eq_turnedCusp {x : N.evalSentence o m zigzagTwo ⟶ N.evalSentence o m (.id pt)}
    {y : N.evalSentence o m (.id pt) ⟶ N.evalSentence o m zigzagTwo}
    (h : IsOldModel (oldValue t x y))
    {χ : Paragraph @BordTwoUnorientedGen₂ zigzagTwo zigzagOneTwisted} (hχ : χ.IsCoherence) :
    x = N.evalParagraph o m (oldValue t x y) χ ≫ N.evalParagraph o m t turnedCusp := by
  refine (h _ _ (.inr (.cuspSymmetry χ hχ))).trans
    ((N.evalParagraph_append_append _ _ _ _ _ _).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (N.evalParagraph_append o m t (gen .cusp)
    (zigzagOneUntwist (gen .symmetryL) (gen .symmetryR))).symm)

/-- Values which satisfy the relations of `Bordism.bordTwoUnorientedComputad`, and in which the
symmetry generators have inverses, satisfy the relations of the presentation. -/
theorem IsOldModel.isModel {c : N.evalSentence o m zigzagTwo ≅ N.evalSentence o m (.id pt)}
    (h : IsOldModel (oldValue t c.hom c.inv)) (hs : SymmetriesInverse t) : IsModel t := by
  intro a b f g p q hpq
  obtain ⟨χ, hχ⟩ := CoherenceQuotient.exists_isCoherence_zigzagTwo_braid
    (G₂ := @BordTwoUnorientedGen₂) leftElbow rightElbow
  obtain ⟨χ', hχ', ic⟩ := exists_isCoherence_inverse.{1, 1, 1, 1} χ hχ
  replace ic := ic N o m (oldValue t c.hom c.inv)
  have hT := (turnedCuspIso t (h _ _ (.inl .cuspInv₁)) (h _ _ (.inl .invCusp₁)) hs).inv_hom_id
  have hx := h.eq_turnedCusp hχ
  have hc := c.inv_hom_id
  have ky : N.evalParagraph o m (oldValue t c.hom c.inv) (χ.append (BordTwo.gen .cusp₂Inv)) =
      N.evalParagraph o m t turnedCuspInv := by
    rw [hx] at hc
    exact (N.evalParagraph_append _ _ _ _ _).trans (comp_eq_of_inverse hc hT)
  have kx : N.evalParagraph o m (oldValue t c.hom c.inv) ((BordTwo.gen .cusp₂).append χ') =
      N.evalParagraph o m t turnedCusp := by
    refine (N.evalParagraph_append _ _ _ _ _).trans ((congrArg (_ ≫ ·) hx).trans ?_)
    rw [← Category.assoc, ic.2, Category.id_comp]
  rcases hpq with hpq | hpq
  · cases hpq with
    | birthSaddle => exact h _ _ (.inl .birthSaddle)
    | saddleBirth => exact h _ _ (.inl .saddleBirth)
    | cosaddleDeath => exact h _ _ (.inl .cosaddleDeath)
    | deathCosaddle => exact h _ _ (.inl .deathCosaddle)
    | cuspCuspInv => exact h _ _ (.inl .cuspInv₁)
    | cuspInvCusp => exact h _ _ (.inl .invCusp₁)
    | swallowtailL φ hφ =>
      obtain ⟨ψ, hψ, e⟩ := exists_isCoherence_of_family.{1, 1, 1, 1} @BordTwoUnorientedGen₂ φ hφ
      have k := h _ _ (.inl (.swallowtailL
        (ψ.append (.whiskerLeft leftElbow (.tensor (.idCell (.id pt)) χ)))
        ((Paragraph.isCoherence_append _ _).2 ⟨hψ, trivial, trivial, hχ⟩)))
      rw [N.evalParagraph_append_append, N.evalParagraph_append, ← Category.assoc,
        ← evalParagraph_whiskerLeft_tensor_append, e N o m t] at k
      refine (N.evalParagraph_append_append _ _ _ _ _ _).trans (Eq.trans ?_ k)
      exact congrArg (fun z => ((tensorMap₂ N.monoidal.tensor (𝟙 _) z ▷ _ ≫ _ ◁ 𝟙 _) ≫ _) ≫ _)
        ky.symm
    | swallowtailR φ hφ =>
      obtain ⟨ψ, hψ, e⟩ := exists_isCoherence_of_family.{1, 1, 1, 1} @BordTwoUnorientedGen₂ φ hφ
      have k := h _ _ (.inl (.swallowtailR
        (ψ.append (.whiskerRight (.tensor χ (.idCell (.id pt))) rightElbow))
        ((Paragraph.isCoherence_append _ _).2 ⟨hψ, ⟨hχ, trivial⟩, trivial⟩)))
      rw [N.evalParagraph_append_append, N.evalParagraph_append, ← Category.assoc,
        ← evalParagraph_whiskerRight_append_tensor, e N o m t] at k
      refine (N.evalParagraph_append_append _ _ _ _ _ _).trans (Eq.trans ?_ k)
      exact congrArg (fun z => ((𝟙 _ ▷ _ ≫ _ ◁ tensorMap₂ N.monoidal.tensor z (𝟙 _)) ≫ _) ≫ _)
        ky.symm
    | cuspFlipCup φ ψ hφ hψ =>
      obtain ⟨φ', hφ', eφ⟩ := exists_isCoherence_of_family.{1, 1, 1, 1} @BordTwoUnorientedGen₂ φ hφ
      obtain ⟨ψ', hψ', eψ⟩ := exists_isCoherence_of_family.{1, 1, 1, 1} @BordTwoUnorientedGen₂ ψ hψ
      have k := h _ _ (.inl (.cuspFlipCup φ' (ψ'.append (.whiskerLeft _ χ)) hφ'
        ((Paragraph.isCoherence_append _ _).2 ⟨hψ', trivial, hχ⟩)))
      rw [N.evalParagraph_append_append, N.evalParagraph_append_append,
        N.evalParagraph_append o m _ ψ', ← Category.assoc, ← evalParagraph_whiskerLeft_append,
        eφ N o m t, eψ N o m t] at k
      refine (N.evalParagraph_append_append _ _ _ _ _ _).trans (k.trans (Eq.trans ?_
        (N.evalParagraph_append_append _ _ _ _ _ _).symm))
      exact congrArg (fun z => ((z ▷ _ ≫ _ ◁ 𝟙 _) ≫ _) ≫ _) ky
    | cuspFlipCap φ ψ hφ hψ =>
      obtain ⟨φ', hφ', eφ⟩ := exists_isCoherence_of_family.{1, 1, 1, 1} @BordTwoUnorientedGen₂ φ hφ
      obtain ⟨ψ', hψ', eψ⟩ := exists_isCoherence_of_family.{1, 1, 1, 1} @BordTwoUnorientedGen₂ ψ hψ
      have k := h _ _ (.inl (.cuspFlipCap ((χ'.whiskerRight _).append φ') ψ'
        ((Paragraph.isCoherence_append _ _).2 ⟨⟨hχ', trivial⟩, hφ'⟩) hψ'))
      rw [N.evalParagraph_append_append, N.evalParagraph_append_append,
        N.evalParagraph_append o m _ _ φ', ← Category.assoc, Category.assoc,
        ← evalParagraph_whiskerRight_append, eφ N o m t, eψ N o m t] at k
      refine (N.evalParagraph_append_append _ _ _ _ _ _).trans (Eq.trans
        (congrArg (fun z => _ ≫ (𝟙 _ ▷ _ ≫ _ ◁ z)) kx.symm) (k.trans (Eq.symm ?_)))
      exact N.evalParagraph_append_append o m t _ _ _
  · cases hpq with
    | symmetryRSymmetryRInv => exact hs.inv_right
    | symmetryRInvSymmetryR => exact hs.right_inv
    | symmetryLSymmetryLInv => exact hs.inv_left
    | symmetryLInvSymmetryL => exact hs.left_inv
    | squareR => exact h _ _ (.inr .squareR)
    | squareL => exact h _ _ (.inr .squareL)
    | deathSymmetry => exact h _ _ (.inr .deathSymmetry)

/-- **The two presentations have the same models.** Values of the ten generators which satisfy the
seventeen relations extend in exactly one way to values of the generators of
`Bordism.bordTwoUnorientedComputad` which satisfy its relations. -/
theorem IsModel.existsUnique_isOldModel (h : IsModel t) :
    ∃! s : ∀ {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b},
      BordTwoUnorientedGen₂ f g → (N.evalSentence o m f ⟶ N.evalSentence o m g),
      IsOldModel s ∧ Agree t s := by
  obtain ⟨x, y, hxy⟩ := h.exists_isOldModel
  refine ⟨@oldValue N o m t x y, ⟨hxy, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun s hs => ?_⟩
  have e := eq_oldValue t s hs.2
  have hs₁ : IsOldModel (oldValue t (s .cusp₂) (s .cusp₂Inv)) := e ▸ hs.1
  obtain ⟨χ, hχ⟩ := CoherenceQuotient.exists_isCoherence_zigzagTwo_braid
    (G₂ := @BordTwoUnorientedGen₂) leftElbow rightElbow
  have hx : s .cusp₂ = x := (hs₁.eq_turnedCusp hχ).trans
    ((congrArg (· ≫ _) (N.evalParagraph_eq_of_isCoherence o m _ _ χ hχ)).trans
      (hxy.eq_turnedCusp hχ).symm)
  have h₁ : s .cusp₂Inv ≫ s .cusp₂ = 𝟙 _ := hs₁ _ _ (.inl .cuspInv₂)
  have h₂ : x ≫ y = 𝟙 _ := hxy _ _ (.inl .invCusp₂)
  have hy : s .cusp₂Inv = y := by
    rw [← Category.comp_id (s .cusp₂Inv), ← h₂, ← hx, ← Category.assoc, h₁, Category.id_comp]
  exact e.trans (congrArg₂ (fun x y => @oldValue N o m t x y) hx hy)

/-- Values of the ten generators, from values `s` of those of `Bordism.bordTwoUnorientedComputad`
and values `x`, `y` of the inverses of its two symmetry generators. -/
def newValue
    (s : ∀ {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b},
      BordTwoUnorientedGen₂ f g → (N.evalSentence o m f ⟶ N.evalSentence o m g))
    (x : N.evalSentence o m rightElbow ⟶ N.evalSentence o m (swap.comp rightElbow))
    (y : N.evalSentence o m leftElbow ⟶ N.evalSentence o m (leftElbow.comp swap)) :
    {a b : FreeMonoidalCategory PUnit.{2}} → {f g : BinarySentence BordTwoGen₁ a b} →
    Generator f g → (N.evalSentence o m f ⟶ N.evalSentence o m g)
  | _, _, _, _, .birth => s .birth
  | _, _, _, _, .death => s .death
  | _, _, _, _, .saddle => s .saddle
  | _, _, _, _, .cosaddle => s .cosaddle
  | _, _, _, _, .cusp => s .cusp₁
  | _, _, _, _, .cuspInv => s .cusp₁Inv
  | _, _, _, _, .symmetryR => s .symmetryR
  | _, _, _, _, .symmetryRInv => x
  | _, _, _, _, .symmetryL => s .symmetryL
  | _, _, _, _, .symmetryLInv => y

/-- Values of the generators of `Bordism.bordTwoUnorientedComputad` which satisfy its relations come
from exactly one family of values of the ten generators which satisfies the seventeen relations. -/
theorem IsOldModel.existsUnique_isModel
    {s : ∀ {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b},
      BordTwoUnorientedGen₂ f g → (N.evalSentence o m f ⟶ N.evalSentence o m g)}
    (h : IsOldModel s) :
    ∃! t : ∀ {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b},
      Generator f g → (N.evalSentence o m f ⟶ N.evalSentence o m g), IsModel t ∧ Agree t s := by
  have iR : IsIso (s .symmetryR) :=
    isIso_of_whiskerRight_comp_eq_pasting _ _ (h _ _ (.inr .squareR))
  have iL : IsIso (s .symmetryL) :=
    isIso_of_whiskerLeft_comp_eq_pasting _ _ (h _ _ (.inr .squareL))
  have e := eq_oldValue (newValue s (inv (s .symmetryR)) (inv (s .symmetryL))) s
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨@newValue N o m s (inv (s .symmetryR)) (inv (s .symmetryL)),
    ⟨IsOldModel.isModel
      (c := ⟨s .cusp₂, s .cusp₂Inv, h _ _ (.inl .invCusp₂), h _ _ (.inl .cuspInv₂)⟩) (e ▸ h)
      ⟨IsIso.inv_hom_id (s .symmetryR), IsIso.hom_inv_id (s .symmetryR),
        IsIso.inv_hom_id (s .symmetryL), IsIso.hom_inv_id (s .symmetryL)⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro t ⟨ht, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
  have hR : t .symmetryRInv = inv (s .symmetryR) := by
    refine (IsIso.inv_eq_of_inv_hom_id ?_).symm
    exact (congrArg (_ ≫ ·) h₇).trans (ht _ _ (.inr .symmetryRSymmetryRInv))
  have hL : t .symmetryLInv = inv (s .symmetryL) := by
    refine (IsIso.inv_eq_of_inv_hom_id ?_).symm
    exact (congrArg (_ ≫ ·) h₈).trans (ht _ _ (.inr .symmetryLSymmetryLInv))
  funext a b f g x
  cases x
  exacts [h₁.symm, h₂.symm, h₃.symm, h₄.symm, h₅.symm, h₆.symm, h₇.symm, hR, h₈.symm, hL]

end Comparison

end FurtherNotions.UnorientedBordism
