import Canon.InfinityCat.ExtensionSquare
import Canon.InfinityCat.ExchangeMap.Sanity
import Canon.Lemmas.HigherCat.TwoCocyclesKan
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.PrTensor.IndObjects

/-!
# Tests of extensions of squares of functors

Between infinity-categories a transformation extends the transformation of a square exactly when
the four identifications are invertible and the two pastings of 2-cells agree in the homotopy
2-category.  It is not enough that they agree at every object: on the classifying space of the
group of order two some automorphism of a constant functor to `K(ℤ/2, 2)` extends the identity at
every object, but not the identity.

Between categories the condition says that the two natural transformations agree through the
identifications.  Each square extends in exactly one way from a category to its Ind-category if the
extension starts at a functor that preserves filtered colimits, and it extends itself along
identities.  An extension is unique along an essentially surjective corner, but not in general.
Another transformation with the same ends need not be an extension, and identifications that are
not invertible do not count.

For any simplicial sets the four functors of an extension extend the given ones up to natural
equivalence, and edges lead from one side of each square to the other.
-/

namespace InfinityCat.ExtensionSquareSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat.ExchangeMapSanity (eq_comp_of_prism)

universe v u w

section SimplicialSets

variable {A B C D A' B' C' D' : SSet.{u}} {jA : A ⟶ A'} {jB : B ⟶ B'} {jC : C ⟶ C'} {jD : D ⟶ D'}
  {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ C} {d : C ⟶ D} {a' : A' ⟶ B'} {b' : B' ⟶ D'} {c' : A' ⟶ C'}
  {d' : C' ⟶ D'} {θa : A ⊗ Δ[1] ⟶ B'} {θb : B ⊗ Δ[1] ⟶ D'} {θc : A ⊗ Δ[1] ⟶ C'}
  {θd : C ⊗ Δ[1] ⟶ D'} {β : A ⊗ Δ[1] ⟶ D} {α : A' ⊗ Δ[1] ⟶ D'}
  (h : IsExtensionOfSquare jA jB jC jD a b c d a' b' c' d' θa θb θc θd β α)

include h

/-- **The four functors are extended**, up to natural equivalence. -/
theorem areNaturallyEquivalent_of_isExtensionOfSquare :
    (AreNaturallyEquivalent (jA ≫ a') (a ≫ jB) ∧ AreNaturallyEquivalent (jB ≫ b') (b ≫ jD)) ∧
      AreNaturallyEquivalent (jA ≫ c') (c ≫ jC) ∧ AreNaturallyEquivalent (jC ≫ d') (d ≫ jD) :=
  ⟨⟨⟨_, h.1⟩, _, h.2.1⟩, ⟨_, h.2.2.1⟩, _, h.2.2.2.1⟩

/-- Edges lead from one side of each of the two squares to the other. -/
theorem nonempty_edge_of_isExtensionOfSquare :
    (∀ x : A _⦋0⦌, Nonempty (Edge (b.app _ (a.app _ x)) (d.app _ (c.app _ x)))) ∧
      ∀ x : A' _⦋0⦌, Nonempty (Edge (b'.app _ (a'.app _ x)) (d'.app _ (c'.app _ x))) := by
  obtain ⟨-, -, -, -, hβ, hα, -⟩ := h
  exact ⟨fun x => ⟨componentEdge β hβ.1 hβ.2 x⟩, fun x => ⟨componentEdge α hα.1 hα.2 x⟩⟩

end SimplicialSets

section InfinityCategories

open Bicategory

variable {X Y : SSet.QCat.{u}}

/-- The hom-categories of the homotopy 2-category of infinity-categories. -/
local instance homCategory (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) :=
  Bicategory.homCategory X Y

/-- The transformations from `f` to `g`. -/
abbrev Trans (f g : X ⟶ Y) : Type u :=
  {h : X.obj ⊗ Δ[1] ⟶ Y.obj // ι₀ ≫ h = f.hom ∧ ι₁ ≫ h = g.hom}

/-- The 2-cell of a transformation in the homotopy 2-category of infinity-categories. -/
noncomputable abbrev cell {f g : X ⟶ Y} (h : Trans f g) : f ⟶ g :=
  TwoCells.twoCell h.1 h.2.1 h.2.2

/-- The third side of a prism on two transformations is their composite. -/
theorem cell_comp_eq {f g k : X ⟶ Y} (p : Trans f g) (q : Trans g k)
    {σ : X.obj ⊗ Δ[2] ⟶ Y.obj} (h₂ : (X.obj ◁ stdSimplex.δ 2) ≫ σ = p.1)
    (h₀ : (X.obj ◁ stdSimplex.δ 0) ≫ σ = q.1) :
    ∃ r : Trans f k, r.1 = (X.obj ◁ stdSimplex.δ 1) ≫ σ ∧ cell p ≫ cell q = cell r :=
  ⟨⟨_, by rw [← Category.assoc, ← ι₀_whiskerLeft_δ_two, Category.assoc, h₂, p.2.1],
      by rw [← Category.assoc, ← ι₁_whiskerLeft_δ_zero, Category.assoc, h₀, q.2.2]⟩, rfl,
    (TwoCells.twoCell_comp_twoCell_iff _ _ _ _ _ _ _ _ _).2 ⟨σ, h₂, h₀, rfl⟩⟩

/-- Two chains of three transformations have the same composite exactly when prisms show it. -/
theorem cell_comp_eq_iff {f g k l g' k' : X ⟶ Y} (p : Trans f g) (q : Trans g k) (r : Trans k l)
    (s : Trans f g') (t : Trans g' k') (z : Trans k' l) :
    cell p ≫ cell q ≫ cell r = cell s ≫ cell t ≫ cell z ↔
      ∃ σ σ' τ τ' : X.obj ⊗ Δ[2] ⟶ Y.obj,
        (X.obj ◁ stdSimplex.δ 2) ≫ σ = p.1 ∧ (X.obj ◁ stdSimplex.δ 0) ≫ σ = q.1 ∧
        (X.obj ◁ stdSimplex.δ 2) ≫ σ' = (X.obj ◁ stdSimplex.δ 1) ≫ σ ∧
        (X.obj ◁ stdSimplex.δ 0) ≫ σ' = r.1 ∧
        (X.obj ◁ stdSimplex.δ 2) ≫ τ = s.1 ∧ (X.obj ◁ stdSimplex.δ 0) ≫ τ = t.1 ∧
        (X.obj ◁ stdSimplex.δ 2) ≫ τ' = (X.obj ◁ stdSimplex.δ 1) ≫ τ ∧
        (X.obj ◁ stdSimplex.δ 0) ≫ τ' = z.1 ∧
        (X.obj ◁ stdSimplex.δ 1) ≫ σ' = (X.obj ◁ stdSimplex.δ 1) ≫ τ' := by
  constructor
  · intro e
    obtain ⟨x, x₀, x₁, hx⟩ := TwoCells.exists_twoCell_eq (cell p ≫ cell q)
    obtain ⟨y, y₀, y₁, hy⟩ := TwoCells.exists_twoCell_eq (cell s ≫ cell t)
    obtain ⟨m, m₀, m₁, hm⟩ := TwoCells.exists_twoCell_eq (cell p ≫ cell q ≫ cell r)
    obtain ⟨σ, σ₂, σ₀, σ₁⟩ := (TwoCells.twoCell_comp_twoCell_iff _ _ _ _ _ _ _ x₀ x₁).1 hx.symm
    obtain ⟨τ, τ₂, τ₀, τ₁⟩ := (TwoCells.twoCell_comp_twoCell_iff _ _ _ _ _ _ _ y₀ y₁).1 hy.symm
    obtain ⟨σ', σ'₂, σ'₀, σ'₁⟩ := (TwoCells.twoCell_comp_twoCell_iff x r.1 m x₀ x₁ r.2.1 r.2.2
      m₀ m₁).1 (by rw [hx, hm, Category.assoc])
    obtain ⟨τ', τ'₂, τ'₀, τ'₁⟩ := (TwoCells.twoCell_comp_twoCell_iff y z.1 m y₀ y₁ z.2.1 z.2.2
      m₀ m₁).1 (by rw [hy, hm, e, Category.assoc])
    exact ⟨σ, σ', τ, τ', σ₂, σ₀, σ'₂.trans σ₁.symm, σ'₀, τ₂, τ₀, τ'₂.trans τ₁.symm, τ'₀,
      σ'₁.trans τ'₁.symm⟩
  · rintro ⟨σ, σ', τ, τ', σ₂, σ₀, σ'₂, σ'₀, τ₂, τ₀, τ'₂, τ'₀, h⟩
    obtain ⟨x, hx, ex⟩ := cell_comp_eq p q σ₂ σ₀
    obtain ⟨x', hx', ex'⟩ := cell_comp_eq x r (σ'₂.trans hx.symm) σ'₀
    obtain ⟨y, hy, ey⟩ := cell_comp_eq s t τ₂ τ₀
    obtain ⟨y', hy', ey'⟩ := cell_comp_eq y z (τ'₂.trans hy.symm) τ'₀
    rw [← Category.assoc, ex, ex', ← Category.assoc, ey, ey',
      show x' = y' from Subtype.ext (hx'.trans (h.trans hy'.symm))]

/-- The 2-cell of a transformation restricted along a functor. -/
theorem whiskerLeft_cell {W V V' : SSet.QCat.{u}} (k : W ⟶ X) {f : X ⟶ V} {f' : V ⟶ Y}
    {g : X ⟶ V'} {g' : V' ⟶ Y} (h : Trans (f ≫ f') (g ≫ g')) :
    (α_ k f f').hom ≫ k ◁ cell h ≫ (α_ k g g').inv =
      cell (f := (k ≫ f) ≫ f') (g := (k ≫ g) ≫ g') ⟨(k.hom ▷ Δ[1]) ≫ h.1, by
        rw [ι₀_comp_assoc, h.2.1]; rfl, by rw [ι₁_comp_assoc, h.2.2]; rfl⟩ := by
  have h₀ : ι₀ ≫ (k.hom ▷ Δ[1]) ≫ h.1 = (k ≫ f ≫ f').hom := by rw [ι₀_comp_assoc, h.2.1]; rfl
  have h₁ : ι₁ ≫ (k.hom ▷ Δ[1]) ≫ h.1 = (k ≫ g ≫ g').hom := by rw [ι₁_comp_assoc, h.2.2]; rfl
  refine (congrArg₂ (· ≫ ·) (congrArg Iso.hom (Strict.associator_eqToIso k f f'))
    (congrArg₂ (· ≫ ·) (TwoCells.whiskerLeft_twoCell h.1 h.2.1 h.2.2 k h₀ h₁)
      (congrArg Iso.inv (Strict.associator_eqToIso k g g')))).trans ?_
  exact (congrArg (_ ≫ ·)
    (TwoCells.twoCell_comp_eqToHom _ _ _ (Strict.assoc k g g').symm _)).trans
      (TwoCells.eqToHom_comp_twoCell _ _ _ (Strict.assoc k f f') _)

/-- The 2-cell of a transformation followed by a functor. -/
theorem whiskerRight_cell {Z : SSet.QCat.{u}} {f g : X ⟶ Y} (h : Trans f g) (k : Y ⟶ Z) :
    cell h ▷ k = cell (f := f ≫ k) (g := g ≫ k) ⟨h.1 ≫ k.hom, by
      rw [← Category.assoc, h.2.1]; rfl, by rw [← Category.assoc, h.2.2]; rfl⟩ :=
  TwoCells.twoCell_whiskerRight _ _ _ _ _ _

/-- A transformation is invertible exactly when its 2-cell is. -/
theorem isInvertibleTransformation_iff_isIso_cell {f g : X ⟶ Y} (h : Trans f g) :
    IsInvertibleTransformation h.1 ↔ IsIso (cell h) :=
  ⟨TwoCells.isIso_twoCell _ _ _, fun _ => TwoCells.isInvertibleTransformation_of_isIso_twoCell
    h.1 h.2.1 h.2.2⟩

variable {A B C D A' B' C' D' : SSet.QCat.{u}} {jA : A ⟶ A'} {jB : B ⟶ B'} {jC : C ⟶ C'}
  {jD : D ⟶ D'} {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ C} {d : C ⟶ D} {a' : A' ⟶ B'} {b' : B' ⟶ D'}
  {c' : A' ⟶ C'} {d' : C' ⟶ D'}

/-- The notion for squares of functors between infinity-categories. -/
def Extends (θa : Trans (jA ≫ a') (a ≫ jB)) (θb : Trans (jB ≫ b') (b ≫ jD))
    (θc : Trans (jA ≫ c') (c ≫ jC)) (θd : Trans (jC ≫ d') (d ≫ jD)) (β : Trans (a ≫ b) (c ≫ d))
    (α : Trans (a' ≫ b') (c' ≫ d')) : Prop :=
  IsExtensionOfSquare jA.hom jB.hom jC.hom jD.hom a.hom b.hom c.hom d.hom a'.hom b'.hom c'.hom
    d'.hom θa.1 θb.1 θc.1 θd.1 β.1 α.1

/-- The pasting of the first two identifications with the transformation of the small square. -/
noncomputable def smallPasting (θa : Trans (jA ≫ a') (a ≫ jB)) (θb : Trans (jB ≫ b') (b ≫ jD))
    (β : Trans (a ≫ b) (c ≫ d)) : (jA ≫ a') ≫ b' ⟶ (c ≫ d) ≫ jD :=
  cell θa ▷ b' ≫ (α_ a jB b').hom ≫ a ◁ cell θb ≫ (α_ a b jD).inv ≫ cell β ▷ jD

/-- The pasting of the transformation of the big square with the last two identifications. -/
noncomputable def bigPasting (θc : Trans (jA ≫ c') (c ≫ jC)) (θd : Trans (jC ≫ d') (d ≫ jD))
    (α : Trans (a' ≫ b') (c' ≫ d')) : (jA ≫ a') ≫ b' ⟶ (c ≫ d) ≫ jD :=
  (α_ jA a' b').hom ≫ jA ◁ cell α ≫ (α_ jA c' d').inv ≫ cell θc ▷ d' ≫ (α_ c jC d').hom ≫
    c ◁ cell θd ≫ (α_ c d jD).inv

/-- **Between infinity-categories** a transformation extends the one of the small square exactly
when the four identifications are invertible and the two pastings agree in the homotopy
2-category. -/
theorem extends_iff_pasting (θa : Trans (jA ≫ a') (a ≫ jB)) (θb : Trans (jB ≫ b') (b ≫ jD))
    (θc : Trans (jA ≫ c') (c ≫ jC)) (θd : Trans (jC ≫ d') (d ≫ jD)) (β : Trans (a ≫ b) (c ≫ d))
    (α : Trans (a' ≫ b') (c' ≫ d')) :
    Extends θa θb θc θd β α ↔
      (IsIso (cell θa) ∧ IsIso (cell θb) ∧ IsIso (cell θc) ∧ IsIso (cell θd)) ∧
        smallPasting θa θb β = bigPasting θc θd α := by
  have key := cell_comp_eq_iff (f := (jA ≫ a') ≫ b') (g := (a ≫ jB) ≫ b') (k := (a ≫ b) ≫ jD)
    (l := (c ≫ d) ≫ jD) (g' := (jA ≫ c') ≫ d') (k' := (c ≫ jC) ≫ d')
    ⟨θa.1 ≫ b'.hom, by rw [← Category.assoc, θa.2.1]; rfl, by rw [← Category.assoc, θa.2.2]; rfl⟩
    ⟨(a.hom ▷ Δ[1]) ≫ θb.1, by rw [ι₀_comp_assoc, θb.2.1]; rfl, by
      rw [ι₁_comp_assoc, θb.2.2]; rfl⟩
    ⟨β.1 ≫ jD.hom, by rw [← Category.assoc, β.2.1]; rfl, by rw [← Category.assoc, β.2.2]; rfl⟩
    ⟨(jA.hom ▷ Δ[1]) ≫ α.1, by rw [ι₀_comp_assoc, α.2.1]; rfl, by
      rw [ι₁_comp_assoc, α.2.2]; rfl⟩
    ⟨θc.1 ≫ d'.hom, by rw [← Category.assoc, θc.2.1]; rfl, by rw [← Category.assoc, θc.2.2]; rfl⟩
    ⟨(c.hom ▷ Δ[1]) ≫ θd.1, by rw [ι₀_comp_assoc, θd.2.1]; rfl, by
      rw [ι₁_comp_assoc, θd.2.2]; rfl⟩
  have small : smallPasting θa θb β = _ :=
    Eq.trans (b := cell θa ▷ b' ≫ ((α_ a jB b').hom ≫ a ◁ cell θb ≫ (α_ a b jD).inv) ≫
      cell β ▷ jD) (by simp only [smallPasting, Category.assoc])
      (congrArg₂ (· ≫ ·) (whiskerRight_cell θa b')
        (congrArg₂ (· ≫ ·) (whiskerLeft_cell a θb) (whiskerRight_cell β jD)))
  have big : bigPasting θc θd α = _ :=
    Eq.trans (b := ((α_ jA a' b').hom ≫ jA ◁ cell α ≫ (α_ jA c' d').inv) ≫ cell θc ▷ d' ≫
      (α_ c jC d').hom ≫ c ◁ cell θd ≫ (α_ c d jD).inv)
      (by simp only [bigPasting, Category.assoc])
      (congrArg₂ (· ≫ ·) (whiskerLeft_cell jA α)
        (congrArg₂ (· ≫ ·) (whiskerRight_cell θc d') (whiskerLeft_cell c θd)))
  refine Iff.trans ?_ (and_congr (and_congr (isInvertibleTransformation_iff_isIso_cell θa)
    (and_congr (isInvertibleTransformation_iff_isIso_cell θb)
      (and_congr (isInvertibleTransformation_iff_isIso_cell θc)
        (isInvertibleTransformation_iff_isIso_cell θd)))) ((Eq.congr small big).trans key).symm)
  constructor
  · rintro ⟨⟨-, -, ha⟩, ⟨-, -, hb⟩, ⟨-, -, hc⟩, ⟨-, -, hd⟩, -, -, h⟩
    exact ⟨⟨ha, hb, hc, hd⟩, h⟩
  · rintro ⟨⟨ha, hb, hc, hd⟩, h⟩
    exact ⟨⟨θa.2.1, θa.2.2, ha⟩, ⟨θb.2.1, θb.2.2, hb⟩, ⟨θc.2.1, θc.2.2, hc⟩,
      ⟨θd.2.1, θd.2.2, hd⟩, β.2, α.2, h⟩

end InfinityCategories

section Categories

variable {A B C D A' B' C' D' : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
  [Category.{v} D] [Category.{v} A'] [Category.{v} B'] [Category.{v} C'] [Category.{v} D']
  {jA : A ⥤ A'} {jB : B ⥤ B'} {jC : C ⥤ C'} {jD : D ⥤ D'} {a : A ⥤ B} {b : B ⥤ D} {c : A ⥤ C}
  {d : C ⥤ D} {a' : A' ⥤ B'} {b' : B' ⥤ D'} {c' : A' ⥤ C'} {d' : C' ⥤ D'}

/-- The notion for squares of functors between categories. -/
def CatExtends (θa : jA ⋙ a' ⟶ a ⋙ jB) (θb : jB ⋙ b' ⟶ b ⋙ jD) (θc : jA ⋙ c' ⟶ c ⋙ jC)
    (θd : jC ⋙ d' ⟶ d ⋙ jD) (β : a ⋙ b ⟶ c ⋙ d) (α : a' ⋙ b' ⟶ c' ⋙ d') : Prop :=
  IsExtensionOfSquare (nerveMap jA) (nerveMap jB) (nerveMap jC) (nerveMap jD) (nerveMap a)
    (nerveMap b) (nerveMap c) (nerveMap d) (nerveMap a') (nerveMap b') (nerveMap c')
    (nerveMap d') (nerveHomotopy θa) (nerveHomotopy θb) (nerveHomotopy θc) (nerveHomotopy θd)
    (nerveHomotopy β) (nerveHomotopy α)

/-- The two natural transformations agree at the object `x` through the identifications. -/
def AgreeAt (θa : jA ⋙ a' ⟶ a ⋙ jB) (θb : jB ⋙ b' ⟶ b ⋙ jD) (θc : jA ⋙ c' ⟶ c ⋙ jC)
    (θd : jC ⋙ d' ⟶ d ⋙ jD) (β : a ⋙ b ⟶ c ⋙ d) (α : a' ⋙ b' ⟶ c' ⋙ d') (x : A) : Prop :=
  b'.map (θa.app x) ≫ θb.app (a.obj x) ≫ jD.map (β.app x) =
    α.app (jA.obj x) ≫ d'.map (θc.app x) ≫ θd.app (c.obj x)

/-- **Between categories** an extension of a square is a natural transformation that agrees with
the one of the square, at every object, through natural isomorphisms of the four functors. -/
theorem catExtends_iff (θa : jA ⋙ a' ⟶ a ⋙ jB) (θb : jB ⋙ b' ⟶ b ⋙ jD)
    (θc : jA ⋙ c' ⟶ c ⋙ jC) (θd : jC ⋙ d' ⟶ d ⋙ jD) (β : a ⋙ b ⟶ c ⋙ d)
    (α : a' ⋙ b' ⟶ c' ⋙ d') :
    CatExtends θa θb θc θd β α ↔
      (IsIso θa ∧ IsIso θb ∧ IsIso θc ∧ IsIso θd) ∧ ∀ x, AgreeAt θa θb θc θd β α x := by
  simp only [NatTrans.isIso_iff_isIso_app]
  let p : jA ⋙ a' ⋙ b' ⟶ a ⋙ jB ⋙ b' := Functor.whiskerRight θa b'
  let q : a ⋙ jB ⋙ b' ⟶ a ⋙ b ⋙ jD := Functor.whiskerLeft a θb
  let r : a ⋙ b ⋙ jD ⟶ c ⋙ d ⋙ jD := Functor.whiskerRight β jD
  let s : jA ⋙ a' ⋙ b' ⟶ jA ⋙ c' ⋙ d' := Functor.whiskerLeft jA α
  let t : jA ⋙ c' ⋙ d' ⟶ c ⋙ jC ⋙ d' := Functor.whiskerRight θc d'
  let w : c ⋙ jC ⋙ d' ⟶ c ⋙ d ⋙ jD := Functor.whiskerLeft c θd
  have hp : nerveHomotopy θa ≫ nerveMap b' = nerveHomotopy p :=
    nerveHomotopy_comp_nerveMap_eq_whiskerRight _ _
  have hq : (nerveMap a ▷ Δ[1]) ≫ nerveHomotopy θb = nerveHomotopy q :=
    whiskerRight_nerveMap_comp_nerveHomotopy _ _
  have hr : nerveHomotopy β ≫ nerveMap jD = nerveHomotopy r :=
    nerveHomotopy_comp_nerveMap_eq_whiskerRight _ _
  have hs : (nerveMap jA ▷ Δ[1]) ≫ nerveHomotopy α = nerveHomotopy s :=
    whiskerRight_nerveMap_comp_nerveHomotopy _ _
  have ht : nerveHomotopy θc ≫ nerveMap d' = nerveHomotopy t :=
    nerveHomotopy_comp_nerveMap_eq_whiskerRight _ _
  have hw : (nerveMap c ▷ Δ[1]) ≫ nerveHomotopy θd = nerveHomotopy w :=
    whiskerRight_nerveMap_comp_nerveHomotopy _ _
  constructor
  · rintro ⟨⟨-, -, ia⟩, ⟨-, -, ib⟩, ⟨-, -, ic⟩, ⟨-, -, id'⟩, -, -, σ, σ', τ, τ', h₁, h₂, h₃, h₄,
      h₅, h₆, h₇, h₈, h₉⟩
    rw [isInvertibleTransformation_nerveHomotopy_iff] at ia ib ic id'
    refine ⟨⟨ia, ib, ic, id'⟩, fun x => ?_⟩
    have eσ := eq_comp_of_prism σ (h₁.trans hp) (h₂.trans hq)
    have eσ' := eq_comp_of_prism σ' (h₃.trans eσ) (h₄.trans hr)
    have eτ := eq_comp_of_prism τ (h₅.trans hs) (h₆.trans ht)
    have eτ' := eq_comp_of_prism τ' (h₇.trans eτ) (h₈.trans hw)
    have key := congrArg (fun z => NatTrans.app z x)
      (nerveHomotopy_injective ((eσ'.symm.trans h₉).trans eτ'))
    simpa [AgreeAt, p, q, r, s, t, w, Category.assoc] using key
  · rintro ⟨⟨ia, ib, ic, id'⟩, h⟩
    refine ⟨⟨ι₀_nerveHomotopy θa, ι₁_nerveHomotopy θa,
        (isInvertibleTransformation_nerveHomotopy_iff θa).2 ia⟩,
      ⟨ι₀_nerveHomotopy θb, ι₁_nerveHomotopy θb,
        (isInvertibleTransformation_nerveHomotopy_iff θb).2 ib⟩,
      ⟨ι₀_nerveHomotopy θc, ι₁_nerveHomotopy θc,
        (isInvertibleTransformation_nerveHomotopy_iff θc).2 ic⟩,
      ⟨ι₀_nerveHomotopy θd, ι₁_nerveHomotopy θd,
        (isInvertibleTransformation_nerveHomotopy_iff θd).2 id'⟩,
      ⟨ι₀_nerveHomotopy β, ι₁_nerveHomotopy β⟩, ⟨ι₀_nerveHomotopy α, ι₁_nerveHomotopy α⟩,
      nervePrism p q, nervePrism (p ≫ q) r, nervePrism s t, nervePrism (s ≫ t) w,
      (δ_two_nervePrism p q).trans hp.symm, (δ_zero_nervePrism p q).trans hq.symm,
      (δ_two_nervePrism _ r).trans (δ_one_nervePrism p q).symm,
      (δ_zero_nervePrism _ r).trans hr.symm,
      (δ_two_nervePrism s t).trans hs.symm, (δ_zero_nervePrism s t).trans ht.symm,
      (δ_two_nervePrism _ w).trans (δ_one_nervePrism s t).symm,
      (δ_zero_nervePrism _ w).trans hw.symm, ?_⟩
    refine (δ_one_nervePrism _ r).trans (Eq.trans ?_ (δ_one_nervePrism _ w).symm)
    refine congrArg nerveHomotopy (NatTrans.ext (funext fun x => ?_))
    simpa [AgreeAt, p, q, r, s, t, w, Category.assoc] using h x

/-- A transformation between functors on a category extends to its Ind-category in exactly one way
if the first functor preserves filtered colimits there. -/
theorem existsUnique_whiskerLeft_yoneda {A : Type u} [Category.{v} A] {E : Type w} [Category.{v} E]
    {F G : Ind A ⥤ E} [Limits.PreservesFilteredColimits F]
    (δ : Ind.yoneda ⋙ F ⟶ Ind.yoneda ⋙ G) : ∃! α : F ⟶ G, Functor.whiskerLeft Ind.yoneda α = δ := by
  have pres (X : Ind A) : ∃ ι : X.presentation.F ⋙ Ind.yoneda ⟶ (Functor.const _).obj X,
      Nonempty (Limits.IsColimit (Limits.Cocone.mk X ι)) :=
    ⟨(Limits.colimit.cocone _).ι ≫ (Functor.const _).map (Ind.colimitPresentationCompYoneda X).hom,
      ⟨(Limits.colimit.isColimit _).ofIsoColimit (Limits.Cocone.ext
        (Ind.colimitPresentationCompYoneda X) fun _ => rfl)⟩⟩
  have fac (X : Ind A) : ∃ t : F.obj X ⟶ G.obj X, ∀ (x : A) (u : Ind.yoneda.obj x ⟶ X),
      F.map u ≫ t = δ.app x ≫ G.map u := by
    obtain ⟨ι, ⟨hι⟩⟩ := pres X
    let s : Limits.Cocone ((X.presentation.F ⋙ Ind.yoneda) ⋙ F) :=
      Limits.Cocone.mk (G.obj X) (Functor.whiskerLeft X.presentation.F δ ≫
        Functor.whiskerRight ι G ≫ (Functor.constComp _ _ _).hom)
    refine ⟨(Limits.isColimitOfPreserves F hι).desc s, fun x u => ?_⟩
    have := PrTensorLemmas.isFinitelyPresentable_indYoneda_obj x
    obtain ⟨j, p, rfl⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hι u
    obtain ⟨q, rfl⟩ := Ind.yoneda.map_surjective p
    have h := (Limits.isColimitOfPreserves F hι).fac s j
    have n := δ.naturality q
    dsimp [s] at h n ⊢
    rw [F.map_comp, Category.assoc, h, G.map_comp, reassoc_of% n]
    simp
  choose t ht using fac
  refine ⟨{ app := t, naturality := fun X Y f => ?_ }, ?_, fun α hα => ?_⟩
  · obtain ⟨ι, ⟨hι⟩⟩ := pres X
    refine (Limits.isColimitOfPreserves F hι).hom_ext fun j => ?_
    have h₁ := ht Y _ (ι.app j ≫ f)
    have h₂ := ht X _ (ι.app j)
    dsimp at h₁ h₂ ⊢
    rw [F.map_comp, Category.assoc] at h₁
    rw [h₁, reassoc_of% h₂, G.map_comp]
  · ext x
    have := ht _ x (𝟙 _)
    simpa using this
  · ext X
    obtain ⟨ι, ⟨hι⟩⟩ := pres X
    refine (Limits.isColimitOfPreserves F hι).hom_ext fun j => ?_
    have h := congrArg (fun θ => θ.app (X.presentation.F.obj j)) hα
    dsimp at h ⊢
    rw [α.naturality, h, ht]

/-- **Every square extends in exactly one way from a category to its Ind-category** if the functor
`a'` followed by `b'`, at which the extension starts, preserves filtered colimits. -/
theorem existsUnique_catExtends_ind {A B C D B' C' D' : Type (v + 1)} [Category.{v} A]
    [Category.{v} B] [Category.{v} C] [Category.{v} D] [Category.{v} B'] [Category.{v} C']
    [Category.{v} D'] {jB : B ⥤ B'} {jC : C ⥤ C'} {jD : D ⥤ D'} {a : A ⥤ B} {b : B ⥤ D} {c : A ⥤ C}
    {d : C ⥤ D} {a' : Ind A ⥤ B'} {b' : B' ⥤ D'} {c' : Ind A ⥤ C'} {d' : C' ⥤ D'}
    [Limits.PreservesFilteredColimits (a' ⋙ b')]
    (θa : Ind.yoneda ⋙ a' ≅ a ⋙ jB) (θb : jB ⋙ b' ≅ b ⋙ jD) (θc : Ind.yoneda ⋙ c' ≅ c ⋙ jC)
    (θd : jC ⋙ d' ≅ d ⋙ jD) (β : a ⋙ b ⟶ c ⋙ d) :
    ∃! α, CatExtends θa.hom θb.hom θc.hom θd.hom β α := by
  let s : Ind.yoneda ⋙ a' ⋙ b' ⟶ (c ⋙ d) ⋙ jD := Functor.whiskerRight θa.hom b' ≫
    Functor.whiskerLeft a θb.hom ≫ Functor.whiskerRight β jD
  let t : Ind.yoneda ⋙ c' ⋙ d' ≅ (c ⋙ d) ⋙ jD :=
    Functor.isoWhiskerRight θc d' ≪≫ Functor.isoWhiskerLeft c θd
  have key (α : a' ⋙ b' ⟶ c' ⋙ d') : CatExtends θa.hom θb.hom θc.hom θd.hom β α ↔
      Functor.whiskerLeft Ind.yoneda α = s ≫ t.inv := by
    rw [catExtends_iff, Iso.eq_comp_inv]
    refine ⟨fun h => ?_, fun h => ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
      fun x => ?_⟩⟩
    · ext x
      simpa [s, t, AgreeAt] using (h.2 x).symm
    · have := congrArg (fun θ => θ.app x) h
      simpa [s, t, AgreeAt] using this.symm
  simpa only [key] using existsUnique_whiskerLeft_yoneda (s ≫ t.inv)

/-- An extension along an essentially surjective functor between the first corners is unique. -/
theorem eq_of_catExtends [jA.EssSurj] {θa : jA ⋙ a' ⟶ a ⋙ jB} {θb : jB ⋙ b' ⟶ b ⋙ jD}
    {θc : jA ⋙ c' ⟶ c ⋙ jC} {θd : jC ⋙ d' ⟶ d ⋙ jD} {β : a ⋙ b ⟶ c ⋙ d}
    {α α' : a' ⋙ b' ⟶ c' ⋙ d'} (h : CatExtends θa θb θc θd β α)
    (h' : CatExtends θa θb θc θd β α') : α = α' := by
  obtain ⟨⟨-, -, hc, hd⟩, e⟩ := (catExtends_iff _ _ _ _ _ _).1 h
  obtain ⟨-, e'⟩ := (catExtends_iff _ _ _ _ _ _).1 h'
  ext y
  rw [← cancel_epi ((a' ⋙ b').map (jA.objObjPreimageIso y).hom), α.naturality, α'.naturality]
  have := (e (jA.objPreimage y)).symm.trans (e' (jA.objPreimage y))
  rw [cancel_mono] at this
  rw [this]

/-- A functor commutes with identities. -/
abbrev unitor (F : A ⥤ B) : 𝟭 A ⋙ F ⟶ F ⋙ 𝟭 B := F.leftUnitor.hom ≫ F.rightUnitor.inv

/-- A square extends itself along identities. -/
theorem catExtends_id (β : a ⋙ b ⟶ c ⋙ d) :
    CatExtends (unitor a) (unitor b) (unitor c) (unitor d) β β :=
  (catExtends_iff _ _ _ _ _ _).2 ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
    fun x => by simp [AgreeAt]⟩

/-- The category with one object whose automorphisms form the group of order two. -/
abbrev Flip : Type := SingleObj (Multiplicative (ZMod 2))

/-- The non-trivial automorphism of the identity of `Flip`. -/
def swap : 𝟭 Flip ⋙ 𝟭 Flip ⟶ 𝟭 Flip ⋙ 𝟭 Flip where
  app _ := Multiplicative.ofAdd (1 : ZMod 2)
  naturality _ _ f := mul_comm (Multiplicative.ofAdd (1 : ZMod 2)) f

/-- Through identities the identity does not extend to the non-trivial automorphism, although it
has the same source and target. -/
theorem not_isExtensionOfSquare_swap :
    ¬ CatExtends (𝟙 (𝟭 Flip ⋙ 𝟭 Flip)) (𝟙 (𝟭 Flip ⋙ 𝟭 Flip)) (𝟙 (𝟭 Flip ⋙ 𝟭 Flip))
      (𝟙 (𝟭 Flip ⋙ 𝟭 Flip)) (𝟙 (𝟭 Flip ⋙ 𝟭 Flip)) swap := by
  intro h
  have := ((catExtends_iff _ _ _ _ _ _).1 h).2 (SingleObj.star _)
  simp [AgreeAt, swap] at this
  exact absurd this
    (by decide : ¬ (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd (1 : ZMod 2))

/-- Without a condition on the first corner an extension need not be unique: if that corner is
empty, every automorphism extends the same transformation. -/
theorem catExtends_empty (α : 𝟭 Flip ⋙ 𝟭 Flip ⟶ 𝟭 Flip ⋙ 𝟭 Flip) :
    CatExtends (𝟙 (Functor.empty Flip ⋙ 𝟭 Flip)) (𝟙 (𝟭 Flip ⋙ 𝟭 Flip))
      (𝟙 (Functor.empty Flip ⋙ 𝟭 Flip)) (𝟙 (𝟭 Flip ⋙ 𝟭 Flip)) (𝟙 (Functor.empty Flip ⋙ 𝟭 Flip))
      α :=
  (catExtends_iff _ _ _ _ _ _).2 ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
    fun x => x.as.elim⟩

/-- The inclusion of an end of `{false < true}`. -/
abbrev constEnd (i : Bool) : Unit ⥤ Bool := (Functor.const Unit).obj i

/-- The transformation of an inequality between the values. -/
def step (F G : Unit ⥤ Bool) (h : F.obj () ≤ G.obj ()) : F ⟶ G where
  app _ := homOfLE h

/-- An identification that is not invertible does not exhibit an extension, even though all the
composites agree. -/
theorem not_isExtensionOfSquare_step :
    ¬ CatExtends (unitor (𝟭 Unit)) (unitor (constEnd false)) (unitor (𝟭 Unit))
      (step (𝟭 Unit ⋙ constEnd false) (constEnd true ⋙ 𝟭 Bool) (by decide))
      (step (𝟭 Unit ⋙ constEnd false) (𝟭 Unit ⋙ constEnd true) (by decide))
      (𝟙 (𝟭 Unit ⋙ constEnd false)) := by
  intro h
  obtain ⟨⟨-, -, -, hd⟩, -⟩ := (catExtends_iff _ _ _ _ _ _).1 h
  exact absurd (leOfHom ((inv (step (𝟭 Unit ⋙ constEnd false) (constEnd true ⋙ 𝟭 Bool) _)).app ()))
    (by decide : ¬ ((true : Bool) ≤ false))

/-- The category with two objects and exactly one morphism between any two. -/
abbrev Pair : Type := Codiscrete Bool

/-- An object of `Pair`, as a functor from the point. -/
abbrev at' (i : Bool) : Unit ⥤ Pair := (Functor.const Unit).obj ⟨i⟩

/-- The only transformation between two functors to `Pair`. -/
def only {J : Type} [Category.{0} J] (F G : J ⥤ Pair) : F ⟶ G where
  app _ := ()
  naturality _ _ _ := rfl

/-- Through isomorphisms that move the functors to other objects the identity square at `false`
extends to the identity square at `true`. -/
theorem isExtensionOfSquare_move :
    CatExtends (only (𝟭 Unit ⋙ at' true) (𝟭 Unit ⋙ at' false))
      (only (at' false ⋙ 𝟭 Pair) (at' false ⋙ 𝟭 Pair)) (𝟙 (𝟭 Unit ⋙ 𝟭 Unit))
      (only (𝟭 Unit ⋙ at' true) (at' false ⋙ 𝟭 Pair))
      (only (𝟭 Unit ⋙ at' false) (𝟭 Unit ⋙ at' false))
      (only (at' true ⋙ 𝟭 Pair) (𝟭 Unit ⋙ at' true)) := by
  have iso {J : Type} [Category.{0} J] (F G : J ⥤ Pair) : IsIso (only F G) := ⟨only G F, rfl, rfl⟩
  exact (catExtends_iff _ _ _ _ _ _).2 ⟨⟨iso _ _, iso _ _, inferInstance, iso _ _⟩, fun _ => rfl⟩

end Categories

section ClassifyingSpace

open HigherCat Opposite

/-- The element of the group of order two on an edge of a simplex of the classifying space. -/
def arrow {n : ℕ} (x : (nerve Flip) _⦋n⦌) (i j : Fin (n + 1)) (h : i ≤ j) : ZMod 2 :=
  Multiplicative.toAdd (show Multiplicative (ZMod 2) from
    (show ComposableArrows Flip n from x).map (homOfLE h))

theorem arrow_self {n : ℕ} (x : (nerve Flip) _⦋n⦌) (i : Fin (n + 1)) : arrow x i i le_rfl = 0 :=
  congrArg Multiplicative.toAdd ((show ComposableArrows Flip n from x).map_id i)

theorem arrow_trans {n : ℕ} (x : (nerve Flip) _⦋n⦌) (i j k : Fin (n + 1)) (h : i ≤ j)
    (h' : j ≤ k) : arrow x i k (h.trans h') = arrow x i j h + arrow x j k h' :=
  (congrArg Multiplicative.toAdd ((show ComposableArrows Flip n from x).map_comp (homOfLE h)
    (homOfLE h'))).trans (add_comm _ _)

/-- The 2-cochain that multiplies the element on the first edge by the class of the interval. -/
def loopCochain (y : (nerve Flip ⊗ Δ[1] : SSet.{0}) _⦋2⦌) : Bool :=
  decide (arrow y.1 0 1 (by decide) = 1) && decide (y.2 1 = 0) && decide (y.2 2 = 1)

theorem loopCochain_σ (i : Fin 2) (z : (nerve Flip ⊗ Δ[1] : SSet.{0}) _⦋1⦌) :
    loopCochain ((nerve Flip ⊗ Δ[1] : SSet.{0}).σ i z) = false := by
  unfold loopCochain
  fin_cases i
  · exact congrArg (fun b => decide (b = (1 : ZMod 2)) && _ && _) (arrow_self z.1 0)
  · have h : ∀ b : Bool, ∀ t : Fin 2, (b && decide (t = 0) && decide (t = 1)) = false := by decide
    exact h _ (z.2 1)

/-- The automorphism of the constant functor from the classifying space to `K(ℤ/2, 2)` whose class
is the generator of the first cohomology. -/
noncomputable def loop : nerve Flip ⊗ Δ[1] ⟶ (twoCocycles : SSet.{0}) :=
  Subcomplex.lift (ofCochain loopCochain loopCochain_σ) (by
    rintro ⟨⟨n⟩⟩ _ ⟨y, rfl⟩ τ
    have key : ∀ (a b : ZMod 2) (r s t : Fin 2), r ≤ s → s ≤ t →
        (((decide (b = 1) && decide (s = 0) && decide (t = 1)) ^^
          (decide (a + b = 1) && decide (s = 0) && decide (t = 1))) ^^
        ((decide (a = 1) && decide (r = 0) && decide (t = 1)) ^^
          (decide (a = 1) && decide (r = 0) && decide (s = 1)))) = false := by decide
    have h := key (arrow y.1 (τ 0) (τ 1) (τ.monotone (by decide)))
      (arrow y.1 (τ 1) (τ 2) (τ.monotone (by decide))) (y.2 (τ 1)) (y.2 (τ 2)) (y.2 (τ 3))
      ((stdSimplex.asOrderHom y.2).monotone (τ.monotone (by decide)))
      ((stdSimplex.asOrderHom y.2).monotone (τ.monotone (by decide)))
    rw [← arrow_trans] at h
    exact h)

/-- The edge of the classifying space on the element of order two. -/
def edge : (Δ[1] : SSet.{0}) ⟶ nerve Flip :=
  yonedaEquiv.symm (ComposableArrows.mk₁ (show SingleObj.star (Multiplicative (ZMod 2)) ⟶
    SingleObj.star _ from Multiplicative.ofAdd (1 : ZMod 2)))

/-- The sum of a transformation over the two triangles of the square on the edge. -/
def winding (h : nerve Flip ⊗ Δ[1] ⟶ (twoCocycles : SSet.{0})) : Bool :=
  cochainOf ((edge ▷ Δ[1]) ≫ h ≫ twoCocycles.ι) (stdSimplex.objMk₁ 2, stdSimplex.objMk₁ 1) ^^
    cochainOf ((edge ▷ Δ[1]) ≫ h ≫ twoCocycles.ι) (stdSimplex.objMk₁ 1, stdSimplex.objMk₁ 2)

theorem winding_loop : winding loop = true := by
  have h (x : (Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋2⦌) : cochainOf ((edge ▷ Δ[1]) ≫ loop ≫ twoCocycles.ι) x =
      loopCochain ((edge ▷ Δ[1]).app _ x) := cochainOf_ofCochain _ loopCochain_σ _
  exact (congrArg₂ xor (h _) (h _)).trans (by decide)

/-- The sum is additive on the sides of a prism. -/
theorem winding_prism (G : nerve Flip ⊗ Δ[2] ⟶ (twoCocycles : SSet.{0})) :
    winding ((nerve Flip ◁ stdSimplex.δ 1) ≫ G) =
      (winding ((nerve Flip ◁ stdSimplex.δ 2) ≫ G) ^^
        winding ((nerve Flip ◁ stdSimplex.δ 0) ≫ G)) := by
  let P := (edge ▷ Δ[2]) ≫ G
  have side (i : Fin 3) (j k : Fin 4) :
      cochainOf ((edge ▷ Δ[1]) ≫ ((nerve Flip ◁ stdSimplex.δ i) ≫ G) ≫ twoCocycles.ι)
          (stdSimplex.objMk₁ j, stdSimplex.objMk₁ k) =
        cochainOf (P ≫ twoCocycles.ι)
          (stdSimplex.objMk₁ j, (stdSimplex.δ i).app _ (stdSimplex.objMk₁ k)) := rfl
  have ends : cochainOf (P ≫ twoCocycles.ι) ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 3 (prismSimplex 2)) =
      cochainOf (P ≫ twoCocycles.ι) ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 0 (prismSimplex 0)) := by
    have : Subsingleton ((nerve Flip) _⦋0⦌) :=
      (nerveEquiv (C := Flip)).subsingleton (β := Unit)
    have point (v w : (Δ[1] : SSet.{0}) _⦋0⦌) :
        edge.app (op ⦋2⦌) ((Δ[1] : SSet.{0}).map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op v) =
          edge.app (op ⦋2⦌) ((Δ[1] : SSet.{0}).map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op w) := by
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
      exact congrArg _ (Subsingleton.elim _ _)
    refine congrArg (cochainOf (G ≫ twoCocycles.ι)) (Prod.ext ?_ ?_)
    · refine (congrArg (edge.app _) ?_).trans ((point (stdSimplex.obj₀Equiv.symm 0)
        (stdSimplex.obj₀Equiv.symm 1)).trans (congrArg (edge.app _) ?_)) <;>
      exact SSet.stdSimplex.ext _ _ (by decide)
    · exact SSet.stdSimplex.ext _ _ (by decide)
  have key := cochainOf_prism P
  have e (x y : (Δ[1] ⊗ Δ[2] : SSet.{0}) _⦋2⦌) (h₁ : ∀ i, x.1 i = y.1 i)
      (h₂ : ∀ i, x.2 i = y.2 i) : x = y :=
    Prod.ext (SSet.stdSimplex.ext _ _ h₁) (SSet.stdSimplex.ext _ _ h₂)
  rw [ends, Bool.xor_self] at key
  simp only [prismSides, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at key
  unfold winding
  simp only [side]
  rw [e ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 0 (prismSimplex 2))
      (stdSimplex.objMk₁ 2, (stdSimplex.δ 0).app _ (stdSimplex.objMk₁ 1)) (by decide) (by decide),
    e ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 1 (prismSimplex 2))
      (stdSimplex.objMk₁ 2, (stdSimplex.δ 1).app _ (stdSimplex.objMk₁ 1)) (by decide) (by decide),
    e ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 0 (prismSimplex 1))
      (stdSimplex.objMk₁ 1, (stdSimplex.δ 0).app _ (stdSimplex.objMk₁ 2)) (by decide) (by decide),
    e ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 3 (prismSimplex 1))
      (stdSimplex.objMk₁ 2, (stdSimplex.δ 2).app _ (stdSimplex.objMk₁ 1)) (by decide) (by decide),
    e ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 2 (prismSimplex 0))
      (stdSimplex.objMk₁ 1, (stdSimplex.δ 1).app _ (stdSimplex.objMk₁ 2)) (by decide) (by decide),
    e ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 3 (prismSimplex 0))
      (stdSimplex.objMk₁ 1, (stdSimplex.δ 2).app _ (stdSimplex.objMk₁ 2)) (by decide) (by decide)]
    at key
  have sum : ∀ x₁ x₂ x₃ x₄ x₅ x₆ : Bool,
      false = (x₁ ^^ (x₂ ^^ (x₃ ^^ (x₄ ^^ (x₅ ^^ (x₆ ^^ false)))))) →
        (x₂ ^^ x₅) = ((x₄ ^^ x₆) ^^ (x₁ ^^ x₃)) := by decide
  exact sum _ _ _ _ _ _ key

/-- The identity of a functor. -/
abbrev still {X Y : SSet.{0}} (f : X ⟶ Y) : X ⊗ Δ[1] ⟶ Y := fst X Δ[1] ≫ f

theorem isInvertibleTransformation_still {X Y : SSet.{0}} (f : X ⟶ Y) :
    IsInvertibleTransformation (still f) := fun k =>
  isInvertibleEdge_of_edge_eq (f := Edge.id (f.app _ k)) (component_fst_comp f k).symm
    (EquivalenceSanity.isInvertibleEdge_id _)

theorem winding_still (f : nerve Flip ⟶ (twoCocycles : SSet.{0})) : winding (still f) = false := by
  obtain ⟨v⟩ := nonempty_unique_twoCocycles_vertex
  have h (x y : (Δ[1] : SSet.{0}) _⦋2⦌) :
      cochainOf ((edge ▷ Δ[1]) ≫ still f ≫ twoCocycles.ι) (x, y) = false :=
    (congrArg (fun g => cochainOf (g ≫ twoCocycles.ι) x)
      (twoCocycles_hom_ext_of_hasDimensionLT (edge ≫ f) (const v.default))).trans
        (cochainOf_const (twoCocycles.ι.app _ v.default) x)
  exact congrArg₂ xor (h _ _) (h _ _)

/-- The automorphism `α` of `f` extends the identity of the restriction of `f` along `j`. -/
def ExtendsIdentity {W X Y : SSet.{0}} (j : W ⟶ X) (f : X ⟶ Y) (α : X ⊗ Δ[1] ⟶ Y) : Prop :=
  IsExtensionOfSquare j (𝟙 Y) (𝟙 Y) (𝟙 Y) (j ≫ f) (𝟙 Y) (j ≫ f) (𝟙 Y) f (𝟙 Y) f (𝟙 Y)
    (still (j ≫ f)) (still (𝟙 Y)) (still (j ≫ f)) (still (𝟙 Y)) (still (j ≫ f)) α

/-- **It is not enough that the pastings agree at every object**: some automorphism of a functor
between infinity-categories extends the identity along each object, but not along the whole. -/
theorem exists_extendsIdentity_objects :
    (nerve Flip).Quasicategory ∧ (twoCocycles : SSet.{0}).Quasicategory ∧
      ∃ (f : nerve Flip ⟶ (twoCocycles : SSet.{0})) (α : nerve Flip ⊗ Δ[1] ⟶ twoCocycles),
        (∀ x : Δ[0] ⟶ nerve Flip, ExtendsIdentity x f α) ∧ ¬ ExtendsIdentity (𝟙 _) f α := by
  refine ⟨inferInstance, quasicategory_twoCocycles, ?_⟩
  obtain ⟨v⟩ := nonempty_unique_twoCocycles_vertex
  let f : nerve Flip ⟶ (twoCocycles : SSet.{0}) := const v.default
  have loop₀ : ι₀ ≫ loop = f := by
    rw [← cancel_mono twoCocycles.ι]
    exact hom_ext_cochainOf fun y => (cochainOf_ofCochain _ loopCochain_σ (ι₀.app _ y)).trans
      ((Bool.and_false _).trans (cochainOf_const (twoCocycles.ι.app _ v.default) y).symm)
  have loop₁ : ι₁ ≫ loop = f := by
    rw [← cancel_mono twoCocycles.ι]
    exact hom_ext_cochainOf fun y => (cochainOf_ofCochain _ loopCochain_σ (ι₁.app _ y)).trans
      ((congrArg (· && _) (Bool.and_false _)).trans
        (cochainOf_const (twoCocycles.ι.app _ v.default) y).symm)
  have hs {X Y : SSet.{0}} (g : X ⟶ Y) : ι₀ ≫ still g = g ∧ ι₁ ≫ still g = g :=
    ⟨ι₀_fst_assoc _ _, ι₁_fst_assoc _ _⟩
  refine ⟨f, loop, fun x => ?_, fun h => ?_⟩
  · have ext (g h : (Δ[0] : SSet.{0}) ⊗ Δ[1] ⟶ (twoCocycles : SSet.{0})) : g = h :=
      haveI : ((Δ[0] : SSet.{0}) ⊗ Δ[1]).HasDimensionLT 2 :=
        (inferInstance : ((Δ[0] : SSet.{0}) ⊗ Δ[1]).HasDimensionLE (0 + 1))
      twoCocycles_hom_ext_of_hasDimensionLT _ _
    exact ⟨⟨(hs _).1, (hs _).2, isInvertibleTransformation_still _⟩,
      ⟨(hs _).1, (hs _).2, isInvertibleTransformation_still _⟩,
      ⟨(hs _).1, (hs _).2, isInvertibleTransformation_still _⟩,
      ⟨(hs _).1, (hs _).2, isInvertibleTransformation_still _⟩, hs _, ⟨loop₀, loop₁⟩,
      const v.default, const v.default, const v.default, const v.default, ext _ _, ext _ _,
      ext _ _, ext _ _, ext _ _, ext _ _, ext _ _, ext _ _, ext _ _⟩
  · obtain ⟨-, -, -, -, -, -, σ, σ', τ, τ', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
    have key := congrArg winding h₉
    rw [winding_prism, winding_prism, h₃, h₄, h₇, h₈, winding_prism, winding_prism, h₁, h₂, h₅, h₆]
      at key
    have e₁ : still (𝟙 _ ≫ f) ≫ 𝟙 _ = still (𝟙 _ ≫ f) := Category.comp_id _
    have e₂ : ((𝟙 _ ≫ f) ▷ Δ[1]) ≫ still (𝟙 _) = still (𝟙 _ ≫ f) := rfl
    have e₃ : ((𝟙 _) ▷ Δ[1]) ≫ loop = loop := rfl
    rw [e₁, e₂, e₃, winding_still, winding_loop] at key
    exact absurd key (by decide)

end ClassifyingSpace

end InfinityCat.ExtensionSquareSanity
