/-
Comparison of algebras over the operad of opens of `ℝⁿ` with `E_n`-algebras on boxes.
-/
import Canon.FactorizationHomology.OpenFamilies
import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.LittleCubesAlgebras
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.FactorizationHomology.BoxOperad.Box

/-!
# Comparison on boxes

The bounded open boxes of `ℝⁿ` with sides parallel to the axes are disks.  Their finite families,
with the inclusions of disjoint boxes in larger ones, form the category of operators of a full
suboperad of the operad of disks in `ℝⁿ`.  Such a family is at once a family of open subsets and,
each box being identified with the cube by its rectilinear parametrisation, an object of the
category of operators of the little `n`-cubes operad.  A functor that turns algebras over the
operad of open subsets of `ℝⁿ` into algebras over `E_n` is the comparison on boxes when the
multiplications it gives are the structure maps of disjoint boxes in larger boxes and its value at
the one cube is the value at `ℝⁿ`.

## Main definitions

* `FactorizationHomology.IsComparedOnBoxes`: the comparison, through the nerve
  `FactorizationHomology.boxTuples n` of the category `BoxTuple n` of finite families of boxes
  and its two readings `FactorizationHomology.boxTupleToCubes` and
  `FactorizationHomology.boxTupleToOpens`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory MonoidalClosed TopologicalSpace Opposite

noncomputable section

namespace FactorizationHomology

open InfinityCat

/-- A finite sequence of boxes in `ℝⁿ`: their number and the boxes. -/
@[implicit_reducible] def BoxTuple (n : ℕ) : Type :=
  Σ k : ℕ, Fin k → RnBox n

namespace BoxTuple

variable {n : ℕ}

/-- The number of boxes. -/
abbrev card (U : BoxTuple n) : ℕ :=
  U.1

/-- The boxes. -/
abbrev box (U : BoxTuple n) : Fin U.card → RnBox n :=
  U.2

/-- The sequence with the given boxes. -/
abbrev of {k : ℕ} (c : Fin k → RnBox n) : BoxTuple n :=
  ⟨k, c⟩

/-- A pointed map is a morphism of families of boxes when it increases the boxes and the boxes
sent to one index are pairwise disjoint. -/
def IsHom (U V : BoxTuple n) (α : Fin U.card → Option (Fin V.card)) : Prop :=
  (∀ a b, α a = some b → U.box a ≤ V.box b) ∧
    ∀ a a' b, α a = some b → α a' = some b → a ≠ a' →
      Disjoint (U.box a).set (U.box a').set

/-- The category of finite families of boxes. -/
instance category : Category.{0} (BoxTuple n) where
  Hom U V := {α : Fin U.card → Option (Fin V.card) // IsHom U V α}
  id U := ⟨some, fun _ _ h => le_of_eq (congrArg U.box (Option.some_injective _ h)),
    fun _ _ _ h h' hne => absurd (Option.some_injective _ (h.trans h'.symm)) hne⟩
  comp {U V W} f g := ⟨fun a => (f.1 a).bind g.1, fun a c h => by
      obtain ⟨b, hb, hc⟩ := Option.bind_eq_some_iff.1 h
      exact (f.2.1 a b hb).trans (g.2.1 b c hc), fun a a' c h h' hne => by
      obtain ⟨b, hb, hc⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b', hb', hc'⟩ := Option.bind_eq_some_iff.1 h'
      by_cases hbb : b = b'
      · subst hbb
        exact f.2.2 a a' b hb hb' hne
      · exact (g.2.2 b b' c hc hc' hbb).mono (RnBox.set_mono (f.2.1 a b hb))
          (RnBox.set_mono (f.2.1 a' b' hb'))⟩
  id_comp f := Subtype.ext (by funext a; rfl)
  comp_id f := Subtype.ext (by funext a; simp)
  assoc f g h := Subtype.ext (by funext a; simp [Option.bind_assoc])

/-- A morphism of families of boxes is determined by its map of indices. -/
@[ext]
theorem hom_ext {U V : BoxTuple n} {f g : U ⟶ V} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- The map of indices of an identity. -/
@[simp] theorem id_apply (U : BoxTuple n) (a : Fin U.card) :
    Subtype.val (𝟙 U) a = some a := rfl

/-- The map of indices of a composite. -/
@[simp] theorem comp_apply {U V W : BoxTuple n} (f : U ⟶ V) (g : V ⟶ W) (a : Fin U.card) :
    Subtype.val (f ≫ g) a = (f.1 a).bind g.1 := rfl

/-- The slot of one box under a morphism: its index and the embedding of the inclusion. -/
def slot {U V : BoxTuple n} (f : U ⟶ V) (a : Fin U.card) : CubeFam.Slot n V.card :=
  if h : (f.1 a).isSome then
    Sum.inr ⟨(f.1 a).get h, RnBox.emb (f.2.1 a _ (Option.some_get h).symm)⟩
  else Sum.inl PUnit.unit

/-- The slot of a box that goes to the index `b`. -/
theorem slot_of_eq_some {U V : BoxTuple n} (f : U ⟶ V) {a : Fin U.card} {b : Fin V.card}
    (h : f.1 a = some b) : slot f a = Sum.inr ⟨b, RnBox.emb (f.2.1 a b h)⟩ := by
  have hs : (f.1 a).isSome := by rw [h]; rfl
  rw [slot, dif_pos hs]
  obtain rfl : (f.1 a).get hs = b := Option.get_of_mem hs h
  rfl

/-- The slot of a box that goes to the base point. -/
theorem slot_of_eq_none {U V : BoxTuple n} (f : U ⟶ V) {a : Fin U.card} (h : f.1 a = none) :
    slot f a = Sum.inl PUnit.unit :=
  dif_neg (by simp [h])

/-- The index of a slot is the map of indices. -/
theorem index_slot {U V : BoxTuple n} (f : U ⟶ V) (a : Fin U.card) :
    (slot f a).index = f.1 a := by
  rcases h : f.1 a with _ | b
  · rw [slot_of_eq_none f h]; rfl
  · rw [slot_of_eq_some f h]; rfl

/-- The slots of a morphism have disjoint little cubes in each cube. -/
theorem isDisjoint_slot {U V : BoxTuple n} (f : U ⟶ V) :
    CubeFam.Slot.IsDisjoint (slot f) := by
  intro a a' b c c' hne h h'
  have hb : f.1 a = some b := by rw [← index_slot f a, h]; rfl
  have hb' : f.1 a' = some b := by rw [← index_slot f a', h']; rfl
  rw [slot_of_eq_some f hb] at h
  rw [slot_of_eq_some f hb'] at h'
  obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
  obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h')).2
  exact (RnBox.disjoint_emb_iff _ _).2 (f.2.2 a a' b hb hb' hne)

/-- Families of boxes read in the category of operators of the little cubes: each box is
identified with the cube by its parametrisation. -/
def toCubeFam (n : ℕ) : BoxTuple n ⥤ CubeFam n where
  obj U := U.card
  map f := ⟨slot f, isDisjoint_slot f⟩
  map_id U := Subtype.ext (funext fun a => by
    change slot (𝟙 U) a = Sum.inr ⟨a, RectEmb.id n⟩
    rw [slot_of_eq_some (𝟙 U) (b := a) rfl, RnBox.emb_refl])
  map_comp {U V W} f g := Subtype.ext (funext fun a => by
    change slot (f ≫ g) a = CubeFam.Slot.comp (slot g) (slot f a)
    rcases hf : f.1 a with _ | b
    · rw [slot_of_eq_none f hf, slot_of_eq_none (f ≫ g) (by simp [hf])]
      rfl
    · rw [slot_of_eq_some f hf]
      rcases hg : g.1 b with _ | c
      · rw [slot_of_eq_none (f ≫ g) (by simp [hf, hg]),
          CubeFam.Slot.comp_inr_inl _ _ _ (slot_of_eq_none g hg)]
      · rw [slot_of_eq_some (f ≫ g) (b := c) (by simp [hf, hg]),
          CubeFam.Slot.comp_inr_inr _ _ _ (slot_of_eq_some g hg), RnBox.emb_comp])

/-- The map of pointed sets of a morphism read in the little cubes. -/
theorem index_toCubeFam_map {U V : BoxTuple n} (f : U ⟶ V) :
    CubeFam.Hom.index ((toCubeFam n).map f) = f.1 :=
  funext (index_slot f)

/-- The boxes of a family as a family of open subsets of `ℝⁿ`. -/
def opens (U : BoxTuple n) : OpenFam (ULift.{u} (Fin n → ℝ)) :=
  ⟨U.card, fun a => (U.box a).openSet⟩

/-- A morphism of families of boxes is one of families of opens, and conversely. -/
theorem isHom_opens_iff {U V : BoxTuple n} (α : Fin U.card → Option (Fin V.card)) :
    OpenFam.IsHom (opens.{u} U) (opens.{u} V) α ↔ IsHom U V α := by
  have hle : ∀ a b, ((U.box a).openSet.{u} : Opens _) ≤ (V.box b).openSet ↔
      U.box a ≤ V.box b := fun a b =>
    (Set.preimage_subset_preimage_iff fun x _ => ⟨ULift.up x, rfl⟩).trans RnBox.set_subset_iff
  have hd : ∀ a a' : Fin U.card,
      Disjoint ((U.box a).openSet.{u} : Set (ULift.{u} (Fin n → ℝ))) (U.box a').openSet ↔
        Disjoint (U.box a).set (U.box a').set := fun a a' => by
    simp only [Set.disjoint_left]
    exact ⟨fun h x hx => h (a := ULift.up x) hx, fun h x hx => h (a := x.down) hx⟩
  exact ⟨fun h => ⟨fun a b e => (hle a b).1 (h.1 a b e),
      fun a a' b e e' hne => (hd a a').1 (h.2 a a' b e e' hne)⟩,
    fun h => ⟨fun a b e => (hle a b).2 (h.1 a b e),
      fun a a' b e e' hne => (hd a a').2 (h.2 a a' b e e' hne)⟩⟩

/-- The functor to families of open subsets of `ℝⁿ`. -/
def toOpenFam (n : ℕ) : BoxTuple n ⥤ OpenFam (ULift.{u} (Fin n → ℝ)) where
  obj U := opens U
  map f := ⟨f.1, (isHom_opens_iff f.1).2 f.2⟩
  map_id _ := rfl
  map_comp _ _ := Subtype.ext (funext fun _ => rfl)

end BoxTuple

/-- The category of operators of the operad of disks in `ℝⁿ` on the colours that are bounded
open boxes with sides parallel to the axes, as a simplicial set in the universe `u`: the nerve of
the category whose objects are the finite sequences of boxes, entries of which may repeat or
overlap as in any category of operators, and whose morphisms (`BoxTuple.category`) are the pointed
maps of indices sending each box only to a box containing it, with the boxes sent to one index
pairwise disjoint.  It is the full suboperad of Lurie's operad of disks (Higher Algebra,
5.4.5.6) on these boxes, a box being recorded by its centre and half sides. -/
def boxTuples (n : ℕ) : SSet.{u} :=
  SSet.uliftFunctor.{u, 0}.obj (nerve (BoxTuple n))

/-- Families of boxes in `ℝⁿ` read in `E_n`: each box is identified with the cube. -/
def boxTupleToCubes (n : ℕ) : boxTuples.{u} n ⟶ LittleCubesOperad.lift.{u} n :=
  SSet.uliftFunctor.{u, 0}.map (nerveMap (BoxTuple.toCubeFam n) ≫ LittleCubesOperad.ofNerve n)

/-- Families of boxes in `ℝⁿ` read as families of open subsets. -/
def boxTupleToOpens (n : ℕ) : boxTuples.{u} n ⟶ nerve (OpenFam (ULift.{u} (Fin n → ℝ))) where
  app _ := ↾fun x => (x.down ⋙ BoxTuple.toOpenFam.{u} n : ComposableArrows _ _)

/-- A map `Φ : S → T`, from a space `S` of maps `F` out of families of open subsets of `ℝⁿ` to a
space `T` of maps out of `E_n`, agrees with the identity on boxes and at the whole space when,
naturally in `F`,

* on the families of boxes in `ℝⁿ`, with disjoint boxes in larger boxes as morphisms, `Φ F` read
  through the rectilinear parametrisation of each box by the cube (`boxTupleToCubes`) is
  naturally equivalent to `F`: the multiplications of `Φ F` are the structure maps of `F`;
* the value of `Φ F` at the one cube is naturally equivalent to `F(ℝⁿ)`.

The map `boxTupleToCubes` is Lurie's map from the operad of disks to `E_n` (Higher Algebra,
5.4.5.8) on the disks that are boxes.  For locally constant algebras the second condition follows
from the first, as a box has the value of the whole space.

See more: brochier-jordan-snyder-dualizability p.30
See more: standard notion (agreement of two functors on boxes and at the whole space; compare Lurie, Higher Algebra, 5.4.5.9)
Convention: `E_n` is the operad of little cubes, so bounded boxes with sides parallel to the axes, anywhere in `ℝⁿ`, stand for balls; families are meant for algebras, maps over `N(Fin_*)`, and `V` for the total space of a symmetric monoidal ∞-category, where equivalences at each object give a natural one. -/
def IsComparedOnBoxes (n : ℕ) {V : SSet.{u}}
    (S : ((ihom (nerve (OpenFam (ULift.{u} (Fin n → ℝ))))).obj V).Subcomplex)
    (T : ((ihom (LittleCubesOperad.lift.{u} n)).obj V).Subcomplex)
    (Φ : (S : SSet.{u}) ⟶ (T : SSet.{u})) : Prop :=
  AreNaturallyEquivalent (S.ι ≫ (pre (boxTupleToOpens.{u} n)).app V)
      (Φ ≫ T.ι ≫ (pre (boxTupleToCubes.{u} n)).app V) ∧
    AreNaturallyEquivalent
      (S.ι ≫ (pre (SSet.const (X := Δ[0])
        (ComposableArrows.mk₀ (OpenFam.single.obj (⊤ : Opens (ULift.{u} (Fin n → ℝ)))) :
          (nerve (OpenFam (ULift.{u} (Fin n → ℝ)))) _⦋0⦌))).app V)
      (Φ ≫ T.ι ≫ (pre (SSet.const (X := Δ[0])
        (ULift.up (LittleCubesOperad.vertex n 1) :
          (LittleCubesOperad.lift.{u} n) _⦋0⦌))).app V)

end FactorizationHomology
