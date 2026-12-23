import Canon.CategoryTheory.StrictNCategory.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Category.Cat

universe u

namespace StrictNCatAgreement

open CategoryTheory

/-- Two strict functors with the same map on cells are equal. -/
theorem hom_ext {n : ℕ} {X Y : StrictNCat.{u} n} {F G : X ⟶ Y} (h : F.toFun = G.toFun) :
    F = G := by
  obtain ⟨f, _, _, _⟩ := F
  obtain ⟨g, _, _, _⟩ := G
  subst h
  rfl

/-- In a strict 0-category every `j`-source is the identity. -/
theorem zero_src {C : Type u} (S : StrictNCategory 0 C) (j : ℕ) (a : C) : S.src j a = a :=
  S.src_of_le j a (Nat.zero_le j)

/-- In a strict 0-category every `j`-target is the identity. -/
theorem zero_tgt {C : Type u} (S : StrictNCategory 0 C) (j : ℕ) (a : C) : S.tgt j a = a :=
  S.tgt_of_le j a (Nat.zero_le j)

/-- In a strict 0-category a `j`-composable pair is a pair of equal cells, and its composite is
that cell. -/
theorem zero_comp {C : Type u} (S : StrictNCategory 0 C) (j : ℕ) (a b : C)
    (h : S.tgt j a = S.src j b) : a = b ∧ S.comp j a b = a := by
  rw [zero_tgt, zero_src] at h
  subst h
  have h' := S.id_comp j a
  rw [zero_src] at h'
  exact ⟨rfl, h'⟩

/-- The discrete strict `n`-category on a type: every source and target is the identity and
every composite is its first cell (so only a cell with itself is composable). -/
def discrete (n : ℕ) (C : Type u) : StrictNCategory n C where
  src _ a := a
  tgt _ a := a
  comp _ a _ := a
  src_of_le _ _ _ := rfl
  tgt_of_le _ _ _ := rfl
  bdry_low _ _ _ _ := ⟨rfl, rfl, rfl, rfl⟩
  bdry_high _ _ _ _ := ⟨rfl, rfl, rfl, rfl⟩
  bdry_comp _ _ _ h := ⟨rfl, h⟩
  bdry_comp_high _ _ _ _ _ _ := ⟨rfl, rfl⟩
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  assoc _ _ _ _ _ _ := rfl
  interchange _ _ _ _ _ _ _ _ _ _ := rfl

/-- A map of cells between strict 0-categories is a strict functor. -/
def zeroHomOfFun {X Y : StrictNCat.{u} 0} (f : X.carrier → Y.carrier) : X ⟶ Y where
  toFun := f
  map_src j a := by rw [zero_src, zero_src]
  map_tgt j a := by rw [zero_tgt, zero_tgt]
  map_comp j a b h := by
    obtain ⟨hab, hc⟩ := zero_comp X.str j a b h
    subst hab
    rw [hc, (zero_comp Y.str j (f a) (f a) (by rw [zero_tgt, zero_src])).2]

/-- Between strict 0-categories, strict functors are exactly the maps of cells. -/
def zeroHomEquiv (X Y : StrictNCat.{u} 0) : (X ⟶ Y) ≃ (X.carrier → Y.carrier) where
  toFun F := F.toFun
  invFun f := zeroHomOfFun f
  left_inv _ := hom_ext rfl
  right_inv _ := rfl

/-- The cells of a strict `n`-category, as a functor to types. -/
def cells (n : ℕ) : StrictNCat.{u} n ⥤ Type u where
  obj X := X.carrier
  map F := TypeCat.ofHom F.toFun
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A type as a discrete strict `n`-category, functorially. -/
def discreteFunctor (n : ℕ) : Type u ⥤ StrictNCat.{u} n where
  obj C := ⟨C, discrete n C⟩
  map f := ⟨fun x => f x, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Every strict 0-category is isomorphic, by the identity on cells, to the discrete one on its
cells: the composite of a non-composable pair carries no information. -/
def zeroIsoDiscrete (X : StrictNCat.{u} 0) : X ≅ (discreteFunctor 0).obj X.carrier where
  hom := zeroHomOfFun id
  inv := zeroHomOfFun id
  hom_inv_id := hom_ext rfl
  inv_hom_id := hom_ext rfl

/-- The base of the printed induction: strict 0-categories with strict functors form a category
equivalent to `Type u`, by their cells. -/
def zeroEquivalence : StrictNCat.{u} 0 ≌ Type u :=
  CategoryTheory.Equivalence.mk (cells 0) (discreteFunctor 0)
    (NatIso.ofComponents zeroIsoDiscrete fun _ => hom_ext rfl)
    (NatIso.ofComponents (fun C => Iso.refl C) fun _ => rfl)

/-- The equivalence `StrictNCat 0 ≌ Type u` sends a strict 0-category to its type of cells. -/
theorem zeroEquivalence_functor_obj (X : StrictNCat.{u} 0) :
    zeroEquivalence.functor.obj X = X.carrier :=
  rfl

section Products

variable {n : ℕ}

/-- The product of two strict `n`-categories: pairs of cells, with sources, targets and
composites taken in each factor. -/
def prod {C D : Type u} (S : StrictNCategory n C) (T : StrictNCategory n D) :
    StrictNCategory n (C × D) where
  src j a := (S.src j a.1, T.src j a.2)
  tgt j a := (S.tgt j a.1, T.tgt j a.2)
  comp j a b := (S.comp j a.1 b.1, T.comp j a.2 b.2)
  src_of_le j a h := Prod.ext (S.src_of_le j a.1 h) (T.src_of_le j a.2 h)
  tgt_of_le j a h := Prod.ext (S.tgt_of_le j a.1 h) (T.tgt_of_le j a.2 h)
  bdry_low i j a h := by
    obtain ⟨s₁, s₂, s₃, s₄⟩ := S.bdry_low i j a.1 h
    obtain ⟨t₁, t₂, t₃, t₄⟩ := T.bdry_low i j a.2 h
    exact ⟨Prod.ext s₁ t₁, Prod.ext s₂ t₂, Prod.ext s₃ t₃, Prod.ext s₄ t₄⟩
  bdry_high i j a h := by
    obtain ⟨s₁, s₂, s₃, s₄⟩ := S.bdry_high i j a.1 h
    obtain ⟨t₁, t₂, t₃, t₄⟩ := T.bdry_high i j a.2 h
    exact ⟨Prod.ext s₁ t₁, Prod.ext s₂ t₂, Prod.ext s₃ t₃, Prod.ext s₄ t₄⟩
  bdry_comp j a b h := by
    obtain ⟨s₁, s₂⟩ := S.bdry_comp j a.1 b.1 (congrArg Prod.fst h)
    obtain ⟨t₁, t₂⟩ := T.bdry_comp j a.2 b.2 (congrArg Prod.snd h)
    exact ⟨Prod.ext s₁ t₁, Prod.ext s₂ t₂⟩
  bdry_comp_high i j a b h h' := by
    obtain ⟨s₁, s₂⟩ := S.bdry_comp_high i j a.1 b.1 h (congrArg Prod.fst h')
    obtain ⟨t₁, t₂⟩ := T.bdry_comp_high i j a.2 b.2 h (congrArg Prod.snd h')
    exact ⟨Prod.ext s₁ t₁, Prod.ext s₂ t₂⟩
  id_comp j a := Prod.ext (S.id_comp j a.1) (T.id_comp j a.2)
  comp_id j a := Prod.ext (S.comp_id j a.1) (T.comp_id j a.2)
  assoc j a b c h h' := Prod.ext
    (S.assoc j a.1 b.1 c.1 (congrArg Prod.fst h) (congrArg Prod.fst h'))
    (T.assoc j a.2 b.2 c.2 (congrArg Prod.snd h) (congrArg Prod.snd h'))
  interchange i j a b c d h h₁ h₂ h₃ := Prod.ext
    (S.interchange i j a.1 b.1 c.1 d.1 h (congrArg Prod.fst h₁) (congrArg Prod.fst h₂)
      (congrArg Prod.fst h₃))
    (T.interchange i j a.2 b.2 c.2 d.2 h (congrArg Prod.snd h₁) (congrArg Prod.snd h₂)
      (congrArg Prod.snd h₃))

/-- The product of two objects of `StrictNCat n`. -/
def prodObj (X Y : StrictNCat.{u} n) : StrictNCat.{u} n :=
  ⟨X.carrier × Y.carrier, prod X.str Y.str⟩

/-- The product of two objects of `StrictNCat n`, with its two projections. -/
def prodFan (X Y : StrictNCat.{u} n) : Limits.BinaryFan X Y :=
  Limits.BinaryFan.mk (P := prodObj X Y)
    (⟨Prod.fst, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩ : prodObj X Y ⟶ X)
    (⟨Prod.snd, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩ : prodObj X Y ⟶ Y)

/-- The pair of two strict functors with a common source, into the product. -/
def prodLift {T X Y : StrictNCat.{u} n} (F : T ⟶ X) (G : T ⟶ Y) : T ⟶ prodObj X Y :=
  ⟨fun z => (F.toFun z, G.toFun z), fun j a => Prod.ext (F.map_src j a) (G.map_src j a),
    fun j a => Prod.ext (F.map_tgt j a) (G.map_tgt j a),
    fun j a b h => Prod.ext (F.map_comp j a b h) (G.map_comp j a b h)⟩

/-- The cellwise product is a product in `StrictNCat n`. -/
def prodFanIsLimit (X Y : StrictNCat.{u} n) : Limits.IsLimit (prodFan X Y) :=
  Limits.BinaryFan.IsLimit.mk (prodFan X Y) prodLift (fun _ _ => hom_ext rfl)
    (fun _ _ => hom_ext rfl) fun _ _ _ h₁ h₂ => hom_ext <| funext fun z =>
      Prod.ext (congrArg (fun F => StrictNFunctor.toFun F z) h₁)
        (congrArg (fun F => StrictNFunctor.toFun F z) h₂)

/-- The strict `n`-category with a single cell. -/
def point : StrictNCat.{u} n :=
  ⟨PUnit, discrete n PUnit⟩

/-- The strict `n`-category with a single cell is terminal in `StrictNCat n`. -/
def pointIsTerminal : Limits.IsTerminal (point : StrictNCat.{u} n) :=
  Limits.IsTerminal.ofUniqueHom
    (fun _ => ⟨fun _ => PUnit.unit, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)
    fun _ _ => hom_ext rfl

/-- Strict `n`-categories with strict functors have finite products: the first input of the
printed induction, whose step enriches in `StrictNCat n` with its cartesian product. -/
theorem hasFiniteProducts : Limits.HasFiniteProducts (StrictNCat.{u} n) := by
  have : Limits.HasBinaryProducts (StrictNCat.{u} n) :=
    @Limits.hasBinaryProducts_of_hasLimit_pair _ _ fun {X Y} =>
      Limits.HasLimit.mk ⟨prodFan X Y, prodFanIsLimit X Y⟩
  have : Limits.HasTerminal (StrictNCat.{u} n) := pointIsTerminal.hasTerminal
  exact hasFiniteProducts_of_has_binary_and_terminal

end Products

section One

variable {C : Type u} (S : StrictNCategory 1 C)

/-- The objects of the category underlying a strict 1-category: the cells fixed by `s_0`. -/
def Obj : Type u :=
  {a : C // S.src 0 a = a}

/-- A cell fixed by `s_0` is fixed by `t_0`. -/
theorem tgt_of_src_eq {a : C} (h : S.src 0 a = a) : S.tgt 0 a = a := by
  have h' := (S.bdry_high 0 0 a le_rfl).2.1
  rwa [h] at h'

/-- The category underlying a strict 1-category: objects the cells fixed by `s_0`, a morphism
`x ⟶ y` a cell with 0-source `x` and 0-target `y`, the identity of `x` the cell `x`, and
composition `∗₀` in diagrammatic order. -/
instance underlying : Category.{u} (Obj S) where
  Hom x y := {f : C // S.src 0 f = x.1 ∧ S.tgt 0 f = y.1}
  id x := ⟨x.1, x.2, tgt_of_src_eq S x.2⟩
  comp f g := ⟨S.comp 0 f.1 g.1, by
    obtain ⟨h₁, h₂⟩ := S.bdry_comp 0 f.1 g.1 (f.2.2.trans g.2.1.symm)
    exact ⟨h₁.trans f.2.1, h₂.trans g.2.2⟩⟩
  id_comp f := Subtype.ext
    ((congrArg (fun c => S.comp 0 c f.1) f.2.1.symm).trans (S.id_comp 0 f.1))
  comp_id f := Subtype.ext
    ((congrArg (fun c => S.comp 0 f.1 c) f.2.2.symm).trans (S.comp_id 0 f.1))
  assoc f g h := Subtype.ext
    (S.assoc 0 f.1 g.1 h.1 (f.2.2.trans g.2.1.symm) (g.2.2.trans h.2.1.symm))

/-- The category underlying a strict 1-category, as an object of `Cat`. -/
def underlyingCat : Cat.{u, u} :=
  Cat.of (Obj S)

/-- A strict functor of strict 1-categories is a functor of the underlying categories. -/
def underlyingFunctor {X Y : StrictNCat.{u} 1} (F : X ⟶ Y) :
    underlyingCat X.str ⟶ underlyingCat Y.str :=
  Functor.toCatHom
    { obj x := ⟨F.toFun x.1, by rw [← F.map_src, x.2]⟩
      map f := ⟨F.toFun f.1, by rw [← F.map_src, f.2.1], by rw [← F.map_tgt, f.2.2]⟩
      map_id _ := rfl
      map_comp f g := Subtype.ext (F.map_comp 0 f.1 g.1 (f.2.2.trans g.2.1.symm)) }

/-- Strict 1-categories and strict functors to small categories and functors: the comparison of
the one-sorted form with the printed one at `n = 1`, in one direction. -/
def toCat : StrictNCat.{u} 1 ⥤ Cat.{u, u} where
  obj X := underlyingCat X.str
  map F := underlyingFunctor F
  map_id _ := Cat.Hom.ext rfl
  map_comp _ _ := Cat.Hom.ext rfl

/-- The functor to `Cat` forgets nothing of a strict functor: a strict functor of strict
1-categories is determined by the functor of the underlying categories. -/
theorem toCat_map_injective {X Y : StrictNCat.{u} 1} {F G : X ⟶ Y}
    (h : toCat.map F = toCat.map G) : F = G := by
  apply hom_ext
  funext a
  have hF := congrArg (fun H : underlyingCat X.str ⟶ underlyingCat Y.str =>
    (H.toFunctor.map (X := ⟨X.str.src 0 a, (X.str.bdry_high 0 0 a le_rfl).1⟩)
      (Y := ⟨X.str.tgt 0 a, (X.str.bdry_high 0 0 a le_rfl).2.2.1⟩)
      ⟨a, rfl, rfl⟩).1) h
  exact hF

/-- In a strict `n`-category, at a level `j ≥ n` a composable pair is a pair of equal cells, and
its composite is that cell. -/
theorem comp_of_le {n : ℕ} {D : Type u} (T : StrictNCategory n D) (j : ℕ) (hj : n ≤ j)
    (a b : D) (h : T.tgt j a = T.src j b) : a = b ∧ T.comp j a b = a := by
  rw [T.tgt_of_le j a hj, T.src_of_le j b hj] at h
  subst h
  have h' := T.id_comp j a
  rw [T.src_of_le j a hj] at h'
  exact ⟨rfl, h'⟩

/-- The 0-source of a cell of a strict 1-category, as an object of the underlying category. -/
def srcObj (a : C) : Obj S :=
  ⟨S.src 0 a, (S.bdry_high 0 0 a le_rfl).1⟩

/-- The 0-target of a cell of a strict 1-category, as an object of the underlying category. -/
def tgtObj (a : C) : Obj S :=
  ⟨S.tgt 0 a, (S.bdry_high 0 0 a le_rfl).2.2.1⟩

/-- A cell of a strict 1-category, as a morphism of the underlying category from its 0-source
to its 0-target. -/
def arrow (a : C) : srcObj S a ⟶ tgtObj S a :=
  ⟨a, rfl, rfl⟩

variable {S}

/-- A functor of underlying categories sends morphisms with the same cell to morphisms with the
same cell. -/
theorem map_val_congr {D : Type u} {T : StrictNCategory 1 D} (G : Obj S ⥤ Obj T)
    {x y x' y' : Obj S} (f : x ⟶ y) (f' : x' ⟶ y') (h : f.1 = f'.1) :
    (G.map f).1 = (G.map f').1 := by
  have hx : x = x' := Subtype.ext (f.2.1.symm.trans ((congrArg (S.src 0) h).trans f'.2.1))
  have hy : y = y' := Subtype.ext (f.2.2.symm.trans ((congrArg (S.tgt 0) h).trans f'.2.2))
  subst hx hy
  have hf : f = f' := Subtype.ext h
  subst hf
  rfl

/-- The cell of an identity of the underlying category is its object. -/
theorem id_val (x : Obj S) : (𝟙 x : x ⟶ x).1 = x.1 :=
  rfl

/-- Composing with a morphism `eqToHom` on the left does not change the cell. -/
theorem eqToHom_comp_val {x x' y : Obj S} (p : x = x') (g : x' ⟶ y) :
    (eqToHom p ≫ g).1 = g.1 := by
  subst p
  rw [eqToHom_refl, Category.id_comp]

/-- Composing with a morphism `eqToHom` on the right does not change the cell. -/
theorem comp_eqToHom_val {x y y' : Obj S} (g : x ⟶ y) (p : y = y') :
    (g ≫ eqToHom p).1 = g.1 := by
  subst p
  rw [eqToHom_refl, Category.comp_id]

/-- The cell map of a functor of underlying categories: a cell goes to the cell of the image of
its arrow. -/
def cellMap {D : Type u} {T : StrictNCategory 1 D} (G : Obj S ⥤ Obj T) (a : C) : D :=
  (G.map (arrow S a)).1

/-- A functor of underlying categories sends the object `x` to the cell of the image of `x`. -/
theorem cellMap_obj {D : Type u} {T : StrictNCategory 1 D} (G : Obj S ⥤ Obj T) (x : Obj S) :
    cellMap G x.1 = (G.obj x).1 :=
  (map_val_congr G (arrow S x.1) (𝟙 x) rfl).trans (congrArg Subtype.val (G.map_id x))

/-- A functor of the underlying categories of strict 1-categories is a strict functor on
cells. -/
def strictOfFunctor {X Y : StrictNCat.{u} 1} (G : Obj X.str ⥤ Obj Y.str) : X ⟶ Y where
  toFun := cellMap G
  map_src j a := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact (cellMap_obj G (srcObj X.str a)).trans (G.map (arrow X.str a)).2.1.symm
    · rw [X.str.src_of_le j a hj, Y.str.src_of_le j _ hj]
  map_tgt j a := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact (cellMap_obj G (tgtObj X.str a)).trans (G.map (arrow X.str a)).2.2.symm
    · rw [X.str.tgt_of_le j a hj, Y.str.tgt_of_le j _ hj]
  map_comp j a b h := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · let g : tgtObj X.str a ⟶ tgtObj X.str b := ⟨b, h.symm, rfl⟩
      have h₁ : cellMap G (X.str.comp 0 a b) = (G.map (arrow X.str a ≫ g)).1 :=
        map_val_congr G _ _ rfl
      have h₂ : (G.map g).1 = cellMap G b := map_val_congr G _ _ rfl
      rw [h₁, G.map_comp]
      exact congrArg (Y.str.comp 0 (G.map (arrow X.str a)).1) h₂
    · obtain ⟨rfl, hc⟩ := comp_of_le X.str j hj a b h
      rw [hc, (comp_of_le Y.str j hj _ _ (by rw [Y.str.tgt_of_le j _ hj,
        Y.str.src_of_le j _ hj])).2]

/-- Every functor of the underlying categories of two strict 1-categories comes from a strict
functor: the comparison functor to `Cat` is full. -/
theorem toCat_map_strictOfFunctor {X Y : StrictNCat.{u} 1}
    (G : underlyingCat X.str ⟶ underlyingCat Y.str) :
    toCat.map (strictOfFunctor G.toFunctor) = G := by
  apply Cat.Hom.ext
  refine CategoryTheory.Functor.ext (fun x => Subtype.ext (cellMap_obj G.toFunctor x))
    fun x y f => ?_
  apply Subtype.ext
  have hf : cellMap G.toFunctor f.1 = (G.toFunctor.map f).1 := map_val_congr _ _ _ rfl
  exact hf.trans ((comp_eqToHom_val _ _).symm.trans (eqToHom_comp_val _ _).symm)

/-- At `n = 1` strict functors are exactly the functors of the underlying categories: the
comparison functor `StrictNCat 1 ⥤ Cat` is full and faithful. -/
theorem toCat_full_faithful : toCat.{u}.Full ∧ toCat.{u}.Faithful :=
  ⟨⟨fun {_ _} G => ⟨strictOfFunctor G.toFunctor, toCat_map_strictOfFunctor G⟩⟩,
    ⟨fun h => toCat_map_injective h⟩⟩

end One

section Arrows

variable (D : Type u) [Category.{u} D] [DecidableEq D]

/-- The arrows of a small category, as one type of cells. -/
abbrev Arr : Type u :=
  Σ (x : D) (y : D), x ⟶ y

/-- The composite of two arrows when the target of the first is the source of the second, and
the first arrow otherwise. -/
def arrComp (a b : Arr D) : Arr D :=
  if h : a.2.1 = b.1 then ⟨a.1, b.2.1, a.2.2 ≫ eqToHom h ≫ b.2.2⟩ else a

/-- The composite of two composable arrows is their composite in the category. -/
theorem arrComp_mk {x y z : D} (f : x ⟶ y) (g : y ⟶ z) :
    arrComp D ⟨x, y, f⟩ ⟨y, z, g⟩ = ⟨x, z, f ≫ g⟩ := by
  unfold arrComp
  rw [dif_pos rfl, eqToHom_refl, Category.id_comp]

/-- The strict 1-category of the arrows of a small category whose objects have decidable
equality: 0-source and 0-target are the identities at the two ends, `∗₀` is the composite of
composable arrows (and the first arrow otherwise), and every higher source, target and
composite is trivial. -/
def arrowsStr : StrictNCategory 1 (Arr D) where
  src j a := if j = 0 then ⟨a.1, a.1, 𝟙 a.1⟩ else a
  tgt j a := if j = 0 then ⟨a.2.1, a.2.1, 𝟙 a.2.1⟩ else a
  comp j a b := if j = 0 then
      arrComp D a b else a
  src_of_le j a h := if_neg (by omega)
  tgt_of_le j a h := if_neg (by omega)
  bdry_low i j a h := by
    rcases j with _ | j
    · omega
    · rcases i with _ | i <;> simp
  bdry_high i j a h := by
    rcases j with _ | j
    · obtain rfl : i = 0 := by omega
      simp
    · rcases i with _ | i <;> simp
  bdry_comp j a b h := by
    rcases j with _ | j
    · obtain ⟨x, y, f⟩ := a
      obtain ⟨y', z, g⟩ := b
      change (⟨y, y, 𝟙 y⟩ : Arr D) = ⟨y', y', 𝟙 y'⟩ at h
      cases h
      simp only [↓reduceIte]
      rw [arrComp_mk]
      exact ⟨rfl, rfl⟩
    · simp only [Nat.add_one_ne_zero, ↓reduceIte] at h
      refine ⟨by simp, ?_⟩
      simpa using h
  bdry_comp_high i j a b h h' := by
    rcases i with _ | i
    · omega
    · simp
  id_comp j a := by
    rcases j with _ | j
    · obtain ⟨x, y, f⟩ := a
      change arrComp D ⟨x, x, 𝟙 x⟩ ⟨x, y, f⟩ = ⟨x, y, f⟩
      rw [arrComp_mk, Category.id_comp]
    · rfl
  comp_id j a := by
    rcases j with _ | j
    · obtain ⟨x, y, f⟩ := a
      change arrComp D ⟨x, y, f⟩ ⟨y, y, 𝟙 y⟩ = ⟨x, y, f⟩
      rw [arrComp_mk, Category.comp_id]
    · rfl
  assoc j a b c h h' := by
    rcases j with _ | j
    · obtain ⟨x, y, f⟩ := a
      obtain ⟨y', z, g⟩ := b
      obtain ⟨z', w, k⟩ := c
      change (⟨y, y, 𝟙 y⟩ : Arr D) = ⟨y', y', 𝟙 y'⟩ at h
      change (⟨z, z, 𝟙 z⟩ : Arr D) = ⟨z', z', 𝟙 z'⟩ at h'
      cases h
      cases h'
      change arrComp D (arrComp D ⟨x, y, f⟩ ⟨y, z, g⟩) ⟨z, w, k⟩ =
        arrComp D ⟨x, y, f⟩ (arrComp D ⟨y, z, g⟩ ⟨z, w, k⟩)
      rw [arrComp_mk, arrComp_mk, arrComp_mk, arrComp_mk, Category.assoc]
    · rfl
  interchange i j a b c d h h₁ h₂ h₃ := by
    rcases j with _ | j
    · omega
    · simp only [Nat.add_one_ne_zero, ↓reduceIte]

/-- An object of a small category, as an object of the category underlying its strict
1-category of arrows: its identity. -/
def toObj (d : D) : Obj (arrowsStr D) :=
  ⟨⟨d, d, 𝟙 d⟩, rfl⟩

/-- A small category to the category underlying its strict 1-category of arrows. -/
def toArrows : D ⥤ Obj (arrowsStr D) where
  obj := toObj D
  map {d e} g := ⟨⟨d, e, g⟩, rfl, rfl⟩
  map_id _ := rfl
  map_comp {d e e'} g k := Subtype.ext (by
    show (⟨d, e', g ≫ k⟩ : Arr D) = arrComp D ⟨d, e, g⟩ ⟨e, e', k⟩
    rw [arrComp_mk])

variable {D}

/-- Every object of the category underlying the strict 1-category of arrows is an identity. -/
theorem obj_eq (x : Obj (arrowsStr D)) : ∃ d, x = toObj D d := by
  obtain ⟨⟨a, b, f⟩, hx⟩ := x
  change (⟨a, a, 𝟙 a⟩ : Arr D) = ⟨a, b, f⟩ at hx
  cases hx
  exact ⟨a, rfl⟩

/-- Every morphism of the category underlying the strict 1-category of arrows between two
identities is an arrow. -/
theorem hom_eq {d e : D} (f : toObj D d ⟶ toObj D e) : ∃ g : d ⟶ e, f = (toArrows D).map g := by
  obtain ⟨⟨a, b, φ⟩, h₁, h₂⟩ := f
  change (⟨a, a, 𝟙 a⟩ : Arr D) = ⟨d, d, 𝟙 d⟩ at h₁
  change (⟨b, b, 𝟙 b⟩ : Arr D) = ⟨e, e, 𝟙 e⟩ at h₂
  cases h₁
  cases h₂
  exact ⟨φ, rfl⟩

/-- The 0-source of a morphism of the underlying category is the source of its arrow. -/
theorem src_fst {x y : Obj (arrowsStr D)} (f : x ⟶ y) : x.1.1 = f.1.1 :=
  (congrArg Sigma.fst f.2.1).symm

/-- The 0-target of a morphism of the underlying category is the target of its arrow. -/
theorem tgt_fst {x y : Obj (arrowsStr D)} (f : x ⟶ y) : f.1.2.1 = y.1.1 :=
  congrArg Sigma.fst f.2.2

/-- The category underlying the strict 1-category of arrows back to the small category: an
object goes to its end, a morphism to its arrow. -/
def fromArrows : Obj (arrowsStr D) ⥤ D where
  obj x := x.1.1
  map f := eqToHom (src_fst f) ≫ f.1.2.2 ≫ eqToHom (tgt_fst f)
  map_id x := by
    obtain ⟨d, rfl⟩ := obj_eq x
    change eqToHom (rfl : d = d) ≫ 𝟙 d ≫ eqToHom (rfl : d = d) = 𝟙 d
    simp
  map_comp {x y z} f g := by
    obtain ⟨d, rfl⟩ := obj_eq x
    obtain ⟨e, rfl⟩ := obj_eq y
    obtain ⟨e', rfl⟩ := obj_eq z
    obtain ⟨φ, rfl⟩ := hom_eq f
    obtain ⟨ψ, rfl⟩ := hom_eq g
    have key : ∀ {x y : Obj (arrowsStr D)} (m m' : x ⟶ y), m = m' →
        eqToHom (src_fst m) ≫ m.1.2.2 ≫ eqToHom (tgt_fst m) =
          eqToHom (src_fst m') ≫ m'.1.2.2 ≫ eqToHom (tgt_fst m') := by
      rintro _ _ m _ rfl
      rfl
    refine (key _ _ ((toArrows D).map_comp φ ψ).symm).trans ?_
    change eqToHom (rfl : d = d) ≫ (φ ≫ ψ) ≫ eqToHom (rfl : e' = e') =
      (eqToHom (rfl : d = d) ≫ φ ≫ eqToHom (rfl : e = e)) ≫
        eqToHom (rfl : e = e) ≫ ψ ≫ eqToHom (rfl : e' = e')
    simp

/-- Going to the arrows and back is the identity functor. -/
theorem toArrows_comp_fromArrows : toArrows D ⋙ fromArrows = 𝟭 D := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun d e g => ?_
  change eqToHom (rfl : d = d) ≫ g ≫ eqToHom (rfl : e = e) =
    eqToHom (rfl : d = d) ≫ g ≫ eqToHom (rfl : e = e)
  rfl

/-- Going back from the arrows and to them again is the identity functor. -/
theorem fromArrows_comp_toArrows : fromArrows ⋙ toArrows D = 𝟭 (Obj (arrowsStr D)) := by
  refine CategoryTheory.Functor.ext (fun x => ?_) fun x y f => ?_
  · obtain ⟨d, rfl⟩ := obj_eq x
    rfl
  · obtain ⟨d, rfl⟩ := obj_eq x
    obtain ⟨e, rfl⟩ := obj_eq y
    obtain ⟨φ, rfl⟩ := hom_eq f
    apply Subtype.ext
    refine Eq.trans ?_ ((eqToHom_comp_val _ _).trans (comp_eqToHom_val _ _)).symm
    change (⟨d, e, eqToHom (rfl : d = d) ≫ φ ≫ eqToHom (rfl : e = e)⟩ : Arr D) = ⟨d, e, φ⟩
    simp

/-- A small category whose objects have decidable equality is isomorphic, in `Cat`, to the
category underlying its strict 1-category of arrows. -/
def underlyingArrowsIso : underlyingCat (arrowsStr D) ≅ Cat.of D where
  hom := (fromArrows (D := D)).toCatHom
  inv := (toArrows D).toCatHom
  hom_inv_id := Cat.Hom.ext (fromArrows_comp_toArrows (D := D))
  inv_hom_id := Cat.Hom.ext (toArrows_comp_fromArrows (D := D))

end Arrows

/-- The comparison functor `StrictNCat 1 ⥤ Cat` is essentially surjective: every small
category is, up to isomorphism, the category underlying a strict 1-category. The proof decides
equality of objects classically. -/
theorem toCat_essSurj : toCat.{u}.EssSurj where
  mem_essImage D := by
    classical
    exact ⟨⟨Arr D, arrowsStr D⟩, ⟨underlyingArrowsIso⟩⟩

/-- At `n = 1` the one-sorted form agrees with the printed one: the comparison functor
`StrictNCat 1 ⥤ Cat` is an equivalence of categories (full, faithful and essentially
surjective). -/
theorem toCat_isEquivalence : toCat.{u}.IsEquivalence :=
  have := toCat_full_faithful.1
  have := toCat_full_faithful.2
  have := toCat_essSurj
  { }

/-- Strict 1-categories with strict functors form a category equivalent to `Cat`; the
equivalence is given by `toCat`. -/
theorem nonempty_one_equivalence_cat : Nonempty (StrictNCat.{u} 1 ≌ Cat.{u, u}) :=
  have := toCat_isEquivalence.{u}
  ⟨toCat.asEquivalence⟩

end StrictNCatAgreement
