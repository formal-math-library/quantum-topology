import Canon.Lemmas.ComplementaryLemmas.OmegaCat.Basic
import Mathlib.Order.Basic

/-!
# Morphisms of a strict ω-category and their composition

The cells of a strict ω-category `X` from an object `x` to an object `y` form a strict ω-category
`Mor(x, y)`, and composition along the objects is a strict ω-functor
`Mor(x, y) × Mor(y, z) ⟶ Mor(x, z)`.

## Main definitions

* `ComplementaryLemmas.OmegaCat.mor`: the strict ω-category of morphisms between two objects.
* `ComplementaryLemmas.OmegaCat.prod`: the product of two strict ω-categories.
* `ComplementaryLemmas.OmegaCat.compFunctor`: composition, a strict ω-functor.
-/

universe u

open CategoryTheory

namespace ComplementaryLemmas.OmegaCat

variable (X : OmegaCat.{u})

/-- The objects (`0`-cells) of a strict ω-category. -/
abbrev Obj : Type u := {x : X.carrier // X.str.src 0 x = x}

variable {X}

/-- An object is its own `j`-source. -/
theorem src_obj (x : X.Obj) (j : ℕ) : X.str.src j x.1 = x.1 :=
  X.str.src_eq_of_le (Nat.zero_le j) x.2

/-- An object is its own `j`-target. -/
theorem tgt_obj (x : X.Obj) (j : ℕ) : X.str.tgt j x.1 = x.1 :=
  X.str.tgt_eq_of_le (Nat.zero_le j) x.2

/-- An object composed with itself is itself. -/
theorem comp_obj (x : X.Obj) (j : ℕ) : X.str.comp j x.1 x.1 = x.1 :=
  X.str.comp_self (src_obj x j)

/-- The `0`-source of a cell, an object. -/
def source (c : X.carrier) : X.Obj := ⟨X.str.src 0 c, X.str.src_src_of_le (Nat.le_refl 0) c⟩

/-- The `0`-target of a cell, an object. -/
def target (c : X.carrier) : X.Obj := ⟨X.str.tgt 0 c, X.str.src_tgt_of_le (Nat.le_refl 0) c⟩

/-- A strict ω-functor on objects. -/
def mapObj {X Y : OmegaCat.{u}} (F : X ⟶ Y) (x : X.Obj) : Y.Obj :=
  ⟨F.toFun x.1, by rw [← F.map_src, x.2]⟩

/-- The cells of `X` with `0`-source `x` and `0`-target `y`. -/
abbrev MorCell (x y : X.Obj) : Type u :=
  {c : X.carrier // X.str.src 0 c = x.1 ∧ X.str.tgt 0 c = y.1}

variable {x y : X.Obj}

/-- The `j`-source in a morphism ω-category. -/
def morSrc (j : ℕ) (c : MorCell x y) : MorCell x y :=
  ⟨X.str.src (j + 1) c.1, by
    rw [X.str.src_src_of_lt j.succ_pos, X.str.tgt_src_of_lt j.succ_pos]; exact c.2⟩

/-- The `j`-target in a morphism ω-category. -/
def morTgt (j : ℕ) (c : MorCell x y) : MorCell x y :=
  ⟨X.str.tgt (j + 1) c.1, by
    rw [X.str.src_tgt_of_lt j.succ_pos, X.str.tgt_tgt_of_lt j.succ_pos]; exact c.2⟩

open scoped Classical in
/-- The composite in a morphism ω-category: that of `X` for cells that meet. -/
noncomputable def morComp (j : ℕ) (a b : MorCell x y) : MorCell x y :=
  if h : X.str.tgt (j + 1) a.1 = X.str.src (j + 1) b.1 then
    ⟨X.str.comp (j + 1) a.1 b.1, by
      rw [← X.str.src_src_of_lt j.succ_pos, ← X.str.tgt_tgt_of_lt j.succ_pos,
        (X.str.bdry_comp _ _ _ h).1, (X.str.bdry_comp _ _ _ h).2,
        X.str.src_src_of_lt j.succ_pos, X.str.tgt_tgt_of_lt j.succ_pos]
      exact ⟨a.2.1, b.2.2⟩⟩ else a

/-- The composite in a morphism ω-category of two cells that meet is that of `X`. -/
theorem morComp_val_of_eq {j : ℕ} {a b : MorCell x y}
    (h : X.str.tgt (j + 1) a.1 = X.str.src (j + 1) b.1) :
    (morComp j a b).1 = X.str.comp (j + 1) a.1 b.1 := by
  rw [morComp, dif_pos h]

/-- The composite in a morphism ω-category of two cells that meet there is that of `X`. -/
theorem morComp_val {j : ℕ} {a b : MorCell x y} (h : morTgt j a = morSrc j b) :
    (morComp j a b).1 = X.str.comp (j + 1) a.1 b.1 :=
  morComp_val_of_eq (congrArg Subtype.val h)

variable (x y)

/-- The strict ω-category of morphisms from the object `x` to the object `y`: the cells of `X` with
`0`-source `x` and `0`-target `y`, all dimensions lowered by one. -/
noncomputable def mor : OmegaCat.{u} :=
  ⟨MorCell x y, .of
      (src := morSrc)
      (tgt := morTgt)
      (comp := morComp)
      (exists_dim := fun a => by
        obtain ⟨j, hj⟩ := X.str.exists_dim a.1
        exact ⟨j, Subtype.ext (X.str.src_eq_of_le j.le_succ hj)⟩)
      (bdry_low := fun i j a h => by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := X.str.bdry_low (i + 1) (j + 1) a.1 (Nat.succ_lt_succ h)
        exact ⟨Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃, Subtype.ext h₄⟩)
      (bdry_high := fun i j a h => by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := X.str.bdry_high (i + 1) (j + 1) a.1 (Nat.succ_le_succ h)
        exact ⟨Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃, Subtype.ext h₄⟩)
      (bdry_comp := fun j a b h => by
        obtain ⟨h₁, h₂⟩ := X.str.bdry_comp (j + 1) a.1 b.1 (congrArg Subtype.val h)
        exact ⟨Subtype.ext ((congrArg _ (morComp_val h)).trans h₁),
          Subtype.ext ((congrArg _ (morComp_val h)).trans h₂)⟩)
      (bdry_comp_high := fun i j a b hij h => by
        have hij := Nat.succ_lt_succ hij
        have h' := congrArg Subtype.val h
        obtain ⟨h₁, h₂⟩ := X.str.bdry_comp_high (i + 1) (j + 1) a.1 b.1 hij h'
        have e₁ : morTgt j (morSrc i a) = morSrc j (morSrc i b) := Subtype.ext
          ((X.str.tgt_src_of_lt hij _).trans (h'.trans (X.str.src_src_of_lt hij _).symm))
        have e₂ : morTgt j (morTgt i a) = morSrc j (morTgt i b) := Subtype.ext
          ((X.str.tgt_tgt_of_lt hij _).trans (h'.trans (X.str.src_tgt_of_lt hij _).symm))
        exact ⟨Subtype.ext (((congrArg _ (morComp_val h)).trans h₁).trans (morComp_val e₁).symm),
          Subtype.ext (((congrArg _ (morComp_val h)).trans h₂).trans (morComp_val e₂).symm)⟩)
      (id_comp := fun j a => by
        have h : morTgt j (morSrc j a) = morSrc j a :=
          Subtype.ext (X.str.tgt_src_of_le (Nat.le_refl _) _)
        exact Subtype.ext ((morComp_val h).trans (X.str.id_comp _ _)))
      (comp_id := fun j a => by
        have h : morTgt j a = morSrc j (morTgt j a) :=
          Subtype.ext (X.str.src_tgt_of_le (Nat.le_refl _) _).symm
        exact Subtype.ext ((morComp_val h).trans (X.str.comp_id _ _)))
      (assoc := fun j a b c h h' => by
        have h₁ : morTgt j (morComp j a b) = morSrc j c := Subtype.ext
          (((congrArg _ (morComp_val h)).trans
            (X.str.bdry_comp _ _ _ (congrArg Subtype.val h)).2).trans (congrArg Subtype.val h'))
        have h₂ : morTgt j a = morSrc j (morComp j b c) := Subtype.ext
          ((congrArg Subtype.val h).trans ((congrArg _ (morComp_val h')).trans
            (X.str.bdry_comp _ _ _ (congrArg Subtype.val h')).1).symm)
        refine Subtype.ext ((morComp_val h₁).trans (Eq.trans ?_ (morComp_val h₂).symm))
        rw [morComp_val h, morComp_val h']
        exact X.str.assoc _ _ _ _ (congrArg Subtype.val h) (congrArg Subtype.val h'))
      (interchange := fun i j a b c d hij h h' h'' => by
        have hij := Nat.succ_lt_succ hij
        have e : X.str.tgt (j + 1) a.1 = X.str.src (j + 1) b.1 := congrArg Subtype.val h
        have e' : X.str.tgt (j + 1) c.1 = X.str.src (j + 1) d.1 := congrArg Subtype.val h'
        have e'' : X.str.tgt (i + 1) a.1 = X.str.src (i + 1) c.1 := congrArg Subtype.val h''
        have hbd : X.str.tgt (i + 1) b.1 = X.str.src (i + 1) d.1 := by
          rw [← X.str.tgt_src_of_lt hij, ← e, X.str.tgt_tgt_of_lt hij, e'',
            ← X.str.src_tgt_of_lt hij c.1, e', X.str.src_src_of_lt hij]
        have hbd' : morTgt i b = morSrc i d := Subtype.ext hbd
        have h₁ : morTgt i (morComp j a b) = morSrc i (morComp j c d) := Subtype.ext (by
          change X.str.tgt (i + 1) (morComp j a b).1 = X.str.src (i + 1) (morComp j c d).1
          rw [morComp_val h, morComp_val h', ← X.str.tgt_tgt_of_lt hij, (X.str.bdry_comp _ _ _ e).2,
            ← X.str.src_src_of_lt hij (X.str.comp _ _ _), (X.str.bdry_comp _ _ _ e').1,
            X.str.tgt_tgt_of_lt hij, X.str.src_src_of_lt hij, hbd, ← X.str.src_tgt_of_lt hij c.1,
            e', X.str.src_src_of_lt hij])
        have h₂ : morTgt j (morComp i a c) = morSrc j (morComp i b d) := Subtype.ext (by
          change X.str.tgt (j + 1) (morComp i a c).1 = X.str.src (j + 1) (morComp i b d).1
          rw [morComp_val h'', morComp_val hbd', (X.str.bdry_comp_high _ _ _ _ hij e'').2,
            (X.str.bdry_comp_high _ _ _ _ hij hbd).1, e, e'])
        refine Subtype.ext ((morComp_val h₁).trans (Eq.trans ?_ (morComp_val h₂).symm))
        rw [morComp_val h, morComp_val h', morComp_val h'', morComp_val hbd']
        exact X.str.interchange _ _ _ _ _ _ hij e e' e'')⟩

variable {x y}

/-- A strict ω-functor on morphism ω-categories. -/
noncomputable def morMap {X Y : OmegaCat.{u}} (F : X ⟶ Y) {x y : X.Obj} {x' y' : Y.Obj}
    (hx : mapObj F x = x') (hy : mapObj F y = y') : mor x y ⟶ mor x' y' :=
  Hom.of
    (toFun := fun c => ⟨F.toFun c.1, by
      rw [← F.map_src, ← F.map_tgt, c.2.1, c.2.2, ← hx, ← hy]; exact ⟨rfl, rfl⟩⟩)
    (map_src := fun j c => Subtype.ext (F.map_src (j + 1) c.1))
    (map_tgt := fun j c => Subtype.ext (F.map_tgt (j + 1) c.1))
    (map_comp := fun j a b h => by
      have h' : X.str.tgt (j + 1) a.1 = X.str.src (j + 1) b.1 := congrArg Subtype.val h
      refine Subtype.ext (Eq.trans ?_ (morComp_val (Subtype.ext ?_)).symm)
      · exact (congrArg F.toFun (morComp_val h)).trans (F.map_comp _ _ _ h')
      · exact (F.map_tgt _ _).symm.trans ((congrArg F.toFun h').trans (F.map_src _ _)))

/-- The product of two strict ω-categories: pairs of cells. -/
def prod (X Y : OmegaCat.{u}) : OmegaCat.{u} :=
  ⟨X.carrier × Y.carrier, .of
      (src := fun j a => (X.str.src j a.1, Y.str.src j a.2))
      (tgt := fun j a => (X.str.tgt j a.1, Y.str.tgt j a.2))
      (comp := fun j a b => (X.str.comp j a.1 b.1, Y.str.comp j a.2 b.2))
      (exists_dim := fun a => by
        obtain ⟨m, hm⟩ := X.str.exists_dim a.1
        obtain ⟨n, hn⟩ := Y.str.exists_dim a.2
        exact ⟨max m n, Prod.ext (X.str.src_eq_of_le (Nat.le_max_left m n) hm)
          (Y.str.src_eq_of_le (Nat.le_max_right m n) hn)⟩)
      (bdry_low := fun i j a h => by
        obtain ⟨s₁, s₂, s₃, s₄⟩ := X.str.bdry_low i j a.1 h
        obtain ⟨t₁, t₂, t₃, t₄⟩ := Y.str.bdry_low i j a.2 h
        exact ⟨Prod.ext s₁ t₁, Prod.ext s₂ t₂, Prod.ext s₃ t₃, Prod.ext s₄ t₄⟩)
      (bdry_high := fun i j a h => by
        obtain ⟨s₁, s₂, s₃, s₄⟩ := X.str.bdry_high i j a.1 h
        obtain ⟨t₁, t₂, t₃, t₄⟩ := Y.str.bdry_high i j a.2 h
        exact ⟨Prod.ext s₁ t₁, Prod.ext s₂ t₂, Prod.ext s₃ t₃, Prod.ext s₄ t₄⟩)
      (bdry_comp := fun j a b h => by
        obtain ⟨s₁, s₂⟩ := X.str.bdry_comp j a.1 b.1 (congrArg Prod.fst h)
        obtain ⟨t₁, t₂⟩ := Y.str.bdry_comp j a.2 b.2 (congrArg Prod.snd h)
        exact ⟨Prod.ext s₁ t₁, Prod.ext s₂ t₂⟩)
      (bdry_comp_high := fun i j a b h h' => by
        obtain ⟨s₁, s₂⟩ := X.str.bdry_comp_high i j a.1 b.1 h (congrArg Prod.fst h')
        obtain ⟨t₁, t₂⟩ := Y.str.bdry_comp_high i j a.2 b.2 h (congrArg Prod.snd h')
        exact ⟨Prod.ext s₁ t₁, Prod.ext s₂ t₂⟩)
      (id_comp := fun j a => Prod.ext (X.str.id_comp j a.1) (Y.str.id_comp j a.2))
      (comp_id := fun j a => Prod.ext (X.str.comp_id j a.1) (Y.str.comp_id j a.2))
      (assoc := fun j a b c h h' => Prod.ext
        (X.str.assoc j a.1 b.1 c.1 (congrArg Prod.fst h) (congrArg Prod.fst h'))
        (Y.str.assoc j a.2 b.2 c.2 (congrArg Prod.snd h) (congrArg Prod.snd h')))
      (interchange := fun i j a b c d h h₁ h₂ h₃ => Prod.ext
        (X.str.interchange i j a.1 b.1 c.1 d.1 h (congrArg Prod.fst h₁) (congrArg Prod.fst h₂)
          (congrArg Prod.fst h₃))
        (Y.str.interchange i j a.2 b.2 c.2 d.2 h (congrArg Prod.snd h₁) (congrArg Prod.snd h₂)
          (congrArg Prod.snd h₃)))⟩

/-- The first projection of a product. -/
def fst (X Y : OmegaCat.{u}) : prod X Y ⟶ X :=
  ⟨Prod.fst, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- The second projection of a product. -/
def snd (X Y : OmegaCat.{u}) : prod X Y ⟶ Y :=
  ⟨Prod.snd, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- The strict ω-functor into a product with given components. -/
def lift {A X Y : OmegaCat.{u}} (F : A ⟶ X) (G : A ⟶ Y) : A ⟶ prod X Y :=
  Hom.of
    (toFun := fun a => (F.toFun a, G.toFun a))
    (map_src := fun j a => Prod.ext (F.map_src j a) (G.map_src j a))
    (map_tgt := fun j a => Prod.ext (F.map_tgt j a) (G.map_tgt j a))
    (map_comp := fun j a b h => Prod.ext (F.map_comp j a b h) (G.map_comp j a b h))

/-- Composition of morphisms, a strict ω-functor `Mor(x, y) × Mor(y, z) ⟶ Mor(x, z)`: the composite
of two cells along the object `y`. -/
noncomputable def compFunctor (x y z : X.Obj) : prod (mor x y) (mor y z) ⟶ mor x z :=
  Hom.of
    (toFun := fun p => ⟨X.str.comp 0 p.1.1 p.2.1, by
      have h : X.str.tgt 0 p.1.1 = X.str.src 0 p.2.1 := p.1.2.2.trans p.2.2.1.symm
      exact ⟨(X.str.bdry_comp 0 _ _ h).1.trans p.1.2.1, (X.str.bdry_comp 0 _ _ h).2.trans p.2.2.2⟩⟩)
    (map_src := fun j p => Subtype.ext (X.str.bdry_comp_high (j + 1) 0 _ _ j.succ_pos
      (p.1.2.2.trans p.2.2.1.symm)).1.symm)
    (map_tgt := fun j p => Subtype.ext (X.str.bdry_comp_high (j + 1) 0 _ _ j.succ_pos
      (p.1.2.2.trans p.2.2.1.symm)).2.symm)
    (map_comp := fun j p q h => by
      have h₁ : morTgt j p.1 = morSrc j q.1 := congrArg Prod.fst h
      have h₂ : morTgt j p.2 = morSrc j q.2 := congrArg Prod.snd h
      have e₁ : X.str.tgt (j + 1) p.1.1 = X.str.src (j + 1) q.1.1 := congrArg Subtype.val h₁
      have e₂ : X.str.tgt (j + 1) p.2.1 = X.str.src (j + 1) q.2.1 := congrArg Subtype.val h₂
      have hp := p.1.2.2.trans p.2.2.1.symm
      have hq := q.1.2.2.trans q.2.2.1.symm
      refine Subtype.ext (Eq.trans ?_ (morComp_val (Subtype.ext ?_)).symm)
      · exact (congrArg₂ (X.str.comp 0) (morComp_val h₁) (morComp_val h₂)).trans
          (X.str.interchange 0 (j + 1) _ _ _ _ j.succ_pos e₁ e₂ hp)
      · exact (X.str.bdry_comp_high (j + 1) 0 _ _ j.succ_pos hp).2.trans
          ((congrArg₂ (X.str.comp 0) e₁ e₂).trans
            (X.str.bdry_comp_high (j + 1) 0 _ _ j.succ_pos hq).1.symm))

end ComplementaryLemmas.OmegaCat
