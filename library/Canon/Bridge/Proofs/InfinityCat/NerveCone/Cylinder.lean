import Canon.Bridge.Proofs.InfinityCat.CatLimits.RelativeLifts
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.NerveInsertion
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.InducedCategory
import Mathlib.CategoryTheory.Join.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Products.Basic

/-!
# The cylinder between a product and a join

For a category `K` the cylinder category has two copies of `K × [r]`, at the levels `0` and `1`,
followed by a copy of `[r]`, with arrows going up in the levels and in `[r]`.  It contains the
prism `(K × [r]) × [1]` and the join `K ⋆ [r]`.  The chains with an object at the level `0` and
one in the last copy pair by inserting or omitting the object at the level `1` over the value of
the first object in the last copy.  So maps given on the other chains, and on the chains missing
a value of `[r]`, extend into quasicategories.  This compares cocones with maps out of joins
(Lurie, *Higher topos theory*, Proposition 4.2.1.2).

## Main definitions and results

* `InfinityCat.NerveCone.Cyl`: the cylinder category.
* `InfinityCat.NerveCone.Cyl.exists_extension`: the extension.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite Limits

noncomputable section

namespace InfinityCat.NerveCone

/-- The objects of the cylinder. -/
inductive CylObj (K : Type u) (r : ℕ) : Type u
  /-- An object at the level `0`. -/
  | zero (k : K) (i : Fin (r + 1))
  /-- An object at the level `1`. -/
  | one (k : K) (i : Fin (r + 1))
  /-- An object after both levels. -/
  | bot (i : Fin (r + 1))

variable {K : Type u} [Category.{v} K] {r : ℕ}

/-- The part in the cone on `K`, the value and the level of an object. -/
def CylObj.position : CylObj K r → Join K (Fin 1) × (Fin (r + 1) × Fin 3)
  | .zero k i => (.left k, i, 0)
  | .one k i => (.left k, i, 1)
  | .bot i => (.right 0, i, 2)

variable (K r) in
/-- The cylinder category. -/
abbrev Cyl : Type u :=
  InducedCategory (Join K (Fin 1) × (Fin (r + 1) × Fin 3)) (CylObj.position (K := K) (r := r))

namespace Cyl

/-- The arrows in the values and levels are unique. -/
theorem snd_eq {a b : Fin (r + 1) × Fin 3} (f g : a ⟶ b) : f = g :=
  CategoryTheory.Prod.hom_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The value of an object in the chain. -/
def coord : Cyl K r ⥤ Fin (r + 1) :=
  inducedFunctor _ ⋙ CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.fst _ _

/-- The objects at the levels `0` and `1`. -/
def isTop : ObjectProperty (Cyl K r)
  | .zero _ _ => True
  | .one _ _ => True
  | .bot _ => False

/-- The object of the prism over a value and a level. -/
def topObj : (K × Fin (r + 1)) × Fin 2 → Cyl K r
  | ((k, i), 0) => CylObj.zero k i
  | ((k, i), 1) => CylObj.one k i

/-- The levels of the prism in those of the cylinder. -/
theorem position_topObj (a : (K × Fin (r + 1)) × Fin 2) :
    CylObj.position (topObj a) = (.left a.1.1, a.1.2, a.2.castSucc) := by
  obtain ⟨⟨k, i⟩, e⟩ := a
  match e with
  | 0 => rfl
  | 1 => rfl

/-- An arrow between two objects of the prism. -/
def topHom : ∀ {a b : (K × Fin (r + 1)) × Fin 2}, (a ⟶ b) → (topObj a ⟶ topObj b)
  | (_, 0), (_, 0), f => InducedCategory.homMk (ULift.up f.1.1, f.1.2, 𝟙 _)
  | (_, 0), (_, 1), f => InducedCategory.homMk (ULift.up f.1.1, f.1.2, homOfLE (Fin.zero_le _))
  | (_, 1), (_, 0), f => absurd (leOfHom f.2) (show ¬ ((1 : Fin 2) ≤ 0) by decide)
  | (_, 1), (_, 1), f => InducedCategory.homMk (ULift.up f.1.1, f.1.2, 𝟙 _)

/-- The prism in the cylinder. -/
def topIncl : (K × Fin (r + 1)) × Fin 2 ⥤ Cyl K r where
  obj := topObj
  map := topHom
  map_id := by
    rintro ⟨⟨k, i⟩, e⟩
    match e with
    | 0 => rfl
    | 1 => rfl
  map_comp := by
    rintro ⟨⟨k, i⟩, e⟩ ⟨⟨k', i'⟩, e'⟩ ⟨⟨k'', i''⟩, e''⟩ f g
    have h := leOfHom f.2
    have h' := leOfHom g.2
    fin_cases e <;> fin_cases e' <;> fin_cases e'' <;> first
      | exact InducedCategory.hom_ext (CategoryTheory.Prod.hom_ext rfl (snd_eq _ _))
      | exact absurd h (show ¬ ((1 : Fin 2) ≤ 0) by decide)
      | exact absurd h' (show ¬ ((1 : Fin 2) ≤ 0) by decide)

/-- The prism object of an object at one of the two levels. -/
def topPoint : ∀ z : Cyl K r, isTop z → (K × Fin (r + 1)) × Fin 2
  | .zero k i, _ => ((k, i), 0)
  | .one k i, _ => ((k, i), 1)
  | .bot _, h => h.elim

/-- The prism arrow of an arrow between objects at the two levels. -/
def topArrow : ∀ {y z : Cyl K r} (hy : isTop y) (hz : isTop z), (y ⟶ z) →
    (topPoint y hy ⟶ topPoint z hz)
  | .zero _ _, .zero _ _, _, _, f => ((f.hom.1.down, f.hom.2.1), 𝟙 _)
  | .zero _ _, .one _ _, _, _, f => ((f.hom.1.down, f.hom.2.1), homOfLE (Fin.zero_le _))
  | .one _ _, .zero _ _, _, _, f => absurd (leOfHom f.hom.2.2) (by simp [CylObj.position])
  | .one _ _, .one _ _, _, _, f => ((f.hom.1.down, f.hom.2.1), 𝟙 _)
  | .bot _, _, h, _, _ => h.elim
  | .zero _ _, .bot _, _, h, _ => h.elim
  | .one _ _, .bot _, _, h, _ => h.elim

/-- The two levels as the prism. -/
def topRetract : (isTop (K := K) (r := r)).FullSubcategory ⥤ (K × Fin (r + 1)) × Fin 2 where
  obj z := topPoint z.obj z.property
  map {y z} f := topArrow y.property z.property f.hom
  map_id := by
    rintro ⟨k | k | k, h⟩
    exacts [rfl, rfl, h.elim]
  map_comp := by
    rintro ⟨a | a | a, ha⟩ ⟨b | b | b, hb⟩ ⟨c | c | c, hc⟩ f g
    all_goals first
      | exact ha.elim
      | exact hb.elim
      | exact hc.elim
      | exact CategoryTheory.Prod.hom_ext rfl (Subsingleton.elim _ _)
      | exact absurd (leOfHom f.hom.hom.2.2) (show ¬ ((1 : Fin 3) ≤ 0) by decide)
      | exact absurd (leOfHom g.hom.hom.2.2) (show ¬ ((1 : Fin 3) ≤ 0) by decide)

/-- The prism is all of the two levels. -/
theorem topRetract_comp_topIncl :
    topRetract ⋙ topIncl (K := K) (r := r) = (isTop (K := K) (r := r)).ι := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨k | k | k, h⟩
    exacts [rfl, rfl, h.elim]
  · rintro ⟨a | a | a, ha⟩ ⟨b | b | b, hb⟩ f
    all_goals first
      | exact ha.elim
      | exact hb.elim
      | exact absurd (leOfHom f.hom.hom.2.2) (show ¬ ((1 : Fin 3) ≤ 0) by decide)
      | exact heq_of_eq (InducedCategory.hom_ext (CategoryTheory.Prod.hom_ext rfl (snd_eq _ _)))

theorem isTop_topObj : ∀ a : (K × Fin (r + 1)) × Fin 2, isTop (topObj a)
  | (_, 0) => trivial
  | (_, 1) => trivial

/-- The objects of the prism at the two levels. -/
theorem topPoint_topObj : ∀ a : (K × Fin (r + 1)) × Fin 2,
    topPoint (topObj a) (isTop_topObj a) = a
  | (_, 0) => rfl
  | (_, 1) => rfl

/-- The prism lies at the two levels, as itself. -/
theorem lift_topIncl_comp_topRetract :
    (isTop (K := K) (r := r)).lift topIncl isTop_topObj ⋙ topRetract = 𝟭 _ := by
  refine CategoryTheory.Functor.hext topPoint_topObj ?_
  rintro ⟨⟨k, i⟩, e⟩ ⟨⟨k', i'⟩, e'⟩ f
  have h := leOfHom f.2
  match e, e' with
  | 0, 0 => exact heq_of_eq (CategoryTheory.Prod.hom_ext rfl (Subsingleton.elim _ _))
  | 0, 1 => exact heq_of_eq (CategoryTheory.Prod.hom_ext rfl (Subsingleton.elim _ _))
  | 1, 0 => exact absurd h (show ¬ ((1 : Fin 2) ≤ 0) by decide)
  | 1, 1 => exact heq_of_eq (CategoryTheory.Prod.hom_ext rfl (Subsingleton.elim _ _))

/-- The chains at the two levels. -/
def top : (nerve (Cyl K r)).Subcomplex where
  obj _ := {x | ∀ l, isTop ((x : ComposableArrows (Cyl K r) _).obj l)}
  map θ _ hx l := hx (θ.unop.toOrderHom l)

/-- The chains that avoid the level `0`. -/
def low : (nerve (Cyl K r)).Subcomplex where
  obj _ := {x | ∀ l k i, (x : ComposableArrows (Cyl K r) _).obj l ≠ CylObj.zero k i}
  map θ _ hx l := hx (θ.unop.toOrderHom l)

/-- The chains that miss a value. -/
def miss : (nerve (Cyl K r)).Subcomplex where
  obj _ := {x | ∃ i, ∀ l, coord.obj ((x : ComposableArrows (Cyl K r) _).obj l) ≠ i}
  map θ _ := fun ⟨i, hi⟩ ↦ ⟨i, fun l ↦ hi (θ.unop.toOrderHom l)⟩

/-- The chains that miss a value outside the level `0`. -/
def missLow : (nerve (Cyl K r)).Subcomplex where
  obj _ := {x | ∃ i, ∀ l, (∀ k j, (x : ComposableArrows (Cyl K r) _).obj l ≠ CylObj.zero k j) →
    coord.obj ((x : ComposableArrows (Cyl K r) _).obj l) ≠ i}
  map θ _ := fun ⟨i, hi⟩ ↦ ⟨i, fun l ↦ hi (θ.unop.toOrderHom l)⟩

/-- A subcomplex that omission of an inserted object keeps. -/
def IsClosed (M : (nerve (Cyl K r)).Subcomplex) : Prop :=
  ∀ (d : ℕ) (x : (nerve (Cyl K r)) _⦋d + 1⦌) (p l : Fin (d + 2)) (i : Fin (r + 1)) (k : K),
    x.obj l = CylObj.bot i → x.obj p = CylObj.one k i →
      (nerve (Cyl K r)).δ p x ∈ M.obj _ → x ∈ M.obj _

/-- Omitting the inserted object keeps the values. -/
theorem isClosed_miss : IsClosed (miss (K := K) (r := r)) :=
  fun d x p l i k hl hp ⟨j, hj⟩ ↦ ⟨j, fun m ↦ by
    obtain rfl | ⟨m, rfl⟩ := Fin.eq_self_or_eq_succAbove p m
    · obtain rfl | ⟨l, rfl⟩ := Fin.eq_self_or_eq_succAbove m l
      · exact absurd (hl.symm.trans hp) nofun
      · refine fun e ↦ hj l (Eq.trans ?_ e)
        change coord.obj (x.obj (m.succAbove l)) = coord.obj (x.obj m)
        rw [hl, hp]
        rfl
    · exact hj m⟩

/-- Omitting the inserted object keeps the values outside the level `0`. -/
theorem isClosed_missLow : IsClosed (missLow (K := K) (r := r)) :=
  fun d x p l i k hl hp ⟨j, hj⟩ ↦ ⟨j, fun m hm ↦ by
    obtain rfl | ⟨m, rfl⟩ := Fin.eq_self_or_eq_succAbove p m
    · obtain rfl | ⟨l, rfl⟩ := Fin.eq_self_or_eq_succAbove m l
      · exact absurd (hl.symm.trans hp) nofun
      · refine fun e ↦ hj l (fun a b h ↦ absurd (hl.symm.trans h) nofun) (Eq.trans ?_ e)
        change coord.obj (x.obj (m.succAbove l)) = coord.obj (x.obj m)
        rw [hl, hp]
        rfl
    · exact hj m hm⟩

/-- An object at the level `0`. -/
abbrev zeroObj (k : K) (i : Fin (r + 1)) : Cyl K r := CylObj.zero k i

/-- An object at the level `1`. -/
abbrev oneObj (k : K) (i : Fin (r + 1)) : Cyl K r := CylObj.one k i

/-- An object of the last copy. -/
abbrev botObj (i : Fin (r + 1)) : Cyl K r := CylObj.bot i

/-- The last copy. -/
def IsBot : Cyl K r → Prop
  | .bot _ => True
  | _ => False

/-- The objects at the level `1` over the value of an object of the last copy. -/
def Mid (w z : Cyl K r) : Prop :=
  ∃ k, z = CylObj.one k ((coord (K := K) (r := r)).obj w)

theorem exists_reflection {y w : Cyl K r} (hw : IsBot w) (hy : ¬ IsBot y) (f : y ⟶ w) :
    ∃ (L : Cyl K r) (η : y ⟶ L), Mid w L ∧
      ∀ z, Mid w z ∨ z = w → Function.Bijective fun g : L ⟶ z ↦ η ≫ g := by
  rcases w with a | a | i
  · exact hw.elim
  · exact hw.elim
  have main : ∀ (k : K) (j : Fin (r + 1)) (y : Cyl K r),
      y = zeroObj k j ∨ y = oneObj k j → (y ⟶ botObj i) →
        ∃ (L : Cyl K r) (η : y ⟶ L), Mid (botObj (K := K) i) L ∧ ∀ z,
          Mid (botObj (K := K) i) z ∨ z = botObj i →
            Function.Bijective fun g : L ⟶ z ↦ η ≫ g := by
    rintro k j y (rfl | rfl) f
    all_goals
      refine ⟨oneObj k i, InducedCategory.homMk (𝟙 (Join.left k), f.hom.2.1,
        homOfLE (by simp [CylObj.position])), ⟨k, rfl⟩, ?_⟩
      rintro z (⟨k', rfl⟩ | rfl)
      · exact ⟨fun g g' h ↦ InducedCategory.hom_ext (CategoryTheory.Prod.hom_ext
          ((Category.id_comp _).symm.trans
            ((congrArg (fun t ↦ t.hom.1) h).trans (Category.id_comp _))) (snd_eq _ _)),
          fun h ↦ ⟨InducedCategory.homMk (h.hom.1, 𝟙 _, 𝟙 _),
            InducedCategory.hom_ext (CategoryTheory.Prod.hom_ext (Category.id_comp _)
              (snd_eq _ _))⟩⟩
      · exact ⟨fun g g' h ↦ InducedCategory.hom_ext (CategoryTheory.Prod.hom_ext
          (Subsingleton.elim (α := Join.left k ⟶ Join.right (0 : Fin 1)) _ _) (snd_eq _ _)),
          fun h ↦ ⟨InducedCategory.homMk (Join.edge _ _, 𝟙 _, homOfLE (Fin.le_last _)),
            InducedCategory.hom_ext (CategoryTheory.Prod.hom_ext
              (Subsingleton.elim (α := Join.left k ⟶ Join.right (0 : Fin 1)) _ _) (snd_eq _ _))⟩⟩
  rcases y with ⟨k, j⟩ | ⟨k, j⟩ | j
  · exact main k j _ (Or.inl rfl) f
  · exact main k j _ (Or.inr rfl) f
  · exact absurd trivial hy

/-- A simplicial subset of the nerve, in the copy in the universe of the maps. -/
abbrev smallCopy (S : (nerve (Cyl K r)).Subcomplex) :
    (nerve (AsSmall.{max u v} (Cyl K r))).Subcomplex where
  obj _ := {x | ((x : ComposableArrows _ _) ⋙ AsSmall.down : ComposableArrows (Cyl K r) _) ∈ S.obj _}
  map θ _ hx := S.map θ hx

/-- The chains outside the levels and the given part pair by insertion. -/
theorem data {M : (nerve (Cyl K r)).Subcomplex} (hM : IsClosed M) :
    Canon.NerveInsertion.Data (C := AsSmall.{max u v} (Cyl K r))
      (fun z ↦ IsBot (AsSmall.down.obj z))
      (fun w z ↦ Mid (AsSmall.down.obj w) (AsSmall.down.obj z)) (smallCopy (top ⊔ low ⊔ M)) where
  bot_of_hom {y z} f h := by
    obtain ⟨y⟩ := y
    obtain ⟨z⟩ := z
    obtain ⟨f⟩ := f
    rcases y with a | a | a
    · exact h.elim
    · exact h.elim
    rcases z with b | b | b
    · exact (Join.false_of_right_to_left f.hom.1).elim
    · exact (Join.false_of_right_to_left f.hom.1).elim
    · trivial
  not_bot := by
    rintro w z ⟨k, hk⟩ h
    rw [hk] at h
    exact h
  exists_reflection {y w} hw hy _ f := by
    obtain ⟨L, η, hL, hη⟩ := exists_reflection hw hy f.down
    refine ⟨AsSmall.up.obj L, ⟨η⟩, hL, fun z hz ↦ ?_⟩
    obtain ⟨hinj, hsurj⟩ := hη (AsSmall.down.obj z) (hz.imp id fun e ↦ congrArg ULift.down e)
    exact ⟨fun g g' h ↦ ULift.down_injective (hinj (congrArg ULift.down h)),
      fun a ↦ (hsurj a.down).elim fun g hg ↦ ⟨⟨g⟩, congrArg ULift.up hg⟩⟩
  exists_vertex d x' hx' := by
    classical
    let x : ComposableArrows (Cyl K r) d := x' ⋙ AsSmall.down
    have hx : x ∉ (top ⊔ low ⊔ M).obj (op ⦋d⦌) := hx'
    have htop : ¬ ∀ l, isTop (x.obj l) := fun h ↦ hx (Or.inl (Or.inl h))
    have hlow : ¬ ∀ l k i, x.obj l ≠ CylObj.zero k i := fun h ↦ hx (Or.inl (Or.inr h))
    push Not at htop hlow
    obtain ⟨l₀, hl₀⟩ := htop
    obtain ⟨l, k, i, hl⟩ := hlow
    let s : Finset (Fin (d + 1)) := Finset.univ.filter fun l ↦ IsBot (x.obj l)
    have hs : s.Nonempty := ⟨l₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rcases h : x.obj l₀ with a | a | a <;> rw [h] at hl₀
      exacts [absurd trivial hl₀, absurd trivial hl₀, trivial]⟩⟩
    have hmin := (Finset.mem_filter.1 (s.min'_mem hs)).2
    refine ⟨s.min' hs, hmin, fun l' hl' h ↦
      not_le.2 hl' (s.min'_le l' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)), l, ?_, ?_⟩
    · by_contra hle
      have f := x.map (homOfLE (not_lt.1 hle))
      rw [show x.obj l = _ from hl] at f
      revert hmin f
      generalize x.obj (s.min' hs) = c
      rintro hmin f
      rcases c with b | b | b
      exacts [hmin.elim, hmin.elim, (Join.false_of_right_to_left f.hom.1).elim]
    · rintro ⟨k', h⟩
      exact absurd (hl.symm.trans h) nofun
  omit_notMem d x' q b hx' hq hT _ := by
    let x : ComposableArrows (Cyl K r) (d + 1) := x' ⋙ AsSmall.down
    have hx : x ∉ (top ⊔ low ⊔ M).obj (op ⦋d + 1⦌) := hx'
    obtain ⟨k, hk⟩ : Mid (x.obj b.succ) (x.obj q.castSucc.succ) := hT
    obtain ⟨i, hi⟩ : ∃ i, x.obj b.succ = CylObj.bot i := by
      have h : IsBot (x.obj b.succ) := hq.bot
      rcases hb : x.obj b.succ with a | a | a <;> rw [hb] at h
      exacts [h.elim, h.elim, ⟨a, rfl⟩]
    rw [hi] at hk
    change x.obj q.castSucc.succ = CylObj.one k i at hk
    obtain ⟨l, hl⟩ : ∃ l, q.castSucc.succ.succAbove l = b.succ := Fin.exists_succAbove_eq fun e ↦
      absurd (hi.symm.trans ((congrArg x.obj e).trans hk)) nofun
    rintro ((h | h) | h)
    · have := h l
      change isTop (x.obj (q.castSucc.succ.succAbove l)) at this
      rw [hl, hi] at this
      exact this
    · refine hx (Or.inl (Or.inr fun m a j e ↦ ?_))
      obtain rfl | ⟨m, rfl⟩ := Fin.eq_self_or_eq_succAbove q.castSucc.succ m
      · exact absurd (hk.symm.trans e) nofun
      · exact h m a j e
    · exact hx (Or.inr (hM d x _ _ i k hi hk h))

/-- The prism part of a chain at the two levels. -/
def topMap : ((top : (nerve (Cyl K r)).Subcomplex) : SSet.{max u v}) ⟶
    nerve ((K × Fin (r + 1)) × Fin 2) where
  app _ := ↾fun x ↦ ((isTop (K := K) (r := r)).lift (x.1 : ComposableArrows (Cyl K r) _) x.2 ⋙
    topRetract : ComposableArrows ((K × Fin (r + 1)) × Fin 2) _)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- A chain at the two levels is that of its prism part. -/
theorem topMap_topIncl {d : ℕ} (x : (top (K := K) (r := r) : SSet.{max u v}) _⦋d⦌) :
    (topMap.app (op ⦋d⦌) x : ComposableArrows _ d) ⋙ topIncl = x.1 :=
  (congrArg (((isTop (K := K) (r := r)).lift (x.1 : ComposableArrows (Cyl K r) d) x.2) ⋙ ·)
    (topRetract_comp_topIncl (K := K) (r := r))).trans rfl

/-- The prism part of a chain of the prism is the chain. -/
theorem topMap_app_topIncl {d : ℕ} (P : ComposableArrows ((K × Fin (r + 1)) × Fin 2) d)
    (h : (P ⋙ topIncl : ComposableArrows (Cyl K r) d) ∈ top.obj (op ⦋d⦌)) :
    topMap.app (op ⦋d⦌) ⟨P ⋙ topIncl, h⟩ = P :=
  show (P ⋙ (isTop (K := K) (r := r)).lift topIncl isTop_topObj ⋙ topRetract :
    ComposableArrows _ d) = P from
      (congrArg (P ⋙ ·) lift_topIncl_comp_topRetract).trans P.comp_id

/-- The level `1` of the prism. -/
def oneSect : K × Fin (r + 1) ⥤ (K × Fin (r + 1)) × Fin 2 :=
  (𝟭 _).prod' ((Functor.const _).obj 1)

/-- A chain of the prism at the level `1`. -/
theorem eq_comp_oneSect {d : ℕ} (P : ComposableArrows ((K × Fin (r + 1)) × Fin 2) d)
    (h : ∀ l, (P.obj l).2 = 1) : (P ⋙ CategoryTheory.Prod.fst _ _) ⋙ oneSect = P := by
  refine CategoryTheory.Functor.hext (fun l ↦ Prod.ext rfl (h l).symm) fun l m g ↦ ?_
  have key : ∀ {a b : (K × Fin (r + 1)) × Fin 2} (φ : a ⟶ b), a.2 = 1 → b.2 = 1 →
      HEq (oneSect.map φ.1) φ := by
    rintro ⟨a, _⟩ ⟨b, _⟩ φ rfl rfl
    exact heq_of_eq (CategoryTheory.Prod.hom_ext rfl (Subsingleton.elim _ _))
  exact key (P.map g) (h l) (h m)

/-- **Maps on the prism, on the chains avoiding the level `0` and on a closed part extend to the
cylinder.** -/
theorem exists_extension {C : SSet.{max u v}} [SSet.Quasicategory C]
    (t : nerve ((K × Fin (r + 1)) × Fin 2) ⟶ C) (l : nerve (Cyl K r) ⟶ C)
    {M : (nerve (Cyl K r)).Subcomplex} (hM : IsClosed M) (m : (M : SSet.{max u v}) ⟶ C)
    (htl : nerveMap oneSect ≫ t = nerveMap (oneSect (K := K) (r := r) ⋙ topIncl) ≫ l)
    (htm : ∀ (d : ℕ) (P : ComposableArrows ((K × Fin (r + 1)) × Fin 2) d)
      (h : (P ⋙ topIncl : ComposableArrows (Cyl K r) d) ∈ M.obj (op ⦋d⦌)),
      t.app (op ⦋d⦌) P = m.app (op ⦋d⦌) ⟨P ⋙ topIncl, h⟩)
    (hlm : ∀ d (x : (nerve (Cyl K r)).obj d) (_ : x ∈ low.obj d) (h : x ∈ M.obj d),
      l.app d x = m.app d ⟨x, h⟩) :
    ∃ g : nerve (Cyl K r) ⟶ C, nerveMap (topIncl (K := K) (r := r)) ≫ g = t ∧
      (∀ d x, x ∈ low.obj d → g.app d x = l.app d x) ∧ M.ι ≫ g = m := by
  obtain ⟨k, hk₁, hk₂, hk₃⟩ := CatLimits.exists_desc_union₃ top low M (topMap ≫ t)
    ((low (K := K) (r := r)).ι ≫ l) m
    (by
      rintro ⟨⟨d⟩⟩ x hx hx'
      have h : ∀ i, ((topMap.app (op ⦋d⦌) ⟨x, hx⟩ : ComposableArrows _ d).obj i).2 = 1 := by
        intro i
        have e : topObj ((topMap.app (op ⦋d⦌) ⟨x, hx⟩ : ComposableArrows _ d).obj i) =
            (x : ComposableArrows (Cyl K r) d).obj i :=
          congrArg (fun y : ComposableArrows (Cyl K r) d ↦ y.obj i) (topMap_topIncl ⟨x, hx⟩)
        generalize (topMap.app (op ⦋d⦌) ⟨x, hx⟩ : ComposableArrows _ d).obj i = a at e
        obtain ⟨⟨k, j⟩, lev⟩ := a
        match lev with
        | 0 => exact absurd e.symm (hx' i k j)
        | 1 => rfl
      let P : ComposableArrows ((K × Fin (r + 1)) × Fin 2) d := topMap.app (op ⦋d⦌) ⟨x, hx⟩
      change t.app (op ⦋d⦌) P = l.app (op ⦋d⦌) x
      rw [← eq_comp_oneSect P h]
      refine (congrArg (fun φ : nerve (K × Fin (r + 1)) ⟶ C ↦
        φ.app (op ⦋d⦌) (P ⋙ CategoryTheory.Prod.fst _ _)) htl).trans ?_
      refine congrArg (l.app (op ⦋d⦌)) ?_
      change ((P ⋙ CategoryTheory.Prod.fst _ _) ⋙ oneSect) ⋙ topIncl = x
      rw [eq_comp_oneSect P h]
      exact topMap_topIncl ⟨x, hx⟩)
    (by
      rintro ⟨⟨d⟩⟩ x hx hx'
      have e := topMap_topIncl (K := K) ⟨x, hx⟩
      refine (htm d _ (e.symm ▸ hx')).trans (congrArg (m.app (op ⦋d⦌)) (Subtype.ext e)))
    (fun d x hx hx' ↦ hlm d x hx hx')
  let S : (nerve (Cyl K r)).Subcomplex := top ⊔ low ⊔ M
  let k' : (smallCopy S : SSet.{max u v}) ⟶ C :=
    { app := fun d ↦ ↾fun x ↦ k.app d ⟨_, x.2⟩
      naturality := fun d d' θ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        NatTrans.naturality_apply k θ ⟨_, x.2⟩ }
  have := Canon.NerveInsertion.innerAnodyneExtensions_ι (data hM) _
    (SSet.mem_innerFibrations (terminal.from C))
  have sq : CommSq k' (smallCopy S).ι (terminal.from C) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  let g : nerve (Cyl K r) ⟶ C :=
    { app := fun d ↦ ↾fun x ↦ sq.lift.app d
        ((x : ComposableArrows (Cyl K r) _) ⋙ AsSmall.up :
          ComposableArrows (AsSmall.{max u v} (Cyl K r)) _)
      naturality := fun d d' θ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        NatTrans.naturality_apply sq.lift θ
          ((x : ComposableArrows (Cyl K r) _) ⋙ AsSmall.up :
            ComposableArrows (AsSmall.{max u v} (Cyl K r)) _) }
  have hg : ∀ d x hx, g.app d x = k.app d ⟨x, hx⟩ := fun d x hx ↦
    congrArg (fun φ : (smallCopy S : SSet.{max u v}) ⟶ C ↦
      φ.app d ⟨((x : ComposableArrows (Cyl K r) _) ⋙ AsSmall.up), hx⟩) sq.fac_left
  refine ⟨g, ?_, fun d x hx ↦ (hg d x (Or.inl (Or.inr hx))).trans (hk₂ d x _ hx), ?_⟩
  · ext ⟨⟨d⟩⟩ P
    have h : (P ⋙ topIncl : ComposableArrows (Cyl K r) d) ∈ top.obj (op ⦋d⦌) :=
      fun i ↦ isTop_topObj _
    exact ((hg _ _ (Or.inl (Or.inl h))).trans (hk₁ _ _ _ h)).trans
      (congrArg (t.app (op ⦋d⦌)) (topMap_app_topIncl P h))
  · ext d ⟨x, hx⟩
    exact (hg d x (Or.inr hx)).trans (hk₃ d x _ hx)

/-! ### The join in the cylinder, and the two foldings onto it -/

/-- The arrow of a join at the level `0` and the first value, and in the last copy. -/
def ofJoin : Join K (Fin (r + 1)) ⥤ Cyl K r where
  obj
    | .left k => CylObj.zero k 0
    | .right i => CylObj.bot i
  map {y z} f := match y, z, f with
    | .left _, .left _, f => InducedCategory.homMk (ULift.up f.down, 𝟙 _, 𝟙 _)
    | .left _, .right _, _ => InducedCategory.homMk
        (Join.edge _ _, homOfLE (Fin.zero_le _), homOfLE (Fin.zero_le _))
    | .right _, .left _, f => (Join.false_of_right_to_left f).elim
    | .right _, .right _, f => InducedCategory.homMk (𝟙 _, f.down, 𝟙 _)
  map_id := by rintro (a | i) <;> rfl
  map_comp := by
    rintro (a | i) (b | j) (c | m) f g
    all_goals first
      | exact (Join.false_of_right_to_left f).elim
      | exact (Join.false_of_right_to_left g).elim
      | exact InducedCategory.hom_ext (CategoryTheory.Prod.hom_ext rfl (snd_eq _ _))

/-- Both levels go to `K`, the last copy to the chain. -/
def foldBoth : Cyl K r ⥤ Join K (Fin (r + 1)) where
  obj
    | .zero k _ => .left k
    | .one k _ => .left k
    | .bot i => .right i
  map {y z} f := match y, z, f with
    | .zero _ _, .zero _ _, f => ULift.up f.hom.1.down
    | .zero _ _, .one _ _, f => ULift.up f.hom.1.down
    | .one _ _, .one _ _, f => ULift.up f.hom.1.down
    | .one _ _, .zero _ _, f => ULift.up f.hom.1.down
    | .zero _ _, .bot _, _ => Join.edge _ _
    | .one _ _, .bot _, _ => Join.edge _ _
    | .bot _, .zero _ _, f => (Join.false_of_right_to_left f.hom.1).elim
    | .bot _, .one _ _, f => (Join.false_of_right_to_left f.hom.1).elim
    | .bot _, .bot _, f => ULift.up f.hom.2.1
  map_id := by rintro (a | a | a) <;> rfl
  map_comp := by
    rintro (a | a | a) (b | b | b) (c | c | c) f g
    all_goals first
      | rfl
      | exact (Join.false_of_right_to_left f.hom.1).elim
      | exact (Join.false_of_right_to_left g.hom.1).elim

/-- The level `0` goes to `K`, the objects after it to their values. -/
def foldFirst : Cyl K r ⥤ Join K (Fin (r + 1)) where
  obj
    | .zero k _ => .left k
    | .one _ i => .right i
    | .bot i => .right i
  map {y z} f := match y, z, f with
    | .zero _ _, .zero _ _, f => ULift.up f.hom.1.down
    | .zero _ _, .one _ _, _ => Join.edge _ _
    | .zero _ _, .bot _, _ => Join.edge _ _
    | .one _ _, .zero _ _, f => absurd (leOfHom f.hom.2.2) (by simp [CylObj.position])
    | .one _ _, .one _ _, f => ULift.up f.hom.2.1
    | .one _ _, .bot _, f => ULift.up f.hom.2.1
    | .bot _, .zero _ _, f => (Join.false_of_right_to_left f.hom.1).elim
    | .bot _, .one _ _, f => (Join.false_of_right_to_left f.hom.1).elim
    | .bot _, .bot _, f => ULift.up f.hom.2.1
  map_id := by rintro (a | a | a) <;> rfl
  map_comp := by
    rintro (a | a | a) (b | b | b) (c | c | c) f g
    all_goals first
      | rfl
      | exact (Join.false_of_right_to_left f.hom.1).elim
      | exact (Join.false_of_right_to_left g.hom.1).elim
      | exact absurd (leOfHom f.hom.2.2) (show ¬ ((1 : Fin 3) ≤ 0) by decide)
      | exact absurd (leOfHom g.hom.2.2) (show ¬ ((1 : Fin 3) ≤ 0) by decide)

/-- The level `1` moved to the level `0`. -/
def lower : Cyl K r ⥤ Cyl K r where
  obj
    | .zero k i => CylObj.zero k i
    | .one k i => CylObj.zero k i
    | .bot i => CylObj.bot i
  map {y z} f := match y, z, f with
    | .zero _ _, .zero _ _, f => InducedCategory.homMk (f.hom.1, f.hom.2.1, 𝟙 _)
    | .zero _ _, .one _ _, f => InducedCategory.homMk (f.hom.1, f.hom.2.1, 𝟙 _)
    | .one _ _, .zero _ _, f => InducedCategory.homMk (f.hom.1, f.hom.2.1, 𝟙 _)
    | .one _ _, .one _ _, f => InducedCategory.homMk (f.hom.1, f.hom.2.1, 𝟙 _)
    | .zero _ _, .bot _, f => InducedCategory.homMk (f.hom.1, f.hom.2.1, homOfLE (Fin.zero_le _))
    | .one _ _, .bot _, f => InducedCategory.homMk (f.hom.1, f.hom.2.1, homOfLE (Fin.zero_le _))
    | .bot _, .zero _ _, f => (Join.false_of_right_to_left f.hom.1).elim
    | .bot _, .one _ _, f => (Join.false_of_right_to_left f.hom.1).elim
    | .bot _, .bot _, f => InducedCategory.homMk (f.hom.1, f.hom.2.1, 𝟙 _)
  map_id := by rintro (a | a | a) <;> rfl
  map_comp := by
    rintro (a | a | a) (b | b | b) (c | c | c) f g
    all_goals first
      | rfl
      | exact (Join.false_of_right_to_left f.hom.1).elim
      | exact (Join.false_of_right_to_left g.hom.1).elim

/-- Folding both levels retracts the cylinder onto the join. -/
theorem ofJoin_foldBoth : ofJoin (K := K) (r := r) ⋙ foldBoth = 𝟭 (Join K (Fin (r + 1))) := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro (a | i) <;> rfl
  · rintro (a | i) (b | j) f
    · rfl
    · exact heq_of_eq (Subsingleton.elim (α := Join.left a ⟶ Join.right j) _ _)
    · exact (Join.false_of_right_to_left f).elim
    · rfl

/-- Folding both levels is folding the first after moving the level `1` down. -/
theorem lower_foldFirst : lower (K := K) (r := r) ⋙ foldFirst = (foldBoth : Cyl K r ⥤ _) := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro (a | a | a) <;> rfl
  · rintro (a | a | a) (b | b | b) f
    all_goals rfl

end Cyl

end InfinityCat.NerveCone
