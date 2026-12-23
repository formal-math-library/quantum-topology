/-
The two-sided bar construction of the monoid of first labels.
-/
import Canon.FactorizationHomology.Models.IntervalFirstLabel
import Canon.InfinityCat.Models.TypeProductsFibre
import Canon.InfinityCat.NDelta
import Mathlib.CategoryTheory.Limits.Cones

/-!
# The bar construction of the monoid of first labels

For a set `S` of labels, `Option S` is a monoid whose product keeps the first factor that is not
`none`.  Its two-sided bar construction with the monoid itself on both sides has in degree `p`
the `p + 2`-tuples of elements, which are indexed here by the monotone maps from `[p]` to `[1]`,
from the map with value `1`, on the left, down to the map with value `0`, on the right; a
monotone map `[m] → [p]` multiplies, in this order, the factors whose restrictions agree.  The
geometric realisation of this simplicial set is `Option S`.

## Main definitions and results

* `FactorizationHomology.IntervalOp.Cut.IsFirst P a l`: `l` is the first label of `a` among the
  maps with the property `P`.
* `FactorizationHomology.IntervalOp.Cut.barFunctor S`: the bar construction, with
  `FactorizationHomology.IntervalOp.Cut.barCocone S` the cocone of the products, which
  `FactorizationHomology.IntervalOp.Cut.isColimitBarCocone` shows to be a colimit cocone.
* `FactorizationHomology.IntervalOp.Disc.labelFunctor S J`: the labellings of the disc-like open
  subsets of `J` by `Option S`, and `FactorizationHomology.IntervalOp.Disc.labelCocone S J`,
  the cocone under them of the first labels in the whole line.
-/

open CategoryTheory SSet Simplicial Opposite Set InfinityCat Limits

namespace FactorizationHomology

namespace IntervalOp

variable {S : Type}

/-- The monotone maps from the linear order `X` to `[1]`: the ways to cut `X` in two. -/
abbrev Cut (X : DeltaN.{1} 1) : Type :=
  X ⟶ DeltaN.of fun _ : Fin 1 => ⦋1⦌

namespace Cut

variable {X Y : DeltaN.{1} 1}

/-- The value of a cut at a point. -/
def val (s : Cut X) (i : Fin ((X.shape 0).len + 1)) : Fin 2 :=
  (s 0).toOrderHom i

theorem ext {s t : Cut X} (h : ∀ i, s.val i = t.val i) : s = t :=
  funext fun k => by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))

instance : Finite (Cut X) :=
  Finite.of_injective val fun _ _ h => ext (congrFun h)

/-- The cut `s` is at the left of the cut `t`, or equal to it: fewer points lie on its left. -/
def LeftOf (s t : Cut X) : Prop :=
  ∀ i, t.val i ≤ s.val i

theorem LeftOf.antisymm {s t : Cut X} (h : LeftOf s t) (h' : LeftOf t s) : s = t :=
  ext fun i => le_antisymm (h' i) (h i)

theorem LeftOf.comp {s t : Cut X} (h : LeftOf s t) (g : Y ⟶ X) : LeftOf (g ≫ s) (g ≫ t) :=
  fun i => h ((g 0).toOrderHom i)

theorem leftOf_total (s t : Cut X) : LeftOf s t ∨ LeftOf t s := by
  refine or_iff_not_imp_left.2 fun h j => ?_
  obtain ⟨i, hi⟩ := not_forall.1 h
  rcases le_total j i with hji | hij
  · have h1 : s.val j ≤ s.val i := (s 0).toOrderHom.monotone hji
    omega
  · have h1 : t.val i ≤ t.val j := (t 0).toOrderHom.monotone hij
    omega

/-- The label `l` is the first label of `a` among the cuts with the property `P`: a cut with
this property has the label `l`, and so has every labelled one at its left. -/
def IsFirst (P : Cut X → Prop) (a : Cut X → Option S) (l : S) : Prop :=
  ∃ s, P s ∧ a s = some l ∧ ∀ s', P s' → LeftOf s' s → ∀ l', a s' = some l' → l' = l

variable {P Q : Cut X → Prop} {a : Cut X → Option S} {l l' : S}

theorem IsFirst.unique (h : IsFirst P a l) (h' : IsFirst P a l') : l = l' := by
  obtain ⟨s, hs, hl, hm⟩ := h
  obtain ⟨t, ht, hl', hm'⟩ := h'
  rcases leftOf_total s t with hst | hts
  · exact hm' s hs hst l hl
  · exact (hm t ht hts l' hl').symm

/-- When some cut with the property `P` is labelled there is a first label among them. -/
theorem exists_isFirst (h : ∃ s, P s ∧ a s ≠ none) : ∃ l, IsFirst P a l := by
  obtain ⟨s, ⟨hs, hne⟩, hmax⟩ := Set.exists_max_image {s | P s ∧ a s ≠ none}
    (fun s => ∑ i, (s.val i : ℕ)) (Set.toFinite _) h
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 hne
  refine ⟨l, s, hs, hl, fun s' hs' hle l' hl' => ?_⟩
  have h1 := (Finset.sum_eq_sum_iff_of_le fun i _ => Fin.le_def.1 (hle i)).1
    (le_antisymm (Finset.sum_le_sum fun i _ => Fin.le_def.1 (hle i))
      (hmax s' ⟨hs', by rw [hl']; simp⟩))
  obtain rfl : s = s' := ext fun i => Fin.ext (h1 i (Finset.mem_univ i))
  exact Option.some.inj (hl'.symm.trans hl)

/-- The first label of `a` among the cuts with the property `P`, or `none`. -/
noncomputable def first (P : Cut X → Prop) (a : Cut X → Option S) : Option S :=
  open Classical in if h : ∃ l, IsFirst P a l then some h.choose else none

theorem first_eq_some_iff : first P a = some l ↔ IsFirst P a l := by
  unfold first
  constructor
  · intro h
    split_ifs at h with h'
    exact Option.some.inj h ▸ h'.choose_spec
  · intro h
    have h' : ∃ l, IsFirst P a l := ⟨l, h⟩
    rw [dif_pos h']
    exact congrArg some (h'.choose_spec.unique h)

/-- When all the labelled cuts with the property `P` have one label and a cut with this
property has it, this is the first label. -/
theorem first_eq {o : Option S} (h : ∀ s, P s → a s = none ∨ a s = o)
    (h' : ∃ s, P s ∧ a s = o) : first P a = o := by
  obtain ⟨s, hs, ho⟩ := h'
  refine Option.ext fun l => first_eq_some_iff.trans ⟨?_, fun hl => ?_⟩
  · rintro ⟨t, ht, hl, -⟩
    rcases h t ht with h0 | h0
    · exact absurd (h0.symm.trans hl) (by simp)
    · exact h0.symm.trans hl
  · refine ⟨s, hs, ho.trans hl, fun s' hs' _ l' hl' => ?_⟩
    rcases h s' hs' with h0 | h0
    · exact absurd (h0.symm.trans hl') (by simp)
    · exact Option.some.inj ((hl'.symm.trans h0).trans hl)

/-- The first label depends only on the labelled cuts. -/
theorem first_congr (h : ∀ s, a s ≠ none → (P s ↔ Q s)) : first P a = first Q a := by
  refine Option.ext fun l => first_eq_some_iff.trans (Iff.trans ?_ first_eq_some_iff.symm)
  constructor <;> rintro ⟨s, hs, hl, hm⟩
  · exact ⟨s, (h s (by rw [hl]; simp)).1 hs, hl, fun s' hs' hle l' hl' =>
      hm s' ((h s' (by rw [hl']; simp)).2 hs') hle l' hl'⟩
  · exact ⟨s, (h s (by rw [hl]; simp)).2 hs, hl, fun s' hs' hle l' hl' =>
      hm s' ((h s' (by rw [hl']; simp)).1 hs') hle l' hl'⟩

/-- The first of the first labels of the fibres of a restriction is the first label. -/
theorem first_comp (g : Y ⟶ X) (R : Cut Y → Prop) (a : Cut X → Option S) :
    first R (fun t => first (fun s => g ≫ s = t) a) = first (fun s => R (g ≫ s)) a := by
  have key : ∀ l, IsFirst (fun s => R (g ≫ s)) a l →
      IsFirst R (fun t => first (fun s => g ≫ s = t) a) l := by
    rintro l ⟨s, hs, hl, hm⟩
    refine ⟨g ≫ s, hs, first_eq_some_iff.2 ⟨s, rfl, hl, fun s' hs' hle l' hl' =>
      hm s' ((congrArg R hs').mpr hs) hle l' hl'⟩, fun t' ht' hle l' hl' => ?_⟩
    obtain ⟨s', rfl, hl'', hm'⟩ := first_eq_some_iff.1 hl'
    rcases leftOf_total s' s with h | h
    · exact hm s' ht' h l' hl''
    · exact (hm' s ((hle.antisymm (h.comp g)).symm) h l hl).symm
  refine Option.ext fun l => first_eq_some_iff.trans
    (Iff.trans ⟨fun h => ?_, key l⟩ first_eq_some_iff.symm)
  obtain ⟨t, ht, hl, -⟩ := id h
  obtain ⟨s, hs, hsl, -⟩ := first_eq_some_iff.1 hl
  obtain ⟨l₀, hl₀⟩ := exists_isFirst (P := fun s => R (g ≫ s)) (a := a)
    ⟨s, hs.symm ▸ ht, by rw [hsl]; simp⟩
  exact (key l₀ hl₀).unique h ▸ hl₀

variable (S)

/-- The two-sided bar construction of the monoid `Option S` of first labels, with the monoid
on both sides: the functions from the cuts to `Option S`, with the products along the
restrictions of cuts. -/
noncomputable def barFunctor : (DeltaN.{1} 1)ᵒᵖ ⥤ Type where
  obj X := Cut X.unop → Option S
  map g := ↾fun a t => first (fun s => g.unop ≫ s = t) a
  map_id X := by
    refine ConcreteCategory.hom_ext _ _ fun a => funext fun t => ?_
    exact first_eq (fun s hs => Or.inr (congrArg a ((Category.id_comp s).symm.trans hs)))
      ⟨t, Category.id_comp t, rfl⟩
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun a => funext fun u => ?_
    exact ((first_comp f.unop (fun t => g.unop ≫ t = u) a).trans
      (congrArg (first · a) (funext fun s => congrArg (· = u)
        (Category.assoc g.unop f.unop s).symm))).symm

/-- The cocone of the products of all the factors, with vertex `Option S`. -/
noncomputable def barCocone : Cocone (barFunctor S) where
  pt := Option S
  ι :=
    { app := fun X => ↾fun a => first (fun _ : Cut X.unop => True) a
      naturality := fun _ _ g =>
        ConcreteCategory.hom_ext _ _ fun a => first_comp g.unop (fun _ => True) a }

variable {S}

/-- The vertex `i` of the edge `[1]`. -/
def pick (i : Fin 2) :
    DeltaN.of.{1} (fun _ : Fin 1 => ⦋0⦌) ⟶ DeltaN.of fun _ : Fin 1 => ⦋1⦌ :=
  fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ i

/-- The element of degree `0` with the left factor `o` and the right factor the unit. -/
def leftFactor (o : Option S) : Cut (DeltaN.of fun _ : Fin 1 => ⦋0⦌) → Option S :=
  fun t => if t.val (0 : Fin 1) = 1 then o else none

theorem first_leftFactor (o : Option S) : first (fun _ => True) (leftFactor o) = o :=
  first_eq (fun t _ => (ite_eq_or_eq (t.val (0 : Fin 1) = 1) o none).symm)
    ⟨pick 1, trivial, if_pos rfl⟩

/-- A cocone under the bar construction takes the same value at a pair of factors and at their
product paired with the unit: both are faces of the triple that ends with the unit. -/
theorem app_eq_app_leftFactor (c : Cocone (barFunctor S))
    (b : Cut (DeltaN.of fun _ : Fin 1 => ⦋0⦌) → Option S) :
    c.ι.app (op (DeltaN.of fun _ : Fin 1 => ⦋0⦌)) b =
      c.ι.app (op (DeltaN.of fun _ : Fin 1 => ⦋0⦌)) (leftFactor (first (fun _ => True) b)) := by
  let a : Cut (DeltaN.of fun _ : Fin 1 => ⦋1⦌) → Option S :=
    fun s => if s.val (1 : Fin 2) = 1 then b (pick 0 ≫ s) else none
  have hb : (barFunctor S).map (pick 0).op a = b := funext fun t => by
    let σ : Fin 2 →o Fin 2 :=
      ⟨![t.val (0 : Fin 1), 1], Fin.monotone_iff_le_succ.2 fun i => by
        obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
        exact Fin.le_last (t.val (0 : Fin 1))⟩
    let s₀ : Cut (DeltaN.of fun _ : Fin 1 => ⦋1⦌) := fun _ => SimplexCategory.Hom.mk σ
    have hs₀ : pick 0 ≫ s₀ = t := ext fun i => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl
    refine first_eq (fun s hs => ?_) ⟨s₀, hs₀, (if_pos rfl).trans (congrArg b hs₀)⟩
    obtain rfl : pick 0 ≫ s = t := hs
    exact (ite_eq_or_eq (s.val (1 : Fin 2) = 1) (b (pick 0 ≫ s)) none).symm
  have hl : (barFunctor S).map (pick 1).op a = leftFactor (first (fun _ => True) b) := by
    funext t
    by_cases ht : t.val (0 : Fin 1) = 1
    · have h1 := (congrArg (first fun _ => True) hb.symm).trans
        (first_comp (pick 0) (fun _ => True) a)
      refine Eq.trans ?_ ((if_pos ht).trans h1).symm
      refine first_congr fun s hs => iff_of_true (ext fun i => ?_) trivial
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact (Decidable.byContradiction fun h => hs (if_neg h) : s.val (1 : Fin 2) = 1).trans
        ht.symm
    · refine Eq.trans ?_ (if_neg ht).symm
      refine Option.eq_none_iff_forall_ne_some.2 fun l hl => ?_
      obtain ⟨s, hs, hsl, -⟩ := first_eq_some_iff.1 hl
      have h1 : s.val (1 : Fin 2) = 1 :=
        Decidable.byContradiction fun h => absurd ((if_neg h).symm.trans hsl) (by simp)
      exact ht ((congrArg (fun u : Cut (DeltaN.of fun _ : Fin 1 => ⦋0⦌) => u.val (0 : Fin 1))
        hs).symm.trans h1)
  have h0 := ConcreteCategory.congr_hom (c.w (pick 0).op) a
  have h1 := ConcreteCategory.congr_hom (c.w (pick 1).op) a
  exact ((congrArg (c.ι.app _) hb).symm.trans (h0.trans h1.symm)).trans
    (congrArg (c.ι.app _) hl)

variable (S)

/-- The geometric realisation of the bar construction of the monoid of first labels is the
monoid: the simplicial set augmented to `Option S` by the products has it as colimit. -/
noncomputable def isColimitBarCocone : IsColimit (barCocone S) where
  desc c := ↾fun o => c.ι.app (op (DeltaN.of fun _ : Fin 1 => ⦋0⦌)) (leftFactor o)
  fac c X := by
    refine ConcreteCategory.hom_ext _ _ fun a => ?_
    let g : DeltaN.of.{1} (fun _ : Fin 1 => ⦋0⦌) ⟶ X.unop :=
      fun k => SimplexCategory.const ⦋0⦌ (X.unop.shape k) 0
    exact ((ConcreteCategory.congr_hom (c.w g.op) a).symm.trans
      ((app_eq_app_leftFactor c ((barFunctor S).map g.op a)).trans
        (congrArg (fun o => c.ι.app (op (DeltaN.of fun _ : Fin 1 => ⦋0⦌)) (leftFactor o))
          (first_comp g (fun _ => True) a)))).symm
  uniq c m hm := by
    refine ConcreteCategory.hom_ext _ _ fun o => ?_
    exact (congrArg m (first_leftFactor o).symm).trans
      (ConcreteCategory.congr_hom (hm (op (DeltaN.of fun _ : Fin 1 => ⦋0⦌))) (leftFactor o))

end Cut

/-! ### The labellings of disc-like open subsets -/

variable {J : Set ℝ}

/-- A component that contains a labelled point of a disc-like open subset has a first label. -/
theorem exists_isFirst_labelling {U : Set ℝ} (hU : IsDiscLike J U)
    (g : {g : ℝ → Option S // IsLabelling U g}) (W : Set ℝ) (t' : ℝ)
    (hne : ∃ t l, uIcc t t' ⊆ W ∧ g.1 t = some l) :
    ∃ l, IsFirst W (fun t l => g.1 t = some l) t' l := by
  obtain ⟨k, I, hI, -, hUI⟩ := hU
  refine exists_isFirst (Set.range I) (Set.finite_range I) ?_ ?_ (fun t l h => ?_)
    (fun t l l' h h' => Option.some.inj (h.symm.trans h')) hne
  · rintro _ ⟨i, rfl⟩
    exact (hI i).2.2.1
  · rintro _ ⟨i, rfl⟩ t ht u hu l h
    exact (g.2.2 t u (((hI i).2.2.1.uIcc_subset ht hu).trans
      ((subset_iUnion I i).trans hUI.superset))).symm.trans h
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hUI.subset (g.2.1 t (by rw [h]; simp)))
    exact ⟨I i, ⟨i, rfl⟩, hi⟩

/-- The first labels in `W` of the first labels in `U' ⊆ W` are the first labels in `W`. -/
theorem firstLab_firstLab {U U' W : Set ℝ} (hU : IsDiscLike J U)
    (g : {g : ℝ → Option S // IsLabelling U g}) (hUU' : U ⊆ U') (hU'W : U' ⊆ W) :
    (firstLab W fun t l => firstLab U' (fun t l => g.1 t = some l) t = some l) =
      firstLab W fun t l => g.1 t = some l :=
  funext fun t' => Option.ext fun l => firstLab_eq_some_iff.trans
    ((isFirst_comp_iff (ι := Unit) (Y := fun _ => U') (R := fun t l => g.1 t = some l)
      (fun _ => hU'W) (fun _ _ => ⟨fun h => ⟨(), firstLab_eq_some_iff.1 h⟩,
        fun ⟨_, h⟩ => firstLab_eq_some_iff.2 h⟩)
      (fun t l h => ⟨(), hUU' (g.2.1 t (by rw [h]; simp))⟩)
      (fun t => exists_isFirst_labelling hU g W t)).trans firstLab_eq_some_iff.symm)

variable (S J)

/-- The functor that sends a disc-like open subset of `J` to the set of the labellings of its
components by `Option S` and an inclusion to the map of first labels. -/
noncomputable def Disc.labelFunctor : Disc.{0} J ⥤ Type where
  obj U := {g : ℝ → Option S // IsLabelling U.down.1 g}
  map {_ U'} _ := ↾fun g =>
    ⟨firstLab U'.down.1 fun t l => g.1 t = some l, isLabelling_firstLab _ _⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun g =>
    Subtype.ext (firstLab_eq_of_isLabelling g.2 fun _ _ => Iff.rfl)
  map_comp {U _ _} a b := ConcreteCategory.hom_ext _ _ fun g =>
    Subtype.ext (firstLab_firstLab U.down.2 g a.down.down b.down.down).symm

/-- The cocone of the first labels in the whole line: the product of all the factors. -/
noncomputable def Disc.labelCocone : Cocone (Disc.labelFunctor S J) where
  pt := Option S
  ι :=
    { app := fun _ => ↾fun g => firstLab univ (fun t l => g.1 t = some l) 0
      naturality := fun U _ a => ConcreteCategory.hom_ext _ _ fun g =>
        congrFun (firstLab_firstLab U.down.2 g a.down.down (subset_univ _)) 0 }

/-- On one-member families the functor of labellings of families is the functor of labellings
of disc-like open subsets. -/
theorem Disc.single_comp_labelFunctor :
    Disc.single J ⋙ Fam.labelFunctor S J = Disc.labelFunctor S J ⋙ TypeProd.single :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun U U' a => heq_of_eq <|
    TypeProd.hom_ext rfl fun j x => by
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact Subtype.ext (congrArg (firstLab U'.down.1) (funext fun t => funext fun l => propext
        ⟨fun ⟨i, hi, h⟩ => by
          obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          exact h, fun h => ⟨(0 : Fin 1), rfl, h⟩⟩))

end IntervalOp

end FactorizationHomology
