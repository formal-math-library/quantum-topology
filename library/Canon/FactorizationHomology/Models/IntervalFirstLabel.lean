/-
The monoid of first labels as an algebra on an interval, with values in sets with the
cartesian product.
-/
import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.InfinityCat.Models.TypeProductsMonoidal
import Canon.Lemmas.FactorizationHomology.IntervalComponents
import Canon.Lemmas.FactorizationHomology.IntervalTruth

/-!
# The monoid of first labels as an algebra on an interval

Let `S` be a set of labels.  The set `Option S` is a monoid under the product that keeps the
first factor that is not `none`: `none` is the unit and `some a * some b = some a`.  With two
labels it is not commutative.  As an algebra on an interval `J` with values in sets with the
cartesian product it assigns to a disc-like open subset `U` the set of the labellings of the
connected components of `U` by elements of `Option S`, and to an inclusion of pairwise disjoint
sets `U_i` in `V` the map that labels a component of `V` by the label of the leftmost of the
labelled components of the `U_i` that it contains.

## Main definitions and results

* `FactorizationHomology.IntervalOp.IsLabelling U g`: the function `g` is a labelling of the
  components of `U`.
* `FactorizationHomology.IntervalOp.IsFirst W R t l`: `l` is the first label, for the partial
  labelling `R`, in the component of `t` in `W`.
* `FactorizationHomology.IntervalOp.Fam.labelFunctor S J`: the functor from the finite families
  of disc-like open subsets of `J` to the finite families of types with the morphisms of the
  cartesian product.
* `FactorizationHomology.IntervalOp.firstLabel S J`: its nerve.
* `FactorizationHomology.IntervalOp.isSymMonFunctor_firstLabel`: it is a symmetric monoidal
  functor.
* `FactorizationHomology.IntervalOp.isInvertibleEdge_map_inclEdge_firstLabel`: it sends the
  edge of an inclusion that is a bijection on components to an invertible edge.
* `FactorizationHomology.IntervalOp.Fam.labelFunctor_map_apply`: the product of the labels of
  two intervals is the label of the left one when this is not `none`, and the label of the
  right one otherwise.
* `FactorizationHomology.IntervalOp.Fam.twoInOne`: the inclusion of `(0, 1)` and `(2, 3)` in
  `(0, 3)`, whose edge an algebra on the line sends to its multiplication.
* `FactorizationHomology.IntervalOp.Fam.labelProd S f j a t`: the product along `f` of the
  labels `a i` of the members of the source.
* `FactorizationHomology.IntervalOp.Fam.actIco`, `FactorizationHomology.IntervalOp.Fam.actIoc`:
  the inclusions of `[-1, -1/2)` and `(0, 1/2)` in `[-1, 1)`, and of `(-1/2, 0)` and `(1/2, 1]`
  in `(-1, 1]`, whose edges an algebra on `[-1, 1]` sends to the actions on its two modules.
-/

open CategoryTheory SSet Simplicial Set InfinityCat

namespace FactorizationHomology

namespace IntervalOp

variable {S : Type} {W : Set ℝ} {R : ℝ → S → Prop} {t' : ℝ} {l : S}

/-! ### Labellings and first labels -/

/-- The function `g` is a *labelling of the components* of the set `U` of real numbers by
elements of `Option S`: it is `none` outside `U` and it takes the same value at two points of
`U` that are joined by an interval in `U`. -/
def IsLabelling (U : Set ℝ) (g : ℝ → Option S) : Prop :=
  (∀ t, g t ≠ none → t ∈ U) ∧ ∀ t u, uIcc t u ⊆ U → g t = g u

/-- For a relation `R` between points and labels, `l` is the *first label* in the component of
`t'` in `W`: some point `t` joined to `t'` by an interval in `W` has the label `l`, and so has
every labelled point to the left of `t` that is joined to `t'` in `W`. -/
def IsFirst (W : Set ℝ) (R : ℝ → S → Prop) (t' : ℝ) (l : S) : Prop :=
  ∃ t, uIcc t t' ⊆ W ∧ R t l ∧ ∀ u l', u ≤ t → uIcc u t' ⊆ W → R u l' → l' = l

theorem uIcc_subset_trans {a b c : ℝ} (h₁ : uIcc a b ⊆ W) (h₂ : uIcc b c ⊆ W) :
    uIcc a c ⊆ W :=
  uIcc_subset_uIcc_union_uIcc.trans (union_subset h₁ h₂)

/-- A component has at most one first label. -/
theorem IsFirst.unique {l' : S} (h : IsFirst W R t' l) (h' : IsFirst W R t' l') : l = l' := by
  obtain ⟨t, ht, hl, hm⟩ := h
  obtain ⟨s, hs, hl', hm'⟩ := h'
  rcases le_total t s with hts | hst
  · exact hm' t l hts ht hl
  · exact (hm s l' hst hs hl').symm

/-- The first label is the same at two points joined by an interval in `W`. -/
theorem IsFirst.of_uIcc_subset {u' : ℝ} (h : IsFirst W R t' l) (hu : uIcc t' u' ⊆ W) :
    IsFirst W R u' l := by
  obtain ⟨t, ht, hl, hm⟩ := h
  exact ⟨t, uIcc_subset_trans ht hu, hl, fun u l' hut huW hR =>
    hm u l' hut (uIcc_subset_trans huW (by rwa [uIcc_comm])) hR⟩

/-- The first label depends only on the labels of the points of `W`. -/
theorem IsFirst.congr {R' : ℝ → S → Prop} (h : IsFirst W R t' l)
    (hR : ∀ u ∈ W, ∀ l, R u l ↔ R' u l) : IsFirst W R' t' l := by
  obtain ⟨t, ht, hl, hm⟩ := h
  exact ⟨t, ht, (hR t (ht left_mem_uIcc) l).1 hl, fun u l' hut huW hR' =>
    hm u l' hut huW ((hR u (huW left_mem_uIcc) l').2 hR')⟩

/-- For a relation that is a labelling of the components of `W`, the first label in the
component of a point is the label of the point. -/
theorem isFirst_iff_of_forall (hsupp : ∀ t l, R t l → t ∈ W)
    (hconst : ∀ t u l, uIcc t u ⊆ W → R t l → R u l)
    (hfun : ∀ t l l', R t l → R t l' → l = l') : IsFirst W R t' l ↔ R t' l := by
  constructor
  · rintro ⟨t, ht, hl, -⟩
    exact hconst t t' l ht hl
  · intro h
    refine ⟨t', ?_, h, fun u l' _ hu hR => hfun t' l' l (hconst u t' l' hu hR) h⟩
    rw [uIcc_self]
    exact singleton_subset_iff.2 (hsupp t' l h)

/-- A labelled component has a first label, when the labelled points are covered by finitely
many intervals on each of which the labelling is constant. -/
theorem exists_isFirst (𝒦 : Set (Set ℝ)) (h𝒦 : 𝒦.Finite) (hord : ∀ K ∈ 𝒦, K.OrdConnected)
    (hconst : ∀ K ∈ 𝒦, ∀ t ∈ K, ∀ u ∈ K, ∀ l, R t l → R u l)
    (hcov : ∀ t l, R t l → ∃ K ∈ 𝒦, t ∈ K) (hfun : ∀ t l l', R t l → R t l' → l = l')
    (hne : ∃ t l, uIcc t t' ⊆ W ∧ R t l) : ∃ l, IsFirst W R t' l := by
  classical
  let P : Set ℝ := {t | uIcc t t' ⊆ W ∧ ∃ l, R t l}
  let p : Set ℝ → ℝ := fun K => if h : (K ∩ P).Nonempty then h.some else 0
  have hp : ∀ K, (K ∩ P).Nonempty → p K ∈ K ∩ P := fun K h => by
    simp only [p, dif_pos h]
    exact h.some_mem
  obtain ⟨t₁, l₁, ht₁, hl₁⟩ := hne
  obtain ⟨K₁, hK₁, ht₁K⟩ := hcov t₁ l₁ hl₁
  have hne' : (𝒦 ∩ {K | (K ∩ P).Nonempty}).Nonempty := ⟨K₁, hK₁, t₁, ht₁K, ht₁, l₁, hl₁⟩
  obtain ⟨K₀, ⟨hK₀, hK₀P⟩, hmin⟩ :=
    Set.exists_min_image _ p (h𝒦.subset inter_subset_left) hne'
  obtain ⟨hpK₀, hpW, l₀, hl₀⟩ := hp K₀ hK₀P
  refine ⟨l₀, p K₀, hpW, hl₀, fun u l' hu huW hR => ?_⟩
  obtain ⟨K, hK, huK⟩ := hcov u l' hR
  have hKP : (K ∩ P).Nonempty := ⟨u, huK, huW, l', hR⟩
  have h1 : p K₀ ≤ p K := hmin K ⟨hK, hKP⟩
  have h2 : p K₀ ∈ K := (hord K hK).out huK (hp K hKP).1 ⟨hu, h1⟩
  exact hfun (p K₀) l' l₀ (hconst K hK u huK (p K₀) h2 l' hR) hl₀

/-- The first label of the first labels of the components of smaller sets `Y j` is the first
label. -/
theorem isFirst_comp_iff {ι : Type} {Z : Set ℝ} {Y : ι → Set ℝ} {R' : ℝ → S → Prop}
    (hY : ∀ j, Y j ⊆ Z) (hR' : ∀ t l, R' t l ↔ ∃ j, IsFirst (Y j) R t l)
    (hcov : ∀ t l, R t l → ∃ j, t ∈ Y j)
    (hex : ∀ t', (∃ t l, uIcc t t' ⊆ Z ∧ R t l) → ∃ l, IsFirst Z R t' l) :
    IsFirst Z R' t' l ↔ IsFirst Z R t' l := by
  have key : ∀ l, IsFirst Z R t' l → IsFirst Z R' t' l := by
    rintro l ⟨t, ht, hl, hm⟩
    obtain ⟨j, hj⟩ := hcov t l hl
    have hself : uIcc t t ⊆ Y j := by
      rw [uIcc_self]
      exact singleton_subset_iff.2 hj
    refine ⟨t, ht, (hR' t l).2 ⟨j, t, hself, hl, fun u l' hut hu hRu =>
      hm u l' hut (uIcc_subset_trans (hu.trans (hY j)) ht) hRu⟩, fun u l' hut huZ hR'u => ?_⟩
    obtain ⟨j', s, hs, hsl, hsm⟩ := (hR' u l').1 hR'u
    rcases le_or_gt s t with hst | hts
    · exact hm s l' hst (uIcc_subset_trans (hs.trans (hY j')) huZ) hsl
    · have htmem : t ∈ uIcc s u := mem_uIcc.2 (Or.inr ⟨hut, hts.le⟩)
      exact (hsm t l hts.le ((uIcc_subset_uIcc htmem right_mem_uIcc).trans hs) hl).symm
  refine ⟨fun h => ?_, key l⟩
  obtain ⟨y, hy, hyl, -⟩ := id h
  obtain ⟨j, z, hz, hzl, -⟩ := (hR' y l).1 hyl
  obtain ⟨l₀, hl₀⟩ := hex t' ⟨z, l, uIcc_subset_trans (hz.trans (hY j)) hy, hzl⟩
  exact (key l₀ hl₀).unique h ▸ hl₀

/-- The labelling of the components of `W` by their first labels for the relation `R`. -/
noncomputable def firstLab (W : Set ℝ) (R : ℝ → S → Prop) (t' : ℝ) : Option S :=
  open Classical in if h : ∃ l, IsFirst W R t' l then some h.choose else none

theorem firstLab_eq_some_iff : firstLab W R t' = some l ↔ IsFirst W R t' l := by
  unfold firstLab
  constructor
  · intro h
    split_ifs at h with h'
    exact Option.some.inj h ▸ h'.choose_spec
  · intro h
    have h' : ∃ l, IsFirst W R t' l := ⟨l, h⟩
    rw [dif_pos h']
    exact congrArg some (h'.choose_spec.unique h)

theorem isLabelling_firstLab (W : Set ℝ) (R : ℝ → S → Prop) : IsLabelling W (firstLab W R) := by
  refine ⟨fun t ht => ?_, fun t u htu => Option.ext fun l => ?_⟩
  · obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 ht
    obtain ⟨s, hs, -⟩ := firstLab_eq_some_iff.1 hl
    exact hs right_mem_uIcc
  · rw [firstLab_eq_some_iff, firstLab_eq_some_iff]
    exact ⟨fun h => h.of_uIcc_subset htu, fun h => h.of_uIcc_subset (by rwa [uIcc_comm])⟩

/-- The first labels of a labelling of the components of `U` are its labels. -/
theorem firstLab_eq_of_isLabelling {U : Set ℝ} {g : ℝ → Option S} (hg : IsLabelling U g)
    (hR : ∀ t l, R t l ↔ g t = some l) : firstLab U R = g := by
  funext t
  refine Option.ext fun l => ?_
  rw [firstLab_eq_some_iff, isFirst_iff_of_forall (fun t l h => ?_) (fun t u l htu h => ?_)
    (fun t l l' h h' => ?_), hR]
  · exact hg.1 t (by rw [(hR t l).1 h]; simp)
  · exact (hR u l).2 ((hg.2 t u htu).symm.trans ((hR t l).1 h))
  · exact Option.some.inj (((hR t l).1 h).symm.trans ((hR t l').1 h'))

/-! ### Families of labellings -/

/-- The relation between points and labels given by a family of labellings of the members
`U i` with `α i = some j` of a family of sets: the point `t` has the label `l` if one of the
labellings takes the value `some l` at `t`. -/
def famRel {m n : ℕ} {U : Fin m → Set ℝ} (α : Fin m → Option (Fin n)) (j : Fin n)
    (x : ∀ i, α i = some j → {g : ℝ → Option S // IsLabelling (U i) g}) (t : ℝ) (l : S) : Prop :=
  ∃ i hi, (x i hi).1 t = some l

section FamRel

variable {m n : ℕ} {U : Fin m → Set ℝ} {α : Fin m → Option (Fin n)} {j : Fin n}
  {x : ∀ i, α i = some j → {g : ℝ → Option S // IsLabelling (U i) g}} {t : ℝ}

theorem famRel_mem (h : famRel α j x t l) : ∃ i, α i = some j ∧ t ∈ U i := by
  obtain ⟨i, hi, h⟩ := h
  exact ⟨i, hi, (x i hi).2.1 t (by rw [h]; simp)⟩

variable (hd : ∀ i i', α i = some j → α i' = some j → i ≠ i' → Disjoint (U i) (U i'))
include hd

theorem famRel_iff_of_mem {i : Fin m} (hi : α i = some j) (ht : t ∈ U i) :
    famRel α j x t l ↔ (x i hi).1 t = some l := by
  refine ⟨fun ⟨i', hi', h⟩ => ?_, fun h => ⟨i, hi, h⟩⟩
  have ht' : t ∈ U i' := (x i' hi').2.1 t (by rw [h]; simp)
  obtain rfl : i' = i := by
    by_contra hne
    exact Set.disjoint_left.1 (hd i' i hi' hi hne) ht' ht
  exact h

theorem famRel_unique {l' : S} (h : famRel α j x t l) (h' : famRel α j x t l') : l = l' := by
  obtain ⟨i, hi, ht⟩ := famRel_mem h
  exact Option.some.inj (((famRel_iff_of_mem hd hi ht).1 h).symm.trans
    ((famRel_iff_of_mem hd hi ht).1 h'))

theorem famRel_of_uIcc_subset {i : Fin m} (hi : α i = some j) {u : ℝ} (htu : uIcc t u ⊆ U i)
    (h : famRel α j x t l) : famRel α j x u l :=
  (famRel_iff_of_mem hd hi (htu right_mem_uIcc)).2 (((x i hi).2.2 t u htu).symm.trans
    ((famRel_iff_of_mem hd hi (htu left_mem_uIcc)).1 h))

end FamRel

variable {J : Set ℝ}

/-- The members of a family of disc-like open subsets that satisfy a condition on the index
are covered by finitely many intervals, each contained in one of them. -/
theorem Fam.exists_finite_cover (X : Fam.{0} J) (p : Fin X.card → Prop) :
    ∃ 𝒦 : Set (Set ℝ), 𝒦.Finite ∧ (∀ K ∈ 𝒦, K.OrdConnected ∧ ∃ i, p i ∧ K ⊆ X.mem i) ∧
      ∀ i, p i → ∀ t ∈ X.mem i, ∃ K ∈ 𝒦, t ∈ K := by
  choose k I hI hd hU using fun i => (X.down.2 i).2
  refine ⟨{K | ∃ i, p i ∧ K ∈ range (I i)},
    (Set.finite_iUnion fun i => Set.finite_range (I i)).subset ?_, ?_, ?_⟩
  · rintro K ⟨i, -, hK⟩
    exact mem_iUnion.2 ⟨i, hK⟩
  · rintro K ⟨i, hi, m, rfl⟩
    exact ⟨(hI i m).2.2.1, i, hi, (subset_iUnion (I i) m).trans (hU i).symm.subset⟩
  · intro i hi t ht
    obtain ⟨m, hm⟩ := mem_iUnion.1 ((hU i).subset ht)
    exact ⟨I i m, ⟨i, hi, m, rfl⟩, hm⟩

/-- A component that contains a point labelled by a family of labellings of pairwise disjoint
disc-like open subsets has a first label. -/
theorem exists_isFirst_famRel {X Y : Fam.{0} J} {α : Fin X.card → Option (Fin Y.card)}
    (hα : Fam.IsAdmissible X Y α) (j : Fin Y.card)
    (x : ∀ i, α i = some j → {g : ℝ → Option S // IsLabelling (X.mem i) g}) (W : Set ℝ) (t' : ℝ)
    (hne : ∃ t l, uIcc t t' ⊆ W ∧ famRel α j x t l) : ∃ l, IsFirst W (famRel α j x) t' l := by
  obtain ⟨𝒦, h𝒦, hK, hcov⟩ := Fam.exists_finite_cover X fun i => α i = some j
  refine exists_isFirst 𝒦 h𝒦 (fun K hKm => (hK K hKm).1) (fun K hKm t ht u hu l h => ?_)
    (fun t l h => ?_) (fun t l l' => famRel_unique fun i i' => hα.1 i i' j) hne
  · obtain ⟨hord, i, hi, hKi⟩ := hK K hKm
    exact famRel_of_uIcc_subset (fun i i' => hα.1 i i' j) hi
      ((hord.uIcc_subset ht hu).trans hKi) h
  · obtain ⟨i, hi, ht⟩ := famRel_mem h
    exact hcov i hi t ht

/-- The first labels of the first labels, along a composite of morphisms of families, are the
first labels. -/
theorem Fam.isFirst_comp {X Y Z : Fam.{0} J} (f : X ⟶ Y) (g : Y ⟶ Z) (k : Fin Z.card)
    (x : ∀ i, (f ≫ g).down.1 i = some k → {g : ℝ → Option S // IsLabelling (X.mem i) g})
    (t : ℝ) (l : S) :
    IsFirst (Z.mem k) (famRel g.down.1 k fun j hj =>
        (⟨firstLab (Y.mem j) (famRel f.down.1 j fun i hi => x i (by
          rw [Fam.comp_down_val, hi]; exact hj)), isLabelling_firstLab _ _⟩ :
          {g : ℝ → Option S // IsLabelling (Y.mem j) g})) t l ↔
      IsFirst (Z.mem k) (famRel (f ≫ g).down.1 k x) t l := by
  have hiff : ∀ j (hj : g.down.1 j = some k), ∀ u ∈ Y.mem j, ∀ l,
      famRel f.down.1 j (fun i hi => x i (by rw [Fam.comp_down_val, hi]; exact hj)) u l ↔
        famRel (f ≫ g).down.1 k x u l := by
    intro j hj u hu l
    constructor
    · rintro ⟨i, hi, h'⟩
      exact ⟨i, _, h'⟩
    · rintro ⟨i, hi, h'⟩
      obtain ⟨j', hj', hj'k⟩ := Option.bind_eq_some_iff.1 ((Fam.comp_down_val f g i).symm.trans hi)
      have hu' : u ∈ Y.mem j' := f.down.2.2 i j' hj' ((x i hi).2.1 u (by rw [h']; simp))
      obtain rfl : j' = j := by
        by_contra hne
        exact Set.disjoint_left.1 (g.down.2.1 j' j k hj'k hj hne) hu' hu
      exact ⟨i, hj', h'⟩
  refine isFirst_comp_iff (ι := {j // g.down.1 j = some k}) (Y := fun j => Y.mem j.1)
    (fun j => g.down.2.2 j.1 k j.2) (fun t l => ⟨?_, ?_⟩) ?_
    fun t' hne => exists_isFirst_famRel (f ≫ g).down.2 k x (Z.mem k) t' hne
  · rintro ⟨j, hj, h⟩
    exact ⟨⟨j, hj⟩, (firstLab_eq_some_iff.1 h).congr (hiff j hj)⟩
  · rintro ⟨⟨j, hj⟩, h⟩
    exact ⟨j, hj, firstLab_eq_some_iff.2 (h.congr fun u hu l => (hiff j hj u hu l).symm)⟩
  · rintro t l ⟨i, hi, h⟩
    obtain ⟨j', hj', hj'k⟩ := Option.bind_eq_some_iff.1 ((Fam.comp_down_val f g i).symm.trans hi)
    exact ⟨⟨j', hj'k⟩, f.down.2.2 i j' hj' ((x i hi).2.1 t (by rw [h]; simp))⟩

/-! ### The functor and its nerve -/

variable (S J)

/-- The functor from the finite families of disc-like open subsets of `J` to the finite
families of types with the morphisms of the cartesian product that sends a family `(U_i)` to
the family of the sets of labellings of the components of the `U_i` by elements of
`Option S`, and a morphism to the maps that label a component of `V_j` by the first label of
the components of the `U_i` with `α i = j` that it contains: the algebra of the monoid
`Option S` whose product keeps the first factor that is not `none`. -/
noncomputable def Fam.labelFunctor : Fam.{0} J ⥤ TypeProd where
  obj X := ⟨X.card, fun i => {g : ℝ → Option S // IsLabelling (X.mem i) g}⟩
  map {X Y} f := ⟨f.down.1, fun j x =>
    ⟨firstLab (Y.mem j) (famRel f.down.1 j x), isLabelling_firstLab _ _⟩⟩
  map_id X := TypeProd.hom_ext rfl fun j x => Subtype.ext
    (firstLab_eq_of_isLabelling (x j rfl).2 fun t l =>
      ⟨fun ⟨i, hi, h⟩ => by
        obtain rfl := Option.some.inj hi
        exact h, fun h => ⟨j, rfl, h⟩⟩)
  map_comp {X Y Z} f g := TypeProd.hom_ext rfl fun k x => Subtype.ext
    (funext fun t => Option.ext fun l => by
      rw [firstLab_eq_some_iff]
      exact (firstLab_eq_some_iff.trans (Fam.isFirst_comp f g k x t l)).symm)

/-- The map from the simplicial set of finite families of disc-like open subsets of `J` to
the nerve of the finite families of types with the morphisms of the cartesian product given
by the labellings of the components by elements of `Option S` and their first labels. -/
noncomputable def firstLabel : (IntervalOp.{0} J).1 ⟶ nerve TypeProd :=
  nerveMap (Fam.labelFunctor S J)

/-- The map of first labels lies over the nerve of pointed finite sets. -/
theorem firstLabel_comp_proj : firstLabel S J ≫ TypeProd.proj = IntervalOp.proj J :=
  rfl

variable {S J}

/-- The first labels of a family of labellings of pairwise disjoint sets whose union is the
target are the labels of the family: the map out of the product of the sets of labellings of
the members of a disjoint union to the set of labellings of the union is a bijection. -/
theorem Fam.bijective_labelFunctor_map {X Y : Fam.{0} J} (f : X ⟶ Y)
    (hY : ∀ j, Y.mem j = Fam.pushMem X f.down.1 j) (j : Fin Y.card) :
    Function.Bijective (((Fam.labelFunctor S J).map f).map j) := by
  have hd : ∀ i i', f.down.1 i = some j → f.down.1 i' = some j → i ≠ i' →
      Disjoint (X.mem i) (X.mem i') := fun i i' => f.down.2.1 i i' j
  have hC : ∀ (x : ∀ i, f.down.1 i = some j → {g : ℝ → Option S // IsLabelling (X.mem i) g})
      (t : ℝ) (l : S), IsFirst (Y.mem j) (famRel f.down.1 j x) t l ↔ famRel f.down.1 j x t l :=
    fun x t l => isFirst_iff_of_forall
      (fun t l h => by
        obtain ⟨i, hi, ht⟩ := famRel_mem h
        exact f.down.2.2 i j hi ht)
      (fun t u l htu h => by
        obtain ⟨i, hi, ht⟩ := famRel_mem h
        exact famRel_of_uIcc_subset hd hi (Fam.subset_mem_of_isPreconnected X f.down.1
          f.down.2.1 hi isPreconnected_uIcc (htu.trans (hY j).subset) left_mem_uIcc ht) h)
      (fun t l l' => famRel_unique hd)
  have hval : ∀ (x : ∀ i, f.down.1 i = some j → {g : ℝ → Option S // IsLabelling (X.mem i) g})
      (t : ℝ) (l : S), (((Fam.labelFunctor S J).map f).map j x).1 t = some l ↔
        famRel f.down.1 j x t l :=
    fun x t l => firstLab_eq_some_iff.trans (hC x t l)
  constructor
  · intro x x' hxx'
    have h1 : ∀ t l, famRel f.down.1 j x t l ↔ famRel f.down.1 j x' t l := fun t l =>
      (hval x t l).symm.trans ((iff_of_eq (congrArg
        (fun y : {g : ℝ → Option S // IsLabelling (Y.mem j) g} => y.1 t = some l) hxx')).trans
        (hval x' t l))
    funext i hi
    refine Subtype.ext (funext fun t => Option.ext fun l => ⟨fun h => ?_, fun h => ?_⟩)
    · have ht : t ∈ X.mem i := (x i hi).2.1 t (by rw [h]; simp)
      exact (famRel_iff_of_mem hd hi ht).1 ((h1 t l).1 ⟨i, hi, h⟩)
    · have ht : t ∈ X.mem i := (x' i hi).2.1 t (by rw [h]; simp)
      exact (famRel_iff_of_mem hd hi ht).1 ((h1 t l).2 ⟨i, hi, h⟩)
  · intro y
    classical
    refine ⟨fun i hi => ⟨fun t => if t ∈ X.mem i then y.1 t else none, fun t ht => ?_,
      fun t u htu => ?_⟩, Subtype.ext (funext fun t => Option.ext fun l => ?_)⟩
    · by_contra h
      exact ht (if_neg h)
    · exact ((if_pos (htu left_mem_uIcc)).trans
        (y.2.2 t u (htu.trans (f.down.2.2 i j hi)))).trans (if_pos (htu right_mem_uIcc)).symm
    · refine (hval _ t l).trans ⟨?_, fun h => ?_⟩
      · rintro ⟨i, hi, h⟩
        by_cases ht : t ∈ X.mem i
        · exact (if_pos ht).symm.trans h
        · exact absurd ((if_neg ht).symm.trans h) (by simp)
      · have ht : t ∈ Fam.pushMem X f.down.1 j := (hY j).subset (y.2.1 t (by rw [h]; simp))
        obtain ⟨i, hi, hti⟩ := mem_iUnion₂.1 ht
        exact ⟨i, hi, (if_pos hti).trans h⟩

/-- The map of first labels is a symmetric monoidal functor to sets with the cartesian
product: a labelling of the components of a disjoint union of disc-like open subsets is a
family of labellings of the components of its members, and the empty set has one
labelling. -/
theorem isSymMonFunctor_firstLabel (S : Type) (J : Set ℝ) :
    IsSymMonFunctor (IntervalOp.proj J) TypeProd.proj (firstLabel S J) := by
  refine ⟨firstLabel_comp_proj S J, fun e he => ?_⟩
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hY := (Fam.isCoCartesianEdge_mk₁_iff f).1 he
  refine (congrArg (IsCoCartesianEdge TypeProd.proj)
    (nerveMap_app_mk₁ (Fam.labelFunctor S J) f)).mpr ?_
  exact (TypeProd.isCoCartesianEdge_mk₁_iff _).2 (Fam.bijective_labelFunctor_map f hY)

/-- For two finite families of basic intervals `I i ⊆ I' i` of `J`, the second pairwise
disjoint, the first labels give a bijection from the labellings of the components of the union
of the `I i` to those of the union of the `I' i`: every component of the larger set contains
exactly one component of the smaller one. -/
theorem bijective_firstLab_of_subset {k : ℕ} {I I' : Fin k → Set ℝ}
    (hI : ∀ i, IsBasic J (I i) ∧ IsBasic J (I' i) ∧ I i ⊆ I' i)
    (hd : Pairwise (Function.onFun Disjoint I')) :
    Function.Bijective fun g : {g : ℝ → Option S // IsLabelling (⋃ i, I i) g} =>
      (⟨firstLab (⋃ i, I' i) fun t l => g.1 t = some l, isLabelling_firstLab _ _⟩ :
        {g : ℝ → Option S // IsLabelling (⋃ i, I' i) g}) := by
  have F1 : ∀ i t t', t' ∈ I' i → uIcc t t' ⊆ ⋃ i, I' i → t ∈ I' i := fun i t t' ht' hsub =>
    subset_of_isPreconnected_of_subset_iUnion (J := J) (fun i => (hI i).2.1.2.2.2.1) hd
      isPreconnected_uIcc hsub right_mem_uIcc ht' left_mem_uIcc
  have F2 : ∀ i t, t ∈ ⋃ i, I i → t ∈ I' i → t ∈ I i := fun i t ht ht' => by
    obtain ⟨m, hm⟩ := mem_iUnion.1 ht
    by_cases hmi : m = i
    · exact hmi ▸ hm
    · exact absurd ht' (Set.disjoint_left.1 (hd hmi) ((hI m).2.2 hm))
  have F3 : ∀ i t u, t ∈ I i → u ∈ I i → uIcc t u ⊆ ⋃ i, I i := fun i t u ht hu =>
    ((hI i).1.2.2.1.uIcc_subset ht hu).trans (subset_iUnion I i)
  have F4 : ∀ i t u, t ∈ I' i → u ∈ I' i → uIcc t u ⊆ ⋃ i, I' i := fun i t u ht hu =>
    ((hI i).2.1.2.2.1.uIcc_subset ht hu).trans (subset_iUnion I' i)
  have hsub : (⋃ i, I i) ⊆ ⋃ i, I' i := iUnion_mono fun i => (hI i).2.2
  have key : ∀ g g' : {g : ℝ → Option S // IsLabelling (⋃ i, I i) g},
      (firstLab (⋃ i, I' i) fun t l => g.1 t = some l) =
        (firstLab (⋃ i, I' i) fun t l => g'.1 t = some l) →
      ∀ t l, g.1 t = some l → g'.1 t = some l := by
    intro g g' hgg' t l h
    have htU : t ∈ ⋃ i, I i := g.2.1 t (by rw [h]; simp)
    obtain ⟨i, hi⟩ := mem_iUnion.1 htU
    have hi' : t ∈ I' i := (hI i).2.2 hi
    have h1 : IsFirst (⋃ i, I' i) (fun t l => g.1 t = some l) t l := by
      refine ⟨t, ?_, h, fun u l' _ hu hl' => ?_⟩
      · rw [uIcc_self]
        exact singleton_subset_iff.2 (hsub htU)
      · have huU : u ∈ ⋃ i, I i := g.2.1 u (by rw [hl']; simp)
        have hu' : u ∈ I i := F2 i u huU (F1 i u t hi' hu)
        exact Option.some.inj (hl'.symm.trans ((g.2.2 u t (F3 i u t hu' hi)).trans h))
    obtain ⟨s, hs, hsl, -⟩ := firstLab_eq_some_iff.1
      ((congrFun hgg' t).symm.trans (firstLab_eq_some_iff.2 h1))
    have hsU : s ∈ ⋃ i, I i := g'.2.1 s (by rw [hsl]; simp)
    have hs' : s ∈ I i := F2 i s hsU (F1 i s t hi' hs)
    exact (g'.2.2 s t (F3 i s t hs' hi)).symm.trans hsl
  constructor
  · intro g g' hgg'
    have h := congrArg Subtype.val hgg'
    exact Subtype.ext (funext fun t => Option.ext fun l =>
      ⟨key g g' h t l, key g' g h.symm t l⟩)
  · intro y
    classical
    refine ⟨⟨fun t => if t ∈ ⋃ i, I i then y.1 t else none, fun t ht => ?_, fun t u htu => ?_⟩,
      Subtype.ext (funext fun t => Option.ext fun l =>
        firstLab_eq_some_iff.trans ⟨?_, fun h => ?_⟩)⟩
    · by_contra h
      exact ht (if_neg h)
    · exact ((if_pos (htu left_mem_uIcc)).trans (y.2.2 t u (htu.trans hsub))).trans
        (if_pos (htu right_mem_uIcc)).symm
    · rintro ⟨s, hs, hsl, -⟩
      by_cases hsU : s ∈ ⋃ i, I i
      · exact (y.2.2 s t hs).symm.trans ((if_pos hsU).symm.trans hsl)
      · exact absurd ((if_neg hsU).symm.trans hsl) (by simp)
    · obtain ⟨i, hi'⟩ := mem_iUnion.1 (y.2.1 t (by rw [h]; simp))
      obtain ⟨s, hs⟩ := (hI i).1.2.1
      have hst : uIcc s t ⊆ ⋃ i, I' i := F4 i s t ((hI i).2.2 hs) hi'
      have hsU : s ∈ ⋃ i, I i := mem_iUnion.2 ⟨i, hs⟩
      refine ⟨s, hst, (if_pos hsU).trans ((y.2.2 s t hst).trans h), fun u l' _ hu hl' => ?_⟩
      by_cases huU : u ∈ ⋃ i, I i
      · exact Option.some.inj (((if_pos huU).symm.trans hl').symm.trans ((y.2.2 u t hu).trans h))
      · exact absurd ((if_neg huU).symm.trans hl') (by simp)

/-- The product of two labelled intervals: if the members of the source of a morphism that
are sent to the index `j` are two intervals, the first to the left of the second, and the
member `j` of the target is an interval, then the label of the target is the label of the
first interval when this is not `none`, and the label of the second interval otherwise. -/
theorem Fam.labelFunctor_map_apply {X Y : Fam.{0} J} (f : X ⟶ Y) (j : Fin Y.card)
    {i₀ i₁ : Fin X.card} (hi₀ : f.down.1 i₀ = some j) (hi₁ : f.down.1 i₁ = some j)
    (hi : ∀ i, f.down.1 i = some j → i = i₀ ∨ i = i₁) (h₀ : (X.mem i₀).OrdConnected)
    (h₁ : (X.mem i₁).OrdConnected) (hY : (Y.mem j).OrdConnected) {p₀ p₁ : ℝ}
    (hp₀ : p₀ ∈ X.mem i₀) (hp₁ : p₁ ∈ X.mem i₁) (hp : p₀ < p₁)
    (x : ∀ i, f.down.1 i = some j → {g : ℝ → Option S // IsLabelling (X.mem i) g}) {t' : ℝ}
    (ht' : t' ∈ Y.mem j) :
    (((Fam.labelFunctor S J).map f).map j x).1 t' =
      ((x i₀ hi₀).1 p₀).orElse fun _ => (x i₁ hi₁).1 p₁ := by
  have hd : ∀ i i', f.down.1 i = some j → f.down.1 i' = some j → i ≠ i' →
      Disjoint (X.mem i) (X.mem i') := fun i i' => f.down.2.1 i i' j
  have hA : ∀ u l', famRel f.down.1 j x u l' →
      (u ∈ X.mem i₀ ∧ (x i₀ hi₀).1 u = some l') ∨ (u ∈ X.mem i₁ ∧ (x i₁ hi₁).1 u = some l') := by
    rintro u l' ⟨i, hi', h⟩
    have hu : u ∈ X.mem i := (x i hi').2.1 u (by rw [h]; simp)
    rcases hi i hi' with rfl | rfl
    · exact Or.inl ⟨hu, h⟩
    · exact Or.inr ⟨hu, h⟩
  have hB₀ : ∀ u ∈ X.mem i₀, (x i₀ hi₀).1 u = (x i₀ hi₀).1 p₀ := fun u hu =>
    (x i₀ hi₀).2.2 u p₀ (h₀.uIcc_subset hu hp₀)
  have hB₁ : ∀ u ∈ X.mem i₁, (x i₁ hi₁).1 u = (x i₁ hi₁).1 p₁ := fun u hu =>
    (x i₁ hi₁).2.2 u p₁ (h₁.uIcc_subset hu hp₁)
  have hp₀Y : uIcc p₀ t' ⊆ Y.mem j := hY.uIcc_subset (f.down.2.2 i₀ j hi₀ hp₀) ht'
  have hp₁Y : uIcc p₁ t' ⊆ Y.mem j := hY.uIcc_subset (f.down.2.2 i₁ j hi₁ hp₁) ht'
  rcases h0 : (x i₀ hi₀).1 p₀ with _ | l
  · rcases h1 : (x i₁ hi₁).1 p₁ with _ | l
    · refine Option.eq_none_iff_forall_ne_some.2 fun l hl => ?_
      obtain ⟨t, -, hR, -⟩ := firstLab_eq_some_iff.1 hl
      rcases hA t l hR with ⟨ht, h⟩ | ⟨ht, h⟩
      · exact absurd ((hB₀ t ht).symm.trans h) (by rw [h0]; simp)
      · exact absurd ((hB₁ t ht).symm.trans h) (by rw [h1]; simp)
    · refine firstLab_eq_some_iff.2 ⟨p₁, hp₁Y, ⟨i₁, hi₁, h1⟩, fun u l' _ _ hR => ?_⟩
      rcases hA u l' hR with ⟨hu, h⟩ | ⟨hu, h⟩
      · exact absurd ((hB₀ u hu).symm.trans h) (by rw [h0]; simp)
      · exact Option.some.inj (h.symm.trans ((hB₁ u hu).trans h1))
  · refine firstLab_eq_some_iff.2 ⟨p₀, hp₀Y, ⟨i₀, hi₀, h0⟩, fun u l' hup _ hR => ?_⟩
    rcases hA u l' hR with ⟨hu, h⟩ | ⟨hu, h⟩
    · exact Option.some.inj (h.symm.trans ((hB₀ u hu).trans h0))
    · have hp₀' : p₀ ∈ X.mem i₁ := h₁.out hu hp₁ ⟨hup, hp.le⟩
      have h2 : (x i₁ hi₁).1 p₀ = some l := (famRel_iff_of_mem hd hi₁ hp₀').1 ⟨i₀, hi₀, h0⟩
      exact Option.some.inj (h.symm.trans
        (((x i₁ hi₁).2.2 u p₀ (h₁.uIcc_subset hu hp₀')).trans h2))

/-! ### Constant labellings and the product of two labelled sets -/

/-- The labelling of the components of `U` that takes the value `a` at every point of `U`. -/
noncomputable def constLabelling (U : Set ℝ) (a : Option S) :
    {g : ℝ → Option S // IsLabelling U g} :=
  open Classical in
  ⟨fun t => if t ∈ U then a else none, fun t ht => by
    by_contra h
    exact ht (if_neg h), fun t u htu =>
    (if_pos (htu left_mem_uIcc)).trans (if_pos (htu right_mem_uIcc)).symm⟩

theorem constLabelling_apply {U : Set ℝ} (a : Option S) {t : ℝ} (ht : t ∈ U) :
    (constLabelling U a).1 t = a :=
  if_pos ht

/-- A labelling of the components of `U` is `none` outside `U`. -/
theorem IsLabelling.eq_none {U : Set ℝ} {g : ℝ → Option S} (hg : IsLabelling U g) {t : ℝ}
    (ht : t ∉ U) : g t = none :=
  by_contra fun h => ht (hg.1 t h)

namespace Fam

variable {U₀ U₁ V : Set ℝ}

/-- The family of two disc-like open subsets of `J`. -/
def pair (h₀ : IsDiscLike J U₀) (h₁ : IsDiscLike J U₁) : Fam.{0} J :=
  Fam.of ![⟨U₀, h₀⟩, ⟨U₁, h₁⟩]

/-- The morphism from the family of two disjoint disc-like open subsets of `V` to the family
with the one member `V`, over the map that sends both indices to the index of `V`: for an
algebra, its image is the multiplication of the value on `U₀` and the value on `U₁`. -/
def mulHom (h₀ : IsDiscLike J U₀) (h₁ : IsDiscLike J U₁) (hV : IsDiscLike J V)
    (hd : Disjoint U₀ U₁) (hs₀ : U₀ ⊆ V) (hs₁ : U₁ ⊆ V) : pair h₀ h₁ ⟶ Fam.single hV :=
  Fam.homMk (fun _ => some 0)
    ⟨fun i i' _ _ _ hne => by
      fin_cases i <;> fin_cases i'
      · exact absurd rfl hne
      · exact hd
      · exact hd.symm
      · exact absurd rfl hne, fun i _ _ => by
      fin_cases i
      · exact hs₀
      · exact hs₁⟩

variable (h₀ : IsDiscLike J U₀) (h₁ : IsDiscLike J U₁) (hV : IsDiscLike J V)
  (hd : Disjoint U₀ U₁) (hs₀ : U₀ ⊆ V) (hs₁ : U₁ ⊆ V)

/-- The product of the labels of two intervals `U₀` and `U₁` in an interval `V`, when `U₀` is
to the left of `U₁`: the label of `U₀` if it is not `none`, and the label of `U₁` otherwise. -/
theorem labelFunctor_map_mulHom_of_lt (hc₀ : U₀.OrdConnected) (hc₁ : U₁.OrdConnected)
    (hcV : V.OrdConnected) {p₀ p₁ : ℝ} (hp₀ : p₀ ∈ U₀) (hp₁ : p₁ ∈ U₁) (hp : p₀ < p₁)
    (x : ∀ i, (mulHom h₀ h₁ hV hd hs₀ hs₁).down.1 i = some 0 →
      {g : ℝ → Option S // IsLabelling ((pair h₀ h₁).mem i) g}) {t' : ℝ} (ht' : t' ∈ V) :
    (((Fam.labelFunctor S J).map (mulHom h₀ h₁ hV hd hs₀ hs₁)).map (0 : Fin 1) x).1 t' =
      ((x (0 : Fin 2) rfl).1 p₀).orElse fun _ => (x (1 : Fin 2) rfl).1 p₁ :=
  Fam.labelFunctor_map_apply (mulHom h₀ h₁ hV hd hs₀ hs₁) (0 : Fin 1) (i₀ := (0 : Fin 2))
    (i₁ := (1 : Fin 2)) rfl rfl (fun i _ => Fin.exists_fin_two.1 ⟨i, rfl⟩)
    hc₀ hc₁ hcV hp₀ hp₁ hp x ht'

/-- The product of the labels of two intervals `U₀` and `U₁` in an interval `V`, when `U₁` is
to the left of `U₀`: the label of `U₁` if it is not `none`, and the label of `U₀` otherwise. -/
theorem labelFunctor_map_mulHom_of_gt (hc₀ : U₀.OrdConnected) (hc₁ : U₁.OrdConnected)
    (hcV : V.OrdConnected) {p₀ p₁ : ℝ} (hp₀ : p₀ ∈ U₀) (hp₁ : p₁ ∈ U₁) (hp : p₁ < p₀)
    (x : ∀ i, (mulHom h₀ h₁ hV hd hs₀ hs₁).down.1 i = some 0 →
      {g : ℝ → Option S // IsLabelling ((pair h₀ h₁).mem i) g}) {t' : ℝ} (ht' : t' ∈ V) :
    (((Fam.labelFunctor S J).map (mulHom h₀ h₁ hV hd hs₀ hs₁)).map (0 : Fin 1) x).1 t' =
      ((x (1 : Fin 2) rfl).1 p₁).orElse fun _ => (x (0 : Fin 2) rfl).1 p₀ :=
  Fam.labelFunctor_map_apply (mulHom h₀ h₁ hV hd hs₀ hs₁) (0 : Fin 1) (i₀ := (1 : Fin 2))
    (i₁ := (0 : Fin 2)) rfl rfl
    (fun i _ => (Fin.exists_fin_two.1 ⟨i, rfl⟩).symm)
    hc₁ hc₀ hcV hp₁ hp₀ hp x ht'

/-- The non-empty bounded open intervals of the line are disc-like. -/
theorem isDiscLike_Ioo {a b : ℝ} (h : a < b) : IsDiscLike univ (Ioo a b) :=
  ⟨1, fun _ => Ioo a b, fun _ => isBasic_univ_iff.2 ⟨nonempty_Ioo.2 h, ordConnected_Ioo,
    isOpen_Ioo⟩, fun i j hij => absurd (Subsingleton.elim i j) hij, (iUnion_const _).symm⟩

/-- The inclusion of the intervals `(0, 1)` and `(2, 3)` in the interval `(0, 3)`, as a
morphism from the family of the two intervals to the family of the one, over the map that
sends both indices to the one index.  The first interval lies on the left of the second, and
an algebra on the line sends the edge of this morphism to its multiplication. -/
def twoInOne :
    pair (J := univ) (isDiscLike_Ioo (show (0 : ℝ) < 1 by norm_num))
        (isDiscLike_Ioo (show (2 : ℝ) < 3 by norm_num)) ⟶
      Fam.single (isDiscLike_Ioo (show (0 : ℝ) < 3 by norm_num)) :=
  mulHom _ _ _ (Set.disjoint_left.2 fun x hx hx' => by linarith [hx.2, hx'.1])
    (Ioo_subset_Ioo_right (by norm_num)) (Ioo_subset_Ioo_left (by norm_num))

/-- In the algebra of first labels, the product of a labelling of `(0, 1)` and a labelling of
`(2, 3)` is the label of the first when this is not `none`, and the label of the second
otherwise. -/
theorem labelFunctor_map_twoInOne (S : Type)
    (x : ∀ i, twoInOne.down.1 i = some 0 → {g : ℝ → Option S // IsLabelling
      ((pair (J := univ) (isDiscLike_Ioo (show (0 : ℝ) < 1 by norm_num))
        (isDiscLike_Ioo (show (2 : ℝ) < 3 by norm_num))).mem i) g}) {t' : ℝ}
    (ht' : t' ∈ Ioo (0 : ℝ) 3) :
    (((Fam.labelFunctor S univ).map twoInOne).map (0 : Fin 1) x).1 t' =
      ((x (0 : Fin 2) rfl).1 (1 / 2)).orElse fun _ => (x (1 : Fin 2) rfl).1 (5 / 2) :=
  labelFunctor_map_mulHom_of_lt _ _ _ _ _ _ ordConnected_Ioo ordConnected_Ioo
    ordConnected_Ioo (by norm_num) (by norm_num) (by norm_num) x ht'

/-- The product of labels along a morphism `f` of families of disc-like open subsets: the
label, at the point `t'` of the member of index `j` of the target, of the image under the
algebra of first labels of the labellings that are constant, with value `a i`, on the members
of the source. -/
noncomputable def labelProd (S : Type) {X Y : Fam.{0} J} (f : X ⟶ Y) (j : Fin Y.card)
    (a : Fin X.card → Option S) (t' : ℝ) : Option S :=
  (((Fam.labelFunctor S J).map f).map j fun i _ => constLabelling (X.mem i) (a i)).1 t'

/-- The algebra of first labels multiplies the labels `a` of `(0, 1)` and `b` of `(2, 3)` to
`a` when `a` is not `none`, and to `b` otherwise. -/
theorem labelProd_twoInOne (S : Type) (a b : Option S) {t' : ℝ} (ht' : t' ∈ Ioo (0 : ℝ) 3) :
    labelProd S twoInOne (0 : Fin 1) ![a, b] t' = a.orElse fun _ => b :=
  (labelFunctor_map_twoInOne S _ ht').trans (by
    change ((constLabelling (Ioo (0 : ℝ) 1) a).1 (1 / 2)).orElse
      (fun _ => (constLabelling (Ioo (2 : ℝ) 3) b).1 (5 / 2)) = _
    rw [constLabelling_apply a (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1),
      constLabelling_apply b (by norm_num : (5 / 2 : ℝ) ∈ Ioo (2 : ℝ) 3)])

/-- The intervals `[-1, a)` with `-1 < a ≤ 1` are disc-like in `[-1, 1]`. -/
theorem isDiscLike_Icc_Ico {a : ℝ} (h : -1 < a) (h' : a ≤ 1) :
    IsDiscLike (Icc (-1 : ℝ) 1) (Ico (-1) a) :=
  (isBasic_Icc_iff.2 (Or.inl ⟨a, h, h', rfl⟩)).isDiscLike

/-- The intervals `(a, b)` with `-1 ≤ a < b ≤ 1` are disc-like in `[-1, 1]`. -/
theorem isDiscLike_Icc_Ioo {a b : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    IsDiscLike (Icc (-1 : ℝ) 1) (Ioo a b) :=
  (isBasic_Icc_iff.2 (Or.inr (Or.inl ⟨a, b, ha, hab, hb, rfl⟩))).isDiscLike

/-- The intervals `(b, 1]` with `-1 ≤ b < 1` are disc-like in `[-1, 1]`. -/
theorem isDiscLike_Icc_Ioc {b : ℝ} (h : -1 ≤ b) (h' : b < 1) :
    IsDiscLike (Icc (-1 : ℝ) 1) (Ioc b 1) :=
  (isBasic_Icc_iff.2 (Or.inr (Or.inr ⟨b, h, h', rfl⟩))).isDiscLike

/-- The inclusion of `[-1, -1/2)` and `(0, 1/2)` in `[-1, 1)`, as a morphism of families of
disc-like open subsets of `[-1, 1]`.  An algebra on `[-1, 1]` sends its edge to the action of
the algebra on the module at the end `-1`: the element of the module is the first factor. -/
def actIco :
    pair (J := Icc (-1 : ℝ) 1)
        (isDiscLike_Icc_Ico (show (-1 : ℝ) < -1 / 2 by norm_num) (by norm_num))
        (isDiscLike_Icc_Ioo (show (-1 : ℝ) ≤ 0 by norm_num)
          (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)) ⟶
      Fam.single (isDiscLike_Icc_Ico (show (-1 : ℝ) < 1 by norm_num) le_rfl) :=
  mulHom _ _ _ (Set.disjoint_left.2 fun x hx hx' => by linarith [hx.2, hx'.1])
    (Ico_subset_Ico_right (by norm_num))
    (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)

/-- In the algebra of first labels on `[-1, 1]`, the action on the module at the end `-1`:
the product of a labelling of `[-1, -1/2)` and a labelling of `(0, 1/2)` is the label of the
first, the element of the module, when this is not `none`, and the label of the second
otherwise. -/
theorem labelFunctor_map_actIco (S : Type)
    (x : ∀ i, actIco.down.1 i = some 0 → {g : ℝ → Option S // IsLabelling
      ((pair (J := Icc (-1 : ℝ) 1)
        (isDiscLike_Icc_Ico (show (-1 : ℝ) < -1 / 2 by norm_num) (by norm_num))
        (isDiscLike_Icc_Ioo (show (-1 : ℝ) ≤ 0 by norm_num)
          (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num))).mem i) g}) {t' : ℝ}
    (ht' : t' ∈ Ico (-1 : ℝ) 1) :
    (((Fam.labelFunctor S (Icc (-1 : ℝ) 1)).map actIco).map (0 : Fin 1) x).1 t' =
      ((x (0 : Fin 2) rfl).1 (-1)).orElse fun _ => (x (1 : Fin 2) rfl).1 (1 / 4) :=
  labelFunctor_map_mulHom_of_lt _ _ _ _ _ _ ordConnected_Ico ordConnected_Ioo
    ordConnected_Ico (by norm_num) (by norm_num) (by norm_num) x ht'

/-- On the module at the end `-1`, the label `m` of `[-1, -1/2)` and the label `a` of
`(0, 1/2)` have the product `m` when `m` is not `none`, and `a` otherwise. -/
theorem labelProd_actIco (S : Type) (m a : Option S) {t' : ℝ} (ht' : t' ∈ Ico (-1 : ℝ) 1) :
    labelProd S actIco (0 : Fin 1) ![m, a] t' = m.orElse fun _ => a :=
  (labelFunctor_map_actIco S _ ht').trans (by
    change ((constLabelling (Ico (-1 : ℝ) (-1 / 2)) m).1 (-1)).orElse
      (fun _ => (constLabelling (Ioo (0 : ℝ) (1 / 2)) a).1 (1 / 4)) = _
    rw [constLabelling_apply m (by norm_num : (-1 : ℝ) ∈ Ico (-1 : ℝ) (-1 / 2)),
      constLabelling_apply a (by norm_num : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2))])

/-- The inclusion of `(-1/2, 0)` and `(1/2, 1]` in `(-1, 1]`, as a morphism of families of
disc-like open subsets of `[-1, 1]`.  An algebra on `[-1, 1]` sends its edge to the action of
the algebra on the module at the end `1`: the element of the algebra is the first factor. -/
def actIoc :
    pair (J := Icc (-1 : ℝ) 1)
        (isDiscLike_Icc_Ioo (show (-1 : ℝ) ≤ -1 / 2 by norm_num)
          (show (-1 / 2 : ℝ) < 0 by norm_num) (by norm_num))
        (isDiscLike_Icc_Ioc (show (-1 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)) ⟶
      Fam.single (isDiscLike_Icc_Ioc (le_refl (-1 : ℝ)) (by norm_num)) :=
  mulHom _ _ _ (Set.disjoint_left.2 fun x hx hx' => by linarith [hx.2, hx'.1])
    (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (Ioc_subset_Ioc_left (by norm_num))

/-- In the algebra of first labels on `[-1, 1]`, the action on the module at the end `1`: the
product of a labelling of `(-1/2, 0)` and a labelling of `(1/2, 1]` is the label of the first,
the element of the algebra, when this is not `none`, and the label of the second, the element
of the module, otherwise. -/
theorem labelFunctor_map_actIoc (S : Type)
    (x : ∀ i, actIoc.down.1 i = some 0 → {g : ℝ → Option S // IsLabelling
      ((pair (J := Icc (-1 : ℝ) 1)
        (isDiscLike_Icc_Ioo (show (-1 : ℝ) ≤ -1 / 2 by norm_num)
          (show (-1 / 2 : ℝ) < 0 by norm_num) (by norm_num))
        (isDiscLike_Icc_Ioc (show (-1 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num))).mem i) g})
    {t' : ℝ} (ht' : t' ∈ Ioc (-1 : ℝ) 1) :
    (((Fam.labelFunctor S (Icc (-1 : ℝ) 1)).map actIoc).map (0 : Fin 1) x).1 t' =
      ((x (0 : Fin 2) rfl).1 (-1 / 4)).orElse fun _ => (x (1 : Fin 2) rfl).1 1 :=
  labelFunctor_map_mulHom_of_lt _ _ _ _ _ _ ordConnected_Ioo ordConnected_Ioc
    ordConnected_Ioc (by norm_num) (by norm_num) (by norm_num) x ht'

/-- On the module at the end `1`, the label `a` of `(-1/2, 0)` and the label `m` of
`(1/2, 1]` have the product `a` when `a` is not `none`, and `m` otherwise. -/
theorem labelProd_actIoc (S : Type) (a m : Option S) {t' : ℝ} (ht' : t' ∈ Ioc (-1 : ℝ) 1) :
    labelProd S actIoc (0 : Fin 1) ![a, m] t' = a.orElse fun _ => m :=
  (labelFunctor_map_actIoc S _ ht').trans (by
    change ((constLabelling (Ioo (-1 / 2 : ℝ) 0) a).1 (-1 / 4)).orElse
      (fun _ => (constLabelling (Ioc (1 / 2 : ℝ) 1) m).1 1) = _
    rw [constLabelling_apply a (by norm_num : (-1 / 4 : ℝ) ∈ Ioo (-1 / 2 : ℝ) 0),
      constLabelling_apply m (by norm_num : (1 : ℝ) ∈ Ioc (1 / 2 : ℝ) 1)])

end Fam

end IntervalOp

end FactorizationHomology

namespace InfinityCat

/-- A morphism between two families of `n` types, for the cartesian product, that lies over
the identity of `⟨n⟩` is a family of maps between the members. -/
theorem TypeProd.exists_map_eq_of_index_eq_some {n : ℕ} {A B : Fin n → Type}
    (f : (⟨n, A⟩ : TypeProd) ⟶ ⟨n, B⟩) (hf : f.index = some) :
    ∃ c : ∀ j, A j → B j, ∀ (j : Fin n) (x : ∀ i, f.index i = some j → A i),
      f.map j x = c j (x j (congrFun hf j)) := by
  obtain ⟨α, φ⟩ := f
  obtain rfl : α = some := hf
  refine ⟨fun j a => φ j fun i hi => Option.some.inj hi ▸ a, fun j x =>
    congrArg (φ j) (funext fun i => funext fun hi => ?_)⟩
  obtain rfl := Option.some.inj hi
  rfl

/-- A morphism between two families of `n` types, for the cartesian product, that lies over
the identity of `⟨n⟩` and whose maps are bijections is an isomorphism. -/
theorem TypeProd.isIso_of_bijective {n : ℕ} {A B : Fin n → Type}
    (f : (⟨n, A⟩ : TypeProd) ⟶ ⟨n, B⟩) (hf : f.index = some)
    (hb : ∀ j, Function.Bijective (f.map j)) : IsIso f := by
  obtain ⟨α, φ⟩ := f
  obtain rfl : α = some := hf
  let e : ∀ j, (∀ i, some i = some j → A i) ≃ B j := fun j => Equiv.ofBijective (φ j) (hb j)
  refine ⟨⟨⟨some, fun j y => (e j).symm (y j rfl) j rfl⟩, ?_, ?_⟩⟩
  · refine TypeProd.hom_ext rfl fun j x => ?_
    exact congrFun (congrFun ((e j).symm_apply_apply fun i hi => x i hi) j) rfl
  · refine TypeProd.hom_ext rfl fun j y => ?_
    have h : (fun i (hi : some i = some j) => (e i).symm (y i hi) i rfl) =
        (e j).symm (y j rfl) := by
      funext i hi
      obtain rfl := Option.some.inj hi
      rfl
    exact (congrArg (φ j) h).trans ((e j).apply_symm_apply _)

end InfinityCat

namespace FactorizationHomology

namespace IntervalOp

variable {S : Type} {J : Set ℝ}

/-- The map of first labels sends the edge of an inclusion of disc-like open subsets to an
invertible edge when every component of the larger set contains exactly one component of the
smaller one: it is locally constant. -/
theorem isInvertibleEdge_map_inclEdge_firstLabel {k : ℕ} {I I' : Fin k → Set ℝ}
    (hI : ∀ i, IsBasic J (I i) ∧ IsBasic J (I' i) ∧ I i ⊆ I' i)
    (hd : Pairwise (Function.onFun Disjoint I')) (hU : IsDiscLike J (⋃ i, I i))
    (hU' : IsDiscLike J (⋃ i, I' i)) (h : (⋃ i, I i) ⊆ ⋃ i, I' i) :
    IsInvertibleEdge ((inclEdge.{0} hU hU' h).map (firstLabel S J)) := by
  refine (isInvertibleEdge_edgeMk_map_nerveMap_iff (Fam.labelFunctor S J) _).2
    (TypeProd.isIso_of_bijective _ rfl fun j => ?_)
  have hj : Function.Bijective fun x : ∀ i : Fin 1, some i = some j →
      {g : ℝ → Option S // IsLabelling (⋃ i, I i) g} => x j rfl :=
    ⟨fun x x' hxx' => by
      funext i hi
      obtain rfl := Option.some.inj hi
      exact hxx', fun a => ⟨fun _ _ => a, rfl⟩⟩
  have heq : ((Fam.labelFunctor S J).map (Fam.homMk (X := Fam.single hU) (Y := Fam.single hU')
      some (Fam.isAdmissible_some_single hU hU' h))).map j =
      (fun g : {g : ℝ → Option S // IsLabelling (⋃ i, I i) g} =>
        (⟨firstLab (⋃ i, I' i) fun t l => g.1 t = some l, isLabelling_firstLab _ _⟩ :
          {g : ℝ → Option S // IsLabelling (⋃ i, I' i) g})) ∘ fun x => x j rfl :=
    funext fun x => Subtype.ext (congrArg (firstLab (⋃ i, I' i)) (funext fun t => funext fun l =>
      propext ⟨fun ⟨i, hi, h⟩ => by
        obtain rfl := Option.some.inj hi
        exact h, fun h => ⟨j, rfl, h⟩⟩))
  exact heq ▸ (bijective_firstLab_of_subset hI hd).comp hj

end IntervalOp

end FactorizationHomology
