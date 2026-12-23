import Canon.Lemmas.ComplementaryLemmas.RepresentedTheory.MapsOfTheories
import Mathlib.Algebra.FiveLemma

/-!
# The group of a pair as a group of its double

The double of a pair `(X, Y)` consists of two copies of `X`, connected by the cylinder over `Y`. The
group `Eⁿ(X, Y)` is the group of the classes of the double that vanish on the second copy.

## Main definition

* `ComplementaryLemmas.MapsOfTheories.toDouble`: the classes of a pair as classes of its double.

## Main results

* `ComplementaryLemmas.MapsOfTheories.bijective_map`: the five lemma for maps of pairs.
* `ComplementaryLemmas.MapsOfTheories.toDouble_injective`, `ComplementaryLemmas.MapsOfTheories.exists_toDouble`:
  the classes of the double that come from the pair.
* `ComplementaryLemmas.MapsOfTheories.pull_doubleMap_toDouble`: naturality.
-/

universe u

open CategoryTheory Opposite TopPair GeneralizedCohomologyTheory unitInterval

namespace ComplementaryLemmas.MapsOfTheories

variable (E : CohomologyTheory.{u})

section

variable {P Q : TopPair.{u}}

/-- A map of pairs is bijective on classes if both maps of spaces are. -/
theorem bijective_map (q : P ⟶ Q) (h₁ : ∀ n, Function.Bijective (pull E n (Hom.fst q)))
    (h₂ : ∀ n, Function.Bijective (pull E n (Hom.snd q))) (n : ℤ) :
    Function.Bijective ((E.A n).map q.op).hom := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
  have hw (k : ℤ) (x : (E.A k).obj (op (incl.obj Q.fst))) :
      ((E.A k).map (incl.map P.map).op).hom (((E.A k).map (incl.map (Hom.fst q)).op).hom x) =
        ((E.A k).map (incl.map (Hom.snd q)).op).hom (((E.A k).map (incl.map Q.map).op).hom x) := by
    rw [map_map_comp, map_map_comp, ← Functor.map_comp, ← Functor.map_comp, Hom.w]
  refine AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    ((E.A m).map (incl.map Q.map).op).hom ((E.δ m).app (op Q)).hom
    ((E.A (m + 1)).map (j Q).op).hom ((E.A (m + 1)).map (incl.map Q.map).op).hom
    ((E.A m).map (incl.map P.map).op).hom ((E.δ m).app (op P)).hom
    ((E.A (m + 1)).map (j P).op).hom ((E.A (m + 1)).map (incl.map P.map).op).hom
    (pull E m (Hom.fst q)) (pull E m (Hom.snd q)) _ (pull E (m + 1) (Hom.fst q))
    (pull E (m + 1) (Hom.snd q)) ?_ ?_ ?_ ?_ (E.exact_mid m Q) (E.exact_right m Q)
    (E.exact_left (m + 1) Q) (E.exact_mid m P) (E.exact_right m P) (E.exact_left (m + 1) P)
    (h₁ m).2 (h₂ m) (h₁ (m + 1)) (h₂ (m + 1)).1
  · ext x
    exact hw m x
  · ext x
    exact congrArg (fun f => f.hom x) ((E.δ m).naturality q.op)
  · ext x
    refine (map_map_comp E (m + 1) (j P) q x).trans (.trans ?_
      (map_map_comp E (m + 1) (incl.map (Hom.fst q)) (j Q) x).symm)
    congr 4
    ext y
    · exact y.elim
    · rfl
  · ext x
    exact hw (m + 1) x

end

/-- A homotopy equivalence is bijective on classes. -/
theorem bijective_pull {X Y : TopCat.{u}} {f : X ⟶ Y} {g : Y ⟶ X} (h : g ≫ f = 𝟙 Y)
    (h' : (f ≫ g).hom.Homotopic (𝟙 X : X ⟶ X).hom) (n : ℤ) : Function.Bijective (pull E n f) :=
  Function.bijective_iff_has_inverse.2 ⟨pull E n g, fun x => (pull_pull E n g f x).trans
    ((congrArg (fun q => pull E n q x) h).trans (SphereClass.pull_id E n x)), fun x =>
      (pull_pull E n f g x).trans ((pull_eq_of_homotopic E n h' x).trans
        (SphereClass.pull_id E n x))⟩

variable (n : ℤ) (P : TopPair.{u})

/-- The map of pairs to which excision applies. -/
abbrev exc : lowerPair P ⟶ ofSubset (upper P) := excisionMap (double P) (upper P) (top P)

/-- The classes of a pair as classes on its double. -/
noncomputable def toDouble :
    (E.A n).obj (op P) →+ (incl.op ⋙ E.A n).obj (op (double P)) :=
  haveI := E.excision n (double P) (upper P) (top P) (closure_top_subset P)
  ((E.A n).map (toPair P).op ≫ inv ((E.A n).map (exc P).op) ≫
    (E.A n).map (j (ofSubset (upper P))).op).hom

/-- The class of the double and the upper part from which it comes. -/
theorem exists_toDouble_eq (v : (E.A n).obj (op P)) :
    ∃ z, ((E.A n).map (exc P).op).hom z = ((E.A n).map (toPair P).op).hom v ∧
      toDouble E n P v = ((E.A n).map (j (ofSubset (upper P))).op).hom z := by
  have := E.excision n (double P) (upper P) (top P) (closure_top_subset P)
  exact ⟨_, congrArg (fun q => q.hom (((E.A n).map (toPair P).op).hom v))
    (IsIso.inv_hom_id ((E.A n).map (exc P).op)), rfl⟩

/-- Excision is bijective. -/
theorem bijective_exc : Function.Bijective ((E.A n).map (exc P).op).hom := by
  have := E.excision n (double P) (upper P) (top P) (closure_top_subset P)
  exact ConcreteCategory.bijective_of_isIso ((E.A n).map (exc P).op)

/-- Nothing is lost. -/
theorem toDouble_injective : Function.Injective (toDouble E n P) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨z, hz, hz'⟩ := exists_toDouble_eq E n P v
  refine injective_toPair P E n ?_
  rw [← hz, injective_map_j P E n ((hz'.symm.trans hv).trans (map_zero _).symm), map_zero, map_zero]

/-- The lower part contracts to the first copy. -/
theorem homotopic_first : (Hom.fst (toPair P) ≫ first P).hom.Homotopic
    (𝟙 (lowerPair P).fst : _ ⟶ (lowerPair P).fst).hom := by
  refine ⟨⟨⟨fun q => ⟨⟨(q.2.1.1.1, min q.1 q.2.1.1.2), ?_⟩, fun h => q.2.2
    (le_antisymm le_one' (h.symm.le.trans (min_le_right _ _)))⟩, ?_⟩, fun q => ?_, fun q => ?_⟩⟩
  · obtain h | h | h := q.2.1.2
    · exact .inl (le_antisymm ((min_le_right _ _).trans h.le) nonneg')
    · exact absurd h q.2.2
    · exact .inr (.inr h)
  · fun_prop
  · exact Subtype.ext (Subtype.ext (Prod.ext rfl (min_eq_left nonneg')))
  · exact Subtype.ext (Subtype.ext (Prod.ext rfl (min_eq_right le_one')))

/-- Its subspace contracts to the copy halfway. -/
theorem homotopic_middle_id : (Hom.snd (toPair P) ≫ middle P).hom.Homotopic
    (𝟙 (lowerPair P).snd : _ ⟶ (lowerPair P).snd).hom := by
  refine ⟨⟨⟨fun q => ⟨⟨⟨(q.2.1.1.1.1, max half (min q.1 q.2.1.1.1.2)),
    .inr (.inr (mem_range P q.2))⟩, ne_of_lt (max_lt half_lt_one ((min_le_right _ _).trans_lt
      (lt_of_le_of_ne le_one' q.2.1.2)))⟩, show half ≤ max half (min q.1 q.2.1.1.1.2) from
        le_max_left _ _⟩, by fun_prop⟩, fun q => ?_, fun q => ?_⟩⟩
  · refine Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext (mem_range P q).choose_spec.symm ?_)))
    change max half (min 0 q.1.1.1.2) = half
    rw [min_eq_left nonneg', max_eq_left nonneg']
  · refine Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl ?_)))
    change max half (min 1 q.1.1.1.2) = q.1.1.1.2
    rw [min_eq_right le_one', max_eq_right q.2]

/-- The lower part contracts to the pair. -/
theorem bijective_toPair : Function.Bijective ((E.A n).map (toPair P).op).hom := by
  refine bijective_map E (toPair P) (bijective_pull E (g := first P) rfl (homotopic_first P))
    (bijective_pull E (g := middle P) ?_ (homotopic_middle_id P)) n
  ext y
  exact P.isEmbedding_map.injective (mem_range P (middle P y)).choose_spec

/-- The first copy of the space in the double. -/
def firstCopy : P.fst ⟶ double P := TopCat.ofHom ⟨fun x => ⟨(x, 0), .inl rfl⟩, by fun_prop⟩

/-- The second copy. -/
def secondCopy : P.fst ⟶ double P := second P ≫ (ofSubset (upper P)).map

/-- Classes of the pair vanish on the second copy. -/
theorem pull_secondCopy_toDouble (v : (E.A n).obj (op P)) :
    pull E n (secondCopy P) (toDouble E n P v) = 0 := by
  obtain ⟨z, -, hz⟩ := exists_toDouble_eq E n P v
  rw [hz]
  exact (pull_pull E n (second P) (ofSubset (upper P)).map _).symm.trans ((congrArg _
    ((E.exact_left n (ofSubset (upper P)) _).2 ⟨z, rfl⟩)).trans (map_zero _))

/-- All classes that vanish on the second copy come from the pair. -/
theorem exists_toDouble (w : (incl.op ⋙ E.A n).obj (op (double P)))
    (hw : pull E n (secondCopy P) w = 0) : ∃ v, toDouble E n P v = w := by
  have h : pull E n (ofSubset (upper P)).map w = 0 :=
    SphereClass.eq_zero_of_pull_eq_zero E n (p := (ofSubset (upper P)).map ≫ fold P)
      (s := second P) (t := second P) (homotopic_second P) rfl _ ((pull_pull E n _ _ w).trans hw)
  obtain ⟨z, rfl⟩ := (E.exact_left n (ofSubset (upper P)) w).1 h
  obtain ⟨v, hv⟩ := (bijective_toPair E n P).2 (((E.A n).map (exc P).op).hom z)
  obtain ⟨z', hz, hz'⟩ := exists_toDouble_eq E n P v
  exact ⟨v, hz'.trans (congrArg _ ((bijective_exc E n P).1 (hz.trans hv)))⟩

/-- On the first copy the class of a pair is its restriction to the space. -/
theorem pull_firstCopy_toDouble (v : (E.A n).obj (op P)) :
    pull E n (firstCopy P) (toDouble E n P v) = ((E.A n).map (j P).op).hom v := by
  obtain ⟨z, hz, hz'⟩ := exists_toDouble_eq E n P v
  have e : incl.map (firstCopy P) ≫ j (ofSubset (upper P)) =
      (incl.map (first P) ≫ j (lowerPair P)) ≫ exc P := by
    ext x
    · exact x.elim
    · rfl
  have e' : (incl.map (first P) ≫ j (lowerPair P)) ≫ toPair P = j P := by
    ext x
    · exact x.elim
    · rfl
  rw [hz']
  refine (map_map_comp E n (incl.map (firstCopy P)) (j (ofSubset (upper P))) z).trans ?_
  rw [e, ← map_map_comp, hz, map_map_comp, e']

variable {P} {Q : TopPair.{u}}

/-- The map of doubles that is induced by a map of pairs. -/
def doubleMap (q : P ⟶ Q) : double P ⟶ double Q :=
  TopCat.ofHom ⟨fun x => ⟨(Hom.fst q x.1.1, x.1.2), x.2.imp_right (Or.imp_right (by
    rintro ⟨y, hy⟩
    exact ⟨Hom.snd q y, (Hom.w_apply q y).trans (congrArg (Hom.fst q) hy)⟩))⟩, by fun_prop⟩

/-- Naturality. -/
theorem pull_doubleMap_toDouble (q : P ⟶ Q) (v : (E.A n).obj (op Q)) :
    pull E n (doubleMap q) (toDouble E n Q v) = toDouble E n P (((E.A n).map q.op).hom v) := by
  obtain ⟨z, hz, hz'⟩ := exists_toDouble_eq E n Q v
  obtain ⟨z₁, h₁, h₁'⟩ := exists_toDouble_eq E n P (((E.A n).map q.op).hom v)
  let u : ofSubset (upper P) ⟶ ofSubset (upper Q) := TopPair.ofHom (doubleMap q)
    (TopCat.ofHom ⟨fun x => ⟨doubleMap q x.1, x.2⟩, by fun_prop⟩)
  let l : lowerPair P ⟶ lowerPair Q := TopPair.ofHom
    (TopCat.ofHom ⟨fun x => ⟨doubleMap q x.1, x.2⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun x => ⟨⟨doubleMap q x.1.1, x.1.2⟩, x.2⟩, by fun_prop⟩)
  have hu : ((E.A n).map u.op).hom z = z₁ := by
    refine (bijective_exc E n P).1 ?_
    have e : exc P ≫ u = l ≫ exc Q := by
      ext x
      · rfl
      · rfl
    have e' : l ≫ toPair Q = toPair P ≫ q := by
      ext x
      · refine Q.isEmbedding_map.injective ((mem_range Q (Hom.snd l x)).choose_spec.trans ?_)
        exact (congrArg (Hom.fst q) (mem_range P x).choose_spec).symm.trans
          (Hom.w_apply q _).symm
      · rfl
    rw [map_map_comp, e, ← map_map_comp, hz, map_map_comp, e', ← map_map_comp, h₁]
  rw [hz', h₁', ← hu]
  have e : incl.map (doubleMap q) ≫ j (ofSubset (upper Q)) = j (ofSubset (upper P)) ≫ u := by
    ext x
    · exact x.elim
    · rfl
  refine (map_map_comp E n (incl.map (doubleMap q)) (j (ofSubset (upper Q))) z).trans ?_
  exact (congrArg (fun r => ((E.A n).map r.op).hom z) e).trans
    (map_map_comp E n (j (ofSubset (upper P))) u z).symm

end ComplementaryLemmas.MapsOfTheories
