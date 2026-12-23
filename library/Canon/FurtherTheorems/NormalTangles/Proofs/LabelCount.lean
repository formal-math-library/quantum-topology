import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.Tangle.Higher.PointCount
import Canon.TangleGeneral.Labels.Proofs.Point

/-!
# Counting labelled points

The points of a family of bordisms of dimension zero whose labels lie in an open and closed set
do not appear or disappear along the family. Their numbers in the boxes between the intervals
add up when a box is cut, and so they give a map from the tangles of dimension zero with labels
to the delooping of the natural numbers.

## Main definitions

* `FurtherTheorems.NormalTangles.part`: an open and closed part of a family of bordisms.
* `FurtherTheorems.NormalTangles.countMap`: the number of points with labels in a given set.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle HigherCat TangleGeneral.Labels

attribute [local instance] RealGrassmannian.topology

universe u

noncomputable section

namespace FurtherTheorems.NormalTangles

section Part

variable {r n d l : ℕ} {k : Fin d → ℕ} (σ : PBordSimplex r n d k l)

/-- Near each of its points an open part of a family is the whole family. -/
theorem exists_isOpen_inter_eq {N : Set σ.M} (hN : IsOpen N) {x : σ.M} (hx : x ∈ N) :
    ∃ W : Set (Ambient r d l), IsOpen W ∧ x.1.toAmbient ∈ W ∧
      Total.toAmbient '' σ.M ∩ W = Total.toAmbient '' (Subtype.val '' N) ∩ W := by
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hN
  obtain ⟨W, hW, rfl⟩ := Total.isInducing_toAmbient.isOpen_iff.1 hO
  refine ⟨W, hW, hx, Set.ext fun e => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨y, hy, rfl⟩, hyW⟩
    exact ⟨⟨y, ⟨⟨y, hy⟩, hyW, rfl⟩, rfl⟩, hyW⟩
  · rintro ⟨⟨_, ⟨y, -, rfl⟩, rfl⟩, hyW⟩
    exact ⟨⟨y, y.2, rfl⟩, hyW⟩

/-- An open and closed part of a family of bordisms is a family of bordisms. -/
def part {N : Set σ.M} (hN : IsClopen N) : PBordSimplex r n d k l where
  I := σ.I
  M := Subtype.val '' N
  subset_box := by
    rintro _ ⟨x, -, rfl⟩
    exact σ.subset_box x x.2
  isBounded := σ.isBounded.subset (Set.image_mono (Subtype.coe_image_subset _ _))
  isClosed x hx hbox := by
    obtain ⟨C, hC, rfl⟩ := isClosed_induced_iff.1 hN.1
    have h1 : x ∈ σ.M := σ.isClosed x (closure_mono (Subtype.coe_image_subset _ _) hx) hbox
    refine ⟨⟨x, h1⟩, closure_minimal ?_ hC hx, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  proper K hK hKc := by
    obtain ⟨C, hC, rfl⟩ := isClosed_induced_iff.1 hN.1
    rw [Subtype.image_preimage_coe, Set.inter_right_comm]
    exact (σ.proper K hK hKc).inter_right hC
  submersion := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨W, hW, hxW, he⟩ := exists_isOpen_inter_eq σ hN.2 hx
    exact (σ.submersion x x.2).congr_inter hW hxW he
  cut_submersive := by
    rintro i j _ ⟨x, hx, rfl⟩ h1 h2
    obtain ⟨W, hW, hxW, he⟩ := exists_isOpen_inter_eq σ hN.2 hx
    exact (σ.cut_submersive i j x x.2 h1 h2).congr_inter hW hxW he

/-- In dimension zero the number of points of an open and closed part does not depend on the
parameter. -/
theorem ncard_eq_of_isClopen (σ : PBordSimplex r 0 d k l) {N : Set σ.M} (hN : IsClopen N)
    (s s' : ExtSimplex l) :
    {x : σ.M | x ∈ N ∧ x.1.2.2 = s}.ncard = {x : σ.M | x ∈ N ∧ x.1.2.2 = s'}.ncard := by
  have key : ∀ s, {x : σ.M | x ∈ N ∧ x.1.2.2 = s}.ncard =
      {x | x ∈ (part σ hN).M ∧ x.2.2 = s}.ncard := fun s => by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext x
    constructor
    · rintro ⟨y, ⟨hy, hs⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, hs⟩
    · rintro ⟨⟨y, hy, rfl⟩, hs⟩
      exact ⟨y, ⟨hy, hs⟩, rfl⟩
  rw [key, key, (part σ hN).ncard_setOf_mem_eq s s']

end Part

section Count

variable {r e l l' : ℕ} {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + 0))))}
  {k k' : Fin (e + 0) → ℕ}

/-- The label of a point of a family. -/
def labelAt (σ : LabelledSimplex a k l) : C(σ.M, P) :=
  σ.label.comp ⟨fun x => ⟨(WithLp.toLp 2 (Sum.elim x.1.1 x.1.2.1), x.1.2.2), x.2⟩,
    (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop)).prodMk
        (by fun_prop)).subtype_mk _⟩

/-- The points with labels in `U` in the box that the intervals `p` and `q` span. -/
def boxPoints (σ : LabelledSimplex a k l) (U : Set P) (p q : ∀ i, Fin (k i + 1)) : Set σ.M :=
  {x | labelAt σ x ∈ U ∧ ∀ i, (σ.I i).a (p i) x.1.2.2 < x.1.2.1 i ∧
    x.1.2.1 i < (σ.I i).b (q i) x.1.2.2}

/-- A point lies beyond an interval or before it. -/
theorem lt_a_or_b_lt (σ : LabelledSimplex a k l) (x : σ.M) (i : Fin (e + 0)) (j : Fin (k i + 1)) :
    x.1.2.1 i < (σ.I i).a j x.1.2.2 ∨ (σ.I i).b j x.1.2.2 < x.1.2.1 i := by
  have h := σ.not_mem_interval i (by have := i.2; omega) j x.2
  by_contra hc
  push Not at hc
  exact h hc

/-- The points in a box form an open and closed part of the family. -/
theorem isClopen_boxPoints (σ : LabelledSimplex a k l) {U : Set P} (hU : IsClopen U)
    (p q : ∀ i, Fin (k i + 1)) : IsClopen (boxPoints σ U p q) := by
  have hx : ∀ i, Continuous fun x : σ.M => x.1.2.1 i := fun i => by fun_prop
  have hs : Continuous fun x : σ.M => x.1.2.2 := by fun_prop
  have ha : ∀ i j, Continuous fun x : σ.M => (σ.I i).a j x.1.2.2 := fun i j =>
    ((σ.I i).continuous_a j).comp hs
  have hb : ∀ i j, Continuous fun x : σ.M => (σ.I i).b j x.1.2.2 := fun i j =>
    ((σ.I i).continuous_b j).comp hs
  have h1 : ∀ i j, IsClopen {x : σ.M | (σ.I i).a j x.1.2.2 < x.1.2.1 i} := fun i j => by
    refine ⟨?_, isOpen_lt (ha i j) (hx i)⟩
    convert isClosed_le (hb i j) (hx i) using 2
    ext x
    have := (σ.I i).lt j x.1.2.2
    rcases lt_a_or_b_lt σ x i j with h | h <;> constructor <;> intro h' <;> linarith
  have h2 : ∀ i j, IsClopen {x : σ.M | x.1.2.1 i < (σ.I i).b j x.1.2.2} := fun i j => by
    refine ⟨?_, isOpen_lt (hx i) (hb i j)⟩
    convert isClosed_le (hx i) (ha i j) using 2
    ext x
    have := (σ.I i).lt j x.1.2.2
    rcases lt_a_or_b_lt σ x i j with h | h <;> constructor <;> intro h' <;> linarith
  have h3 : boxPoints σ U p q = labelAt σ ⁻¹' U ∩ ⋂ i, ({x | (σ.I i).a (p i) x.1.2.2 < x.1.2.1 i} ∩
      {x | x.1.2.1 i < (σ.I i).b (q i) x.1.2.2}) := by
    ext x
    simp [boxPoints]
  rw [h3]
  exact (hU.preimage (labelAt σ).continuous).inter
    (isClopen_iInter_of_finite fun i => (h1 i _).inter (h2 i _))

/-- The number of points with labels in `U` in the box that two intervals span. -/
def count (σ : LabelledSimplex a k l) (U : Set P) (p q : ∀ i, Fin (k i + 1)) : ℕ :=
  {x | x ∈ boxPoints σ U p q ∧ x.1.2.2 = ExtSimplex.vertex 0}.ncard

/-- The points may be counted over any parameter. -/
theorem count_eq_ncard (σ : LabelledSimplex a k l) {U : Set P} (hU : IsClopen U)
    (p q : ∀ i, Fin (k i + 1)) (s : ExtSimplex l) :
    count σ U p q = {x | x ∈ boxPoints σ U p q ∧ x.1.2.2 = s}.ncard :=
  ncard_eq_of_isClopen σ.toPBordSimplex (isClopen_boxPoints σ hU p q) _ s

/-- A box of no size has no points. -/
theorem count_eq_zero (σ : LabelledSimplex a k l) (U : Set P) {p q : ∀ i, Fin (k i + 1)}
    {i : Fin (e + 0)} (h : q i ≤ p i) : count σ U p q = 0 := by
  refine (congrArg Set.ncard (Set.eq_empty_iff_forall_notMem.2 ?_)).trans (Set.ncard_empty _)
  rintro x ⟨⟨-, hx⟩, -⟩
  have h1 := (σ.I i).b_mono _ _ h x.1.2.2
  rcases lt_a_or_b_lt σ x i (p i) with h2 | h2 <;> linarith [(hx i).1, (hx i).2]

/-- The numbers of points add up when a box is cut. -/
theorem count_eq_add (σ : LabelledSimplex a k l) (U : Set P) {p q : ∀ i, Fin (k i + 1)}
    {i : Fin (e + 0)} {y : Fin (k i + 1)} (hp : p i ≤ y) (hq : y ≤ q i) :
    count σ U p q = count σ U p (Function.update q i y) + count σ U (Function.update p i y) q := by
  have hfin : ∀ p q, {x | x ∈ boxPoints σ U p q ∧ x.1.2.2 = ExtSimplex.vertex 0}.Finite :=
    fun p q => Set.Finite.of_finite_image
      ((σ.finite_setOf_mem (ExtSimplex.vertex 0)).subset (by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x.2, hx.2⟩)) Subtype.val_injective.injOn
  rw [count, count, count, ← Set.ncard_union_eq ?_ (hfin _ _) (hfin _ _)]
  · congr 1
    ext x
    constructor
    · rintro ⟨⟨hU, hx⟩, hs⟩
      rcases lt_a_or_b_lt σ x i y with h | h
      · refine Or.inl ⟨⟨hU, fun j => ⟨(hx j).1, ?_⟩⟩, hs⟩
        rcases eq_or_ne j i with rfl | hj
        · rw [Function.update_self]
          exact h.trans ((σ.I j).lt _ _)
        · rw [Function.update_of_ne hj]
          exact (hx j).2
      · refine Or.inr ⟨⟨hU, fun j => ⟨?_, (hx j).2⟩⟩, hs⟩
        rcases eq_or_ne j i with rfl | hj
        · rw [Function.update_self]
          exact ((σ.I j).lt _ _).trans h
        · rw [Function.update_of_ne hj]
          exact (hx j).1
    · rintro (⟨⟨hU, hx⟩, hs⟩ | ⟨⟨hU, hx⟩, hs⟩)
      · refine ⟨⟨hU, fun j => ⟨(hx j).1, (hx j).2.trans_le ?_⟩⟩, hs⟩
        rcases eq_or_ne j i with rfl | hj
        · rw [Function.update_self]
          exact (σ.I j).b_mono _ _ hq _
        · rw [Function.update_of_ne hj]
      · refine ⟨⟨hU, fun j => ⟨lt_of_le_of_lt ?_ (hx j).1, (hx j).2⟩⟩, hs⟩
        rcases eq_or_ne j i with rfl | hj
        · rw [Function.update_self]
          exact (σ.I j).a_mono _ _ hp _
        · rw [Function.update_of_ne hj]
  · refine Set.disjoint_left.2 fun x hx hx' => ?_
    have h1 := (hx.1.2 i).2
    have h2 := (hx'.1.2 i).1
    rw [Function.update_self] at h1 h2
    rcases lt_a_or_b_lt σ x i y with h | h <;> linarith

/-- Points are counted in the same way after a change of the parameter. -/
theorem count_spatial (σ : LabelledSimplex a k l) {U : Set P} (hU : IsClopen U)
    (f : Fin (l' + 1) → Fin (l + 1)) (p q : ∀ i, Fin (k i + 1)) :
    count (σ.spatial f) U p q = count σ U p q := by
  rw [count_eq_ncard σ hU p q (ExtSimplex.map f (ExtSimplex.vertex 0)), count]
  refine Set.ncard_congr (fun x _ => ⟨Total.map f x.1, x.2⟩) ?_ ?_ ?_
  · rintro x ⟨hx, hs⟩
    exact ⟨hx, congrArg (ExtSimplex.map f) hs⟩
  · rintro x y ⟨-, hx⟩ ⟨-, hy⟩ h
    have h' := congrArg Subtype.val h
    exact Subtype.ext (Prod.ext (congrArg Prod.fst h' :) (Prod.ext
      (congrArg (fun z : Total _ _ _ => z.2.1) h' :) (hx.trans hy.symm)))
  · rintro ⟨⟨x, y, s⟩, hx⟩ ⟨h, rfl⟩
    exact ⟨⟨(x, y, ExtSimplex.vertex 0), hx⟩, ⟨h, rfl⟩, rfl⟩

/-- Points are counted in the same way after a choice of intervals. -/
theorem count_reindex (σ : LabelledSimplex a k l) (U : Set P)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (p q : ∀ i, Fin (k' i + 1)) :
    count (σ.reindex g) U p q = count σ U (fun i => g i (p i)) fun i => g i (q i) := by
  refine Set.ncard_congr (fun x _ => ⟨x.1, x.2.1⟩) (fun x hx => hx) ?_ ?_
  · rintro x y - - h
    exact Subtype.ext (congrArg Subtype.val h :)
  · rintro x hx
    exact ⟨⟨x.1, x.2, fun i => ⟨((σ.I i).a_mono _ _ ((g i).monotone (Fin.zero_le _)) _).trans_lt
      (hx.1.2 i).1, (hx.1.2 i).2.trans_le
        ((σ.I i).b_mono _ _ ((g i).monotone (Fin.le_last _)) _)⟩⟩, hx, rfl⟩

/-- The numbers of points with labels in a set, each point counted with a fixed weight, label the
cells of a grid. -/
theorem isBoxFunction_count {K : Fin (e + 0) → SimplexCategory}
    (σ : LabelledSimplex a (fun i => (K i).len) l) (U : Set P) {A : Type u} [AddCommMonoid A]
    (m : A) : IsBoxFunction A (m := K) fun p q => count σ U p q • m :=
  ⟨fun _ _ ⟨_, h⟩ => (congrArg (· • m) (count_eq_zero σ U h)).trans (zero_nsmul m),
    fun _ _ _ _ hp hq => (congrArg (· • m) (count_eq_add σ U hp hq)).trans (add_nsmul m _ _)⟩

variable (a) in
/-- The number of points with labels in an open and closed set, each of them counted with the same
weight, is a map from the tangles of dimension zero to the delooping of the monoid of weights. -/
def countMap {U : Set P} (hU : IsClopen U) {A : Type u} [AddCommMonoid A] (m : A) :
    Labelled a ⋙ SSet.uliftFunctor.{u, 0} ⟶ bar (e + 0) A where
  app K :=
    { app := fun L => TypeCat.ofHom fun σ => ⟨_, isBoxFunction_count (K := K.unop) σ.down U m⟩
      naturality := fun L L' f => by
        ext σ
        exact Subtype.ext (funext fun p => funext fun q =>
          congrArg (· • m) (count_spatial σ.down hU f.unop.toOrderHom p q)) }
  naturality K K' g := by
    ext L σ
    exact Subtype.ext (funext fun p => funext fun q =>
      congrArg (· • m) (count_reindex σ.down U (fun i => (g.unop i).toOrderHom) p q))

end Count

end FurtherTheorems.NormalTangles
