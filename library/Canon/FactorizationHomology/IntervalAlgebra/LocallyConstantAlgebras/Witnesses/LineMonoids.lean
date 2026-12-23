/-
Locally constant algebras on the line in sets are monoids.
-/
import Canon.FactorizationHomology.IntervalAlgebra.ModulePairs.Witnesses.Triples
import Canon.Lemmas.FactorizationHomology.AssocRL.Reparam
import Canon.Lemmas.FurtherNotions.LineAlgebras.Models.AssociativeAlgebras
import Canon.Models.FurtherTheory.SetCentres.Total

/-!
# Locally constant algebras on the line in sets are monoids

Let `F` be a locally constant algebra on the line with values in sets with the cartesian product.
Its value at every interval is its value `A` at the line, and its value at several disjoint
intervals is a power of `A`.  Two intervals side by side give a multiplication of `A`, which does
not depend on the intervals: they can be enlarged to the half-lines on the two sides of a point, and
this point can be moved.  Three intervals give associativity and the empty set gives the unit.

## Main definitions and results

* `ComparisonTheorems.IntervalAlgebra.LineMonoids.IsOrdered`: the members of a family are intervals in
  their order along the line.
* `ComparisonTheorems.IntervalAlgebra.LineMonoids.monoid`: the monoid.
* `ComparisonTheorems.IntervalAlgebra.LineMonoids.existsUnique_monoid`: there is only one such monoid.
* `ComparisonTheorems.IntervalAlgebra.LineMonoids.exists_monoidAlgebra`: every monoid arises.
-/

open CategoryTheory SSet Simplicial Opposite Set InfinityCat
open FactorizationHomology FactorizationHomology.IntervalOp FurtherTheory.SetCentres

namespace ComparisonTheorems.IntervalAlgebra.LineMonoids

/-- The line is a basic interval of itself. -/
theorem isBasic_univ : IsBasic univ (univ : Set ℝ) :=
  isBasic_univ_iff.2 ⟨univ_nonempty, ordConnected_univ, isOpen_univ⟩

/-- The half-line below `c` is a basic interval of the line. -/
theorem isBasic_Iio (c : ℝ) : IsBasic univ (Iio c) :=
  isBasic_univ_iff.2 ⟨nonempty_Iio, ordConnected_Iio, isOpen_Iio⟩

/-- The half-line above `c` is a basic interval of the line. -/
theorem isBasic_Ioi (c : ℝ) : IsBasic univ (Ioi c) :=
  isBasic_univ_iff.2 ⟨nonempty_Ioi, ordConnected_Ioi, isOpen_Ioi⟩

/-- The line, as a disc in itself. -/
abbrev line : Fam.{0} (univ : Set ℝ) :=
  Fam.single isBasic_univ.isDiscLike

/-- The members of a family are intervals, in their order along the line. -/
structure IsOrdered (X : Fam.{0} (univ : Set ℝ)) : Prop where
  /-- They are intervals. -/
  isBasic (i) : IsBasic univ (X.mem i)
  /-- They are in their order. -/
  lt (i j) : i < j → ∀ x ∈ X.mem i, ∀ y ∈ X.mem j, x < y

variable {X Y : Fam.{0} (univ : Set ℝ)}

/-- Two members of an ordered family are disjoint. -/
theorem IsOrdered.disjoint (hX : IsOrdered X) {i j : Fin X.card} (h : i ≠ j) :
    Disjoint (X.mem i) (X.mem j) :=
  disjoint_left.2 fun _ hx hy =>
    (h.lt_or_gt.elim (fun h => hX.lt _ _ h _ hx _ hy) fun h => hX.lt _ _ h _ hy _ hx).false

/-- There is a point between an interval and those before it. -/
theorem IsOrdered.exists_between (hX : IsOrdered X) {i₀ k : Fin X.card} (h : i₀ < k) :
    ∃ c, (∀ i < k, X.mem i ⊆ Iio c) ∧ X.mem k ⊆ Ioi c := by
  have ho i : IsOpen (X.mem i) := (isBasic_univ_iff.1 (hX.isBasic i)).2.2
  obtain ⟨a, ha⟩ := (hX.isBasic i₀).2.1
  have hk : BddBelow (X.mem k) := ⟨a, fun _ hy => (hX.lt _ _ h _ ha _ hy).le⟩
  refine ⟨sInf (X.mem k), fun i hi x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨x', hx', hm⟩ := ((ho i).eventually_mem hx).exists_gt
    exact hx'.trans_le (le_csInf (hX.isBasic k).2.1 fun y hy => (hX.lt _ _ hi _ hm _ hy).le)
  · obtain ⟨y', hy', hm⟩ := ((ho k).eventually_mem hy).exists_lt
    exact (csInf_le hk hm).trans_lt hy'

open Classical in
/-- The morphism to the line that keeps the intervals with indices in `s`. -/
noncomputable def keep (hX : IsOrdered X) (s : Set (Fin X.card)) : X ⟶ line :=
  Fam.homMk (Y := line) (fun i => if i ∈ s then some (0 : Fin 1) else none)
    ⟨fun _ _ _ _ _ hne => hX.disjoint hne, fun _ _ _ => subset_univ _⟩

/-- The morphism `keep hX s` keeps exactly the intervals with indices in `s`. -/
theorem keep_eq_some_iff (hX : IsOrdered X) {s : Set (Fin X.card)} {i : Fin X.card} :
    (keep hX s).down.1 i = some (0 : Fin 1) ↔ i ∈ s := by
  classical
  exact Option.ite_none_right_eq_some.trans (and_iff_left rfl)

/-- A morphism to the line that keeps exactly the intervals with indices in `s` is `keep hX s`. -/
theorem eq_keep (hX : IsOrdered X) {s : Set (Fin X.card)} {f : X ⟶ line}
    (h : ∀ i, f.down.1 i = some (0 : Fin 1) ↔ i ∈ s) : f = keep hX s :=
  Fam.hom_ext (funext fun i => Option.ext fun (j : Fin 1) => by
    obtain rfl := Subsingleton.elim j 0
    exact (h i).trans (keep_eq_some_iff hX).symm)

/-- A functor to sets is an algebra on the line when its value at several intervals is the product
of its values at the line, one for every interval. -/
def IsLineAlgebra (L : Fam.{0} (univ : Set ℝ) ⥤ Type) : Prop :=
  ∀ (X : Fam.{0} univ) (hX : IsOrdered X),
    Function.Bijective fun (x : L.obj X) i => L.map (keep hX {i}) x

variable {L : Fam.{0} (univ : Set ℝ) ⥤ Type} (hL : IsLineAlgebra L)

/-- A morphism `r` followed by the one that keeps `s` acts as the one that keeps the intervals that
`r` sends into `s`. -/
theorem map_keep_map (hX : IsOrdered X) (hY : IsOrdered Y) (r : X ⟶ Y) {s : Set (Fin Y.card)}
    {t : Set (Fin X.card)} (h : ∀ i, (∃ j, r.down.1 i = some j ∧ j ∈ s) ↔ i ∈ t) (x : L.obj X) :
    L.map (keep hY s) (L.map r x) = L.map (keep hX t) x := by
  have hr : r ≫ keep hY s = keep hX t := eq_keep hX fun i =>
    (Option.bind_eq_some_iff.trans (exists_congr fun j =>
      and_congr_right fun _ => keep_eq_some_iff hY)).trans (h i)
  exact (Functor.map_comp_apply L _ _ x).symm.trans (congrArg (fun f => L.map f x) hr)

/-! ### The multiplication -/

/-- The half-lines `(-∞, c)` and `(d, ∞)`. -/
abbrev halves (c d : ℝ) : Fam.{0} (univ : Set ℝ) :=
  Fam.of ![⟨Iio c, (isBasic_Iio c).isDiscLike⟩, ⟨Ioi d, (isBasic_Ioi d).isDiscLike⟩]

/-- The half-lines `(-∞, c)` and `(d, ∞)` are in order when `c ≤ d`. -/
theorem isOrdered_halves {c d : ℝ} (h : c ≤ d) : IsOrdered (halves c d) where
  isBasic := Fin.forall_fin_two.2 ⟨isBasic_Iio c, isBasic_Ioi d⟩
  lt i j hij := by
    obtain ⟨rfl, rfl⟩ := (by decide : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1) i j hij
    exact fun x hx y hy => (lt_of_lt_of_le hx h).trans hy

/-- The inclusion of two half-lines in two others. -/
def grow {c d c' d' : ℝ} (h : c ≤ d) (hc : c ≤ c') (hd : d' ≤ d) : halves c d ⟶ halves c' d' :=
  Fam.homMk (X := halves c d) (Y := halves c' d') some
    ⟨fun _ _ _ _ _ hne => (isOrdered_halves h).disjoint hne, fun i _ hij => by
      obtain rfl := Option.some.inj hij
      revert i
      exact Fin.forall_fin_two.2 ⟨fun _ => Iio_subset_Iio hc, fun _ => Ioi_subset_Ioi hd⟩⟩

/-- Keeping some of two half-lines gives the same value before and after they are enlarged. -/
theorem map_keep_grow {c d c' d' : ℝ} (h : c ≤ d) (h' : c' ≤ d') (hc : c ≤ c') (hd : d' ≤ d)
    (s : Set (Fin 2)) (x : L.obj (halves c d)) :
    L.map (keep (isOrdered_halves h') s) (L.map (grow h hc hd) x) =
      L.map (keep (isOrdered_halves h) s) x :=
  map_keep_map (isOrdered_halves h) (isOrdered_halves h') (grow h hc hd)
    (fun i => ⟨fun ⟨_, (hj : some i = some _), hs⟩ => Option.some.inj hj ▸ hs,
      fun hi => ⟨i, rfl, hi⟩⟩) x

/-- The product of two elements: they are put on the two sides of `0`. -/
noncomputable def mul (a b : L.obj line) : L.obj line :=
  L.map (keep (isOrdered_halves le_rfl) univ)
    ((Equiv.ofBijective _ (hL (halves 0 0) (isOrdered_halves le_rfl))).symm ![a, b])

/-- The elements can be put in any two half-lines. -/
theorem map_keep_halves {c d : ℝ} (h : c ≤ d) (x : L.obj (halves c d)) :
    L.map (keep (isOrdered_halves h) univ) x =
      mul hL (L.map (keep (isOrdered_halves h) {(0 : Fin 2)}) x)
        (L.map (keep (isOrdered_halves h) {(1 : Fin 2)}) x) := by
  have h₀ : min c 0 ≤ max d 0 := min_le_iff.2 (.inr (le_max_right _ _))
  obtain ⟨y, hy⟩ := (hL _ (isOrdered_halves h₀)).2 fun i => L.map (keep (isOrdered_halves h) {i}) x
  obtain rfl : L.map (grow h₀ (min_le_left _ _) (le_max_left _ _)) y = x :=
    (hL _ (isOrdered_halves h)).1 ((funext fun i => map_keep_grow h₀ h _ _ {i} y).trans hy)
  have e := fun s => (map_keep_grow (L := L) h₀ h (min_le_left _ _) (le_max_left _ _) s y).trans
    (map_keep_grow h₀ (le_refl (0 : ℝ)) (min_le_right _ _) (le_max_right _ _) s y).symm
  refine (e univ).trans (Eq.trans ?_ (congrArg₂ (mul hL) (e {(0 : Fin 2)}) (e {(1 : Fin 2)})).symm)
  refine congrArg (L.map (keep (isOrdered_halves le_rfl) univ)) ((Equiv.eq_symm_apply _).2 ?_)
  exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- The value at the intervals on the two sides of a point is the product. -/
theorem map_keep_union (hX : IsOrdered X) {s t : Set (Fin X.card)} (c : ℝ)
    (hs : ∀ i ∈ s, X.mem i ⊆ Iio c) (ht : ∀ i ∈ t, X.mem i ⊆ Ioi c) (x : L.obj X) :
    L.map (keep hX (s ∪ t)) x = mul hL (L.map (keep hX s) x) (L.map (keep hX t) x) := by
  classical
  let α : Fin X.card → Option (Fin 2) := fun i =>
    if i ∈ s then some 0 else if i ∈ t then some 1 else none
  have h₀ : ∀ i, α i = some 0 ↔ i ∈ s := fun i => by
    simp only [α]
    split_ifs <;> simp_all
  have h₁ : ∀ i, α i = some 1 ↔ i ∈ t := fun i => by
    have : i ∈ s → i ∉ t := fun h h' => by
      obtain ⟨y, hy⟩ := (hX.isBasic i).2.1
      exact ((mem_Iio.1 (hs i h hy)).trans (mem_Ioi.1 (ht i h' hy))).false
    simp only [α]
    split_ifs <;> simp_all
  let k : X ⟶ halves c c := Fam.homMk (X := X) (Y := halves c c) α
    ⟨fun _ _ _ _ _ hne => hX.disjoint hne, fun i => Fin.forall_fin_two.2
      ⟨fun h => hs i ((h₀ i).1 h), fun h => ht i ((h₁ i).1 h)⟩⟩
  have hk := fun s t => map_keep_map (L := L) (s := s) (t := t) hX (isOrdered_halves (le_refl c)) k
  rw [← hk univ, ← hk {(0 : Fin 2)}, ← hk {(1 : Fin 2)}]
  · exact map_keep_halves hL le_rfl _
  all_goals
    intro i
    refine Fin.exists_fin_two.trans ?_
    simp [k, h₀, h₁]

/-! ### The unit and associativity -/

/-- The family with no member. -/
abbrev noDisc : Fam.{0} (univ : Set ℝ) :=
  Fam.of fun i : Fin 0 => i.elim0

/-- The family with no member is ordered. -/
theorem isOrdered_noDisc : IsOrdered noDisc where
  isBasic i := i.elim0
  lt i := i.elim0

/-- The unit, the value at the inclusion of no interval. -/
noncomputable def one : L.obj line :=
  L.map (keep isOrdered_noDisc univ)
    ((Equiv.ofBijective _ (hL noDisc isOrdered_noDisc)).symm fun i => i.elim0)

/-- A morphism that keeps no interval has the unit as its value. -/
theorem map_keep_empty (hX : IsOrdered X) (x : L.obj X) : L.map (keep hX ∅) x = one hL := by
  let k : X ⟶ noDisc := Fam.homMk (Y := noDisc) (fun _ => none)
    ⟨fun _ _ _ _ _ hne => hX.disjoint hne, fun _ j => j.elim0⟩
  rw [← map_keep_map hX isOrdered_noDisc k (s := univ) fun i => by simp [k]]
  exact congrArg _ ((hL noDisc isOrdered_noDisc).1 (funext fun i => i.elim0))

/-- The intervals `(-∞, 0)`, `(0, 1)` and `(1, ∞)`. -/
abbrev thirds : Fam.{0} (univ : Set ℝ) :=
  Fam.of ![⟨Iio 0, (isBasic_Iio 0).isDiscLike⟩, ⟨Ioo 0 1, (isBasic_univ_iff.2
    ⟨nonempty_Ioo.2 one_pos, ordConnected_Ioo, isOpen_Ioo⟩).isDiscLike⟩,
      ⟨Ioi 1, (isBasic_Ioi 1).isDiscLike⟩]

/-- The intervals `(-∞, 0)`, `(0, 1)` and `(1, ∞)` are in their order along the line. -/
theorem isOrdered_thirds : IsOrdered thirds where
  isBasic (i : Fin 3) := by
    fin_cases i
    exacts [isBasic_Iio 0,
      isBasic_univ_iff.2 ⟨nonempty_Ioo.2 one_pos, ordConnected_Ioo, isOpen_Ioo⟩, isBasic_Ioi 1]
  lt i j hij x hx y hy := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := (by decide : ∀ i j : Fin 3, i < j →
      i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 2) i j hij
    · exact lt_trans (b := (0 : ℝ)) hx hy.1
    · exact (lt_trans (b := (0 : ℝ)) hx one_pos).trans hy
    · exact hx.2.trans hy

/-- The value at the line of an algebra on the line is a monoid. -/
noncomputable abbrev monoid : Monoid (L.obj line) where
  mul := mul hL
  one := one hL
  mul_assoc a b c := by
    have h₀ : ∀ i ∈ ({0} : Set (Fin 3)), thirds.mem i ⊆ Iio 0 := fun _ h => h ▸ subset_rfl
    have h₁ : ∀ i ∈ ({1} : Set (Fin 3)), thirds.mem i ⊆ Ioi 0 := fun _ h => h ▸ fun _ hx => hx.1
    have h₁' : ∀ i ∈ ({1} : Set (Fin 3)), thirds.mem i ⊆ Iio 1 := fun _ h => h ▸ fun _ hx => hx.2
    have h₂ : ∀ i ∈ ({2} : Set (Fin 3)), thirds.mem i ⊆ Ioi 1 := fun _ h => h ▸ subset_rfl
    have h₀₁ : ∀ i ∈ ({0} ∪ {1} : Set (Fin 3)), thirds.mem i ⊆ Iio 1 := fun i =>
      Or.rec (fun h => (h₀ i h).trans (Iio_subset_Iio zero_le_one)) (h₁' i)
    have h₁₂ : ∀ i ∈ ({1} ∪ {2} : Set (Fin 3)), thirds.mem i ⊆ Ioi 0 := fun i =>
      Or.rec (h₁ i) fun h => (h₂ i h).trans (Ioi_subset_Ioi zero_le_one)
    obtain ⟨x, hx⟩ := (hL _ isOrdered_thirds).2 ![a, b, c]
    have ha : L.map (keep isOrdered_thirds {(0 : Fin 3)}) x = a := congrFun hx (0 : Fin 3)
    have hb : L.map (keep isOrdered_thirds {(1 : Fin 3)}) x = b := congrFun hx (1 : Fin 3)
    have hc : L.map (keep isOrdered_thirds {(2 : Fin 3)}) x = c := congrFun hx (2 : Fin 3)
    change mul hL (mul hL a b) c = mul hL a (mul hL b c)
    rw [← ha, ← hb, ← hc, ← map_keep_union hL _ 0 h₀ h₁, ← map_keep_union hL _ 1 h₀₁ h₂,
      ← map_keep_union hL _ 1 h₁' h₂, ← map_keep_union hL _ 0 h₀ h₁₂, Set.union_assoc]
  one_mul a := by
    obtain ⟨x, hx⟩ := (hL _ isOrdered_thirds).2 fun _ => a
    have h := map_keep_union hL isOrdered_thirds (s := ∅) (t := {(2 : Fin 3)}) 1
      (fun _ h => h.elim) (fun _ h => h ▸ subset_rfl) x
    have ha : L.map (keep isOrdered_thirds {(2 : Fin 3)}) x = a := congrFun hx (2 : Fin 3)
    rw [Set.empty_union, map_keep_empty hL, ha] at h
    exact h.symm
  mul_one a := by
    obtain ⟨x, hx⟩ := (hL _ isOrdered_thirds).2 fun _ => a
    have h := map_keep_union hL isOrdered_thirds (s := {(0 : Fin 3)}) (t := ∅) 0
      (fun _ h => h ▸ subset_rfl) (fun _ h => h.elim) x
    have ha : L.map (keep isOrdered_thirds {(0 : Fin 3)}) x = a := congrFun hx (0 : Fin 3)
    rw [Set.union_empty, map_keep_empty hL, ha] at h
    exact h.symm

/-- The value at intervals in order along the line is the product. -/
theorem map_keep_univ (hX : IsOrdered X) (x : L.obj X) :
    letI := monoid hL
    L.map (keep hX univ) x = (List.ofFn fun i => L.map (keep hX {i}) x).prod := by
  let := monoid hL
  have h₀ : ({i | i.1 < 0} : Set (Fin X.card)) = ∅ :=
    eq_empty_of_forall_notMem fun i => i.1.not_lt_zero
  have key : ∀ k ≤ X.card, L.map (keep hX {i | i.1 < k}) x =
      ((List.ofFn fun i => L.map (keep hX {i}) x).take k).prod := by
    intro k
    induction k with
    | zero =>
      exact fun _ => (congrArg (fun s => L.map (keep hX s) x) h₀).trans (map_keep_empty hL hX x)
    | succ k ih =>
      intro hk
      have hs : ({i | i.1 < k + 1} : Set (Fin X.card)) = {i | i.1 < k} ∪ {⟨k, hk⟩} :=
        Set.ext fun i => Nat.lt_succ_iff_lt_or_eq.trans
          (or_congr_right (Fin.ext_iff (a := i) (b := ⟨k, hk⟩)).symm)
      rw [List.prod_take_succ _ _ (hk.trans_eq List.length_ofFn.symm),
        ← ih (Nat.le_of_succ_le hk), hs, List.getElem_ofFn]
      obtain rfl | h := k.eq_zero_or_pos
      · rw [h₀, Set.empty_union, map_keep_empty hL]
        exact (one_mul _).symm
      · obtain ⟨c, hc, hc'⟩ := hX.exists_between (i₀ := ⟨0, h.trans hk⟩) (k := ⟨k, hk⟩) h
        exact map_keep_union hL hX (t := {⟨k, hk⟩}) c hc
          (fun i hi => by rwa [mem_singleton_iff.1 hi]) x
  have hu : ({i | i.1 < X.card} : Set (Fin X.card)) = univ := eq_univ_of_forall fun i => i.2
  rw [← hu, key _ le_rfl, List.take_of_length_le List.length_ofFn.le]

/-! ### Locally constant algebras in sets -/

/-- The product of a list of one element is this element. -/
theorem prod_ofFn_one {M : Type} [Monoid M] (f : Fin 1 → M) : (List.ofFn f).prod = f 0 := by
  simp [List.ofFn_succ]

/-- The product of a list of two elements is the first times the second. -/
theorem prod_ofFn_two {M : Type} [Monoid M] (f : Fin 2 → M) :
    (List.ofFn f).prod = f 0 * f 1 := by
  simp [List.ofFn_succ]

/-- The points of the values of a locally constant algebra on the line in sets with the cartesian
product are an algebra on the line. -/
theorem isLineAlgebra_points {F : Fam.{0} (univ : Set ℝ) ⥤ TypeProd}
    (hF : IsSymMonFunctor (IntervalOp univ).2 TypeProd.proj (nerveMap F))
    (hF' : IsLocallyConstant univ (nerveMap F)) :
    IsLineAlgebra (F ⋙ coyoneda.obj (op TypeProd.noMember)) := fun X hX => by
  have hi : F ⋙ TypeProd.index = Fam.index univ := NerveCone.nerveMap_injective hF.1
  have hp (k j) : (keep hX {k}).down.1 j = some (0 : Fin 1) ↔ j = k :=
    (keep_eq_some_iff hX).trans mem_singleton_iff
  have h := bijective_total (fun i => F.map (keep hX {i})) (fun k => ?_) fun i => ?_
  · refine (congrArg Function.Bijective (funext fun p => funext fun i => ?_)).mpr
      (((Equiv.piCongrRight fun _ => TypeProd.pointEquiv (F.obj line)).bijective.comp h).comp
        (TypeProd.pointEquiv (F.obj X)).symm.bijective)
    obtain ⟨w, rfl⟩ := (TypeProd.pointEquiv (F.obj X)).surjective p
    exact (TypeProd.pointEquiv_comp w _).trans (congrArg (fun w => TypeProd.pointEquiv _
      (total.map (F.map (keep hX {i})) w)) (Equiv.symm_apply_apply _ w).symm)
  · refine (TypeProd.isCoCartesianEdge_mk₁_iff _).1
      ((congrArg (IsCoCartesianEdge TypeProd.proj) (nerveMap_app_mk₁ F (keep hX {k}))).mp ?_)
    exact isCoCartesianEdge_map_of_isIsotopyEquivalence (q := TypeProd.proj) inferInstance hF hF'
      (keep hX {k}) fun (j : Fin 1) => ⟨k, fun i' => Subsingleton.elim 0 j ▸ hp k i',
        FurtherNotions.LineAlgebras.isIsotopyEquivalence_of_subset (hX.isBasic k) isBasic_univ
          (subset_univ _)⟩
  · have hc Y : (F.obj Y).card = Y.card := congrArg FinPtd.card (Functor.congr_obj hi Y)
    have h k : (F.map (keep hX {k})).index i ≠ none ↔ Fin.cast (hc X) i = k := by
      have h : (F.map (keep hX {k})).index i =
          ((keep hX {k}).down.1 (Fin.cast (hc X) i)).map (Fin.cast (hc line).symm) :=
        (congrFun (Functor.congr_hom hi (keep hX {k})) i).trans
          (TypeProd.eqToHom_comp_comp_eqToHom_apply (a := TypeProd.index.obj (F.obj X))
            (d := TypeProd.index.obj (F.obj line)) (Functor.congr_obj hi X)
              ((Fam.index univ).map (keep hX {k})) (Functor.congr_obj hi line).symm i)
      rw [h, Ne, Option.map_eq_none_iff, ← hp]
      cases (keep hX {k}).down.1 (Fin.cast (hc X) i) with
      | none => simp
      | some a => simp [Subsingleton.elim (α := Fin 1) a 0]
    exact ⟨_, (h _).2 rfl, fun k hk => ((h k).1 hk).symm⟩

/-- **A locally constant algebra on the line in sets is a monoid.**  The points of its value at the
line have exactly one structure of a monoid for which the inclusion of intervals in the line is the
product in their order along the line. -/
theorem existsUnique_monoid {F : Fam.{0} (univ : Set ℝ) ⥤ TypeProd}
    (hF : IsSymMonFunctor (IntervalOp univ).2 TypeProd.proj (nerveMap F))
    (hF' : IsLocallyConstant univ (nerveMap F)) :
    ∃! _m : Monoid (TypeProd.noMember ⟶ F.obj line), ∀ X, IsOrdered X →
      ∀ (f : X ⟶ line) (p : Fin X.card → (X ⟶ line)), (∀ i, f.down.1 i = some (0 : Fin 1)) →
        (∀ i j, (p i).down.1 j = some (0 : Fin 1) ↔ j = i) → ∀ x : TypeProd.noMember ⟶ F.obj X,
          x ≫ F.map f = (List.ofFn fun i => x ≫ F.map (p i)).prod := by
  have hL := isLineAlgebra_points hF hF'
  refine ⟨monoid hL, fun X hX f p hf hp x => ?_, fun m hm => ?_⟩
  · obtain rfl : f = keep hX univ := eq_keep hX fun i => iff_of_true (hf i) (mem_univ i)
    obtain rfl : p = fun i => keep hX {i} := funext fun i => eq_keep hX fun j =>
      (hp i j).trans mem_singleton_iff.symm
    exact map_keep_univ hL hX x
  · refine Monoid.ext (funext fun a => funext fun b => ?_)
    have hX := isOrdered_halves (le_refl (0 : ℝ))
    obtain ⟨x, hx⟩ := (hL _ hX).2 ![a, b]
    have h := hm _ hX (keep hX univ) (fun i => keep hX {i})
      (fun i => (keep_eq_some_iff hX).2 (mem_univ i))
      (fun i j => (keep_eq_some_iff hX).trans mem_singleton_iff) x
    obtain rfl : x ≫ F.map (keep hX {(0 : Fin 2)}) = a := congrFun hx (0 : Fin 2)
    obtain rfl : x ≫ F.map (keep hX {(1 : Fin 2)}) = b := congrFun hx (1 : Fin 2)
    exact (prod_ofFn_two _).symm.trans (h.symm.trans (map_keep_halves hL le_rfl x))

open AssocRL Triples in
/-- **Every monoid is that of a locally constant algebra on the line in sets.** -/
theorem exists_monoidAlgebra (A : Type) [Monoid A] :
    ∃ F : Fam.{0} (univ : Set ℝ) ⥤ TypeProd,
      IsSymMonFunctor (IntervalOp univ).2 TypeProd.proj (nerveMap F) ∧
      IsLocallyConstant univ (nerveMap F) ∧ ∃ e : (TypeProd.noMember ⟶ F.obj line) ≃ A,
        ∀ X, IsOrdered X → ∀ (f : X ⟶ line) (p : Fin X.card → (X ⟶ line)),
          (∀ i, f.down.1 i = some (0 : Fin 1)) →
          (∀ i j, (p i).down.1 j = some (0 : Fin 1) ↔ j = i) → ∀ x : TypeProd.noMember ⟶ F.obj X,
            e (x ≫ F.map f) = (List.ofFn fun i => e (x ≫ F.map (p i))).prod := by
  obtain ⟨F, e, ⟨-, hF, hF', -⟩, he⟩ :=
    exists_isAlgebraOf_triples (A := A) PUnit.unit.{1} PUnit.unit.{1} univ
  have hM (I) : IntervalFam.colour univ I = .M := colour_univ I
  have hprod (l : List (Element A PUnit.{1} PUnit.{1})) {c : Colour} (hc : c = .M) :
      toMonoid ⟨c, product PUnit.unit PUnit.unit l c⟩ = (l.map toMonoid).prod := by
    subst hc
    rfl
  let t (I : {I : Set ℝ // IsBasic univ I})
      (z : TypeProd.noMember ⟶ F.obj (Fam.single I.2.isDiscLike)) : A := toMonoid ⟨_, e I z⟩
  have ht : Function.Bijective (t ⟨univ, isBasic_univ⟩) := by
    refine Function.Bijective.comp (g := fun a => toMonoid ⟨_, a⟩) ?_
      (e ⟨univ, isBasic_univ⟩).bijective
    rw [hM]
    exact Function.bijective_id
  have key {X : Fam.{0} univ} (hX : IsOrdered X) {f : X ⟶ line}
      (hf : ∀ i, f.down.1 i = some (0 : Fin 1)) (x : TypeProd.noMember ⟶ F.obj X) :
      t ⟨univ, isBasic_univ⟩ (x ≫ F.map f) =
        (List.ofFn fun i => t ⟨_, hX.isBasic i⟩ (x ≫ F.map (toMember X i))).prod := by
    refine (congrArg (fun a => toMonoid ⟨_, a⟩)
      (he X hX.isBasic ⟨univ, isBasic_univ⟩ f hf hX.lt x)).trans ?_
    rw [hprod _ (hM _), List.map_ofFn]
    rfl
  refine ⟨F, hF, hF', Equiv.ofBijective _ ht, fun X hX f p hf hp x => (key hX hf x).trans
    (congrArg (fun a => (List.ofFn a).prod) (funext fun i => ?_))⟩
  let incl : Fam.single (hX.isBasic i).isDiscLike ⟶ line :=
    Fam.homMk some (Fam.isAdmissible_some_single _ _ (subset_univ _))
  have hi : p i = toMember X i ≫ incl :=
    Fam.hom_ext (funext fun j => Option.ext fun (k : Fin 1) => by
      obtain rfl := Subsingleton.elim k 0
      refine (hp i j).trans (Iff.symm ?_)
      exact (congrArg (· = some (0 : Fin 1))
        (Option.bind_fun_some (FinPtd.rho.{0} X.card i j))).to_iff.trans
          (Option.ite_none_right_eq_some.trans (and_iff_left rfl)))
  have h₁ : toMember (Fam.single.{0} (hX.isBasic i).isDiscLike) (0 : Fin 1) = 𝟙 _ :=
    Fam.hom_ext (funext fun j => (if_pos (Subsingleton.elim (α := Fin 1) j 0)).trans
      (congrArg some (Subsingleton.elim (α := Fin 1) 0 j)))
  have h := key (X := Fam.single (hX.isBasic i).isDiscLike) (f := incl)
    ⟨fun _ => hX.isBasic i, fun j j' h => absurd (Subsingleton.elim (α := Fin 1) j j') h.ne⟩
    (fun j => congrArg some (Subsingleton.elim (α := Fin 1) j 0)) (x ≫ F.map (toMember X i))
  change _ = t ⟨univ, isBasic_univ⟩ (x ≫ F.map (p i))
  rw [hi, F.map_comp, ← Category.assoc, h]
  refine Eq.trans ?_ (prod_ofFn_one _).symm
  rw [h₁, F.map_id, Category.comp_id]

end ComparisonTheorems.IntervalAlgebra.LineMonoids
