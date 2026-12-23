/-
Pairs of modules in sets: a monoid that acts on two sets.
-/
import Canon.FactorizationHomology.IntervalAlgebra.AssocRL.Witnesses.Classification
import Canon.FactorizationHomology.IntervalAlgebra.ModulePairs.Witnesses.Triples
import Canon.Lemmas.FactorizationHomology.AssocRL.Models.ModulePair

/-!
# Pairs of modules in sets

Let `F` be a functor from the families of disc-like open subsets of `[-1, 1]` to sets with the
cartesian product.  Its points on `(-1, 1)`, on `[-1, 1)` and on `(-1, 1]` are a monoid `A`, a
pointed left `A`-set `M` and a pointed right `A`-set `N`, when the inclusions of two intervals in a
third are products, with the factors listed along the line from `1` down to `-1`.

## Main definitions and results

* `ComparisonTheorems.IntervalAlgebra.Actions.IsActionPair`: the inclusions are the products.
* `ComparisonTheorems.IntervalAlgebra.Actions.exists_isActionPair`: every pair of modules is of this form.
* `ComparisonTheorems.IntervalAlgebra.Actions.exists_isModulePair`: every monoid with a pointed left set
  and a pointed right set arises.
-/

open CategoryTheory SSet Simplicial Set InfinityCat
open FactorizationHomology FactorizationHomology.IntervalOp

namespace ComparisonTheorems.IntervalAlgebra.Actions

/-- A basic interval of `[-1, 1]`. -/
abbrev Interval : Type :=
  {I : Set ℝ // IsBasic (Icc (-1 : ℝ) 1) I}

/-- The interval `(-1, 1)`. -/
def middle : Interval :=
  ⟨Ioo (-1) 1, isBasic_Icc_iff.2 (.inr (.inl ⟨-1, 1, le_rfl, by norm_num, le_rfl, rfl⟩))⟩

/-- The interval `[-1, 1)`. -/
def lower : Interval :=
  ⟨Ico (-1) 1, isBasic_Icc_iff.2 (.inl ⟨1, by norm_num, le_rfl, rfl⟩)⟩

/-- The interval `(-1, 1]`. -/
def upper : Interval :=
  ⟨Ioc (-1) 1, isBasic_Icc_iff.2 (.inr (.inr ⟨-1, le_rfl, by norm_num, rfl⟩))⟩

/-- The family with the one member `I`. -/
abbrev one (I : Interval) : Fam.{0} (Icc (-1 : ℝ) 1) :=
  Fam.single I.2.isDiscLike

/-- The family with the members `I` and `I'`. -/
abbrev two (I I' : Interval) : Fam.{0} (Icc (-1 : ℝ) 1) :=
  Fam.of ![⟨I.1, I.2.isDiscLike⟩, ⟨I'.1, I'.2.isDiscLike⟩]

/-- A morphism to a family with one member *keeps* the members with the indices in `s`: it includes
these in this member and drops the others. -/
def Keeps {X : Fam.{0} (Icc (-1 : ℝ) 1)} {K : Interval} (f : X ⟶ one K) (s : Set (Fin X.card)) :
    Prop :=
  ∀ i, f.down.1 i = some (0 : Fin 1) ↔ i ∈ s

variable {F : Fam.{0} (Icc (-1 : ℝ) 1) ⥤ TypeProd}

variable (F) in
/-- The points of the value of `F` at an interval. -/
abbrev Points (I : Interval) : Type :=
  TypeProd.noMember ⟶ F.obj (one I)

/-- The functions `a`, `m` and `n`, from the points of `F` on `(-1, 1)`, `[-1, 1)` and `(-1, 1]` to
a monoid, a left set over it with the point `m₀` and a right set with the point `n₀`, turn the
inclusion of no interval into the unit and the points, and the inclusions of two intervals, the
first below the second, into products, with the factors listed along the line from `1` down to
`-1`. -/
structure IsActionPair {A M N : Type} [Monoid A] [MulAction A M] [MulAction Aᵐᵒᵖ N]
    (m₀ : M) (n₀ : N) (a : Points F middle → A) (m : Points F lower → M) (n : Points F upper → N) :
    Prop where
  map_one {X} {f : X ⟶ one middle} (hf : Keeps f ∅) (x) : a (x ≫ F.map f) = 1
  map_left_point {X} {f : X ⟶ one lower} (hf : Keeps f ∅) (x) : m (x ≫ F.map f) = m₀
  map_right_point {X} {f : X ⟶ one upper} (hf : Keeps f ∅) (x) : n (x ≫ F.map f) = n₀
  map_mul {I I' : Interval} (h : ∀ x ∈ I.1, ∀ y ∈ I'.1, x < y) {f g g' : two I I' ⟶ one middle}
    (hf : Keeps f univ) (hg : Keeps g {(0 : Fin 2)}) (hg' : Keeps g' {(1 : Fin 2)}) (x) :
    a (x ≫ F.map f) = a (x ≫ F.map g') * a (x ≫ F.map g)
  map_left_smul {I I' : Interval} (h : ∀ x ∈ I.1, ∀ y ∈ I'.1, x < y)
    {f g : two I I' ⟶ one lower} {g' : two I I' ⟶ one middle}
    (hf : Keeps f univ) (hg : Keeps g {(0 : Fin 2)}) (hg' : Keeps g' {(1 : Fin 2)}) (x) :
    m (x ≫ F.map f) = a (x ≫ F.map g') • m (x ≫ F.map g)
  map_right_smul {I I' : Interval} (h : ∀ x ∈ I.1, ∀ y ∈ I'.1, x < y)
    {f g' : two I I' ⟶ one upper} {g : two I I' ⟶ one middle}
    (hf : Keeps f univ) (hg : Keeps g {(0 : Fin 2)}) (hg' : Keeps g' {(1 : Fin 2)}) (x) :
    n (x ≫ F.map f) = MulOpposite.op (a (x ≫ F.map g)) • n (x ≫ F.map g')

open AssocRL AssocRL.Triples

/-- The interval `[-1, 1)` is coloured `L`. -/
theorem colour_lower : IntervalFam.colour (Icc (-1) 1) lower.1 = .L :=
  colour_eq_L_iff.2 ⟨-1, ⟨le_rfl, by norm_num⟩, isLeast_Icc (by norm_num)⟩

/-- The interval `(-1, 1]` is coloured `R`. -/
theorem colour_upper : IntervalFam.colour (Icc (-1) 1) upper.1 = .R :=
  (colour_eq_R_iff upper.2).2 ⟨1, ⟨by norm_num, le_rfl⟩, isGreatest_Icc (by norm_num)⟩

/-- An interval inside `(-1, 1)` is coloured `M`. -/
theorem colour_eq_M {I : Interval} (h : I.1 ⊆ middle.1) :
    IntervalFam.colour (Icc (-1) 1) I.1 = .M := by
  rcases colour_cases (IntervalFam.colour (Icc (-1) 1) I.1) with hI | hI | hI
  · exact hI
  · obtain ⟨x, hx, hx'⟩ := colour_eq_L_iff.1 hI
    exact absurd (hx'.2 (left_mem_Icc.2 (by norm_num))) (h hx).1.not_ge
  · obtain ⟨x, hx, hx'⟩ := (colour_eq_R_iff I.2).1 hI
    exact absurd (hx'.2 (right_mem_Icc.2 (by norm_num))) (h hx).2.not_ge

section Products

variable {A P Q : Type} [Monoid A] [MulAction Aᵐᵒᵖ P] [MulAction A Q] {p₀ : P} {q₀ : Q}
  {e : ∀ I : Interval, Points F I ≃ Value A P Q (IntervalFam.colour (Icc (-1) 1) I.1)}
  (he : ∀ (X : Fam.{0} (Icc (-1 : ℝ) 1)) (hX : ∀ i, IsBasic (Icc (-1) 1) (X.mem i)) (I : Interval)
    (f : X ⟶ one I), (∀ i, f.down.1 i = some 0) →
    (∀ i j, i < j → ∀ x ∈ X.mem i, ∀ y ∈ X.mem j, x < y) →
    ∀ p, e I (p ≫ F.map f) = product p₀ q₀
      (List.ofFn fun i => ⟨_, e ⟨X.mem i, hX i⟩ (p ≫ F.map (toMember X i))⟩)
        (IntervalFam.colour _ I.1))

include he

/-- The image of a member is its product. -/
theorem map_of_keeps_singleton {X : Fam.{0} (Icc (-1 : ℝ) 1)} {K : Interval} {g : X ⟶ one K}
    {i : Fin X.card} (hX : IsBasic (Icc (-1) 1) (X.mem i)) (hg : Keeps g {i})
    (x : TypeProd.noMember ⟶ F.obj X) : e K (x ≫ F.map g) = product p₀ q₀
      [⟨_, e ⟨X.mem i, hX⟩ (x ≫ F.map (toMember X i))⟩] (IntervalFam.colour _ K.1) := by
  let I : Interval := ⟨X.mem i, hX⟩
  let c : one I ⟶ one K := Fam.homMk some
    (Fam.isAdmissible_some_single _ _ (g.down.2.2 i (0 : Fin 1) ((hg i).2 rfl)))
  have hc : toMember X i ≫ c = g := by
    refine Fam.hom_ext (funext fun j => (Option.bind_fun_some _).trans (Option.ext fun k => ?_))
    obtain rfl := Subsingleton.elim (α := Fin 1) 0 k
    exact (Option.ite_none_right_eq_some.trans (and_iff_left rfl)).trans (hg j).symm
  have h₁ : toMember (one I) (0 : Fin 1) = 𝟙 _ :=
    Fam.hom_ext (funext fun j => (if_pos (Subsingleton.elim (α := Fin 1) j 0)).trans
      (congrArg some (Subsingleton.elim (α := Fin 1) 0 j)))
  rw [← hc, F.map_comp, ← Category.assoc]
  refine (he (one I) (fun _ => hX) K c (fun i => congrArg some (Subsingleton.elim (α := Fin 1) i 0))
    (fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h.ne) _).trans ?_
  refine congrArg (fun l => product p₀ q₀ l _) ((List.ofFn_succ (n := 0)).trans
    (congrArg (· :: []) (Sigma.ext rfl (heq_of_eq (congrArg (e I) ?_)))))
  exact (congrArg (_ ≫ F.map ·) h₁).trans ((congrArg (_ ≫ ·) (F.map_id _)).trans
    (Category.comp_id _))

/-- The image of two members is their product. -/
theorem map_of_keeps_univ {I I' K : Interval} (h : ∀ x ∈ I.1, ∀ y ∈ I'.1, x < y)
    {f : two I I' ⟶ one K} (hf : Keeps f univ) (x : TypeProd.noMember ⟶ F.obj (two I I')) :
    e K (x ≫ F.map f) = product p₀ q₀ [⟨_, e I (x ≫ F.map (toMember (two I I') (0 : Fin 2)))⟩,
      ⟨_, e I' (x ≫ F.map (toMember (two I I') (1 : Fin 2)))⟩] (IntervalFam.colour _ K.1) := by
  have hX : ∀ i : Fin 2, IsBasic (Icc (-1) 1) ((two I I').mem i) :=
    Fin.forall_fin_two.2 ⟨I.2, I'.2⟩
  refine (he (two I I') hX K f (fun i => (hf i).2 (mem_univ i)) (fun i j hij => ?_) x).trans rfl
  obtain ⟨rfl, rfl⟩ := (by decide : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1) i j hij
  exact h

/-- If every member is dropped, the image is the empty product. -/
theorem map_of_keeps_empty {X : Fam.{0} (Icc (-1 : ℝ) 1)} {K : Interval} {f : X ⟶ one K}
    (hf : Keeps f ∅) (x : TypeProd.noMember ⟶ F.obj X) :
    e K (x ≫ F.map f) = product p₀ q₀ [] (IntervalFam.colour _ K.1) := by
  let O : Fam.{0} (Icc (-1 : ℝ) 1) := Fam.of ![]
  let d : X ⟶ O := Fam.homMk (fun _ => none) ⟨nofun, nofun⟩
  let u : O ⟶ one K := Fam.homMk (fun i => i.elim0) ⟨fun i => i.elim0, fun i => i.elim0⟩
  have hu : d ≫ u = f := Fam.hom_ext (funext fun i => Option.ext fun k => by
    obtain rfl := Subsingleton.elim (α := Fin 1) 0 k
    exact iff_of_false nofun fun h => (hf i).1 h)
  rw [← hu, F.map_comp, ← Category.assoc]
  exact he O (fun i => i.elim0) K u (fun i => i.elim0) (fun i => i.elim0) _

/-- **Products along the line make a pair of modules**, over the opposite monoid, as the factors
are listed from `1` down to `-1`. -/
theorem exists_isActionPair_of_product {B : Type} [Monoid B] [MulAction B P] [MulAction Bᵐᵒᵖ Q]
    (ε : A ≃* Bᵐᵒᵖ) (hP : ∀ (a : A) (p : P), MulOpposite.op a • p = (ε a).unop • p)
    (hQ : ∀ (a : A) (q : Q), a • q = ε a • q) :
    ∃ (a : Points F middle ≃ B) (m : Points F lower ≃ P) (n : Points F upper ≃ Q),
      IsActionPair p₀ q₀ a m n := by
  have hM {c : Colour} (hc : c = .M) : (Function.Bijective fun v : Value A P Q c =>
      toMonoid ⟨c, v⟩) ∧ (∀ l : List (Element A P Q), toMonoid ⟨c, product p₀ q₀ l c⟩ =
        (l.map toMonoid).prod) ∧
        ∀ v : Value A P Q c, (∀ p, mulRight p ⟨c, v⟩ = MulOpposite.op (toMonoid ⟨c, v⟩) • p) ∧
          ∀ q, mulLeft ⟨c, v⟩ q = toMonoid ⟨c, v⟩ • q := by
    subst hc
    exact ⟨Function.bijective_id, fun _ => rfl, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
  have hL {c : Colour} (hc : c = .L) : (Function.Bijective fun v : Value A P Q c =>
      mulRight p₀ ⟨c, v⟩) ∧ ∀ l : List (Element A P Q),
        mulRight p₀ ⟨c, product p₀ q₀ l c⟩ = l.foldl mulRight p₀ := by
    subst hc
    exact ⟨Function.bijective_id, fun _ => rfl⟩
  have hR {c : Colour} (hc : c = .R) : (Function.Bijective fun v : Value A P Q c =>
      mulLeft ⟨c, v⟩ q₀) ∧ ∀ l : List (Element A P Q),
        mulLeft ⟨c, product p₀ q₀ l c⟩ q₀ = l.foldr mulLeft q₀ := by
    subst hc
    exact ⟨Function.bijective_id, fun _ => rfl⟩
  have hm := hM (colour_eq_M (I := middle) subset_rfl)
  refine ⟨(e middle).trans ((Equiv.ofBijective _ hm.1).trans
    (ε.toEquiv.trans MulOpposite.opEquiv.symm)),
    (e lower).trans (Equiv.ofBijective _ (hL colour_lower).1),
    (e upper).trans (Equiv.ofBijective _ (hR colour_upper).1), ?_⟩
  constructor
  · intro X f hf x
    change (ε (toMonoid ⟨_, e middle (x ≫ F.map f)⟩)).unop = 1
    rw [map_of_keeps_empty he hf, hm.2.1]
    simp
  · intro X f hf x
    change mulRight p₀ ⟨_, e lower (x ≫ F.map f)⟩ = p₀
    rw [map_of_keeps_empty he hf, (hL colour_lower).2]
    rfl
  · intro X f hf x
    change mulLeft ⟨_, e upper (x ≫ F.map f)⟩ q₀ = q₀
    rw [map_of_keeps_empty he hf, (hR colour_upper).2]
    rfl
  · intro I I' h f g g' hf hg hg' x
    change (ε (toMonoid ⟨_, e middle (x ≫ F.map f)⟩)).unop =
      (ε (toMonoid ⟨_, e middle (x ≫ F.map g')⟩)).unop *
        (ε (toMonoid ⟨_, e middle (x ≫ F.map g)⟩)).unop
    rw [map_of_keeps_univ he h hf, map_of_keeps_singleton he I.2 hg,
      map_of_keeps_singleton he I'.2 hg', hm.2.1, hm.2.1, hm.2.1]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul,
      MulOpposite.unop_mul]
    rfl
  · intro I I' h f g g' hf hg hg' x
    change mulRight p₀ ⟨_, e lower (x ≫ F.map f)⟩ =
      (ε (toMonoid ⟨_, e middle (x ≫ F.map g')⟩)).unop • mulRight p₀ ⟨_, e lower (x ≫ F.map g)⟩
    rw [map_of_keeps_univ he h hf, map_of_keeps_singleton he I.2 hg,
      map_of_keeps_singleton he I'.2 hg', (hL colour_lower).2, (hL colour_lower).2, hm.2.1, ← hP]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.foldl_cons,
      List.foldl_nil]
    have hI' : I'.1 ⊆ middle.1 := g'.down.2.2 (1 : Fin 2) (0 : Fin 1) ((hg' (1 : Fin 2)).2 rfl)
    exact ((hM (colour_eq_M hI')).2.2 _).1 _
  · intro I I' h f g' g hf hg hg' x
    change mulLeft ⟨_, e upper (x ≫ F.map f)⟩ q₀ =
      ε (toMonoid ⟨_, e middle (x ≫ F.map g)⟩) • mulLeft ⟨_, e upper (x ≫ F.map g')⟩ q₀
    rw [map_of_keeps_univ he h hf, map_of_keeps_singleton he I.2 hg,
      map_of_keeps_singleton he I'.2 hg', (hR colour_upper).2, (hR colour_upper).2, hm.2.1, ← hQ]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.foldr_cons,
      List.foldr_nil]
    have hI : I.1 ⊆ middle.1 := g.down.2.2 (0 : Fin 2) (0 : Fin 1) ((hg (0 : Fin 2)).2 rfl)
    exact ((hM (colour_eq_M hI)).2.2 _).2 _

end Products

/-- **In sets, every pair of modules is a monoid with a pointed left set and a pointed right set.**
-/
theorem exists_isActionPair {B : (IntervalOp.{0} univ).1 ⟶ nerve TypeProd}
    (h : IsModulePair TypeProd.proj B (nerveMap F)) :
    ∃ (A M N : Type) (_ : Monoid A) (_ : MulAction A M) (_ : MulAction Aᵐᵒᵖ N) (m₀ : M) (n₀ : N)
      (a : Points F middle ≃ A) (m : Points F lower ≃ M) (n : Points F upper ≃ N),
      IsActionPair m₀ n₀ a m n := by
  obtain ⟨S, hS⟩ := exists_isAlgebraOf h.2.1.2.1 h.2.1.2.2
  obtain ⟨A, P, Q, _, _, _, p₀, q₀, e⟩ := exists_areNaturallyEquivalentOver_functor hS.1
  have hq := h.1.1.isCoCartesianFibration
  have hF : IsAlgebraOf (Icc (-1) 1) TypeProd.proj (nerveMap (functor (A := A) p₀ q₀))
      (nerveMap F) :=
    ⟨isOperadMap_functor p₀ q₀, hS.2.1, hS.2.2.1, CatTransfer.areNaturallyEquivalentOver_trans hq
      (CatTransfer.areNaturallyEquivalentOver_comp_left _
        (CatTransfer.areNaturallyEquivalentOver_symm hq e)) hS.2.2.2⟩
  obtain ⟨e, he⟩ := hF.exists_points
  let _ : MulAction Aᵐᵒᵖᵐᵒᵖ Q := MulAction.compHom Q (MulEquiv.opOp A).symm.toMonoidHom
  exact ⟨Aᵐᵒᵖ, P, Q, _, _, _, p₀, q₀,
    exists_isActionPair_of_product he (MulEquiv.opOp A) (fun _ _ => rfl) fun _ _ => rfl⟩

/-- **Every monoid with a pointed left set and a pointed right set gives a pair of modules.** -/
theorem exists_isModulePair {A M N : Type} [Monoid A] [MulAction A M] [MulAction Aᵐᵒᵖ N] (m₀ : M)
    (n₀ : N) : ∃ (B : (IntervalOp.{0} univ).1 ⟶ nerve TypeProd)
      (F : Fam.{0} (Icc (-1 : ℝ) 1) ⥤ TypeProd) (a : Points F middle ≃ A) (m : Points F lower ≃ M)
      (n : Points F upper ≃ N),
      IsModulePair TypeProd.proj B (nerveMap F) ∧ IsActionPair m₀ n₀ a m n := by
  let _ : MulAction Aᵐᵒᵖᵐᵒᵖ M := MulAction.compHom M (MulEquiv.opOp A).symm.toMonoidHom
  obtain ⟨F, e, hF, he⟩ := exists_isAlgebraOf_triples (A := Aᵐᵒᵖ) m₀ n₀ (Icc (-1) 1)
  obtain ⟨a, m, n, h⟩ := exists_isActionPair_of_product he (MulEquiv.refl _) (fun _ _ => rfl)
    fun _ _ => rfl
  exact ⟨_, F, a, m, n, hF.isModulePair_reparam_comp (orderIsoIooNegOneOne ℝ), h⟩

end ComparisonTheorems.IntervalAlgebra.Actions
