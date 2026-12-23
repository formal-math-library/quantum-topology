/-
Tests for the ∞-category of locally constant algebras on an interval.
-/
import Canon.FactorizationHomology.IntervalAlgebra.LocallyConstantAlgebras
import Canon.FactorizationHomology.IntervalAlgebra.LocallyConstantAlgebras.Witnesses.ClosedInterval
import Canon.FactorizationHomology.IntervalAlgebra.LocallyConstantAlgebras.Witnesses.LineMonoids
import Canon.FactorizationHomology.IntervalLocallyConstant.Sanity
import Canon.InfinityCat.SymmetricMonoidal.Sanity
import Canon.InfinityCat.UnitVertex
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.IntervalUnions
import Canon.Lemmas.InfinityCat.FunTensorEquivalent

/-!
# Tests for the ∞-category of locally constant algebras on an interval

* Objects.  They are the symmetric monoidal functors that are locally constant: the `E₁`-algebras
  on the line, and the pairs of modules over some `E₁`-algebra on `[-1, 1]`.  They take the empty
  set to a unit object.
* Morphisms.  They are the natural transformations over pointed finite sets, all of them, and the
  same holds in every dimension: a simplex of transformations over pointed finite sets belongs to
  the ∞-category as soon as its vertices do.  For a symmetric monoidal ∞-category as target this is
  an ∞-category, and two of its objects are equivalent exactly when they are naturally equivalent
  over pointed finite sets.
* Factorization algebras.  These have a value on every open subset.  The locally constant ones on
  the line and the constructible ones on `[-1, 1]`, restricted to disks, are objects.
* Monoids.  In sets the objects on the line are the monoids: the value at the line is a monoid, in
  exactly one way such that intervals are multiplied in their order, and every monoid arises.
* Examples.  In sets, the connected components and the labellings of the components are objects on
  every `J`.  In truth values "`U` is not empty" and "`-1 ∈ U`" are objects on `[-1, 1]`.
* Non-examples.  "`0 ∈ U`" on the line is monoidal but not locally constant, and the value "true"
  is locally constant but not monoidal; neither is an object.
* In truth values there is a morphism from the object of one property to that of another exactly
  when the first implies the second.  So there is one from "`-1 ∈ U`" to "`U` is not empty" on
  `[-1, 1]` and none back: not all morphisms are invertible.
* In the final symmetric monoidal ∞-category the locally constant algebras form a point.
-/

namespace ComparisonTheorems.IntervalAlgebra

namespace LocallyConstantAlgebrasSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Set
  InfinityCat FactorizationHomology IntervalOp FactorizationHomology.IntervalSanity

universe u

variable {J : Set ℝ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]

/-! ### Objects -/

/-- The objects are the locally constant symmetric monoidal functors. -/
theorem mem_iff (T : (IntervalOp.{u} J).1 ⟶ V) :
    homVertexEquiv _ _ T ∈ (locallyConstantAlgebras J q).obj (op ⦋0⦌) ↔
      IsSymMonFunctor (IntervalOp J).2 q T ∧ IsLocallyConstant J T := by
  refine and_congr (SymmetricMonoidalSanity.vertex_mem_funTensor_iff _ _ T)
    ((vertex_mem_fullSubcomplex_iff _).trans ?_)
  change IsLocallyConstant J ((homVertexEquiv (IntervalOp.{u} J).1 V).symm
    (homVertexEquiv (IntervalOp.{u} J).1 V T)) ↔ _
  rw [Equiv.symm_apply_apply]

/-- On the line the objects are the `E₁`-algebras. -/
theorem mem_univ_iff_isE1Algebra (B : (IntervalOp.{u} univ).1 ⟶ V) :
    homVertexEquiv _ _ B ∈ (locallyConstantAlgebras univ q).obj (op ⦋0⦌) ↔ IsE1Algebra q B :=
  (mem_iff B).trans (and_iff_right ‹IsSymmetricMonoidal q›).symm

/-- On `[-1, 1]` the objects are the pairs of modules over some `E₁`-algebra. -/
theorem mem_Icc_iff_exists_isModulePair {V : SSet.{1}} {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q]
    (T : (IntervalOp.{0} (Icc (-1 : ℝ) 1)).1 ⟶ V) :
    homVertexEquiv _ _ T ∈ (locallyConstantAlgebras (Icc (-1 : ℝ) 1) q).obj (op ⦋0⦌) ↔
      ∃ B, IsModulePair q B T :=
  (mem_iff T).trans ⟨fun h =>
      ⟨_, isModulePair_reparam_comp (orderIsoIooNegOneOne ℝ) ⟨inferInstance, h⟩⟩,
    fun ⟨_, h⟩ => h.2.1.2⟩

/-- An object takes the empty set to a unit object. -/
theorem isUnitVertex_empty {T : (IntervalOp.{u} J).1 ⟶ V}
    (hT : homVertexEquiv _ _ T ∈ (locallyConstantAlgebras J q).obj (op ⦋0⦌)) :
    IsUnitVertex q (T.app _ (pt (isDiscLike_empty J))) := by
  obtain ⟨hT, -⟩ := (mem_iff T).1 hT
  let f : (Fam.of.{u} (J := J) fun i : Fin 0 => i.elim0) ⟶ Fam.single.{u} (isDiscLike_empty J) :=
    Fam.homMk (fun i => i.elim0) ⟨fun i => i.elim0, fun i => i.elim0⟩
  let e : (IntervalOp.{u} J).1 _⦋1⦌ := ComposableArrows.mk₁ f
  have he : IsCoCartesianEdge (IntervalOp.{u} J).2 e :=
    Fam.isCoCartesianEdge_of_mem_eq f fun j => (Set.eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨i, -⟩ := mem_iUnion.1 hx
      exact i.elim0).symm
  exact ⟨T.app _ e, (congrArg (fun φ : (IntervalOp.{u} J).1 ⟶ NFin => φ.app _ e) hT.1).trans
    (ComposableArrows.ext₁ rfl rfl (funext fun i => i.elim0)), hT.2 _ he,
    (δ_naturality_apply T 0 e).symm.trans (congrArg (T.app _) (ComposableArrows.ext₀ rfl))⟩

/-! ### Morphisms and equivalences -/

/-- Locally constant algebras in a symmetric monoidal ∞-category form an ∞-category. -/
theorem quasicategory_locallyConstantAlgebras :
    Quasicategory (locallyConstantAlgebras J q : SSet.{u + 1}) :=
  quasicategory_inf_fullSubcomplex _ _

/-- A natural transformation belongs to the ∞-category exactly when it lies over pointed finite
sets and goes from an object to an object. -/
theorem edge_mem_iff (H : (IntervalOp.{u} J).1 ⊗ Δ[1] ⟶ V) :
    yonedaEquiv (MonoidalClosed.curry H) ∈ (locallyConstantAlgebras J q).obj (op ⦋1⦌) ↔
      H ≫ q = fst _ _ ≫ (IntervalOp J).2 ∧
        homVertexEquiv _ _ (ι₀ ≫ H) ∈ (locallyConstantAlgebras J q).obj (op ⦋0⦌) ∧
        homVertexEquiv _ _ (ι₁ ≫ H) ∈ (locallyConstantAlgebras J q).obj (op ⦋0⦌) := by
  rw [mem_iff, mem_iff]
  have h1 := SymmetricMonoidalSanity.edge_mem_funTensor_iff (IntervalOp.{u} J).2 q H
  have h2 : yonedaEquiv (MonoidalClosed.curry H) ∈
      (InfinityCat.fullSubcomplex ((ihom (IntervalOp.{u} J).1).obj V)
        {x | IntervalOp.IsLocallyConstant J ((homVertexEquiv (IntervalOp.{u} J).1 V).symm x)}).obj
          (op ⦋1⦌) ↔ IsLocallyConstant J (ι₀ ≫ H) ∧ IsLocallyConstant J (ι₁ ≫ H) := by
    rw [FullSubcomplexSanity.edge_mem_iff, SymmetricMonoidalSanity.δ_one_yonedaEquiv_curry,
      SymmetricMonoidalSanity.δ_zero_yonedaEquiv_curry]
    simp only [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
  exact (and_congr h1 h2).trans (by tauto)

/-- A simplex of natural transformations over pointed finite sets belongs to the ∞-category as
soon as its vertices do. -/
theorem mem_of_forall_vertex {n : ℕ} (x : ((ihom (IntervalOp.{u} J).1).obj V) _⦋n⦌)
    (hx : ((ihom (IntervalOp.{u} J).1).map q).app _ x =
      ((ihom (IntervalOp.{u} J).1).obj NFin).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
        (homVertexEquiv _ _ (IntervalOp J).2))
    (hv : ∀ i : Fin (n + 1), ((ihom (IntervalOp.{u} J).1).obj V).map
      (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x ∈ (locallyConstantAlgebras J q).obj (op ⦋0⦌)) :
    x ∈ (locallyConstantAlgebras J q).obj (op ⦋n⦌) := by
  have hv' : ∀ f : ⦋0⦌ ⟶ ⦋n⦌, ((ihom (IntervalOp.{u} J).1).obj V).map f.op x ∈
      (locallyConstantAlgebras J q).obj (op ⦋0⦌) := fun f => by
    obtain ⟨i, rfl⟩ := SimplexCategory.exists_eq_const_of_zero f
    exact hv i
  exact ⟨⟨mem_fibre_of_app_eq _ hx, fun f => (vertex_mem_fullSubcomplex_iff _).1 (hv' f).1.2⟩,
    fun f => (vertex_mem_fullSubcomplex_iff _).1 (hv' f).2⟩

/-- The morphisms are the natural transformations over pointed finite sets. -/
theorem nonempty_edge_iff {T T' : (IntervalOp.{u} J).1 ⟶ V}
    (hT : homVertexEquiv _ _ T ∈ (locallyConstantAlgebras J q).obj (op ⦋0⦌))
    (hT' : homVertexEquiv _ _ T' ∈ (locallyConstantAlgebras J q).obj (op ⦋0⦌)) :
    Nonempty (Edge (X := (locallyConstantAlgebras J q : SSet.{u + 1})) ⟨_, hT⟩ ⟨_, hT'⟩) ↔
      ∃ H : (IntervalOp.{u} J).1 ⊗ Δ[1] ⟶ V,
        ι₀ ≫ H = T ∧ ι₁ ≫ H = T' ∧ H ≫ q = fst _ _ ≫ (IntervalOp J).2 := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨H, hH⟩ : ∃ H : (IntervalOp.{u} J).1 ⊗ Δ[1] ⟶ V,
        yonedaEquiv (MonoidalClosed.curry H) = e.edge.1 :=
      ⟨MonoidalClosed.uncurry (yonedaEquiv.symm e.edge.1), by
        rw [MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]⟩
    exact ⟨H, (homVertexEquiv _ _).injective
        ((SymmetricMonoidalSanity.δ_one_yonedaEquiv_curry H).symm.trans
          ((congrArg _ hH).trans (congrArg Subtype.val e.src_eq))),
      (homVertexEquiv _ _).injective
        ((SymmetricMonoidalSanity.δ_zero_yonedaEquiv_curry H).symm.trans
          ((congrArg _ hH).trans (congrArg Subtype.val e.tgt_eq))),
      ((edge_mem_iff (q := q) H).1 (hH ▸ e.edge.2)).1⟩
  · rintro ⟨H, rfl, rfl, hq⟩
    exact ⟨Edge.mk ⟨_, (edge_mem_iff H).2 ⟨hq, hT, hT'⟩⟩
      (Subtype.ext (SymmetricMonoidalSanity.δ_one_yonedaEquiv_curry H))
      (Subtype.ext (SymmetricMonoidalSanity.δ_zero_yonedaEquiv_curry H))⟩

/-- Two objects are equivalent exactly when they are naturally equivalent over pointed finite
sets. -/
theorem exists_invertible_edge_iff {T T' : (IntervalOp.{u} J).1 ⟶ V}
    (hT : homVertexEquiv _ _ T ∈ (locallyConstantAlgebras J q).obj (op ⦋0⦌))
    (hT' : homVertexEquiv _ _ T' ∈ (locallyConstantAlgebras J q).obj (op ⦋0⦌)) :
    (∃ e : Edge (X := (locallyConstantAlgebras J q : SSet.{u + 1})) ⟨_, hT⟩ ⟨_, hT'⟩,
      InfinityCat.IsInvertibleEdge e) ↔ AreNaturallyEquivalentOver q T T' := by
  constructor
  · rintro ⟨e, he⟩
    have he' := he.map (locallyConstantAlgebras J q).ι
    obtain ⟨H, hH⟩ : ∃ H : (IntervalOp.{u} J).1 ⊗ Δ[1] ⟶ V,
        yonedaEquiv (MonoidalClosed.curry H) = e.edge.1 :=
      ⟨MonoidalClosed.uncurry (yonedaEquiv.symm e.edge.1), by
        rw [MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]⟩
    have hmem := (edge_mem_iff (q := q) H).1 (hH ▸ e.edge.2)
    have h₀ : ι₀ ≫ H = T := (homVertexEquiv _ _).injective
      ((SymmetricMonoidalSanity.δ_one_yonedaEquiv_curry H).symm.trans
        ((congrArg _ hH).trans (congrArg Subtype.val e.src_eq)))
    have h₁ : ι₁ ≫ H = T' := (homVertexEquiv _ _).injective
      ((SymmetricMonoidalSanity.δ_zero_yonedaEquiv_curry H).symm.trans
        ((congrArg _ hH).trans (congrArg Subtype.val e.tgt_eq)))
    refine areNaturallyEquivalentOver_of_transformation H h₀ h₁
      (hmem.1.trans (by rw [((mem_iff T).1 hT).1.1])) fun k => ?_
    refine isInvertibleEdge_of_edge_eq ?_
      (he'.map (lift (SSet.const k) (𝟙 _) ≫ (ihom.ev (IntervalOp.{u} J).1).app V))
    change (lift (SSet.const k) (𝟙 _) ≫ (ihom.ev (IntervalOp.{u} J).1).app V).app _ e.edge.1 =
      yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)
    rw [← hH, ← SSet.yonedaEquiv_comp, comp_lift_assoc, comp_const, Category.comp_id]
    refine congrArg yonedaEquiv (Eq.trans ?_
      (congrArg (lift (SSet.const k) (𝟙 Δ[1]) ≫ ·) (MonoidalClosed.uncurry_curry H)))
    rw [MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp]
  · intro h
    obtain ⟨e, he⟩ := exists_invertible_edge_funTensor (p := (IntervalOp.{u} J).2) (q := q)
      (x := ⟨_, hT.1⟩) (y := ⟨_, hT'.1⟩) (by simpa only [Equiv.symm_apply_apply] using h)
    let g : (locallyConstantAlgebras J q : SSet.{u + 1}) _⦋1⦌ := ⟨e.edge.1, e.edge.2,
      mem_fullSubcomplex_of_edge (e.map (FunTensor (IntervalOp.{u} J).2 q).ι)
        ((vertex_mem_fullSubcomplex_iff _).1 hT.2) ((vertex_mem_fullSubcomplex_iff _).1 hT'.2)⟩
    have hs := congrArg Subtype.val e.src_eq
    have ht := congrArg Subtype.val e.tgt_eq
    exact ⟨Edge.mk g (Subtype.ext hs) (Subtype.ext ht), isInvertibleEdge_of_edge_eq
      (f := Edge.mk' g) rfl (isInvertibleEdge_inf_fullSubcomplex g
        (isInvertibleEdge_of_edge_eq (f := e) rfl he))⟩

/-! ### Factorization algebras -/

/-- **Restriction to disks is a functor from the locally constant factorization algebras on the
line**, which have a value on every open subset, to the locally constant algebras on the line. -/
theorem locallyConstantFactorizationAlgebras_le_preimage
    (C : SymmetricMonoidalInfinityCategory.{u + 1}) [IsSymmetricMonoidal C.proj] :
    locallyConstantFactorizationAlgebras (ULift.{u + 1} ℝ) 1 C ≤
      (locallyConstantAlgebras univ C.proj).preimage
        ((MonoidalClosed.pre (OpenSubsets.opens OpenSubsets.line)).app C.total) := by
  rintro ⟨n⟩ x hx
  induction n using SimplexCategory.rec with | _ n
  refine mem_of_forall_vertex _ ?_ fun i => ?_
  · obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx.1.1
    obtain rfl : f = SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 := Subsingleton.elim _ _
    exact congrArg (((MonoidalClosed.pre (OpenSubsets.opens OpenSubsets.line)).app NFin).app _)
      hf.symm
  · exact (mem_iff (OpenSubsets.opens OpenSubsets.line ≫ (homVertexEquiv _ C.total).symm
      (((ihom _).obj C.total).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x))).2
        (OpenSubsets.isSymMonFunctor_line (hx.2 _))

/-- **A constructible factorization algebra on `[-1, 1]`**, stratified by its end points, restricts
to an object on `[-1, 1]`. -/
theorem constructible_mem {C : SymmetricMonoidalInfinityCategory.{u + 1}}
    [IsSymmetricMonoidal C.proj] {A : nerve (OpenFam (ULift.{u + 1} (Icc (-1 : ℝ) 1))) ⟶ C.total}
    (hA : IsConstructibleFactorizationAlgebra 2 OpenSubsets.endPoints C A) :
    homVertexEquiv _ _ (OpenSubsets.opens Homeomorph.ulift ≫ A) ∈
      (locallyConstantAlgebras (Icc (-1 : ℝ) 1) C.proj).obj (op ⦋0⦌) :=
  (mem_iff _).2 (OpenSubsets.isSymMonFunctor_constructible hA)

/-! ### Examples -/

section Examples

attribute [local instance] TypeProd.isSymmetricMonoidal_proj

/-- In sets with disjoint unions, the sets of connected components are an object on every `J`. -/
theorem components_mem (J : Set ℝ) : homVertexEquiv _ _ (IntervalOp.components J) ∈
    (locallyConstantAlgebras J TypeFam.proj).obj (op ⦋0⦌) :=
  (mem_iff _).2 (isAlgebra_components J).2

/-- In sets with products, the labellings of the components by a monoid that need not be
commutative are an object on every `J`. -/
theorem firstLabel_mem (S : Type) (J : Set ℝ) : homVertexEquiv _ _ (firstLabel S J) ∈
    (locallyConstantAlgebras J TypeProd.proj).obj (op ⦋0⦌) :=
  (mem_iff _).2 (isAlgebra_firstLabel S J).2

/-- In sets with products, the sets of end points that lie in `U` are an object on `[-1, 1]`, given
by a constructible factorization algebra. -/
theorem ends_mem :
    IsConstructibleFactorizationAlgebra 2 OpenSubsets.endPoints setsCategory
        (finitePoints OpenSubsets.ends).algebra ∧
      homVertexEquiv _ _
          (OpenSubsets.opens Homeomorph.ulift ≫ (finitePoints OpenSubsets.ends).algebra) ∈
        (locallyConstantAlgebras (Icc (-1 : ℝ) 1) TypeProd.proj).obj (op ⦋0⦌) :=
  ⟨OpenSubsets.isConstructibleFactorizationAlgebra_ends,
    constructible_mem (C := setsCategory) OpenSubsets.isConstructibleFactorizationAlgebra_ends⟩

/-- **In sets an object on the line is a monoid.**  The points of its value at the line have exactly
one structure of a monoid such that the inclusion `f` of intervals in the line, listed in their
order, is the product.  Here `p i` is the inclusion of the interval of index `i` alone. -/
theorem existsUnique_monoid {F : Fam.{0} (univ : Set ℝ) ⥤ TypeProd}
    (hF : homVertexEquiv _ _ (nerveMap F) ∈
      (locallyConstantAlgebras univ TypeProd.proj).obj (op ⦋0⦌)) :
    ∃! _m : Monoid (TypeProd.noMember ⟶ F.obj LineMonoids.line),
      ∀ X : Fam.{0} univ, (∀ i, IsBasic univ (X.mem i)) →
        (∀ i j, i < j → ∀ x ∈ X.mem i, ∀ y ∈ X.mem j, x < y) →
        ∀ (f : X ⟶ LineMonoids.line) (p : Fin X.card → (X ⟶ LineMonoids.line)),
          (∀ i, f.down.1 i = some (0 : Fin 1)) →
          (∀ i j, (p i).down.1 j = some (0 : Fin 1) ↔ j = i) → ∀ x : TypeProd.noMember ⟶ F.obj X,
            x ≫ F.map f = (List.ofFn fun i => x ≫ F.map (p i)).prod := by
  obtain ⟨m, h, h'⟩ := LineMonoids.existsUnique_monoid ((mem_iff _).1 hF).1 ((mem_iff _).1 hF).2
  exact ⟨m, fun X hX hlt => h X ⟨hX, hlt⟩, fun m' hm' => h' m' fun X hX => hm' X hX.1 hX.2⟩

/-- **Every monoid is that of an object on the line.** -/
theorem exists_mem_of_monoid (A : Type) [Monoid A] :
    ∃ F : Fam.{0} (univ : Set ℝ) ⥤ TypeProd, homVertexEquiv _ _ (nerveMap F) ∈
        (locallyConstantAlgebras univ TypeProd.proj).obj (op ⦋0⦌) ∧
      ∃ e : (TypeProd.noMember ⟶ F.obj LineMonoids.line) ≃ A,
        ∀ X : Fam.{0} univ, (∀ i, IsBasic univ (X.mem i)) →
          (∀ i j, i < j → ∀ x ∈ X.mem i, ∀ y ∈ X.mem j, x < y) →
          ∀ (f : X ⟶ LineMonoids.line) (p : Fin X.card → (X ⟶ LineMonoids.line)),
            (∀ i, f.down.1 i = some (0 : Fin 1)) →
            (∀ i j, (p i).down.1 j = some (0 : Fin 1) ↔ j = i) → ∀ x : TypeProd.noMember ⟶ F.obj X,
              e (x ≫ F.map f) = (List.ofFn fun i => e (x ≫ F.map (p i))).prod := by
  obtain ⟨F, hF, hF', e, he⟩ := LineMonoids.exists_monoidAlgebra A
  exact ⟨F, (mem_iff _).2 ⟨hF, hF'⟩, e, fun X hX hlt => he X ⟨hX, hlt⟩⟩

/-- In truth values "`U` is not empty" is an object on `[-1, 1]`. -/
theorem nonempty_mem :
    homVertexEquiv _ _ (ofPred (fun U : Set ℝ => U.Nonempty) fun _ _ h hU => hU.mono h) ∈
      (locallyConstantAlgebras (Icc (-1 : ℝ) 1) PropFam.proj.{1}).obj (op ⦋0⦌) :=
  (mem_iff _).2 isModulePair_ofPred_nonempty.2.1.2

/-- In truth values "`-1 ∈ U`" is an object on `[-1, 1]`. -/
theorem left_mem :
    homVertexEquiv _ _ (ofPred (fun U : Set ℝ => (-1 : ℝ) ∈ U) fun _ _ h hU => h hU) ∈
      (locallyConstantAlgebras (Icc (-1 : ℝ) 1) PropFam.proj.{1}).obj (op ⦋0⦌) :=
  (mem_iff _).2 isAlgebra_ofPred_left.2

/-- "`0 ∈ U`" on the line takes disjoint unions to disjunctions and is not an object, since it is
not locally constant. -/
theorem zero_mem_notMem :
    homVertexEquiv _ _ (ofPred (fun U : Set ℝ => (0 : ℝ) ∈ U) fun _ _ h hU => h hU) ∈
        (FunTensor (IntervalOp.{0} univ).2 PropFam.proj.{1}).obj (op ⦋0⦌) ∧
      homVertexEquiv _ _ (ofPred (fun U : Set ℝ => (0 : ℝ) ∈ U) fun _ _ h hU => h hU) ∉
        (locallyConstantAlgebras univ PropFam.proj.{1}).obj (op ⦋0⦌) :=
  ⟨homVertexEquiv_mem_funTensor isSymMonFunctor_ofPred_zero_mem, fun h =>
    IntervalLocallyConstantSanity.not_isLocallyConstant_ofPred_zero_mem ((mem_iff _).1 h).2⟩

/-- The constant value "true" on the line is locally constant and is not an object, since it does
not take the empty set to "false", the unit. -/
theorem true_notMem :
    IsLocallyConstant.{0} univ (ofPred (fun _ : Set ℝ => True) fun _ _ _ h => h) ∧
      homVertexEquiv _ _ (ofPred (fun _ : Set ℝ => True) fun _ _ _ h => h) ∉
        (locallyConstantAlgebras univ PropFam.proj.{1}).obj (op ⦋0⦌) :=
  ⟨IntervalLocallyConstantSanity.isLocallyConstant_ofPred_true.1, fun h =>
    not_isSymMonFunctor_ofPred_true ((mem_iff _).1 h).1⟩

/-! ### Morphisms in truth values -/

section Pred

variable {φ ψ : Set ℝ → Prop} {hφ : ∀ ⦃U W : Set ℝ⦄, U ⊆ W → φ U → φ W}
  {hψ : ∀ ⦃U W : Set ℝ⦄, U ⊆ W → ψ U → ψ W}

/-- The natural transformation of an implication between two properties. -/
def predHom (h : ∀ U, IsDiscLike J U → φ U → ψ U) :
    Fam.predFunctor (J := J) φ hφ ⟶ Fam.predFunctor ψ hψ where
  app X := ⟨some, fun a b hab ha => by
    obtain rfl := Option.some.inj hab
    exact h _ (X.down.2 a).2 ha⟩
  naturality X Y f := Subtype.ext (funext fun a => by
    change (f.down.1 a).bind some = f.down.1 a
    cases f.down.1 a <;> rfl)

/-- In truth values there is a morphism from the object of a property to the object of another
exactly when the first implies the second. -/
theorem nonempty_edge_ofPred_iff
    (hT : homVertexEquiv _ _ (ofPred φ hφ) ∈
      (locallyConstantAlgebras J PropFam.proj.{1}).obj (op ⦋0⦌))
    (hT' : homVertexEquiv _ _ (ofPred ψ hψ) ∈
      (locallyConstantAlgebras J PropFam.proj.{1}).obj (op ⦋0⦌)) :
    Nonempty (Edge (X := (locallyConstantAlgebras J PropFam.proj.{1} : SSet.{1}))
      ⟨_, hT⟩ ⟨_, hT'⟩) ↔ ∀ U, IsDiscLike J U → φ U → ψ U := by
  constructor
  · rintro he U hU hφU
    obtain ⟨H, h₀, h₁, hq⟩ := (nonempty_edge_iff hT hT').1 he
    have hs : (nerve PropFam.{1}).δ 1 (yonedaEquiv (lift (SSet.const (pt hU)) (𝟙 Δ[1]) ≫ H)) =
        ComposableArrows.mk₀ (PropFam.of.{1} fun _ : Fin 1 => φ U) :=
      (δ_one_component H _).trans (by rw [h₀]; rfl)
    have ht : (nerve PropFam.{1}).δ 0 (yonedaEquiv (lift (SSet.const (pt hU)) (𝟙 Δ[1]) ≫ H)) =
        ComposableArrows.mk₀ (PropFam.of.{1} fun _ : Fin 1 => ψ U) :=
      (δ_zero_component H _).trans (by rw [h₁]; rfl)
    have hp : PropFam.proj.{1}.app _ (yonedaEquiv (lift (SSet.const (pt hU)) (𝟙 Δ[1]) ≫ H)) =
        ComposableArrows.mk₁ (𝟙 (FinPtd.of.{1} 1)) := by
      have h := component_comp H PropFam.proj.{1} (pt hU)
      rw [hq] at h
      exact h.symm.trans ((component_fst_comp (IntervalOp J).2 (pt hU)).trans
        (ComposableArrows.ext₁ rfl rfl rfl))
    obtain ⟨X, Y, f, hf⟩ := ComposableArrows.mk₁_surjective
      (yonedaEquiv (lift (SSet.const (pt hU)) (𝟙 Δ[1]) ≫ H))
    rw [hf] at hs ht hp
    obtain rfl : X = PropFam.of fun _ : Fin 1 => φ U :=
      congrArg (fun s : ComposableArrows PropFam.{1} 0 => s.obj 0) hs
    obtain rfl : Y = PropFam.of fun _ : Fin 1 => ψ U :=
      congrArg (fun s : ComposableArrows PropFam.{1} 0 => s.obj 0) ht
    obtain ⟨_, _, h3⟩ := (mk₁_eq_mk₁_iff _ _).1
      ((nerveMap_app_mk₁ PropFam.index f).symm.trans hp)
    exact f.2 (0 : Fin 1) (0 : Fin 1) (congrFun h3 (0 : Fin 1)) hφU
  · intro h
    refine (nonempty_edge_iff hT hT').2 ⟨nerveHomotopy (predHom (hφ := hφ) (hψ := hψ) h),
      ι₀_nerveHomotopy _, ι₁_nerveHomotopy _, ?_⟩
    have hw : Functor.whiskerRight (predHom (hφ := hφ) (hψ := hψ) h) PropFam.index =
        𝟙 (Fam.index J) := by
      ext X
      rfl
    exact (nerveHomotopy_comp_nerveMap_eq_whiskerRight _ PropFam.index).trans
      ((congrArg nerveHomotopy hw).trans (nerveHomotopy_id _))

end Pred

/-- Morphisms need not be invertible: on `[-1, 1]` there is one from "`-1 ∈ U`" to "`U` is not
empty" and none back. -/
theorem exists_nonempty_edge_isEmpty_edge :
    ∃ (hT : homVertexEquiv _ _ (ofPred (fun U : Set ℝ => (-1 : ℝ) ∈ U) fun _ _ h hU => h hU) ∈
        (locallyConstantAlgebras (Icc (-1 : ℝ) 1) PropFam.proj.{1}).obj (op ⦋0⦌))
      (hT' : homVertexEquiv _ _ (ofPred (fun U : Set ℝ => U.Nonempty) fun _ _ h hU => hU.mono h) ∈
        (locallyConstantAlgebras (Icc (-1 : ℝ) 1) PropFam.proj.{1}).obj (op ⦋0⦌)),
      Nonempty (Edge (X := (locallyConstantAlgebras (Icc (-1 : ℝ) 1) PropFam.proj.{1} : SSet.{1}))
          ⟨_, hT⟩ ⟨_, hT'⟩) ∧
        IsEmpty (Edge (X := (locallyConstantAlgebras (Icc (-1 : ℝ) 1) PropFam.proj.{1} : SSet.{1}))
          ⟨_, hT'⟩ ⟨_, hT⟩) := by
  refine ⟨left_mem, nonempty_mem, (nonempty_edge_ofPred_iff _ _).2 fun U _ hU => ⟨_, hU⟩,
    not_nonempty_iff.1 fun h => ?_⟩
  have hU := (nonempty_edge_ofPred_iff nonempty_mem left_mem).1 h (Ioo 0 1)
    (isBasic_Icc_iff.2 (Or.inr (Or.inl ⟨0, 1, by norm_num, by norm_num, le_rfl, rfl⟩))).isDiscLike
    ⟨1 / 2, by norm_num, by norm_num⟩
  exact absurd hU.1 (by norm_num)

end Examples

/-! ### The final symmetric monoidal ∞-category -/

/-- In the final symmetric monoidal ∞-category the locally constant algebras form a point: the
structure map and its identities. -/
theorem locallyConstantAlgebras_id (J : Set ℝ) :
    locallyConstantAlgebras J (𝟙 NFin.{u + 1}) =
      Subcomplex.ofSimplex (homVertexEquiv _ _ (IntervalOp.{u} J).2) := by
  have hf : fibre ((ihom (IntervalOp.{u} J).1).map (𝟙 NFin.{u + 1}))
      (homVertexEquiv _ _ (IntervalOp.{u} J).2) =
        Subcomplex.ofSimplex (homVertexEquiv _ _ (IntervalOp.{u} J).2) := by
    rw [(ihom (IntervalOp.{u} J).1).map_id]
    rfl
  refine le_antisymm (inf_le_left.trans (inf_le_left.trans hf.le)) ?_
  rw [Subcomplex.ofSimplex_le_iff]
  exact (mem_iff _).2 ⟨⟨Category.comp_id _, fun _ _ => isCoCartesianEdge_id _⟩, fun U U' h =>
    isInvertibleEdge_of_edge_eq (f := nerve.edgeMk (𝟙 (FinPtd.of.{u + 1} 1)))
      (ComposableArrows.ext₁ rfl rfl rfl) (isInvertibleEdge_edgeMk_of_isIso _)⟩

end LocallyConstantAlgebrasSanity

end ComparisonTheorems.IntervalAlgebra
