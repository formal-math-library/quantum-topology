import Canon.FactorizationHomology.BFramedAlgebra
import Canon.FactorizationHomology.Models.BFramedAlgebra
import Canon.InfinityCat.SymmetricMonoidal.Sanity
import Canon.Lemmas.FactorizationHomology.BFramedLine
import Canon.Lemmas.InfinityCat.OperadicNerveCells
import Canon.Lemmas.InfinityCat.SymmetricMonoidal

/-!
# Tests for algebras over `B`-framed disks

* The disks are an algebra in themselves, pointed finite sets receive the terminal algebra, and
  algebras are carried along symmetric monoidal functors.
* "Having a point" is an algebra in truth values.  The invariant "true" is only a map of
  ∞-operads and is no algebra, a constant map is none, and there is none in a coCartesian
  fibration without the Segal condition.
* A commutative monoid `A` is an algebra in sets: its value at a disk is `A`, at two disks
  `A × A`, at the empty manifold a point, and an embedding of two disks in one adds.
* The objects of `diskAlgebras` are the algebras and its morphisms are the transformations
  over pointed finite sets; it is an ∞-category.
-/

namespace FactorizationHomology.BFrMfld

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat Bundle Topology

variable {n : ℕ} {B : Type} [TopologicalSpace B] {E : B → Type} [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  {V W : SSet.{1}} {q : V ⟶ NFin.{1}} {q' : W ⟶ NFin.{1}}

/-! ### Algebras -/

/-- The disks are an algebra in themselves. -/
theorem isDiskAlgebra_id : IsDiskAlgebra n E (diskOp n E).2 (𝟙 _) :=
  ⟨isSymmetricMonoidal_diskOp n E, Category.id_comp _, fun _ he => he⟩

/-- The terminal algebra. -/
theorem isDiskAlgebra_proj : IsDiskAlgebra n E (𝟙 NFin.{1}) (diskOp n E).2 :=
  ⟨isSymmetricMonoidal_id, Category.comp_id _, fun _ _ => isCoCartesianEdge_id _⟩

/-- A symmetric monoidal functor carries algebras to algebras. -/
theorem IsDiskAlgebra.comp {A : (diskOp n E).1 ⟶ V} {G : V ⟶ W} (h : IsDiskAlgebra n E q A)
    (hq' : IsSymmetricMonoidal q') (hG : IsSymMonFunctor q q' G) :
    IsDiskAlgebra n E q' (A ≫ G) :=
  ⟨hq', by rw [Category.assoc, hG.1, h.2.1], fun e he => hG.2 _ (h.2.2 e he)⟩

/-- An algebra sends an object of the disks over `⟨k⟩` to one of `V` over `⟨k⟩`. -/
theorem IsDiskAlgebra.proj_app {A : (diskOp n E).1 ⟶ V} (h : IsDiskAlgebra n E q A)
    (v : (diskOp n E).1 _⦋0⦌) : q.app _ (A.app _ v) = (diskOp n E).2.app _ v :=
  congrArg (fun φ => φ.app (op ⦋0⦌) v) h.2.1

/-- A constant map is not an algebra. -/
theorem not_isDiskAlgebra_const (k : ℕ) :
    ¬ IsDiskAlgebra n E (𝟙 NFin.{1}) (SSet.const (NFin.pt k)) := by
  intro h
  have key : ∀ v : (diskOp n E).1 _⦋0⦌, NFin.pt.{1} k = (diskOp n E).2.app _ v := fun v =>
    ((const_app_zero (X := (diskOp n E).1) (NFin.pt k) v).symm.trans
      (congrArg (fun φ : (diskOp n E).1 ⟶ NFin.{1} => φ.app (op ⦋0⦌) v) h.2.1))
  have := isEmpty_empty (n := n) (E := E)
  have h1 : NFin.pt.{1} k = NFin.pt 1 :=
    (key ⟨OperadicNerve.vertex (OperadicNerve.Fam.singleObj (points n E) continuous_comp
      (empty n E)), (vertex_mem_diskSubcomplex_iff _).2 fun _ => isDiskUnion_of_isEmpty _⟩).trans
      (OperadicNerve.proj_app_vertex _)
  let X : MfldFam n E := ⟨0, Fin.elim0⟩
  have h0 : NFin.pt.{1} k = NFin.pt 0 :=
    (key ⟨OperadicNerve.vertex X, (vertex_mem_diskSubcomplex_iff X).2 fun i => i.elim0⟩).trans
      (OperadicNerve.proj_app_vertex X)
  exact absurd (NFin.pt_injective (h1.symm.trans h0)) (by decide)

/-- "Having a point" is an algebra in truth values. -/
theorem isDiskAlgebra_nonempty : IsDiskAlgebra n E PropFam.proj.{1} (nonemptyMap n E) :=
  ⟨PropFam.isSymmetricMonoidal_proj, isSymMonFunctor_nonemptyMap n E⟩

/-- The invariant "true" is a map of ∞-operads. -/
theorem isOperadMap_trueMap : IsOperadMap (diskOp n E).2 PropFam.proj.{1} (trueMap n E) :=
  isOperadMap_true n E

/-- The invariant "true" is no algebra: the unit of truth values is "false". -/
theorem not_isDiskAlgebra_true : ¬ IsDiskAlgebra n E PropFam.proj.{1} (trueMap n E) := by
  intro h
  have hE := isEmpty_empty (n := n) (E := E)
  have : IsEmpty ((points n E).obj (empty n E)) := hE
  have hm : OperadicNerve.edge (OperadicNerve.Fam.Hom.ofEmpty (U := points n E)
      (hC := continuous_comp)
      (OperadicNerve.Fam.singleObj (points n E) continuous_comp (empty n E))) ∈
        (diskSubcomplex n E).obj (op ⦋1⦌) :=
    edge_mem_diskSubcomplex _ (fun i => i.elim0) fun _ => isDiskUnion_of_isEmpty _
  have h1 := h.2.2 ⟨_, hm⟩ (OperadicNerve.isCoCartesianEdge_memberSubcomplex IsDiskUnion ⟨_, hm⟩
    (OperadicNerve.isCoCartesianEdge_edge_of_isEmpty this
      (fun Z => nonempty_unique_hom_of_isEmpty (empty n E) Z) _))
  change IsCoCartesianEdge PropFam.proj
    ((OperadicNerve.ofInvariant (fun _ : BFrMfld n E => True) fun _ _ _ h => h).app _
      (OperadicNerve.edge _)) at h1
  erw [OperadicNerve.ofInvariant_app_edge, PropFam.isCoCartesianEdge_iff] at h1
  obtain ⟨i, -⟩ := (h1 (0 : Fin 1)).1 trivial
  exact i.elim0

/-- There is no algebra in a coCartesian fibration without the Segal condition, although there
is a map over pointed finite sets that preserves coCartesian edges. -/
theorem not_isDiskAlgebra_elements :
    ¬ IsDiskAlgebra n E (V := nerve ((Functor.const FinPtd.{1}).obj (ULift.{1} Bool)).Elements)
      (nerveMap (CategoryOfElements.π _)) (elementsMap n E) := fun h =>
  SymmetricMonoidalSanity.isCoCartesianFibration_and_not_isSymmetricMonoidal_const.2 h.1

/-- A commutative monoid is an algebra in sets with the cartesian product. -/
theorem isDiskAlgebra_monoid (A : Type) [AddCommMonoid A] :
    IsDiskAlgebra n E TypeProd.proj ((diskSubcomplex n E).ι ≫ monoidMap n E A) :=
  ⟨TypeProd.isSymmetricMonoidal_proj, isSymMonFunctor_monoidMap n E A⟩

/-- The value of the algebra of a monoid at a connected manifold is the monoid. -/
theorem exists_equiv_monoid (A : Type) [AddCommMonoid A] (M : BFrMfld n E)
    [ConnectedSpace M.carrier] :
    ∃ T : Type, (monoidMap n E A).app _ (OperadicNerve.pt (points n E) continuous_comp M) =
      nerveEquiv.symm (TypeProd.single.obj T) ∧ Nonempty (T ≃ A) :=
  have : Unique (ConnectedComponents M.carrier) :=
    @uniqueOfSubsingleton _ inferInstance
      (ConnectedComponents.mk (Classical.arbitrary M.carrier))
  ⟨_, monoidMap_app_pt A M, ⟨Finsupp.uniqueEquiv default⟩⟩

/-- Its value at the empty manifold is a point, the unit. -/
theorem exists_unique_monoid_empty (A : Type) [AddCommMonoid A] :
    ∃ T : Type, (monoidMap n E A).app _
        (OperadicNerve.pt (points n E) continuous_comp (empty n E)) =
      nerveEquiv.symm (TypeProd.single.obj T) ∧ Nonempty (Unique T) :=
  have : IsEmpty (empty n E).carrier := isEmpty_empty
  have : IsEmpty (ConnectedComponents (empty n E).carrier) :=
    ⟨fun c => isEmptyElim (ConnectedComponents.surjective_coe c).choose⟩
  ⟨_, monoidMap_app_pt A _, ⟨@uniqueOfSubsingleton _ inferInstance 0⟩⟩

/-- The two components of a disjoint union of two connected manifolds. -/
theorem bijective_components_two (M N : BFrMfld n E) [ConnectedSpace M.carrier]
    [ConnectedSpace N.carrier] (x : M.carrier) (y : N.carrier) :
    Function.Bijective ![(ConnectedComponents.mk (Sum.inl x) :
      ConnectedComponents (sum M N).carrier), ConnectedComponents.mk (Sum.inr y)] := by
  refine ⟨fun i j h => ?_, fun c => ?_⟩
  · have hc : Continuous (Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1) :
        (sum M N).carrier → Fin 2) :=
      Continuous.sumElim continuous_const continuous_const
    have h' := congrArg hc.connectedComponentsLift h
    have key : ∀ i : Fin 2, hc.connectedComponentsLift (![(ConnectedComponents.mk (Sum.inl x) :
        ConnectedComponents (sum M N).carrier), ConnectedComponents.mk (Sum.inr y)] i) = i := by
      intro i
      fin_cases i <;> rfl
    exact (key i).symm.trans (h'.trans (key j))
  · obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    rcases z with a | a
    · exact ⟨0, congrArg (fun t => (components n E).map (inl M N) t)
        (Subsingleton.elim (ConnectedComponents.mk x) (ConnectedComponents.mk a))⟩
    · exact ⟨1, congrArg (fun t => (components n E).map (inr M N) t)
        (Subsingleton.elim (ConnectedComponents.mk y) (ConnectedComponents.mk a))⟩

/-- The pushforward of a function on two points to a point adds the two values. -/
theorem mapDomain_apply_of_bijective_two {X Y A : Type*} [AddCommMonoid A] [Subsingleton Y]
    {a : Fin 2 → X} (ha : Function.Bijective a) (f : X → Y) (c : X →₀ A) (t : Y) :
    Finsupp.mapDomain f c t = c (a 0) + c (a 1) := by
  classical
  have hc : c = Finsupp.single (a 0) (c (a 0)) + Finsupp.single (a 1) (c (a 1)) := by
    refine Finsupp.ext fun x => ?_
    obtain ⟨i, rfl⟩ := ha.2 x
    fin_cases i <;> simp [ha.1.eq_iff]
  conv_lhs => rw [hc]
  rw [Finsupp.mapDomain_add, Finsupp.add_apply, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single, Subsingleton.elim (f (a 0)) t, Subsingleton.elim (f (a 1)) t,
    Finsupp.single_eq_same, Finsupp.single_eq_same]

/-- Two connected manifolds go to `A × A`, and a morphism from their disjoint union to a
connected manifold adds. -/
theorem exists_app_edge_eq_add (A : Type) [AddCommMonoid A] (M N P : BFrMfld n E)
    [ConnectedSpace M.carrier] [ConnectedSpace N.carrier] [ConnectedSpace P.carrier]
    (g : sum M N ⟶ P) :
    ∃ (e : (ConnectedComponents (sum M N).carrier →₀ A) ≃ A × A)
      (e' : (ConnectedComponents P.carrier →₀ A) ≃ A)
      (f : (ConnectedComponents (sum M N).carrier →₀ A) → ConnectedComponents P.carrier →₀ A),
      (∀ c, e' (f c) = (e c).1 + (e c).2) ∧
      (monoidMap n E A).app _ (OperadicNerve.edge
          (OperadicNerve.Fam.Hom.ofIndexed (U := points n E) (hC := continuous_comp)
            (X := OperadicNerve.Fam.singleObj _ _ (sum M N))
            (Y := OperadicNerve.Fam.singleObj _ _ P) id (fun _ => g)
            (fun _ => injective_points_map g)
            fun i i' h => absurd (Subsingleton.elim (α := Fin 1) i i') h.ne)) =
        ComposableArrows.mk₁ (TypeProd.single.map (↾f)) := by
  classical
  obtain ⟨x⟩ := (inferInstance : Nonempty M.carrier)
  obtain ⟨y⟩ := (inferInstance : Nonempty N.carrier)
  obtain ⟨z⟩ := (inferInstance : Nonempty P.carrier)
  have : Unique (ConnectedComponents P.carrier) :=
    @uniqueOfSubsingleton _ inferInstance (ConnectedComponents.mk z)
  have ha := bijective_components_two M N x y
  refine ⟨((Finsupp.domCongr (Equiv.ofBijective _ ha).symm).toEquiv.trans
      Finsupp.equivFunOnFinite).trans (piFinTwoEquiv fun _ => A),
    Finsupp.uniqueEquiv default, Finsupp.mapDomain ((components n E).map g), fun c => ?_, ?_⟩
  · exact mapDomain_apply_of_bijective_two ha _ c (default : ConnectedComponents P.carrier)
  · refine (congrArg ((nerveMap (TypeProd.free A)).app (op ⦋1⦌))
      (OperadicNerve.toNerve_app_edge (isConstantOnEdges_components n E) _)).trans ?_
    refine (nerveMap_app_mk₁ _ _).trans ?_
    refine congrArg ComposableArrows.mk₁ ((congrArg (TypeProd.free A).map
      (?_ : _ = TypeFam.single.map ((components n E).map g))).trans
        (TypeProd.free_map_single_map A _))
    refine TypeFam.hom_ext ?_ ?_ <;> rfl

/-! ### Framed disks -/

instance (m : ℕ) : ConnectedSpace (pointLine (n := m) PUnit.unit
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin m)))).carrier :=
  inferInstanceAs (ConnectedSpace (EuclideanSpace ℝ (Fin m)))

/-- The two half lines embed two framed lines in one, so the addition is attained. -/
theorem exists_hom_two_lines :
    Nonempty (sum (pointLine (n := 1) PUnit.unit (ContinuousLinearEquiv.refl ℝ _))
        (pointLine PUnit.unit (ContinuousLinearEquiv.refl ℝ _)) ⟶
      pointLine (n := 1) PUnit.unit (ContinuousLinearEquiv.refl ℝ _)) :=
  let ⟨k, _⟩ := exists_desc (halfLineHom PUnit.unit 1 (by norm_num))
    (halfLineHom PUnit.unit (-1) (by norm_num)) SmoothMfld.disjoint_range_halfLine
  ⟨k⟩

/-- Over a point with the trivial bundle an algebra is a symmetric monoidal functor from the
framed disks: an `E_m`-algebra. -/
theorem isDiskAlgebra_framed_iff (m : ℕ) (hq : IsSymmetricMonoidal q)
    (A : (framedDiskOp m).1 ⟶ V) :
    IsDiskAlgebra m (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin m))) q A ↔
      IsSymMonFunctor (framedDiskOp m).2 q A :=
  ⟨fun h => h.2, fun h => ⟨hq, h⟩⟩

/-- The integers are such an algebra in sets, with value `ℤ` at the standard framed disk. -/
theorem exists_framed_algebra_int (m : ℕ) :
    ∃ A : (framedDiskOp m).1 ⟶ nerve TypeProd,
      IsDiskAlgebra m (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin m))) TypeProd.proj A ∧
      ∃ (S : (framedDiskOp m).1 _⦋0⦌) (T : Type),
        S.1 = OperadicNerve.pt _ continuous_comp
            (pointLine (n := m) PUnit.unit (ContinuousLinearEquiv.refl ℝ _)) ∧
          A.app _ S = nerveEquiv.symm (TypeProd.single.obj T) ∧ Nonempty (T ≃ ℤ) := by
  refine ⟨_, isDiskAlgebra_monoid ℤ, ⟨OperadicNerve.pt _ continuous_comp
      (pointLine (n := m) PUnit.unit (ContinuousLinearEquiv.refl ℝ _)),
    (vertex_mem_diskSubcomplex_iff _).2 fun _ =>
      (⟨1, fun _ => 𝟙 (SmoothMfld.euclidean m),
        fun a b h => absurd (Subsingleton.elim a b) h,
        Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨0, x, rfl⟩⟩ :
        IsDiskUnion (pointLine (n := m) PUnit.unit (ContinuousLinearEquiv.refl ℝ _)))⟩, ?_⟩
  obtain ⟨T, hT, hA⟩ := exists_equiv_monoid ℤ
    (pointLine (n := m) PUnit.unit (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin m))))
  exact ⟨T, rfl, hT, hA⟩

/-! ### The ∞-category of algebras -/

/-- The objects are the algebras. -/
theorem vertex_mem_diskAlgebras_iff [hq : IsSymmetricMonoidal q] (A : (diskOp n E).1 ⟶ V) :
    homVertexEquiv _ _ A ∈ (diskAlgebras n E q).obj (op ⦋0⦌) ↔ IsDiskAlgebra n E q A :=
  (SymmetricMonoidalSanity.vertex_mem_funTensor_iff _ _ A).trans
    ⟨fun h => ⟨hq, h⟩, fun h => h.2⟩

/-- The morphisms are the transformations over pointed finite sets between algebras. -/
theorem edge_mem_diskAlgebras_iff [hq : IsSymmetricMonoidal q]
    (H : (diskOp n E).1 ⊗ Δ[1] ⟶ V) :
    SSet.yonedaEquiv (MonoidalClosed.curry H) ∈ (diskAlgebras n E q).obj (op ⦋1⦌) ↔
      H ≫ q = fst _ Δ[1] ≫ (diskOp n E).2 ∧ IsDiskAlgebra n E q (ι₀ ≫ H) ∧
        IsDiskAlgebra n E q (ι₁ ≫ H) :=
  (SymmetricMonoidalSanity.edge_mem_funTensor_iff _ _ H).trans
    ⟨fun h => ⟨h.1, ⟨hq, h.2.1⟩, hq, h.2.2⟩, fun h => ⟨h.1, h.2.1.2, h.2.2.2⟩⟩

/-- The algebras form an ∞-category. -/
theorem quasicategory_diskAlgebras [IsSymmetricMonoidal q] :
    Quasicategory (diskAlgebras n E q : SSet.{1}) :=
  SymmetricMonoidalSanity.quasicategory_funTensor _ _

/-- "Having a point" is an object and "true" is none. -/
theorem nonempty_mem_and_true_notMem :
    letI := PropFam.isSymmetricMonoidal_proj.{1}
    homVertexEquiv _ _ (nonemptyMap n E) ∈
        (diskAlgebras n E PropFam.proj.{1}).obj (op ⦋0⦌) ∧
      homVertexEquiv _ _ (trueMap n E) ∉
        (diskAlgebras n E PropFam.proj.{1}).obj (op ⦋0⦌) :=
  letI := PropFam.isSymmetricMonoidal_proj.{1}
  ⟨(vertex_mem_diskAlgebras_iff _).2 isDiskAlgebra_nonempty,
    fun h => not_isDiskAlgebra_true ((vertex_mem_diskAlgebras_iff _).1 h)⟩

/-- The constant transformation of an algebra is a morphism. -/
theorem const_mem_diskAlgebras [IsSymmetricMonoidal q] {A : (diskOp n E).1 ⟶ V}
    (h : IsDiskAlgebra n E q A) :
    SSet.yonedaEquiv (MonoidalClosed.curry (fst (diskOp n E).1 Δ[1] ≫ A)) ∈
      (diskAlgebras n E q).obj (op ⦋1⦌) :=
  SymmetricMonoidalSanity.yonedaEquiv_curry_fst_comp_mem_funTensor _ _ _ h.2

/-- The terminal algebra has no morphism but the identity: a natural transformation of pointed
finite sets that gives one is the identity at `⟨1⟩`. -/
theorem app_one_eq_id_of_mem_diskAlgebras :
    ∀ η : 𝟭 FinPtd.{1} ⟶ 𝟭 FinPtd.{1},
      SSet.yonedaEquiv (MonoidalClosed.curry
          ((diskOp n E).2 ▷ Δ[1] ≫ nerveHomotopy η)) ∈
        (diskAlgebras n E (𝟙 NFin.{1})).obj (op ⦋1⦌) →
      η.app (FinPtd.of 1) = 𝟙 (FinPtd.of.{1} 1) := by
  intro η h
  have h' := (Category.comp_id _).symm.trans ((edge_mem_diskAlgebras_iff _).1 h).1
  have := isEmpty_empty (n := n) (E := E)
  let v : (diskOp n E).1 _⦋0⦌ :=
    ⟨OperadicNerve.vertex (OperadicNerve.Fam.singleObj (points n E) continuous_comp (empty n E)),
      (vertex_mem_diskSubcomplex_iff _).2 fun _ => isDiskUnion_of_isEmpty _⟩
  have hv : (diskOp n E).2.app _ v = NFin.pt 1 := OperadicNerve.proj_app_vertex _
  have h1 := congrArg (fun φ => SSet.yonedaEquiv
    (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 Δ[1]) ≫ φ)) h'
  have e : CartesianMonoidalCategory.lift (SSet.const v) (𝟙 Δ[1]) ≫ (diskOp n E).2 ▷ Δ[1] =
      CartesianMonoidalCategory.lift (SSet.const (NFin.pt.{1} 1)) (𝟙 Δ[1]) := by
    rw [CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp, hv]
  have h1' := (congrArg SSet.yonedaEquiv
    ((congrArg (· ≫ nerveHomotopy η) e).symm.trans (Category.assoc _ _ _))).trans
      (h1.trans (component_fst_comp _ _))
  have h2 : ComposableArrows.mk₁ (η.app (FinPtd.of 1)) =
      ComposableArrows.mk₁ (𝟙 (FinPtd.of.{1} 1)) :=
    (component_nerveHomotopy η (FinPtd.of 1)).symm.trans
      (h1'.trans (ComposableArrows.ext₁ rfl rfl rfl))
  obtain ⟨_, _, h3⟩ := (mk₁_eq_mk₁_iff _ _).1 h2
  exact h3

/-- A transformation between two algebras that does not lie over pointed finite sets is no
morphism: the maps to the base point do not give an endomorphism of the terminal algebra. -/
theorem zero_notMem_diskAlgebras :
    SSet.yonedaEquiv (MonoidalClosed.curry
        ((diskOp n E).2 ▷ Δ[1] ≫ SymmetricMonoidalSanity.zeroHomotopy.{1})) ∉
      (diskAlgebras n E (𝟙 NFin.{1})).obj (op ⦋1⦌) := fun h =>
  absurd (congrFun (app_one_eq_id_of_mem_diskAlgebras _ h) (0 : Fin 1))
    (by rintro h'; exact Option.some_ne_none _ h'.symm)

end FactorizationHomology.BFrMfld
