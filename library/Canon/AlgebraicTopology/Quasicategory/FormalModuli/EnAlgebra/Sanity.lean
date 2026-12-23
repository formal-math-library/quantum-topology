import Canon.AlgebraicTopology.Quasicategory.FormalModuli.EnAlgebra
import Canon.Lemmas.ComplementaryLemmas.EnAlgebra.ComplexFunctors
import Canon.Lemmas.ComplementaryLemmas.EnAlgebra.SmallUnit
import Canon.Lemmas.ComplementaryLemmas.EnAlgebra.SuspensionHomology
import Canon.Lemmas.ComplementaryLemmas.EnAlgebra.TrivialAlgebra
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteClauses
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.CoproductsOnly
import Canon.Lemmas.InfinityCat.SectionKan.PointSections
import Canon.Lemmas.InfinityCat.TerminalSquare
import Canon.Lemmas.InfinityCat.UnitVertexExists
import Canon.Lemmas.FurtherNotions.InfinityCat.Generation
import Canon.Lemmas.FurtherNotions.WeaklyAffine.ZeroAlgebra
import Canon.Lemmas.Quasicategory.CartesianSquare
import Canon.Models.FurtherTheory.SimplicialModules.SheavesTensor
import Canon.Models.FurtherNotions.ModulesComplexFunctor

/-!
# Tests for `E_n`-algebras over a field and formal moduli problems

Modules over a field are complexes of vector spaces, the unit being the field in degree zero.
-/

noncomputable section

namespace ComplementaryLemmas.EnAlgebra

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial SSet
  Opposite InfinityCat InfinityCat.SectionKan DerivedGeometry

variable {k : Type u} [Field k]

variable (k) in
/-- There is a functor that takes the modules over a field to their complexes. -/
theorem exists_isComplexFunctor : ∃ T, IsComplexFunctor k T := by
  obtain ⟨T, hT, h⟩ :=
    FurtherTheory.SimplicialModules.exists_isEquivalence_derived_unit (CommAlgCat.of k k)
  refine ⟨T, hT, fun x hx => ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, ?_⟩⟩
  · exact (HomologicalComplex.isZero_single_obj_homology _ _ _ _ hi.ne).of_iso (h x hx i).some
  · exact (HomologicalComplex.isZero_single_obj_homology _ _ _ _ hi.ne').of_iso (h x hx i).some
  · exact ⟨(h x hx 0).some ≪≫ HomologicalComplex.singleObjHomologySelfIso _ _ _⟩

/-- All functors to complexes agree on which homotopy groups of a module vanish and on which have
finite dimension. -/
theorem homotopy_congr {T T' : mod k ⟶ derivedInfinityCategory (ModuleCat.{u} k)}
    (hT : IsComplexFunctor k T) (hT' : IsComplexFunctor k T') (M : (mod k) _⦋0⦌) (i : ℤ) :
    (Limits.IsZero ((derivedUnderlying _ (T.app _ M)).homology i) ↔
        Limits.IsZero ((derivedUnderlying _ (T'.app _ M)).homology i)) ∧
      (FiniteDimensional k ((derivedUnderlying _ (T.app _ M)).homology i) ↔
        FiniteDimensional k ((derivedUnderlying _ (T'.app _ M)).homology i)) := by
  have ⟨_, hx⟩ := (modules k).isSymmetricMonoidal.exists_isUnitVertex
  have t : FreeComplex.TakesToField T _ := ⟨hT.1, hT.2 _ hx⟩
  have t' : FreeComplex.TakesToField T' _ := ⟨hT'.1, hT'.2 _ hx⟩
  exact ⟨⟨t.isZero_homology t', t'.isZero_homology t⟩, t.finite_homology t', t'.finite_homology t⟩

/-- So whether a map is surjective on `π₀` can be read off from every functor to complexes. -/
theorem isPiZeroSurjective_iff_forall {M N : (mod k) _⦋0⦌} (f : Edge M N) :
    IsPiZeroSurjective f ↔ ∀ T, IsComplexFunctor k T → Function.Surjective (piZeroMap T f) := by
  constructor
  · rintro ⟨T, hT, hf⟩ T' hT'
    have ⟨_, hx⟩ := (modules k).isSymmetricMonoidal.exists_isUnitVertex
    exact FreeComplex.TakesToField.surjective ⟨hT.1, hT.2 _ hx⟩ ⟨hT'.1, hT'.2 _ hx⟩ f hf
  · intro h
    obtain ⟨T, hT⟩ := exists_isComplexFunctor k
    exact ⟨T, hT, h T hT⟩

/-- The unit of the modules is not zero. -/
theorem not_isZeroVertex_of_isUnitVertex {x : (mod k) _⦋0⦌}
    (hx : IsUnitVertex (modules k).proj x.1) : ¬ IsZeroVertex (mod k) x := by
  intro h
  obtain ⟨T, hT⟩ := exists_isComplexFunctor k
  obtain ⟨φ⟩ := nonempty_piZero_equiv hT hx
  have : Subsingleton (piZero T x) := ModuleCat.subsingleton_of_isZero
    (DerivedHo.exactAt_of_isZeroVertex (hT.1.isZeroVertex_app h) 0).isZero_homology
  exact one_ne_zero (φ.symm.injective (Subsingleton.elim (φ.symm 1) (φ.symm 0)))

/-- A map from a zero module to the unit is not surjective on `π₀`. -/
theorem not_isPiZeroSurjective_of_isZeroVertex {M N : (mod k) _⦋0⦌} (hM : IsZeroVertex (mod k) M)
    (hN : IsUnitVertex (modules k).proj N.1) (f : Edge M N) : ¬ IsPiZeroSurjective f := by
  rintro ⟨T, hT, hf⟩
  obtain ⟨φ⟩ := nonempty_piZero_equiv hT hN
  have : Subsingleton (piZero T M) := ModuleCat.subsingleton_of_isZero
    (DerivedHo.exactAt_of_isZeroVertex (hT.1.isZeroVertex_app hM) 0).isZero_homology
  have : Subsingleton (piZero T N) := hf.subsingleton
  exact one_ne_zero (φ.symm.injective (Subsingleton.elim (φ.symm 1) (φ.symm 0)))

/-- The unit of the modules is connective with finite-dimensional homotopy. -/
theorem isConnectiveFinite_of_isUnitVertex {x : (mod k) _⦋0⦌}
    (hx : IsUnitVertex (modules k).proj x.1) : IsConnectiveFinite x :=
  (exists_isComplexFunctor k).choose_spec.isConnectiveFinite hx

/-- A suspension of a connective module with finite-dimensional homotopy is one. -/
theorem isConnectiveFinite_of_isSuspension {x y : (mod k) _⦋0⦌}
    (h : InfinityCat.IsSuspension (mod k) x y) (hx : IsConnectiveFinite x) :
    IsConnectiveFinite y := by
  obtain ⟨T, hT, h₀, ⟨N, hN⟩, hf⟩ := hx
  have e (i : ℤ) : Nonempty ((derivedUnderlying _ (T.app _ y)).homology i ≅
      (derivedUnderlying _ (T.app _ x)).homology (i - 1)) := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [add_sub_cancel_right]
    exact nonempty_homology_iso_of_isSuspension (isSuspension_app_of_isEquivalence hT.1 h) j
  exact ⟨T, hT, fun i hi => (h₀ (i - 1) (by omega)).of_iso (e i).some,
    ⟨N + 1, fun i hi => (hN (i - 1) (by omega)).of_iso (e i).some⟩, fun i =>
      have := hf (i - 1)
      Module.Finite.equiv (e i).some.symm.toLinearEquiv⟩

/-- If the unit is a suspension of a module, then this module is not connective. -/
theorem not_isConnectiveFinite_of_isSuspension {x y : (mod k) _⦋0⦌}
    (hy : IsUnitVertex (modules k).proj y.1) (h : InfinityCat.IsSuspension (mod k) x y) :
    ¬ IsConnectiveFinite x := by
  rintro ⟨T, hT, hx, -⟩
  have hz := ((hx (-1) (by omega)).of_iso (nonempty_homology_iso_of_isSuspension
    (isSuspension_app_of_isEquivalence hT.1 h) (-1)).some).of_iso (hT.2 y hy).2.some.symm
  exact one_ne_zero (@Subsingleton.elim k (ModuleCat.subsingleton_of_isZero hz) 1 0)

variable (k) in
/-- There is an initial `E_n`-algebra over `k`, and the module that underlies it is the unit. -/
theorem exists_isHomInitial (n : ℕ) : ∃ A : (algebras k n) _⦋0⦌, IsHomInitial (algebras k n) A ∧
    IsUnitVertex (modules k).proj ((forget k n).app _ A).1 := by
  obtain ⟨F, hF, hi, hc⟩ := exists_trivialAlgebra (modules k) n
  have h : ((forget k n).app _ ⟨_, hF⟩).1 = F.app _ (LittleCubesTower.vertex n 1) :=
    evalVertex_homVertexEquiv _ _
  exact ⟨⟨_, hF⟩, hi, h ▸ isUnitVertex_of_isCoCartesianEdge
    (homVertexEquiv_mem_operadAlgebras.1 hF).1 hc⟩

/-- A fibre of an identity is zero. -/
theorem isZeroVertex_fiber_of_const {X M : SSet.{u}} [Quasicategory M] (hM : IsStableCategory M)
    {e : X ⟶ (ihom Δ[1]).obj M} (q : FiberSquares e) {x : X _⦋0⦌} {m : M _⦋0⦌}
    (hx : e.app _ x = diagramVertex (SSet.const m)) : IsZeroVertex M (q.fiber.app _ x) := by
  obtain ⟨hq, hz⟩ := q.isFiber x
  have he : squareEdgeIncl ≫ homOfVertex (q.square.app _ x) = SSet.const m := by
    rw [← homOfVertex_pre_app_vertex, ← NatTrans.comp_app_apply, q.edge_eq, hx,
      homOfVertex_diagramVertex_eq]
  have h : (squareEdgeIncl ≫ homOfVertex (q.square.app _ x)).app _
      (stdSimplex.edge 1 0 1 (by decide)) = (Edge.id m).edge := by
    rw [he]
    exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => M.map g.op m) (Subsingleton.elim _ _)
  have key := FoundationalLemmas.SigmaInfinity.isInvertibleEdge_left_of_isPullbackSquare hM
    ((isCartesianCube_iff_isPullbackSquare _).1 hq) (isInvertibleEdge_of_edge_eq
      (f := Edge.id m) (h.symm.trans (congrArg ((homOfVertex (q.square.app _ x)).app _) (show
        (squareEdgeIncl.app _ (stdSimplex.edge 1 0 1 (by decide)) :
          ComposableArrows (ULift.{u} (Finset (Fin 2))) 1) = squareCube.app _
            (unitSquareEdge 1 0 1 1).edge from
        ComposableArrows.ext₁
          (congrArg ULift.up (by decide : ({0} : Finset (Fin 2)) = cornerSet 1 0))
          (congrArg ULift.up (by decide : Finset.univ = cornerSet 1 1))
          (Subsingleton.elim _ _)))) (isInvertibleEdge_id m))
  exact (congrArg (IsZeroVertex M) (evalAt_app_eq_homOfVertex_app _ _)).mpr
    (isZeroVertex_of_iso (@asIso _ _ _ _ _ ((CoreKan.isInvertibleEdge_iff_isIso _).1 key)).symm hz)

variable (k) in
/-- The modules over a field are a stable ∞-category. -/
theorem isStableCategory_mod : IsStableCategory (mod k) := by
  obtain ⟨T, ⟨hA, hB, G, h₁, h₂⟩, -⟩ := exists_isComplexFunctor k
  exact isStableCategory_of_isEquivalence ⟨hB, hA, T, h₂.symm, h₁.symm⟩
    (FurtherTheory.DerivedInfinityCategory.isStableCategory_derivedInfinityCategory _)

/-- The identity of an initial algebra is an augmentation, and its augmentation ideal is zero. -/
theorem exists_augmented {n : ℕ} {A : (algebras k n) _⦋0⦌} (hA : IsHomInitial (algebras k n) A) :
    ∃ ε : (augmented k n : SSet.{u + 1}) _⦋0⦌, (augmented.source k n).app _ ε = A ∧
      ∀ I : AugmentationIdeal k n, IsZeroVertex (mod k) ((FiberSquares.fiber I).app _ ε) := by
  have h (v : (Δ[1] : SSet.{u + 1}) _⦋0⦌) :
      (evalVertex (algebras k n) v).app _ (homVertexEquiv _ _ (SSet.const A)) = A :=
    (evalVertex_homVertexEquiv _ _).trans (const_app_zero _ _)
  refine ⟨⟨homVertexEquiv _ _ (SSet.const A), (vertex_mem_fullSubcomplex_iff _).2
    ((congrArg (IsHomInitial _) (h (stdSimplex.obj₀Equiv.symm 1))).mpr hA)⟩,
      h (stdSimplex.obj₀Equiv.symm 0), fun I => ?_⟩
  refine isZeroVertex_fiber_of_const (isStableCategory_mod k) I (m := (forget k n).app _ A) ?_
  exact congrArg (homVertexEquiv Δ[1] (mod k)) (const_comp A (forget k n))

/-- If an object has a map to an initial object and goes to zero, then so does the initial one. -/
theorem isZeroVertex_app_of_edge {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] (U : C ⟶ D)
    {a b : C _⦋0⦌} (hb : IsHomInitial C b) (e : Edge a b) (ha : IsZeroVertex D (U.app _ a)) :
    IsZeroVertex D (U.app _ b) := by
  obtain ⟨s⟩ := hb.nonempty_edge a
  have := FurtherNotions.Generation.subsingleton_hom_of_contractible (hb b)
  let i : hoObj b ⟶ hoObj a := Truncated.HomotopyCategory.homMk s.toTruncated
  let p : hoObj a ⟶ hoObj b := Truncated.HomotopyCategory.homMk e.toTruncated
  have h : (hoFunctor.map U).toFunctor.map i ≫ (hoFunctor.map U).toFunctor.map p = 𝟙 _ := by
    rw [← Functor.map_comp, Subsingleton.elim (i ≫ p) (𝟙 _), CategoryTheory.Functor.map_id]
  exact isZeroVertex_of_iso ⟨_, _, (isZero_hoObj ha).eq_of_src _ _, h⟩ ha

/-- An arrow of a simplicial set is an edge between its ends. -/
theorem nonempty_edge_evalVertex {X : SSet.{u}} (ε : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
    Nonempty (Edge ((evalVertex X (stdSimplex.obj₀Equiv.symm 0)).app _ ε)
      ((evalVertex X (stdSimplex.obj₀Equiv.symm 1)).app _ ε)) := by
  rw [evalVertex_app_eq_homOfVertex, evalVertex_app_eq_homOfVertex]
  exact ⟨(Edge.mk (stdSimplex.edge 1 0 1 zero_le_one)
    (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
    (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)).map (homOfVertex ε)⟩

/-- The module that underlies an augmented algebra is not zero. -/
theorem not_isZeroVertex_source {n : ℕ} (ε : (augmented k n : SSet.{u + 1}) _⦋0⦌) :
    ¬ IsZeroVertex (mod k) ((forget k n).app _ ((augmented.source k n).app _ ε)) := by
  intro h
  have hM := (isStableCategory_mod k).quasicategory
  have : InnerFibration (modules k).proj := (modules k).isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (algebras k n) := quasicategory_inf_fullSubcomplex _ _
  obtain ⟨e⟩ := nonempty_edge_evalVertex ε.1
  have hε := (vertex_mem_fullSubcomplex_iff _).1 ε.2
  obtain ⟨A, hA, hu⟩ := exists_isHomInitial k n
  obtain ⟨s⟩ := hε.nonempty_edge A
  exact not_isZeroVertex_of_isUnitVertex hu (isZeroVertex_app_of_edge (forget k n) hA s
    (isZeroVertex_app_of_edge (forget k n) hε e h))

variable (k) in
/-- There is an `E_n`-algebra with zero underlying module.  So it has no augmentation. -/
theorem exists_isZeroVertex (n : ℕ) :
    ∃ A : (algebras k n) _⦋0⦌, IsZeroVertex (mod k) ((forget k n).app _ A) := by
  have hM := isStableCategory_mod k
  have := hM.quasicategory
  obtain ⟨z, hz⟩ := hM.exists_zero
  obtain ⟨Z, hZ⟩ := Operators.exists_zeroAlgebra (C := modules k) (fun _ hT =>
    FurtherTheory.SimplicialModules.preservesColimitsInEachVariable_familyFibreProj _ _ hT) hz
  obtain ⟨hs, hi⟩ := isOperadMap_algebraSection (modules k).proj Z
  have hF : IsOperadMap (LittleCubesOperad.liftProj n) (modules k).proj
      (LittleCubesOperad.liftProj n ≫ algebraSection (modules k).proj Z) :=
    ⟨by rw [Category.assoc, hs, Category.comp_id], fun e he => hi _ ⟨he.1, isCoCartesianEdge_id _⟩⟩
  let a : (mod k) _⦋0⦌ := ⟨(algebraSection (modules k).proj Z).app _ (NFin.pt 1),
    (vertex_mem_fibre_iff _ _ _).2 (ConcreteCategory.congr_hom (NatTrans.congr_app hs _) _)⟩
  have ha : IsZeroVertex (mod k) a :=
    Operators.isZeroVertex_of_isZero_objColour (C := modules k) ⟨z, hz⟩ (x := a) hZ
  refine ⟨⟨_, homVertexEquiv_mem_operadAlgebras.2 hF⟩, (congrArg _ (Subtype.ext ?_)).mpr ha⟩
  exact (evalVertex_homVertexEquiv _ _).trans
    (congrArg ((algebraSection (modules k).proj Z).app _) (liftProj_vertex 1))

/-- An initial `E_n`-algebra is small, for `n ≥ 1`. -/
theorem isSmall_of_isHomInitial {n : ℕ} (hn : 1 ≤ n) {A : (algebras k n) _⦋0⦌}
    (hA : IsHomInitial (algebras k n) A) : IsSmall hn A :=
  (exists_isComplexFunctor k).choose_spec.isSmall hn hA

variable (k) in
/-- The `E_n`-algebra `k` is small, for every `n`. -/
theorem exists_small (n : ℕ) : ∃ B : (small k n).1 _⦋0⦌,
    IsHomInitial (algebras k n) ((small k n).2.app _ B) := by
  obtain ⟨A, hA, hu⟩ := exists_isHomInitial k n
  cases n with
  | zero =>
    obtain ⟨ε, rfl, -⟩ := exists_augmented hA
    exact ⟨⟨ε, (vertex_mem_fullSubcomplex_iff _).2 (isConnectiveFinite_of_isUnitVertex hu)⟩, hA⟩
  | succ n => exact ⟨⟨A, (vertex_mem_fullSubcomplex_iff _).2 (isSmall_of_isHomInitial _ hA)⟩, hA⟩

/-- An algebra with zero underlying module is not small. -/
theorem not_isSmallE1_of_isZeroVertex {A : (algebras k 1) _⦋0⦌}
    (hA : IsZeroVertex (mod k) ((forget k 1).app _ A)) : ¬ IsSmallE1 A := by
  rintro ⟨-, R, ⟨T, u, h, e, φ, hT, -⟩, hR, -⟩
  have hz := hT.1.isZeroVertex_app hA
  have : Subsingleton (piZero T ((forget k 1).app _ A)) :=
    ModuleCat.subsingleton_of_isZero (DerivedHo.exactAt_of_isZeroVertex hz 0).isZero_homology
  have : Subsingleton R := φ.symm.injective.subsingleton
  exact hR (Subsingleton.elim (0 : R) 1 ▸ zero_mem _)

/-- The inclusion of the little `a`-cubes in the little `b`-cubes keeps the vertex of `⟨m⟩`. -/
theorem incl_app_vertex {a b : ℕ} (h : a ≤ b) (m : ℕ) :
    (LittleCubesTower.incl.{u} h).app _ (LittleCubesTower.vertex a m) =
      LittleCubesTower.vertex b m := by
  obtain ⟨n, hn⟩ := LittleCubesTower.exists_eq_vertex
    ((LittleCubesTower.incl.{u} h).app _ (LittleCubesTower.vertex a m))
  have := congrArg ((LittleCubesTower.proj b).app _) hn
  rw [← NatTrans.comp_app_apply, LittleCubesTower.incl_comp_proj, LittleCubesTower.proj_vertex,
    LittleCubesTower.proj_vertex] at this
  rw [hn, LittleCubesTower.finStarVertex_injective this]

/-- An `E_n`-algebra and the `E_1`-algebra that underlies it have the same underlying module. -/
theorem toE1_comp_forget {n : ℕ} (hn : 1 ≤ n) : toE1 k hn ≫ forget k 1 = forget k n := by
  have h (m : ℕ) : forget k m ≫ Subcomplex.ι _ = (littleCubesAlgebras m (modules k)).ι ≫
      evalVertex _ (LittleCubesTower.vertex m 1) := Subcomplex.lift_ι _ _
  have h' : toE1 k hn ≫ (littleCubesAlgebras 1 (modules k)).ι =
      (littleCubesAlgebras n (modules k)).ι ≫
        (MonoidalClosed.pre (LittleCubesTower.incl hn)).app _ :=
    Subcomplex.lift_ι _ (Published2.range_pre_le_operadAlgebras (isOperadMap_incl hn) _)
  refine (cancel_mono (Subcomplex.ι _)).1 ((Category.assoc _ _ _).trans ?_)
  rw [h, h, reassoc_of% h', pre_evalVertex, incl_app_vertex]

/-- So an `E_n`-algebra with zero underlying module is not small. -/
theorem not_isSmall_of_isZeroVertex {n : ℕ} (hn : 1 ≤ n) {A : (algebras k n) _⦋0⦌}
    (hA : IsZeroVertex (mod k) ((forget k n).app _ A)) : ¬ IsSmall hn A :=
  not_isSmallE1_of_isZeroVertex (by
    rwa [← NatTrans.comp_app_apply, toE1_comp_forget])

/-- A constant functor at a contractible space is a formal moduli problem. -/
theorem exists_formalModuliProblem_const (n : ℕ) {x : infinityCategoryOfSpaces.{u} _⦋0⦌}
    (hx : IsHomTerminal infinityCategoryOfSpaces.{u} x) :
    ∃ F : FormalModuliProblem k n, F.toFun = SSet.const x := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  have h {Y : SSet.{u + 1}} (y : Y _⦋0⦌) : (SSet.const (X := Y) x).app _ y = x :=
    const_app_zero x y
  exact ⟨{
    toFun := SSet.const x
    map_unit := fun A _ => (h A).symm ▸ hx
    map_isPullback := fun τ₁ τ₂ _ _ _ => (NerveSquare.isPullbackSquare_congr rfl rfl).1
      (isPullbackSquare_map_of_isHomTerminal (SSet.const x) fun _ _ => (h _).symm ▸ hx) }, rfl⟩

/-- So a constant functor is a formal moduli problem only at a contractible space. -/
theorem isHomTerminal_of_const {n : ℕ} {x : infinityCategoryOfSpaces.{u} _⦋0⦌}
    (F : FormalModuliProblem k n) (hF : F.toFun = SSet.const x) :
    IsHomTerminal infinityCategoryOfSpaces.{u} x := by
  obtain ⟨B, hB⟩ := exists_small k n
  have h : F.toFun.app _ B = x := by
    rw [hF]
    exact const_app_zero x B
  exact h ▸ F.map_unit B hB

/-- The constant functors among the formal moduli problems. -/
theorem const_mem_moduli_iff {n : ℕ} {x : infinityCategoryOfSpaces.{u} _⦋0⦌} :
    homVertexEquiv _ _ (SSet.const x) ∈ (moduli k n).obj (op ⦋0⦌) ↔
      IsHomTerminal infinityCategoryOfSpaces.{u} x := by
  refine (vertex_mem_fullSubcomplex_iff _).trans ⟨fun ⟨F, hF⟩ => isHomTerminal_of_const F
    (hF.trans (Equiv.symm_apply_apply _ _)), fun hx => ?_⟩
  obtain ⟨F, hF⟩ := exists_formalModuliProblem_const (k := k) n hx
  exact ⟨F, hF.trans (Equiv.symm_apply_apply _ _).symm⟩

end ComplementaryLemmas.EnAlgebra

end
