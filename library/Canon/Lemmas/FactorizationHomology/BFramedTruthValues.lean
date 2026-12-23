import Canon.FactorizationHomology.BFramedDisk
import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.FactorizationHomology.BFramedUnion
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.OperadicNerveFactor
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal

/-!
# Maps of `B`-framed disks to truth values

* `FactorizationHomology.BFrMfld.invariantMap P hP`: the map to truth values of a property of
  manifolds that is inherited along embeddings.
* `FactorizationHomology.BFrMfld.isSymMonFunctor_nonemptyMap`: "having a point" is a symmetric
  monoidal functor.
* `FactorizationHomology.BFrMfld.isOperadMap_true`: "true" is a map of ∞-operads.
* `FactorizationHomology.BFrMfld.isSymMonFunctor_elementsMap`: a symmetric monoidal map over
  pointed finite sets to a coCartesian fibration without Segal condition.
-/

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat Bundle Topology

noncomputable section

namespace FactorizationHomology.BFrMfld

variable {n : ℕ} {B : Type} [TopologicalSpace B] {E : B → Type} [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

variable (n E) in
/-- The topological category of finite families of `B`-framed manifolds. -/
abbrev MfldFam : Type 1 := OperadicNerve.Fam (points n E) continuous_comp

/-- A family lies in the disks exactly when each of its members is a union of disks. -/
theorem vertex_mem_diskSubcomplex_iff (X : MfldFam n E) :
    (OperadicNerve.vertex X : (mfldOp n E).1 _⦋0⦌) ∈ (diskSubcomplex n E).obj (op ⦋0⦌) ↔
      ∀ i, IsDiskUnion (X.2 i) :=
  (vertex_mem_fullSubcomplex_iff _).trans
    (iff_of_eq (congrArg (fun Z : MfldFam n E => ∀ i, IsDiskUnion (Z.2 i))
      (OperadicNerve.family_vertex X)))

/-- The edge of a morphism between families of unions of disks is an edge of disks. -/
theorem edge_mem_diskSubcomplex {X Y : MfldFam n E} (F : X ⟶ Y) (hX : ∀ i, IsDiskUnion (X.2 i))
    (hY : ∀ j, IsDiskUnion (Y.2 j)) :
    OperadicNerve.edge F ∈ (diskSubcomplex n E).obj (op ⦋1⦌) := by
  have key : ∀ Z : MfldFam n E, Z = X ∨ Z = Y → ∀ j, IsDiskUnion (Z.2 j) := by
    rintro Z (rfl | rfl) j
    exacts [hX j, hY j]
  exact fun v => key _ (OperadicNerve.family_map_edge F v)

/-- The map to truth values of a property that is inherited along embeddings, on the disks. -/
abbrev invariantMap (P : BFrMfld n E → Prop)
    (hP : ∀ ⦃M N : BFrMfld n E⦄, (M ⟶ N) → P M → P N) : (diskOp n E).1 ⟶ nerve PropFam.{1} :=
  (diskSubcomplex n E).ι ≫ OperadicNerve.ofInvariant P hP

theorem invariantMap_comp_proj (P : BFrMfld n E → Prop)
    (hP : ∀ ⦃M N : BFrMfld n E⦄, (M ⟶ N) → P M → P N) :
    invariantMap P hP ≫ PropFam.proj = (diskOp n E).2 := by
  exact (Category.assoc _ _ _).trans (congrArg _ (OperadicNerve.ofInvariant_comp_proj P hP))

theorem isSymMonFunctor_invariantMap (P : BFrMfld n E → Prop)
    (hP : ∀ ⦃M N : BFrMfld n E⦄, (M ⟶ N) → P M → P N)
    (h : ∀ {X Y : MfldFam n E} (F : X ⟶ Y)
      (hF : OperadicNerve.edge F ∈ (diskSubcomplex n E).obj (op ⦋1⦌)),
      IsCoCartesianEdge (diskOp n E).2 ⟨OperadicNerve.edge F, hF⟩ →
        ∀ j, P (Y.2 j) → ∃ i, OperadicNerve.Fam.Hom.index F i = some j ∧ P (X.2 i)) :
    IsSymMonFunctor (diskOp n E).2 PropFam.proj.{1} (invariantMap P hP) := by
  refine ⟨invariantMap_comp_proj P hP, fun e he => ?_⟩
  obtain ⟨e, he'⟩ := e
  obtain ⟨X, Y, F, rfl⟩ := OperadicNerve.exists_edge_eq e
  change IsCoCartesianEdge PropFam.proj
    ((OperadicNerve.ofInvariant P hP).app _ (OperadicNerve.edge F))
  erw [OperadicNerve.ofInvariant_app_edge]
  exact PropFam.isCoCartesianEdge_of_forall_mem _ fun j hj => h F he' he j hj

/-- A coCartesian edge of disks covers the members of its target that have points. -/
theorem exists_nonempty_of_isCoCartesianEdge {X Y : MfldFam n E} (F : X ⟶ Y)
    (hF : OperadicNerve.edge F ∈ (diskSubcomplex n E).obj (op ⦋1⦌))
    (he : IsCoCartesianEdge (diskOp n E).2 ⟨OperadicNerve.edge F, hF⟩)
    (j : Fin Y.1) (hj : Nonempty (Y.2 j).carrier) :
    ∃ i, OperadicNerve.Fam.Hom.index F i = some j ∧ Nonempty (X.2 i).carrier :=
  have := isEmpty_empty (n := n) (E := E)
  OperadicNerve.exists_index_eq_some_of_isCoCartesianEdge (diskSubcomplex n E) F hF he
    (empty n E) this
    (fun M hM =>
      have : IsEmpty M.carrier := hM
      (nonempty_unique_hom_of_isEmpty M _).map fun u => u.default)
    (fun G => edge_mem_diskSubcomplex G
      ((vertex_mem_diskSubcomplex_iff X).1 (by
        have h := (diskSubcomplex n E).map (SimplexCategory.δ 1).op hF
        exact (OperadicNerve.δ_one_edge F) ▸ h))
      fun _ => isDiskUnion_of_isEmpty _) j hj

/-- A morphism takes a manifold with a point to one with a point. -/
theorem nonempty_of_hom ⦃M N : BFrMfld n E⦄ (f : M ⟶ N) (h : Nonempty M.carrier) :
    Nonempty N.carrier :=
  h.map f.emb

variable (n E) in
/-- The algebra in truth values that says whether a disk union has a point. -/
abbrev nonemptyMap : (diskOp n E).1 ⟶ nerve PropFam.{1} :=
  invariantMap (fun M : BFrMfld n E => Nonempty M.carrier) nonempty_of_hom

variable (n E) in
/-- The invariant "true". -/
abbrev trueMap : (diskOp n E).1 ⟶ nerve PropFam.{1} :=
  invariantMap (fun _ : BFrMfld n E => True) fun _ _ _ h => h

variable (n E) in
/-- Having a point is a symmetric monoidal functor. -/
theorem isSymMonFunctor_nonemptyMap :
    IsSymMonFunctor (diskOp n E).2 PropFam.proj.{1} (nonemptyMap n E) :=
  isSymMonFunctor_invariantMap _ _ fun F hF he j hj =>
    exists_nonempty_of_isCoCartesianEdge F hF he j hj

variable (n E) in
/-- The invariant "true" is a map of ∞-operads. -/
theorem isOperadMap_true : IsOperadMap (diskOp n E).2 PropFam.proj.{1} (trueMap n E) := by
  refine ⟨invariantMap_comp_proj _ _, fun e he => ?_⟩
  obtain ⟨e, he'⟩ := e
  obtain ⟨X, Y, F, rfl⟩ := OperadicNerve.exists_edge_eq e
  have h1 : ∀ j : Fin Y.1, ∃! i, OperadicNerve.Fam.Hom.index F i = some j := by
    have h : NFin.IsInertEdge ((OperadicNerve.proj (points n E) continuous_comp).app _
      (OperadicNerve.edge F)) := he.1
    erw [OperadicNerve.proj_app_edge] at h
    exact h
  refine ⟨?_, ?_⟩
  · change NFin.IsInertEdge (PropFam.proj.app _
      ((invariantMap (fun _ : BFrMfld n E => True) fun _ _ _ h => h).app _ _))
    have h := congrArg (fun φ => φ.app (op ⦋1⦌) (⟨OperadicNerve.edge F, he'⟩ :
      (diskOp n E).1 _⦋1⦌)) (invariantMap_comp_proj (fun _ : BFrMfld n E => True) fun _ _ _ h => h)
    exact h.symm ▸ he.1
  · change IsCoCartesianEdge PropFam.proj
      ((OperadicNerve.ofInvariant (fun _ : BFrMfld n E => True) fun _ _ _ h => h).app _
        (OperadicNerve.edge F))
    erw [OperadicNerve.ofInvariant_app_edge]
    exact PropFam.isCoCartesianEdge_of_forall_mem _ fun j _ =>
      ⟨(h1 j).exists.choose, (h1 j).exists.choose_spec, trivial⟩

/-! ### A target without Segal condition -/

/-- The section of the category of elements of the constant functor at a set with two elements
that chooses `true` over every pointed finite set. -/
def elementsSection : FinPtd.{1} ⥤ ((Functor.const FinPtd.{1}).obj (ULift.{1} Bool)).Elements where
  obj m := ⟨m, ⟨true⟩⟩
  map α := ⟨α, rfl⟩

variable (n E) in
/-- The map of the disks to that category of elements. -/
abbrev elementsMap : (diskOp n E).1 ⟶
    nerve ((Functor.const FinPtd.{1}).obj (ULift.{1} Bool)).Elements :=
  (diskOp n E).2 ≫ nerveMap elementsSection

variable (n E) in
/-- It is over pointed finite sets and preserves coCartesian edges. -/
theorem isSymMonFunctor_elementsMap :
    IsSymMonFunctor (diskOp n E).2
      (D := nerve ((Functor.const FinPtd.{1}).obj (ULift.{1} Bool)).Elements)
      (nerveMap (CategoryOfElements.π _)) (elementsMap n E) :=
  ⟨rfl, fun _ _ => isCoCartesianEdge_nerveMap_π _ _⟩

end FactorizationHomology.BFrMfld
