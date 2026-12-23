import Canon.LanglandsStatement.GlobalChain
import Canon.LanglandsStatement.GlobalNode.Sanity
import Canon.LanglandsStatement.Hecke.Projections
import Canon.Lemmas.LanglandsTheory.ColourChains.LineExamples
import Canon.Lemmas.LanglandsStatement.GlobalChain.BundleChains
import Canon.Lemmas.LanglandsStatement.GlobalChain.CurveModification
import Canon.Lemmas.LanglandsStatement.GlobalChain.GrassmannianChains
import Canon.Lemmas.LanglandsStatement.GlobalChain.IteratedChains

/-!
# Tests for points with a chain of modifications of bundles on the curve

The chains over an operation by which no colour acts are the bundles on the curve, those over one by
which one Hecke colour acts are the points of the Hecke stack, and those for two are the pairs of
such points of which the second modifies the result of the first.  Over the trivial bundle the
points of the Hecke stack are those of the Beilinson–Drinfeld Grassmannian.  Every bundle gives a
chain without modifications over every operation.  On a smooth projective curve a modification at a
point turns the trivial bundle of a torus into one without sections.

A chain restricts to every part of its operation and along every map of algebras, and every
morphism is such a restriction, so the chains over one operation and one algebra form a groupoid.
A morphism is determined by its maps of the bundles on the whole curve.  Chains at different points
of the line have no morphism, and over `k × k` the exchange of the factors is an endomorphism of
order two.
-/

noncomputable section

namespace LanglandsStatement.GlobalChain.Sanity

universe u v v' w

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands
open DerivedGeometry
open GlobalNode.Sanity (heckeOp iteratedOp)
open HeckeExamples (obj hecke)
open LanglandsTheory.ColourChains (constantChain lineChain linePoint constantPoint swapAlg
  restrictDomain_nodeι)
open LanglandsSpectral.GlobalChain (push toPush)

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

section Domains

variable [IsSeparated X.hom] {ρ : ModuleOperation.{w}} {R : CommAlgCat.{u} k}
  (x : Fin ρ.tgt.size → (testScheme R ⟶ X))

/-- The inclusion of the part of the curve of a node. -/
abbrev domainι (n : GlobalNode ρ) : n.domain x ⟶ X ⊗ testScheme R :=
  graphsComplementι fun p : {p // p ∈ n.puncturedPoints x} => p.1

/-- The part of the curve of a node consists of the points on no graph of a punctured point. -/
theorem mem_range_domainι (n : GlobalNode ρ) (y : ↥(X ⊗ testScheme R).left) :
    y ∈ Set.range (domainι x n).left ↔ ∀ i ∈ n.punctured, ∀ t,
      Limits.pullback.lift (x i).left (𝟙 _) ((Over.w (x i)).trans (Category.id_comp _).symm) t ≠
        y := by
  change y ∈ Set.range (graphsComplementOpens _).ι ↔ _
  rw [Scheme.Opens.range_ι, SetLike.mem_coe, mem_graphsComplementOpens]
  refine ⟨fun h i hi t e => h ⟨x i, (GlobalNode.mem_puncturedPoints x).2 ⟨i, hi, rfl⟩⟩ ⟨t, e⟩, ?_⟩
  rintro h ⟨p, hp⟩ ⟨t, e⟩
  obtain ⟨i, hi, rfl⟩ := (GlobalNode.mem_puncturedPoints x).1 hp
  exact h i hi t e

end Domains

section Chains

variable [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- **Without acting colours** and labels the chains are the bundles on the curve, over the
algebras. -/
theorem exists_equivalence_bundles {ρ : ModuleOperation.{w}}
    (ha : ModuleOperation.actingInputs ρ = ∅) (hs : ρ.tgt.size = 0) :
    ∃ e : BunPoint (k := CommRingCat.of k) X G ≌ (toOperation (X := X) (G := G)).Fiber ρ,
      Nonempty (e.functor ⋙ Functor.Fiber.fiberInclusion ⋙ toAlgebra ≅
        BunPoint.toAlgebra (k := CommRingCat.of k) X G) ∧
      ∀ (B : BunPoint (k := CommRingCat.of k) X G) (n : GlobalNode (e.functor.obj B).1.operation)
        (hn : n.punctured = ∅), Nonempty ((e.functor.obj B).1.cutBundle n hn ≅ B) :=
  BundleChains.exists_equivalence ha hs

/-- The bundle on the whole curve after `i` modifications is `B`. -/
def HasBundle (A : GlobalChain.{u, w} X G) (i : ℕ) (B : BunPoint (k := CommRingCat.of k) X G) :
    Prop :=
  ∀ (n : GlobalNode A.operation) (hn : n.punctured = ∅), n.inputs.ncard = i →
    Nonempty (A.cutBundle n hn ≅ B)

/-- The category `C` over the algebras is that of the chains over the operation `ρ`, and `B i` gives
the bundle on the whole curve after `i` modifications. -/
def AreChains (ρ : ModuleOperation.{w}) {C : Type v} [Category.{v'} C] (p : C ⥤ CommAlgCat.{u} k)
    {m : ℕ} (B : Fin m → C → BunPoint (k := CommRingCat.of k) X G) : Prop :=
  ∃ e : C ≌ (toOperation (X := X) (G := G)).Fiber ρ,
    Nonempty (e.functor ⋙ Functor.Fiber.fiberInclusion ⋙ toAlgebra ≅ p) ∧
      ∀ c (i : Fin m), HasBundle (e.functor.obj c).1 i (B i c)

/-- **With one acting Hecke colour** that has all the labels the chains are the points of the Hecke
stack, over the algebras.  The bundles on the whole curve before and after the modification are the
images of the point under the two forgetful maps. -/
theorem exists_equivalence_heckePoint {ρ : ModuleOperation.{w}} {a : Fin ρ.src.points.index.card}
    (ha : ModuleOperation.actingInputs ρ = {a}) (hr : ∀ j, ModuleOperation.Reaches ρ a j) :
    ∃ e : HeckePoint (k := CommRingCat.of k) X G (ULift.{u} (Fin ρ.tgt.size)) ≌
        (toOperation (X := X) (G := G)).Fiber ρ,
      Nonempty (e.functor ⋙ Functor.Fiber.fiberInclusion ⋙ toAlgebra ≅
        HeckePoint.toAlgebra (k := CommRingCat.of k) X G _) ∧
      ∀ (H : HeckePoint (k := CommRingCat.of k) X G (ULift.{u} (Fin ρ.tgt.size)))
        (n : GlobalNode (e.functor.obj H).1.operation) (hn : n.punctured = ∅),
        (n.inputs.ncard = 0 → Nonempty ((e.functor.obj H).1.cutBundle n hn ≅
          (heckeSource X G _).obj H)) ∧
        (n.inputs.ncard = 1 → Nonempty ((e.functor.obj H).1.cutBundle n hn ≅
          (heckeModified X G _).obj H)) :=
  HeckeChains.exists_equivalence ha hr

/-- The labels of the module of an operation. -/
abbrev Labels (ρ : ModuleOperation.{w}) : Type u := ULift.{u} (Fin ρ.tgt.size)

/-- In short, the chains are the points of the Hecke stack, whose two forgetful maps give the
bundles before and after the modification. -/
theorem areChains_heckePoint {ρ : ModuleOperation.{w}} {a : Fin ρ.src.points.index.card}
    (ha : ModuleOperation.actingInputs ρ = {a}) (hr : ∀ j, ModuleOperation.Reaches ρ a j) :
    AreChains ρ (HeckePoint.toAlgebra (k := CommRingCat.of k) X G (Labels ρ))
      ![(heckeSource X G _).obj, (heckeModified X G _).obj] := by
  obtain ⟨e, he, h⟩ := exists_equivalence_heckePoint (X := X) (G := G) ha hr
  exact ⟨e, he, fun H => Fin.forall_fin_two.2 ⟨fun n hn => (h H n hn).1, fun n hn => (h H n hn).2⟩⟩

/-- **Over the trivial bundle they are the points of the Beilinson–Drinfeld Grassmannian.** With a
trivialisation of the bundle `h.obj A` before the modification the chains map to these points, over
the algebras, and every point and every map of points comes from chains. -/
theorem exists_functor_grassmannian [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    {ρ : ModuleOperation.{w}} {a : Fin ρ.src.points.index.card}
    (ha : ModuleOperation.actingInputs ρ = {a}) (hr : ∀ j, ModuleOperation.Reaches ρ a j) :
    ∃ (h : (toOperation (X := X) (G := G)).Fiber ρ ⥤ BunPoint (k := CommRingCat.of k) X G)
      (F : StructuredArrow ⟨CommAlgCat.of k k, SchemeTorsor.trivial G _⟩ h ⥤
        (BeilinsonDrinfeld.grassmannian (k := CommRingCat.of k) X G
          (ULift.{u} (Fin ρ.tgt.size))).Elements),
      (∀ A (n : GlobalNode A.1.operation) (hn : n.punctured = ∅), n.inputs.ncard = 0 →
        Nonempty (A.1.cutBundle n hn ≅ h.obj A)) ∧ F.Full ∧ F.EssSurj ∧
      Nonempty (F ⋙ CategoryOfElements.π _ ≅
        StructuredArrow.proj _ _ ⋙ Functor.Fiber.fiberInclusion ⋙ toAlgebra) :=
  GrassmannianChains.exists_functor ha hr

/-- In short, a chain with a trivialisation of its first bundle is a point of the Grassmannian over
the same algebra. -/
theorem exists_functor_elements [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    {ρ : ModuleOperation.{w}} {a : Fin ρ.src.points.index.card}
    (ha : ModuleOperation.actingInputs ρ = {a}) (hr : ∀ j, ModuleOperation.Reaches ρ a j) :
    ∃ (h : (toOperation (X := X) (G := G)).Fiber ρ ⥤ BunPoint (k := CommRingCat.of k) X G)
      (F : StructuredArrow (GrassmannianFibre.trivialBundle X G) h ⥤
        (BeilinsonDrinfeld.grassmannian (k := CommRingCat.of k) X G (Labels ρ)).Elements),
      (∀ A, HasBundle A.1 0 (h.obj A)) ∧ F.Full ∧ F.EssSurj ∧
      Nonempty (F ⋙ CategoryOfElements.π _ ≅
        StructuredArrow.proj _ _ ⋙ Functor.Fiber.fiberInclusion ⋙ toAlgebra) :=
  exists_functor_grassmannian ha hr

/-- The Hecke functor has one acting colour, which has the label. -/
theorem actingInputs_heckeOp : ModuleOperation.actingInputs heckeOp.{w} = {(0 : Fin 1)} ∧
    ∀ j, ModuleOperation.Reaches heckeOp.{w} (0 : Fin 1) j :=
  ⟨Set.eq_singleton_iff_unique_mem.2 ⟨⟨rfl, rfl⟩, fun a _ => Subsingleton.elim (α := Fin 1) a 0⟩,
    fun j => ⟨_, rfl, (0 : Fin 1), Subsingleton.elim (α := Fin 1) _ j⟩⟩

/-- So the chains over it are the points of the Hecke stack with one label. -/
theorem areChains_heckeOp : AreChains heckeOp.{w}
    (HeckePoint.toAlgebra (k := CommRingCat.of k) X G (ULift.{u} (Fin 1)))
      ![(heckeSource X G _).obj, (heckeModified X G _).obj] :=
  areChains_heckePoint actingInputs_heckeOp.1 actingInputs_heckeOp.2

open scoped Classical in
/-- **With two acting Hecke colours** that share the labels out the chains are the points of the
fibre product of two Hecke stacks along the bundle in between, over the algebras.  The three bundles
on the whole curve are those of the two points of the Hecke stack. -/
theorem exists_equivalence_fiberProduct {ρ : ModuleOperation.{w}}
    {a b : Fin ρ.src.points.index.card} (hab : ρ.hom.before a b)
    (ha : ModuleOperation.actingInputs ρ = {a, b})
    (hr : ∀ j, Xor (ModuleOperation.Reaches ρ a j) (ModuleOperation.Reaches ρ b j)) :
    ∃ e : (ClassicalPrestack.fiberProduct
        (heckeModified (k := CommRingCat.of k) X G (ULift.{u} {j // ModuleOperation.Reaches ρ a j}))
        (heckeSource X G (ULift.{u} {j // ModuleOperation.Reaches ρ b j}))).obj ≌
          (toOperation (X := X) (G := G)).Fiber ρ,
      Nonempty (e.functor ⋙ Functor.Fiber.fiberInclusion ⋙ toAlgebra ≅
        (ClassicalPrestack.fiberProduct _ _).p) ∧
      ∀ P (n : GlobalNode (e.functor.obj P).1.operation) (hn : n.punctured = ∅),
        (n.inputs.ncard = 0 → Nonempty ((e.functor.obj P).1.cutBundle n hn ≅
          (heckeSource X G _).obj P.fst)) ∧
        (n.inputs.ncard = 1 → Nonempty ((e.functor.obj P).1.cutBundle n hn ≅
          (heckeModified X G _).obj P.fst)) ∧
        (n.inputs.ncard = 2 → Nonempty ((e.functor.obj P).1.cutBundle n hn ≅
          (heckeModified X G _).obj P.snd)) :=
  IteratedChains.exists_equivalence hab ha hr

section Pairs

variable (X G) (I J : Type u) [Fintype I] [Fintype J]

/-- The pairs of points of the Hecke stack of which the second modifies the result of the first. -/
abbrev heckePairs : ClassicalPrestack (CommRingCat.of k) :=
  ClassicalPrestack.fiberProduct (heckeModified X G I) (heckeSource X G J)

/-- The bundles of such a pair: before, between and after the two modifications. -/
def pairBundle : Fin 3 → (heckePairs X G I J).obj → BunPoint (k := CommRingCat.of k) X G :=
  ![fun P => (heckeSource X G I).obj P.fst, fun P => (heckeModified X G I).obj P.fst,
    fun P => (heckeModified X G J).obj P.snd]

end Pairs

open scoped Classical in
/-- In short, the chains are these pairs of points of the Hecke stack. -/
theorem areChains_heckePairs {ρ : ModuleOperation.{w}} {a b : Fin ρ.src.points.index.card}
    (hab : ρ.hom.before a b) (ha : ModuleOperation.actingInputs ρ = {a, b})
    (hr : ∀ j, Xor (ModuleOperation.Reaches ρ a j) (ModuleOperation.Reaches ρ b j)) :
    AreChains ρ (heckePairs X G (ULift.{u} {j // ModuleOperation.Reaches ρ a j})
      (ULift.{u} {j // ModuleOperation.Reaches ρ b j})).p (pairBundle X G _ _) := by
  obtain ⟨e, he, h⟩ := exists_equivalence_fiberProduct (X := X) (G := G) hab ha hr
  exact ⟨e, he, fun P i => match i with
    | 0 => fun n hn => (h P n hn).1
    | 1 => fun n hn => (h P n hn).2.1
    | 2 => fun n hn => (h P n hn).2.2⟩

/-- The iterated Hecke functor has two acting colours, each of which has one of the two labels. -/
theorem actingInputs_iteratedOp : iteratedOp.{w}.hom.before (0 : Fin 2) (1 : Fin 2) ∧
    ModuleOperation.actingInputs iteratedOp.{w} = {(0 : Fin 2), (1 : Fin 2)} ∧
    ∀ j, Xor (ModuleOperation.Reaches iteratedOp.{w} (0 : Fin 2) j)
      (ModuleOperation.Reaches iteratedOp.{w} (1 : Fin 2) j) := by
  have h (a j : Fin 2) : ModuleOperation.Reaches iteratedOp.{w} a j ↔ a = j :=
    ⟨fun ⟨l, hl, i, hi⟩ => (congrFun (Option.some_injective _ hl) i).trans hi,
      fun e => ⟨_, rfl, (0 : Fin 1), e⟩⟩
  have hu : ModuleOperation.actingInputs iteratedOp.{w} = Set.univ :=
    Set.eq_univ_of_forall fun _ => ⟨rfl, rfl⟩
  exact ⟨Nat.zero_lt_one, hu.trans
    (Set.eq_univ_of_forall (Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr rfl⟩)).symm,
    Fin.forall_fin_two.2 ⟨Or.inl ⟨(h 0 0).2 rfl, fun e => Fin.zero_ne_one ((h 1 0).1 e).symm⟩,
      Or.inr ⟨(h 1 1).2 rfl, fun e => Fin.zero_ne_one ((h 0 1).1 e)⟩⟩⟩

open scoped Classical in
/-- So the chains over it are the pairs of points of the Hecke stack with one label each. -/
theorem areChains_iteratedOp : AreChains iteratedOp.{w}
    (heckePairs X G (ULift.{u} {j // ModuleOperation.Reaches iteratedOp.{w} (0 : Fin 2) j})
      (ULift.{u} {j // ModuleOperation.Reaches iteratedOp.{w} (1 : Fin 2) j})).p
    (pairBundle X G _ _) :=
  have h := actingInputs_iteratedOp.{w}
  areChains_heckePairs h.1 h.2.1 h.2.2

/-- Every bundle gives a chain over every operation and every tuple, with no modification. -/
theorem exists_constant (ρ : ModuleOperation.{w}) {R : CommAlgCat.{u} k}
    (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) (P : SchemeTorsor G (X ⊗ testScheme R)) :
    ∃ A : GlobalChain.{u, w} X G, A.operation = ρ ∧ HEq A.points x ∧
      ∀ n, ∃ j, Nonempty (SchemeTorsor.MapOver j (A.torsor n) P) :=
  ⟨constantChain ρ x P, rfl, HEq.rfl, fun n =>
    ⟨_, ⟨LanglandsTheory.ColourChains.constantFst (x := x) P n⟩⟩⟩

/-- There is a chain over every operation and every tuple: that of the trivial bundle. -/
theorem exists_chain [Flat G.hom] [LocallyOfFinitePresentation G.hom] (ρ : ModuleOperation.{w})
    (R : CommAlgCat.{u} k) (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) :
    ∃ A : GlobalChain X G, (toOperation).obj A = ρ ∧ (toAlgebra).obj A = R :=
  ⟨constantChain ρ x (SchemeTorsor.trivial G _), rfl, rfl⟩

/-- A morphism carries the points to those of the part, along the labels and the algebras. -/
theorem hom_points {A B : GlobalChain.{u, w} X G} (f : GlobalChain.Hom A B)
    (i : Fin B.operation.tgt.size) :
    B.points i = testHom f.map ≫ A.points (ModuleOperation.labelMap f.operation i) :=
  f.points_eq i

/-- Along two morphisms in turn the points are carried by the product of the maps of algebras and
of labels. -/
theorem comp_points {A B C : GlobalChain.{u, w} X G} (f : A ⟶ B) (g : B ⟶ C)
    (i : Fin C.operation.tgt.size) :
    C.points i = testHom (Hom.map g) ≫ testHom (Hom.map f) ≫
      A.points (ModuleOperation.labelMap (Hom.operation (f ≫ g)) i) := by
  rw [Hom.points_eq (f ≫ g), ← Category.assoc, ← PuncturedDiscData.testHom_comp]
  rfl

/-- The bundles of a part are the inverse images of those of the whole at the lifted nodes. -/
theorem hom_bundle {A B : GlobalChain.{u, w} X G} (f : GlobalChain.Hom A B)
    (n : GlobalNode B.operation) :
    Nonempty (B.torsor n ≅
      (A.torsor (n.lift f.operation)).pullback (liftDomain f.operation f.map f.points_eq n)) :=
  ⟨SchemeTorsor.isoPullback (f.torsor n).hom (f.torsor n).isPullback (f.torsor n).act_hom⟩

/-- A morphism is determined by its maps of the bundles on the whole curve. -/
theorem hom_ext_of_whole {A B : GlobalChain.{u, w} X G} {f g : A ⟶ B}
    (ho : Hom.operation f = Hom.operation g) (hm : Hom.map f = Hom.map g)
    (ht : ∀ n, n.punctured = ∅ → HEq (Hom.torsor f n).hom (Hom.torsor g n).hom) : f = g := by
  obtain ⟨o, φ, hp, t, hn⟩ := f
  obtain ⟨o', φ', hp', t', hn'⟩ := g
  dsimp only at ho hm ht
  subst ho hm
  obtain rfl : t = t' := funext fun n => by
    have h : (⟨n.inputs, ∅, n.inputs_subset, n.mem_of_before⟩ : GlobalNode B.operation) ≤ n :=
      ⟨Set.empty_subset _, fun a ha => absurd Iff.rfl ha⟩
    have h' := GlobalNode.lift_monotone o h
    have := mono_of_mono_fac (restrictDomain_nodeι A.points h')
    have := TowerChains.mono_hom (A.restrict h')
    exact SchemeTorsor.MapOver.ext ((cancel_mono (A.restrict h').hom).1
      ((hn h).symm.trans ((congrArg (_ ≫ ·) (eq_of_heq (ht _ rfl))).trans (hn' h))))
  rfl

/-- A chain restricts to every part of its operation and changes its algebra along every map. -/
theorem exists_hom_over (A : GlobalChain.{u, w} X G) {ρ : ModuleOperation.{w}}
    {R : CommAlgCat.{u} k} (f : A.operation ⟶ ρ) (φ : A.algebra ⟶ R) :
    ∃ (B : GlobalChain.{u, w} X G) (g : A ⟶ B),
      toOperation.IsHomLift f g ∧ toAlgebra.IsHomLift φ g :=
  let g : A ⟶ push A f φ := toPush A f φ
  ⟨push A f φ, g, IsHomLift.map toOperation g, IsHomLift.map toAlgebra g⟩

/-- **Every morphism is such a restriction:** it is cocartesian over the operations and the
algebras. -/
theorem isStronglyCocartesian {A B : GlobalChain.{u, w} X G} (f : A ⟶ B) :
    (toOperation.prod' toAlgebra : GlobalChain.{u, w} X G ⥤ _).IsStronglyCocartesian
      ((toOperation.prod' toAlgebra : GlobalChain.{u, w} X G ⥤ _).map f) f :=
  GlobalChain.isStronglyCocartesian f

/-- So the chains over one operation and one algebra form a groupoid. -/
theorem isIso_of_isIso {A B : GlobalChain.{u, w} X G} (f : A ⟶ B) (ho : IsIso (toOperation.map f))
    (hm : IsIso (toAlgebra.map f)) : IsIso f :=
  GlobalChain.isIso_of_isIso f

end Chains

section Curve

/-- **A modification changes the bundle.** On a smooth projective curve over an algebraically closed
field the Hecke functor at any point takes the trivial bundle of a torus to one without sections, by
some modification. -/
theorem exists_modification {k : Type u} [Field k] [IsAlgClosed k] (M : Type u) [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Nontrivial M] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ (A : GlobalChain.{u, w} X (SplitTorus.scheme k M)) (n n' : GlobalNode A.operation),
      A.operation = ⟨obj 1 true 0 0, obj 0 true 0 1, hecke⟩ ∧ HEq A.points (fun _ : Fin 1 => x) ∧
        n.punctured = ∅ ∧ n'.punctured = ∅ ∧
          (∃ s, s ≫ (A.torsor n).proj = 𝟙 _) ∧ ∀ s, s ≫ (A.torsor n').proj ≠ 𝟙 _ :=
  CurveModification.exists_chain M actingInputs_heckeOp.1 actingInputs_heckeOp.2 (fun _ => x)
    (0 : Fin 1)

variable {k : Type u} [Field k] (G : Over (Spec (CommRingCat.of k))) [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom]

/-- At different rational points of the projective line the chains of the trivial bundle with one
modification have no morphism. -/
theorem isEmpty_hom_line {a b : k} (h : a ≠ b) :
    IsEmpty (lineChain.{u, w} G (linePoint a) ⟶ lineChain G (linePoint b)) :=
  LanglandsTheory.ColourChains.isEmpty_hom_lineChain G h

/-- Over `k × k` the exchange of the factors is an endomorphism of the chain at a constant point
other than the identity, and with itself it composes to the identity. -/
theorem exists_swap (a : k) :
    ∃ s : lineChain.{u, w} G (constantPoint a) ⟶ lineChain G (constantPoint a),
      Hom.map s = swapAlg ∧ s ≠ 𝟙 _ ∧ s ≫ s = 𝟙 _ :=
  LanglandsTheory.ColourChains.exists_swap_involution G a

end Curve

end LanglandsStatement.GlobalChain.Sanity

end
