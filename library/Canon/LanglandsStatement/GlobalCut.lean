import Canon.ClassicalLanglands.BunStack
import Canon.LanglandsStatement.GlobalChain

/-!
# The bundles on the whole curve of a chain

A node without punctured labels is a cut of the chain.  Its bundle lives on the complement of no
graphs, which is the curve times the test scheme, so it is a point of the stack of bundles, and a
morphism of chains gives one of these points.

## Main definitions

* `LanglandsStatement.GlobalCut ρ`: the cuts of an operation, with their lift along parts.
* `LanglandsStatement.GlobalChain.cutBundle`, `cutBundleMap`: the points of the stack of bundles.
* `LanglandsStatement.GlobalChain.cutMap`: their maps below the lift, with their functoriality.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands

namespace LanglandsStatement

/-- A cut of an operation with the module as output: a node without punctured labels, so the
bundle of the chain at it is on the whole curve.

See more: gaitsgory-outline-gl2 p.34 -/
abbrev GlobalCut (ρ : ModuleOperation.{w}) : Type :=
  {n : GlobalNode ρ // n.punctured = ∅}

/-- The cut of the whole under a cut of a part. -/
def GlobalCut.lift {ρ ρ' : ModuleOperation.{w}} (f : ρ ⟶ ρ') (c : GlobalCut ρ') : GlobalCut ρ :=
  ⟨c.1.lift f, by simp [GlobalNode.lift, c.2]⟩

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

omit [IsProper X.hom] in
/-- A node without punctured labels has no punctured points. -/
lemma GlobalNode.puncturedPoints_eq_empty {ρ : ModuleOperation.{w}} {R : CommAlgCat.{u} k}
    (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) {n : GlobalNode ρ} (hn : n.punctured = ∅) :
    n.puncturedPoints x = ∅ :=
  Finset.eq_empty_of_forall_notMem fun q hq => by
    obtain ⟨i, hi, -⟩ := (GlobalNode.mem_puncturedPoints x).1 hq
    simp [hn] at hi

/-- With no graph taken out the complement is everything. -/
theorem isIso_graphsComplementι {B : Scheme.{u}} {Y S : Over B} [IsSeparated Y.hom] {ι : Type*}
    [Fintype ι] [IsEmpty ι] (x : ι → (S ⟶ Y)) : IsIso (graphsComplementι x) := by
  have h : graphsComplementOpens x = ⊤ := TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun y =>
    (mem_graphsComplementOpens x y).2 isEmptyElim)
  have : Epi (graphsComplementι x).left.base :=
    (TopCat.epi_iff_surjective _).2 fun y => ⟨⟨y, h ▸ trivial⟩, rfl⟩
  have : IsIso ((Over.forget B).map (graphsComplementι x)) :=
    show IsIso (graphsComplementι x).left from IsOpenImmersion.isIso _
  exact isIso_of_reflects_iso _ (Over.forget B)

/-- The part of the curve of a node without punctured labels is all of it. -/
theorem GlobalNode.isIso_ι {ρ : ModuleOperation.{w}} {R : CommAlgCat.{u} k}
    (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) {n : GlobalNode ρ} (hn : n.punctured = ∅) :
    IsIso (graphsComplementι fun p : {p // p ∈ n.puncturedPoints x} => p.1) :=
  have : IsEmpty {p // p ∈ n.puncturedPoints x} :=
    ⟨fun p => by simpa [GlobalNode.puncturedPoints_eq_empty x hn] using p.2⟩
  isIso_graphsComplementι _

/-- The inverse of the inclusion of the part of the curve of a node without punctured labels. -/
def GlobalNode.wholeCurve {ρ : ModuleOperation.{w}} {R : CommAlgCat.{u} k}
    (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) (n : GlobalNode ρ) (hn : n.punctured = ∅) :
    X ⊗ testScheme R ⟶ n.domain x :=
  have := GlobalNode.isIso_ι x hn
  inv (graphsComplementι _)

@[reassoc]
theorem GlobalNode.wholeCurve_ι {ρ : ModuleOperation.{w}} {R : CommAlgCat.{u} k}
    (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) (n : GlobalNode ρ) (hn : n.punctured = ∅) :
    n.wholeCurve x hn ≫ graphsComplementι _ = 𝟙 _ :=
  have := GlobalNode.isIso_ι x hn
  IsIso.inv_hom_id _

namespace GlobalChain

variable {A B C : GlobalChain.{u, w} X G}

/-- The bundle of a cut, on the whole curve, as a point of the stack of bundles.  `X` is any proper
scheme over any commutative ring and `G` any group scheme over it, where the source has a smooth
projective curve and a reductive group.

See more: gaitsgory-outline-gl2 p.34 -/
abbrev cutBundle (A : GlobalChain.{u, w} X G) (n : GlobalNode A.operation) (hn : n.punctured = ∅) :
    BunPoint X G :=
  ⟨A.algebra, (A.torsor n).pullback (n.wholeCurve A.points hn)⟩

/-- Cuts lift to cuts. -/
lemma lift_punctured_eq_empty (f : A.operation ⟶ B.operation) {n : GlobalNode B.operation}
    (hn : n.punctured = ∅) : (n.lift f).punctured = ∅ := by
  change ModuleOperation.labelMap f '' n.punctured = ∅
  rw [hn, Set.image_empty]

/-- The map of the bundle at a cut of a part to that at its lift is one over the curve. -/
theorem fromCurve_cutMap (f : Hom A B) {D : GlobalCut A.operation} {c : GlobalCut B.operation}
    (h : D.1 ≤ c.1.lift f.operation) :
    (X ◁ testHom f.map) ≫ D.1.wholeCurve A.points D.2 = c.1.wholeCurve B.points c.2 ≫
      liftDomain f.operation f.map f.points_eq c.1 ≫ GlobalNode.restrictDomain A.points h := by
  refine graphsComplement.hom_ext ?_
  simp only [liftDomain, GlobalNode.restrictDomain, Category.assoc, GlobalNode.wholeCurve_ι,
    Category.comp_id, GlobalNode.domainHom_ι]
  simp only [← Category.assoc, GlobalNode.domainHom_ι]
  simp [GlobalNode.wholeCurve_ι_assoc, testHom]

/-- The map of bundles of a morphism at a cut of the part: the bundle at a cut below the lift goes
to that at the cut of the part, over the map of algebras, so the forgetful maps to bundles on the
curve are natural.  `X` is any proper scheme over any commutative ring and `G` any group scheme over
it, where the source has a smooth projective curve and a reductive group.

See more: gaitsgory-outline-gl2 p.34 -/
def cutMap (f : Hom A B) {D : GlobalCut A.operation} {c : GlobalCut B.operation}
    (h : D.1 ≤ c.1.lift f.operation) : A.cutBundle D.1 D.2 ⟶ B.cutBundle c.1 c.2 :=
  { map := f.map
    torsor := ((f.torsor c.1).compOver (A.restrict h) rfl).restrict (X ◁ testHom f.map)
      (fromCurve_cutMap f h) }

theorem cutMap_pullbackFst (f : Hom A B) {D : GlobalCut A.operation}
    {c : GlobalCut B.operation} (h : D.1 ≤ c.1.lift f.operation) :
    (BunPoint.Hom.torsor (cutMap f h)).hom ≫ (A.torsor D.1).pullbackFst _ =
      (B.torsor c.1).pullbackFst _ ≫ (f.torsor c.1).hom ≫ (A.restrict h).hom :=
  SchemeTorsor.MapOver.restrict_hom_fst ((f.torsor c.1).compOver (A.restrict h) rfl) _
    (fromCurve_cutMap f h)

/-- The rearrangement of five maps used for composites. -/
theorem comp_assoc₅ {V W W' Y Z Z' U : Over (Spec (CommRingCat.of k))} {g : V ⟶ W}
    {fL : W ⟶ Y} {r₁ : Y ⟶ Z} {r₂ : Z ⟶ U} {b : W ⟶ W'} {fE : W' ⟶ Z'} {r₄ : Y ⟶ Z'}
    {r₅ : Z' ⟶ U} {r₃ : Y ⟶ U} (e₁ : r₁ ≫ r₂ = r₃) (e₂ : r₄ ≫ r₅ = r₃)
    (e₃ : b ≫ fE = fL ≫ r₄) : ((g ≫ fL) ≫ r₁) ≫ r₂ = g ≫ b ≫ fE ≫ r₅ := by
  rw [← Category.assoc b, e₃, Category.assoc, Category.assoc, Category.assoc, e₁, e₂]

/-- The identity gives the identity of bundles. -/
theorem cutMap_id (c : GlobalCut A.operation) (h : c.1 ≤ c.1.lift (Hom.id A).operation) :
    cutMap (Hom.id A) h = 𝟙 (A.cutBundle c.1 c.2) := by
  refine BunPoint.Hom.ext rfl (((A.torsor c.1).isPullback_pullbackFst _).hom_ext ?_ ?_)
  · refine (cutMap_pullbackFst _ h).trans ?_
    change _ ≫ (A.restrict _).hom ≫ (A.restrict h).hom = 𝟙 _ ≫ _
    exact (congrArg (_ ≫ ·) ((A.restrict_trans _ _).trans (A.restrict_refl _))).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  · refine (cutMap (Hom.id A) h).torsor.isPullback.w.trans ?_
    change _ ≫ X ◁ testHom (𝟙 A.algebra) = 𝟙 _ ≫ _
    simp [testHom]

/-- Composites give composites of bundle maps. -/
theorem cutMap_comp (f : Hom A B) (g : Hom B C) {D : GlobalCut A.operation}
    {E : GlobalCut B.operation} {c : GlobalCut C.operation}
    (h : D.1 ≤ c.1.lift (Hom.comp f g).operation) (h₁ : D.1 ≤ E.1.lift f.operation)
    (h₂ : E.1 ≤ c.1.lift g.operation) :
    cutMap (Hom.comp f g) h = cutMap f h₁ ≫ cutMap g h₂ := by
  refine BunPoint.Hom.ext rfl (((A.torsor D.1).isPullback_pullbackFst _).hom_ext ?_ ?_)
  · refine (cutMap_pullbackFst _ h).trans ?_
    change _ = ((BunPoint.Hom.torsor (cutMap g h₂)).hom ≫
      (BunPoint.Hom.torsor (cutMap f h₁)).hom) ≫ _
    rw [Category.assoc, cutMap_pullbackFst, ← Category.assoc (BunPoint.Hom.torsor _).hom,
      cutMap_pullbackFst]
    simp only [Category.assoc]
    exact congrArg (_ ≫ ·) (comp_assoc₅ (A.restrict_trans _ _) (A.restrict_trans _ _)
      (f.naturality h₂))
  · exact (cutMap (Hom.comp f g) h).torsor.isPullback.w.trans
      (cutMap f h₁ ≫ cutMap g h₂).torsor.isPullback.w.symm

/-- The morphism of bundles of cuts of a morphism of chains. -/
abbrev cutBundleMap (f : A ⟶ B) (n : GlobalNode B.operation) (hn : n.punctured = ∅) :
    A.cutBundle (n.lift (GlobalChain.Hom.operation f)) (lift_punctured_eq_empty _ hn) ⟶
      B.cutBundle n hn :=
  cutMap f (D := ⟨_, lift_punctured_eq_empty _ hn⟩) (c := ⟨n, hn⟩) le_rfl

end GlobalChain

end LanglandsStatement
