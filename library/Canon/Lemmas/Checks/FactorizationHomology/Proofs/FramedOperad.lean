/-
Framed manifolds form a symmetric monoidal ∞-category under disjoint union.
-/
import Canon.HomologyTheories.Proofs.Model.CoherentNerveFullyFaithful
import Canon.Lemmas.FactorizationHomology.CubeFamiliesMonoidal
import Canon.Lemmas.FactorizationHomology.Properties.Exact

/-!
# Framed manifolds form a symmetric monoidal ∞-category under disjoint union

The ∞-operad `FrOp n` of framed manifolds of dimension `n` and framed embeddings is the operadic
nerve of a topological category, that of pieces and framed embeddings.  Framed manifolds have
disjoint unions, so it is a symmetric monoidal ∞-category (Calaque and Scheimbauer, *A note on the
(∞, n)-category of cobordisms*, Definition 9.6).

## Main definitions and results

* `FactorizationHomology.Checks.PieceCat n`: the topological category of pieces.
* `FactorizationHomology.Checks.nerveIso n`: its operadic nerve is `FrOp n`.
* `FactorizationHomology.Checks.isSymmetricMonoidal_proj`: disjoint union is a symmetric monoidal
  structure.
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory InfinityCat

noncomputable section

namespace FactorizationHomology.Checks

variable {n : ℕ}

/-- Every map of pointed finite sets lifts to a coCartesian edge from every family of pieces over
its source: the disjoint unions of the members. -/
theorem isCoCartesianFibration_proj (n : ℕ) : IsCoCartesianFibration (FrOp.proj.{w} n) := by
  have : ∀ X Y : FrFam.{w} n, KanComplex (SimplicialCategory.sHom X Y) := fun X Y =>
    inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (X ⟶ Y))))
  have : Quasicategory (FrOp.{w} n) := CoherentNerve.quasicategory_simplicialNerve
  refine ⟨innerFibration_of_quasicategory_nerve (D := FinPtd.{w}) _, fun x f hf => ?_⟩
  obtain ⟨X, rfl⟩ : ∃ X : FrFam.{w} n, x = FrOp.vertex X := ⟨_, (FrOp.vertex_family x).symm⟩
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f (hf.trans (FrOp.proj_vertex _))
  obtain ⟨U, g, rfl, hg⟩ := FrFam.exists_isExact X α
  exact ⟨_, FrOp.δ_one_ofNerve_app_mk₁ g, FrOp.proj_app_edge g,
    FrOp.isCoCartesianEdge_of_isExact hg⟩

/-- A piece, as an object of the category of pieces and framed embeddings. -/
def PieceCat (n : ℕ) : Type 1 := ULift.{1} (Piece n)

namespace PieceCat

instance instCategory : Category.{0} (PieceCat n) where
  Hom P Q := Emb1 P.down Q.down
  id P := Emb1.id P.down
  comp f g := g.comp f
  id_comp f := Emb1.comp_id f
  comp_id f := Emb1.id_comp f
  assoc f g h := (Emb1.comp_assoc h g f).symm

instance instTopologicalSpaceHom (P Q : PieceCat n) : TopologicalSpace (P ⟶ Q) :=
  inferInstanceAs (TopologicalSpace (Emb1 P.down Q.down))

/-- The composite of two framed embeddings of pieces depends continuously on both. -/
theorem continuous_comp (P Q R : PieceCat n) :
    Continuous fun p : (P ⟶ Q) × (Q ⟶ R) => p.1 ≫ p.2 :=
  (Emb1.continuous_comp _ _ _).comp continuous_swap

/-- The points of a piece. -/
def points (n : ℕ) : PieceCat n ⥤ Type where
  obj P := P.down.pts
  map f := ↾f.map

/-- The category of finite families of pieces, as a category of operators. -/
abbrev Families (n : ℕ) : Type 1 :=
  OperadicNerve.Fam (points n) (continuous_comp (n := n))

/-- A family in the category of pieces as a family of pieces. -/
def family (X : Families n) : FrFam.{1} n :=
  FrFam.of fun i => (X.2 i).down

/-- Every family of pieces comes from exactly one family in the category of pieces. -/
theorem bijective_family : Function.Bijective (family (n := n)) := by
  constructor
  · rintro ⟨m, X⟩ ⟨m', X'⟩ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj h
    obtain rfl : m = m' := congrArg ULift.down h1
    exact congrArg (Sigma.mk m) (funext fun i => ULift.ext _ _ (congrFun (eq_of_heq h2) i))
  · rintro ⟨⟨m⟩, P⟩
    exact ⟨⟨m, fun i => ⟨P i⟩⟩, rfl⟩

/-- Embeddings of the members of a family in those of another are a morphism of families if
those with the same target have disjoint images. -/
theorem isHom_iff {X Y : Families n} (F : ∀ i : Fin X.1, OperadicNerve.Fam.Component X Y i) :
    OperadicNerve.Fam.IsHom F ↔ FrFam.Slot.IsDisjoint (X := family X) (Y := family Y) F :=
  ⟨fun h => h.2, fun h => ⟨fun _ _ f _ => Emb1.injective_map f, h⟩⟩

/-- The morphisms of families in the category of pieces are those of families of pieces, as
spaces. -/
def homHomeomorph (X Y : Families n) : (X ⟶ Y) ≃ₜ (family X ⟶ family Y) where
  toFun F := ⟨F.1, (isHom_iff F.1).1 F.2⟩
  invFun f := ⟨f.1, (isHom_iff f.1).2 f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- The passage from morphisms in the category of pieces to morphisms of families of pieces respects
composition. -/
theorem homHomeomorph_comp {X Y Z : Families n} (F : X ⟶ Y) (G : Y ⟶ Z) :
    homHomeomorph X Z (F ≫ G) = homHomeomorph X Y F ≫ homHomeomorph Y Z G :=
  rfl

/-- The passage to families of pieces, as a simplicial functor. -/
def functor (n : ℕ) : EnrichedFunctor SSet.{0} (Families n) (FrFam.{1} n) where
  obj := family
  map X Y := TopCat.toSSet.map (TopCat.isoOfHomeo (X := TopCat.of (X ⟶ Y))
    (Y := TopCat.of (family X ⟶ family Y)) (homHomeomorph X Y)).hom
  map_id X := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map f) ?_
    ext u
    rfl
  map_comp X Y Z := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map f) ?_
    ext p
    exact homHomeomorph_comp p.1 p.2

instance isIso_functor_map (X Y : Families n) : IsIso ((functor n).map X Y) :=
  inferInstanceAs (IsIso (TopCat.toSSet.mapIso (TopCat.isoOfHomeo (X := TopCat.of (X ⟶ Y))
    (Y := TopCat.of (family X ⟶ family Y)) (homHomeomorph X Y))).hom)

/-- The ∞-operad of framed manifolds is the operadic nerve of the category of pieces. -/
def nerveIso (n : ℕ) : OperadicNerve (points n) (continuous_comp (n := n)) ≅ FrOp.{1} n :=
  @asIso _ _ (SimplicialNerve (Families n)) (SimplicialNerve (FrFam.{1} n))
    (CoherentNerve.mapOfEnriched (functor n))
    (HomologyTheories.isIso_mapOfEnriched (functor n) bijective_family)

/-- On single morphisms the simplicial functor is this passage to families of pieces. -/
theorem underlying_functor_map {X Y : Families n} (F : X ⟶ Y) :
    (CoherentNerve.underlying (functor n)).map F = homHomeomorph X Y F := by
  rw [CoherentNerve.underlying_map, OperadicNerve.Fam.homEquiv'_eq]
  exact (FrFam.homEquiv'_symm_eq _).trans rfl

/-- The identification with the operadic nerve lies over pointed finite sets. -/
theorem nerveIso_hom_comp_proj (n : ℕ) :
    (nerveIso n).hom ≫ FrOp.proj n = OperadicNerve.proj (points n) continuous_comp := by
  ext d T
  refine HomologyTheories.toNerveApp_comp_enriched (functor n)
    (OperadicNerve.Fam.isConstantOnEdges_indexFunctor _ _) (FrFam.isConstantOnEdges_indexFunctor n)
    ?_ d.unop.len T
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y F => heq_of_eq ?_
  exact congrArg (FrFam.indexFunctor n).map (underlying_functor_map F)

end PieceCat

/-- **Disjoint union is a symmetric monoidal structure.**  The ∞-operad of framed manifolds and
framed embeddings is a symmetric monoidal ∞-category. -/
theorem isSymmetricMonoidal_proj (n : ℕ) : IsSymmetricMonoidal (FrOp.proj.{1} n) := by
  refine ⟨isCoCartesianFibration_proj n, fun m => ?_⟩
  obtain ⟨F, hF, hE⟩ := OperadicNerve.segal_proj (PieceCat.points n) PieceCat.continuous_comp m
  have sq : IsPullback (PieceCat.nerveIso n).inv (FrOp.proj.{1} n)
      (OperadicNerve.proj (PieceCat.points n) PieceCat.continuous_comp) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by
      rw [Category.comp_id, ← PieceCat.nerveIso_hom_comp_proj, Iso.inv_hom_id_assoc]⟩
  exact exists_isAssociatedFunctor_of_isPullback_of_eq sq (fun i => NFin.rho m i)
    (fun i => NFin.rho m i) (fun _ => rfl) rfl (fun _ => rfl) F hF hE

end FactorizationHomology.Checks
