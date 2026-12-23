import Canon.DerivedGeometry.RanFunctor
import Canon.LanglandsStatement.Hecke.Stack
import Canon.Lemmas.LanglandsStatement.GlobalChain.TwoBundles
import Canon.Lemmas.SatakeTheory.Hecke.LoopModification

/-!
# Tests of the Hecke stack

The tuples are the points of the scheme `X^ι`, with the diagonals they form the functor of the
powers of `X`, and every tuple carries a point of the Hecke stack.
Without points to modify at two bundles are joined exactly when they are isomorphic; in general
they need not be isomorphic.  Between trivial bundles the modifications up to isomorphism are the
double cosets of the group off the graphs by the group on the curve, the morphisms being the pairs
of elements on the curve, so that points have automorphisms; on the affine line the coordinate gives
a modification that is not trivial.
-/

namespace LanglandsStatement.HeckeStackSanity

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands SatakeTheory
open BeilinsonDrinfeldLineWitness (atPoint inv_mult_ne_id line mult point)

section General

variable {k : CommRingCat.{u}} (X G : Over (Spec k)) [GrpObj G] [IsSeparated X.hom]
  (ι : Type u) [Fintype ι]

omit [IsSeparated X.hom] in
/-- The prestack of tuples is that of the points of the scheme `X^ι`. -/
theorem pointsStack_power :
    ∃ F : (DerivedGeometry.ClassicalPrestack.ofFunctor ((algSpec k).rightOp ⋙
        yoneda.obj (BeilinsonDrinfeld.power X ι))).toBasedCategory ⥤ᵇ
          (pointsStack X ι).toBasedCategory,
      F.toFunctor.IsEquivalence ∧ ∀ a, F.obj a = ⟨a.1, BeilinsonDrinfeld.coord a.2⟩ := by
  let α : yoneda.obj (BeilinsonDrinfeld.power X ι) ⟶ markedPoints X ι :=
    { app _ := ↾fun x i => BeilinsonDrinfeld.coord x i
      naturality _ _ f := by
        ext x
        exact funext fun i => BeilinsonDrinfeld.coord_comp f.unop x i }
  refine ⟨DerivedGeometry.ClassicalPrestack.ofFunctorMap ((algSpec k).rightOp.whiskerLeft α),
    ⟨⟨fun h => CategoryOfElements.ext _ _ _ (congrArg Subtype.val h :)⟩, ⟨fun {a b} f => ?_⟩,
      ⟨fun b => ?_⟩⟩, fun _ => rfl⟩
  · exact ⟨⟨f.1, BeilinsonDrinfeld.power_hom_ext fun i =>
      (BeilinsonDrinfeld.coord_comp _ _ i).trans (congrFun f.2 i)⟩, rfl⟩
  · exact ⟨⟨b.1, BeilinsonDrinfeld.tuple b.2⟩, ⟨eqToIso (Sigma.ext rfl (heq_of_eq (funext fun i =>
      BeilinsonDrinfeld.coord_tuple _ i)))⟩⟩

omit [IsSeparated X.hom] in
/-- At the non-empty finite sets the prestacks of tuples are the values of the functor `X^fSet` of
the powers of `X`. -/
theorem pointsStack_powers (I : DerivedGeometry.FiniteSurjections.{u}) :
    pointsStack X I.carrier = .ofFunctor
      ((DerivedGeometry.powers ((algSpec k).rightOp ⋙ yoneda.obj X)).obj (op I)) :=
  rfl

/-- The Hecke stacks lie over this functor: relabelling along a surjection covers its diagonal. -/
theorem heckeDiagonal_heckePoints {I J : DerivedGeometry.FiniteSurjections.{u}}
    [Fintype I.carrier] [Fintype J.carrier] (φ : J ⟶ I) :
    (heckeDiagonal X G φ.toFun φ.surjective).comp (heckePoints X G J.carrier) =
      (heckePoints X G I.carrier).comp (DerivedGeometry.ClassicalPrestack.ofFunctorMap
        ((DerivedGeometry.powers ((algSpec k).rightOp ⋙ yoneda.obj X)).map φ.op)) :=
  rfl

/-- Every bundle with every tuple of points gives a point of the Hecke stack: no modification. -/
noncomputable def unmodified (R : CommAlgCat.{u} k) (x : ι → ((algSpec k).obj (op R) ⟶ X))
    (P : SchemeTorsor G (X ⊗ (algSpec k).obj (op R))) : HeckePoint X G ι :=
  ⟨R, x, P, P, Iso.refl _⟩

/-- For the trivial torsor the Hecke stack has a point over each tuple. -/
theorem heckePoints_surjective [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    (p : (pointsStack X ι).obj) : ∃ A : (heckeStack X G ι).obj, (heckePoints X G ι).obj A = p :=
  ⟨unmodified X G ι p.1 p.2 (SchemeTorsor.trivial G _), rfl⟩

/-- The tuple of a point keeps the labels of its members. -/
theorem eq_of_heckePoints_eq (R : CommAlgCat.{u} k) (x y : ι → ((algSpec k).obj (op R) ⟶ X))
    (P : SchemeTorsor G (X ⊗ (algSpec k).obj (op R)))
    (h : (heckePoints X G ι).obj ⟨R, x, P, P, Iso.refl _⟩ =
      (heckePoints X G ι).obj ⟨R, y, P, P, Iso.refl _⟩) : x = y :=
  eq_of_heq (Sigma.mk.inj h).2

/-- The points over one algebra form a groupoid. -/
theorem isIso_of_isIso_map {A C : HeckePoint X G ι} (m : A ⟶ C) (h : IsIso (HeckePoint.Hom.map m)) :
    IsIso m :=
  have := HeckePoint.isStronglyCocartesian m
  have : IsIso ((HeckePoint.toAlgebra X G ι).map m) := h
  Functor.IsStronglyCocartesian.isIso_of_base_isIso (HeckePoint.toAlgebra X G ι)
    ((HeckePoint.toAlgebra X G ι).map m) m

omit [IsSeparated X.hom] in
/-- With no points to modify at, two bundles are joined exactly when they are isomorphic. -/
theorem modification_empty (R : CommAlgCat.{u} k)
    (x : PEmpty.{u + 1} → ((algSpec k).obj (op R) ⟶ X))
    (P Q : SchemeTorsor G (X ⊗ (algSpec k).obj (op R))) :
    (∃ A : HeckePoint X G PEmpty.{u + 1}, ∃ _ : A.algebra = R, HEq A.source P ∧ HEq A.target Q ∧
        HEq A.points x) ↔ Nonempty (P ≅ Q) := by
  constructor
  · rintro ⟨⟨R', x', P', Q', α⟩, rfl : R' = R, hP, hQ, -⟩
    obtain rfl : P' = P := eq_of_heq hP
    obtain rfl : Q' = Q := eq_of_heq hQ
    have : IsIso (graphsComplementι x').left := by
      have : graphsComplementOpens x' = ⊤ := by
        refine TopologicalSpace.Opens.ext ?_
        change (SetLike.coe (graphsIdeal x').support)ᶜ = Set.univ
        rw [graphsIdeal, Finset.univ_eq_empty, Finset.prod_empty]
        exact compl_eq_top.mpr rfl
      change IsIso (graphsComplementOpens x').ι
      rw [this]
      exact (Scheme.topIso _).isIso_hom
    have : IsIso (graphsComplementι x') :=
      have : IsIso ((Over.forget (Spec k)).map (graphsComplementι x')) := this
      isIso_of_reflects_iso _ (Over.forget (Spec k))
    let back := (SchemeTorsor.MapOver.ofPullback P' (graphsComplementι x')).lift
      (SchemeTorsor.MapOver.idMap P' rfl) (inv (graphsComplementι x')) (IsIso.inv_hom_id _)
    exact ⟨((back.comp (SchemeTorsor.MapOver.ofIso α)).compOver
      (SchemeTorsor.MapOver.ofPullback Q' (graphsComplementι x'))
      (f' := 𝟙 _) (by rw [Category.comp_id, IsIso.inv_hom_id])).toIso rfl⟩
  · rintro ⟨e⟩
    exact ⟨⟨R, x, P, Q, (SchemeTorsor.pullbackFunctor _).mapIso e⟩, rfl, HEq.rfl, HEq.rfl,
      HEq.rfl⟩

/-- Relabelling along a surjection keeps the bundles and composes the tuple. -/
theorem heckeDiagonal_obj {κ : Type u} [Fintype κ] (φ : ι → κ) (hφ : Function.Surjective φ)
    (A : (heckeStack X G κ).obj) :
    ((heckeDiagonal X G φ hφ).obj A).source = A.source ∧
      ((heckeDiagonal X G φ hφ).obj A).target = A.target ∧
        ((heckeDiagonal X G φ hφ).obj A).points = A.points ∘ φ :=
  ⟨rfl, rfl, rfl⟩

end General

section Point

open TwoBundles (curve group bundle algebra)

/-- On a curve that is a point nothing is left off the graph of a point. -/
theorem isEmpty_graphsComplement {B : Scheme.{u}} {X S : Over B} [IsIso X.hom] {ι : Type u}
    [Fintype ι] (x : ι → (S ⟶ X)) (i : ι) : IsEmpty (graphsComplement x).left :=
  ⟨fun y => by
    refine (mem_graphsComplementOpens x y.1).1 y.2 i ⟨Limits.pullback.snd X.hom _ y.1, ?_⟩
    apply (Limits.pullback.snd X.hom S.hom).homeomorph.injective
    change Limits.pullback.snd X.hom _ (Limits.pullback.lift (x i).left (𝟙 _) _
      (Limits.pullback.snd X.hom _ y.1)) = _
    rw [← Scheme.Hom.comp_apply, Limits.pullback.lift_snd]
    rfl⟩

/-- A modification can change the bundle: over `ℚ`, with a point as the curve and `μ₂` as the
group, the trivial bundle and that of the square roots of two are joined. -/
theorem exists_not_isomorphic :
    ∃ (k : CommRingCat.{0}) (X G : Over (Spec k)) (_ : GrpObj G) (_ : IsSeparated X.hom)
      (A : (heckeStack X G PUnit.{1}).obj), IsEmpty (A.source ≅ A.target) := by
  let x : PUnit.{1} → ((algSpec (CommRingCat.of ℚ)).obj (op algebra) ⟶ curve) := fun _ =>
    CartesianMonoidalCategory.toUnit _
  obtain ⟨m⟩ := TwoBundles.exists_map_of_isEmpty ((bundle true).pullback (graphsComplementι x))
    ((bundle false).pullback (graphsComplementι x)) (𝟙 _) (isEmpty_graphsComplement x PUnit.unit)
  exact ⟨_, curve, TwoBundles.group, inferInstance, inferInstance,
    ⟨algebra, x, bundle false, bundle true, m.toIso rfl⟩, TwoBundles.isEmpty_iso_bundle⟩

end Point

section Loops

open scoped MonObj

variable {k : Type u} [CommRing k] (X G : Over (Spec (CommRingCat.of k))) [GrpObj G]
  [IsSeparated X.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] {I : Type u} [Fintype I]

/-- Two trivial bundles joined off the graphs by the translation by `g`. -/
noncomputable def loopPoint {R : CommAlgCat.{u} (CommRingCat.of k)}
    (x : I → ((algSpec (CommRingCat.of k)).obj (op R) ⟶ X)) (g : graphsComplement x ⟶ G) :
    HeckePoint X G I :=
  ⟨R, x, SchemeTorsor.trivial G _, SchemeTorsor.trivial G _, offTranslation (graphsComplementι x) g⟩

omit [IsSeparated X.hom] in
/-- The unit of the group gives the point without modification. -/
theorem loopPoint_one {R : CommAlgCat.{u} (CommRingCat.of k)}
    (x : I → ((algSpec (CommRingCat.of k)).obj (op R) ⟶ X)) :
    loopPoint X G x 1 = ⟨R, x, SchemeTorsor.trivial G _, SchemeTorsor.trivial G _, Iso.refl _⟩ :=
  congrArg (HeckePoint.mk R x _ _) (Iso.symm_self_id _)

/-- Morphisms between points with trivial bundles are double cosets of the group off the graphs
by the group on the curve. -/
theorem exists_hom_loopPoint_iff {R S : CommAlgCat.{u} (CommRingCat.of k)} (f : R ⟶ S)
    {x : I → ((algSpec (CommRingCat.of k)).obj (op R) ⟶ X)}
    {y : I → ((algSpec (CommRingCat.of k)).obj (op S) ⟶ X)}
    (h : ∀ i, y i = (algSpec (CommRingCat.of k)).map f.op ≫ x i) (g : graphsComplement x ⟶ G)
    (g' : graphsComplement y ⟶ G) :
    (∃ m : HeckePoint.Hom (loopPoint X G x g) (loopPoint X G y g'), m.map = f) ↔
      ∃ a b : X ⊗ (algSpec (CommRingCat.of k)).obj (op S) ⟶ G,
        (graphsComplementι y ≫ b) * g' =
          (graphsComplementMap _ x y h ≫ g) * (graphsComplementι y ≫ a) := by
  constructor
  · rintro ⟨⟨f', hf, s, t, hc⟩, hm⟩
    change f' = f at hm
    subst f'
    obtain ⟨a, ha⟩ := SatakeTheory.exists_eq_translateMap _ s
    obtain ⟨b, hb⟩ := SatakeTheory.exists_eq_translateMap _ t
    obtain rfl := SchemeTorsor.MapOver.ext ha
    obtain rfl := SchemeTorsor.MapOver.ext hb
    exact ⟨a, b, (offTranslation_comm_iff _ g g' a b).1 hc⟩
  · rintro ⟨a, b, hc⟩
    exact ⟨⟨f, h, SatakeTheory.translateMap _ a, SatakeTheory.translateMap _ b,
      (offTranslation_comm_iff (graphsComplementMap_ι _ _ _ _) g g' a b).2 hc⟩, rfl⟩

/-- The morphisms are the pairs themselves: each pair of elements on the curve that takes one
modification to the other gives exactly one. -/
theorem existsUnique_hom_loopPoint {R S : CommAlgCat.{u} (CommRingCat.of k)} (f : R ⟶ S)
    {x : I → ((algSpec (CommRingCat.of k)).obj (op R) ⟶ X)}
    {y : I → ((algSpec (CommRingCat.of k)).obj (op S) ⟶ X)}
    (h : ∀ i, y i = (algSpec (CommRingCat.of k)).map f.op ≫ x i) (g : graphsComplement x ⟶ G)
    (g' : graphsComplement y ⟶ G) (a b : X ⊗ (algSpec (CommRingCat.of k)).obj (op S) ⟶ G) :
    (∃! m : HeckePoint.Hom (loopPoint X G x g) (loopPoint X G y g'), m.map = f ∧
      m.source.hom = (translateMap (X ◁ (algSpec (CommRingCat.of k)).map f.op) a).hom ∧
      m.target.hom = (translateMap (X ◁ (algSpec (CommRingCat.of k)).map f.op) b).hom) ↔
      (graphsComplementι y ≫ b) * g' =
        (graphsComplementMap _ x y h ≫ g) * (graphsComplementι y ≫ a) := by
  constructor
  · rintro ⟨⟨f', hf, s, t, hc⟩, ⟨hm, ha, hb⟩, -⟩
    change f' = f at hm
    subst f'
    obtain rfl := SchemeTorsor.MapOver.ext ha
    obtain rfl := SchemeTorsor.MapOver.ext hb
    exact (offTranslation_comm_iff _ g g' a b).1 hc
  · exact fun hc => ⟨⟨f, h, translateMap _ a, translateMap _ b,
      (offTranslation_comm_iff (graphsComplementMap_ι _ _ _ _) g g' a b).2 hc⟩, ⟨rfl, rfl, rfl⟩,
        fun m hm => HeckePoint.Hom.ext hm.1 hm.2.1 hm.2.2⟩

/-- Points have automorphisms: on the punctured line the coordinate multiplies the trivial
`𝔾_m`-bundle. -/
theorem exists_automorphism_ne : ∃ (A : HeckePoint mult mult PUnit.{1}) (m m' : A ⟶ A),
    HeckePoint.Hom.map m = 𝟙 _ ∧ HeckePoint.Hom.map m' = 𝟙 _ ∧ m ≠ m' := by
  have key (a : mult ⊗ point ⟶ mult) :=
    ((existsUnique_hom_loopPoint mult mult (𝟙 (CommAlgCat.of ℚ ℚ)) (x := fun _ : PUnit.{1} => 1)
      (y := fun _ => 1) (fun _ => by simp) 1 1 a a).2 (by simp)).exists
  obtain ⟨m, hm, h, -⟩ := key (CartesianMonoidalCategory.fst _ _)
  obtain ⟨m', hm', h', -⟩ := key 1
  refine ⟨_, m, m', hm, hm', ?_⟩
  rintro rfl
  have h₁ := atPoint mult ≫= translateMap_injective _ (h.symm.trans h')
  refine inv_mult_ne_id ?_
  rw [show 𝟙 mult = 1 by simpa [atPoint] using h₁, inv_one]

/-- On the affine line the trivial `𝔾_m`-bundle has a modification at the origin, by the
coordinate, that no isomorphism of bundles on the line turns into the identity. -/
theorem exists_modification_line : ∃ A : (heckeStack line mult PUnit.{1}).obj,
    A.source = SchemeTorsor.trivial mult _ ∧ A.target = SchemeTorsor.trivial mult _ ∧
      IsEmpty (Quiver.Hom (V := (heckeStack line mult PUnit.{1}).obj) ⟨A.algebra, A.points,
        SchemeTorsor.trivial mult _, SchemeTorsor.trivial mult _, Iso.refl _⟩ A) := by
  obtain ⟨t, ht⟩ := exists_offCoordinate
  refine ⟨loopPoint line mult (R := CommAlgCat.of ℚ ℚ) lineOriginTuple t, rfl, rfl, ⟨fun m => ?_⟩⟩
  have m' : HeckePoint.Hom (loopPoint line mult lineOriginTuple 1)
      (loopPoint line mult lineOriginTuple t) :=
    loopPoint_one line mult (R := CommAlgCat.of ℚ ℚ) lineOriginTuple ▸ m
  obtain ⟨a, b, h⟩ := (exists_hom_loopPoint_iff line mult m'.map m'.points_eq 1 t).1 ⟨m', rfl⟩
  exact ht a b (h.trans (by rw [MonObj.comp_one, one_mul]; rfl))

/-- The trivial bundle with the identity as modification, over the algebra and the point of `A`. -/
noncomputable def identityPoint (A : HeckePoint line mult PUnit.{1}) :
    (heckeStack line mult PUnit.{1}).obj :=
  ⟨A.algebra, A.points, SchemeTorsor.trivial mult _, SchemeTorsor.trivial mult _, Iso.refl _⟩

/-- So a modification of the trivial bundle on the line need not be isomorphic to the identity. -/
theorem exists_isEmpty_identityPoint_hom : ∃ A : (heckeStack line mult PUnit.{1}).obj,
    A.source = SchemeTorsor.trivial mult _ ∧ A.target = SchemeTorsor.trivial mult _ ∧
      IsEmpty (identityPoint A ⟶ A) :=
  exists_modification_line

end Loops

end LanglandsStatement.HeckeStackSanity
