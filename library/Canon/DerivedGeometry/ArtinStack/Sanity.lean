import Canon.DerivedGeometry.ArtinStack
import Canon.DerivedGeometry.HomotopyAlgebra.Sanity
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.QuasiCompactScheme
import Canon.DerivedGeometry.SmoothPoints.Sanity
import Canon.Lemmas.DerivedGeometry.AnimatedInitial
import Canon.Lemmas.DerivedGeometry.ArtinStack.DerivedSchemes
import Canon.Lemmas.DerivedGeometry.ArtinStack.FormalCompletion
import Canon.Lemmas.DerivedGeometry.ArtinStack.PointCopies
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.FiniteGroup
import Canon.Lemmas.DerivedGeometry.EmptyStack
import Canon.Lemmas.DerivedGeometry.SmoothPoints.AlgebraPoint
import Canon.Lemmas.DerivedGeometry.SmoothPointsAux
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.AtlasFields
import Canon.Lemmas.DerivedGeometry.ZeroAlgebra
import Canon.Lemmas.InfinityCat.EdgeSubcomplexEquivalence
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.StronglyInitialFullSubcomplex
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.FurtherTheorems.PerfectStacks.Equivalence
import Canon.Lemmas.FurtherNotions.JointSurjectivity.Affine
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves
import Mathlib.RingTheory.Spectrum.Prime.Basic

/-!
# Tests for Artin stacks

Smooth atlases:
* `isSmoothAtlas_spec_iff`, `isSmoothAtlas_point_iff`: over the rationals an atlas of an affine is
  a family of smooth maps of algebras that covers the spectrum; `isSmoothAtlas_identityPoint`,
  `isSmoothAtlas_affineLine` are examples.
* `not_isSmoothAtlas_empty`, `not_isSmoothAtlas_point_empty`: the empty family covers nothing with
  a prime; `not_isSmoothAtlas_dualNumber`: flat and surjective is not enough.
* `isSmoothAtlas_iff_isAffineAtlas`: they are the atlases by affines for the smooth maps.
* `isSmoothAtlas_iff_isSmoothOver`: over an Artin stack the members are the affines whose map to it
  is smooth, as for Artin stacks of all levels.

Artin stacks:
* `isArtinStack_iff_isHigherArtinStack`: with affine diagonal these are the Artin stacks of all
  levels.
* `isArtinStack_spec`, `isArtinStack_of_isQuasiCompactScheme`: affine schemes and derived schemes
  with affine diagonal; `isArtinStack_doubledLine`: the line with doubled origin, not affine;
  `isSmoothAtlas_trivialTorsor`: the torsors under a finite group, no scheme.
* `isDerivedStack_point`, `isArtinStack_point`: the point, with the atlas by itself;
  `isArtinStack_zeroLocus`: the empty stack, with the atlas by no affines.
* `isArtinStack_pointCopies_iff`: disjoint unions of copies of the point are Artin stacks exactly
  when the copies are small in number, finite or not.
* `not_isArtinStack_of_separate`, `not_isArtinStack_twoPoints`: no constant family of two points;
  `not_isArtinStack_of_isEmpty`: no prestack without points; `not_isArtinStack_nilpotentLocus`: no
  formal completion, though it is a derived stack with affine diagonal.

Affine schemes smooth over a stack:
* `mem_smoothAffines_iff`, `edge_mem_smoothAffines_iff`, `mem_smoothAffinesSmoothMaps_iff`,
  `edge_mem_smoothAffinesSmoothMaps_iff`, `smoothAffinesSmoothMaps_le`: their objects and maps;
  `mem_smoothAffines_iff_isSmoothOver`: over an Artin stack they are those whose map to it
  is smooth.
* `nonempty_edge_smoothAffines_iff`, `nonempty_edge_smoothAffinesSmoothMaps_iff`: their maps go
  against those of points; `isStronglyInitial_smoothAffines_spec`: so in the
  opposite of those over `Spec A` the identity is initial.
* `unop_op`, `op_unop`: `SSet.Subcomplex.unop` undoes the opposite of a simplicial subset.
* `mem_range_ι_iff`, `exists_iso_op_ι`: the diagram of points of a category of affine schemes over
  `Y` is the opposite of its inclusion.
* `smoothPoints_eq_preimage`: the dg points over affines smooth over `Y` with smooth maps are the
  simplices over `smoothAffinesSmoothMaps Y`.
* `discreteVertex_mem_smoothAffines_iff`: over the point they are the smooth algebras;
  `origin_mem_smoothAffines`, `origin_notMem_smoothAffinesSmoothMaps`: the origin of the affine
  line is a map between them that is not smooth; `exists_not_mem_smoothAffines_twoPoints`: not
  every affine is smooth.
-/

namespace DerivedGeometry.ArtinStackSanity

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

universe u

variable {k : Type u} [CommRing k] (Y : Prestack k)

/-- The dg points smooth over `Y` with smooth maps are those over the points of the affine schemes
in `smoothAffinesSmoothMaps Y`. -/
theorem smoothPoints_eq_preimage :
    Prestack.smoothPoints Y =
      (Prestack.smoothAffinesSmoothMaps Y).unop.preimage (Prestack.dgPoints.point Y) := by
  ext d x
  refine forall_congr' fun e ↦ ?_
  simp only [Set.mem_ofPred_eq, δ_naturality_apply]
  rw [← NatTrans.naturality_apply (Prestack.dgPoints.point Y)]
  rfl

/-- The affine scheme of a point is smooth over `Y` exactly when the point is smooth. -/
theorem mem_smoothAffines_iff (y : Y.points _⦋0⦌) :
    opObjEquiv.symm y ∈ (Prestack.smoothAffines Y).obj (op ⦋0⦌) ↔ Prestack.IsSmoothPoint Y y := by
  change y ∈ (Prestack.smoothAffines Y).unop.obj (op ⦋0⦌) ↔ _
  refine ⟨fun h ↦ ?_, fun h v ↦ ?_⟩
  · have := h (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at this
  · obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    rwa [op_id, Functor.map_id_apply]

/-- With smooth maps only there are no more affines than with all maps. -/
theorem smoothAffinesSmoothMaps_le :
    Prestack.smoothAffinesSmoothMaps Y ≤ Prestack.smoothAffines Y := by
  change (Prestack.smoothAffinesSmoothMaps Y).unop ≤ (Prestack.smoothAffines Y).unop
  intro d x hx v
  have h := (hx (SimplexCategory.const ⦋1⦌ d.unop (v.toOrderHom 0))).1
  change Prestack.IsSmoothPoint Y _ at h
  rw [SimplicialObject.δ, ← Functor.map_comp_apply] at h
  change Prestack.IsSmoothPoint Y _
  convert h using 3
  rw [← op_comp]
  refine congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a ↦ ?_)))
  obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
  rfl

/-- The map of affine schemes of an edge of points lies in `smoothAffines Y` exactly when its two
ends are smooth. -/
theorem edge_mem_smoothAffines_iff {x y : Y.points _⦋0⦌} (e : SSet.Edge x y) :
    opObjEquiv.symm e.edge ∈ (Prestack.smoothAffines Y).obj (op ⦋1⦌) ↔
      Prestack.IsSmoothPoint Y x ∧ Prestack.IsSmoothPoint Y y :=
  ⟨fun h ↦ ⟨e.src_eq ▸ h (SimplexCategory.δ 1), e.tgt_eq ▸ h (SimplexCategory.δ 0)⟩,
    fun h ↦ InfinityCat.edge_mem_fullSubcomplex_of_mem e h.1 h.2⟩

/-- The affine schemes smooth over `Y` are the same with the smooth maps only. -/
theorem mem_smoothAffinesSmoothMaps_iff (y : Y.points _⦋0⦌) :
    opObjEquiv.symm y ∈ (Prestack.smoothAffinesSmoothMaps Y).obj (op ⦋0⦌) ↔
      Prestack.IsSmoothPoint Y y := by
  refine ⟨fun h ↦ (mem_smoothAffines_iff Y y).1 (smoothAffinesSmoothMaps_le Y _ h), fun h e ↦ ?_⟩
  obtain rfl : e = SimplexCategory.σ 0 := SimplexCategory.isTerminalZero.hom_ext _ _
  have hσ : Y.proj.app _ (Y.points.σ 0 y) = (animatedAlgebras k).σ 0 (Y.proj.app _ y) :=
    NatTrans.naturality_apply Y.proj _ y
  exact ⟨(SSet.Edge.id y).src_eq.symm ▸ h, (SSet.Edge.id y).tgt_eq.symm ▸ h,
    hσ.symm ▸ animatedAlgebras.isSmooth_σ _⟩

/-- The map of affine schemes of an edge of points lies in `smoothAffinesSmoothMaps Y` exactly when
its two ends are smooth and its map of algebras is smooth. -/
theorem edge_mem_smoothAffinesSmoothMaps_iff {x y : Y.points _⦋0⦌} (e : SSet.Edge x y) :
    opObjEquiv.symm e.edge ∈ (Prestack.smoothAffinesSmoothMaps Y).obj (op ⦋1⦌) ↔
      Prestack.IsSmoothPoint Y x ∧ Prestack.IsSmoothPoint Y y ∧
        animatedAlgebras.IsSmooth (Y.proj.app _ e.edge) := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy, he⟩ ↦ InfinityCat.edge_mem_edgeSubcomplex
    (x := ⟨x, (mem_smoothAffinesSmoothMaps_iff Y x).2 hx⟩)
    (y := ⟨y, (mem_smoothAffinesSmoothMaps_iff Y y).2 hy⟩) e
    ⟨e.src_eq.symm ▸ hx, e.tgt_eq.symm ▸ hy, he⟩⟩
  have h := InfinityCat.edge_mem_of_mem_edgeSubcomplex h
  exact ⟨e.src_eq ▸ h.1, e.tgt_eq ▸ h.2.1, h.2.2⟩

/-- Every simplicial subset of `X` is the opposite of its opposite. -/
theorem unop_op {X : SSet.{u}} (A : X.Subcomplex) : A.op.unop = A :=
  rfl

/-- Every simplicial subset of `X.op` is the opposite of its opposite. -/
theorem op_unop {X : SSet.{u}} (A : X.op.Subcomplex) : A.unop.op = A :=
  rfl

/-- Edges of a simplicial subset of the opposite run against those of the simplicial set. -/
theorem nonempty_edge_subcomplex_op_iff {X : SSet.{u}} (A : X.Subcomplex) {x y : X _⦋0⦌}
    (hx : x ∈ A.obj (op ⦋0⦌)) (hy : y ∈ A.obj (op ⦋0⦌)) :
    Nonempty (SSet.Edge (X := (A.op : SSet.{u})) ⟨opObjEquiv.symm x, hx⟩ ⟨opObjEquiv.symm y, hy⟩) ↔
      ∃ e : SSet.Edge y x, e.edge ∈ A.obj (op ⦋1⦌) :=
  ⟨fun ⟨e⟩ ↦ ⟨.mk (opObjEquiv e.edge.1)
      ((δ_opObjEquiv X 1 e.edge.1).trans (congrArg (fun z ↦ opObjEquiv z.1) e.tgt_eq))
      ((δ_opObjEquiv X 0 e.edge.1).trans (congrArg (fun z ↦ opObjEquiv z.1) e.src_eq)), e.edge.2⟩,
    fun ⟨e, he⟩ ↦ ⟨.mk ⟨opObjEquiv.symm e.edge, he⟩
      (Subtype.ext ((op_δ X 1 _).trans (congrArg opObjEquiv.symm e.tgt_eq)))
      (Subtype.ext ((op_δ X 0 _).trans (congrArg opObjEquiv.symm e.src_eq)))⟩⟩

/-- Maps between the affine schemes smooth over `Y` go against the maps of points. -/
theorem nonempty_edge_smoothAffines_iff {x y : Y.points _⦋0⦌}
    (hx : Prestack.IsSmoothPoint Y x) (hy : Prestack.IsSmoothPoint Y y) :
    Nonempty (SSet.Edge (X := (Prestack.smoothAffines Y : SSet.{u + 1}))
      ⟨opObjEquiv.symm x, (mem_smoothAffines_iff Y x).2 hx⟩
      ⟨opObjEquiv.symm y, (mem_smoothAffines_iff Y y).2 hy⟩) ↔ Nonempty (SSet.Edge y x) :=
  (nonempty_edge_subcomplex_op_iff (Prestack.smoothAffines Y).unop _ _).trans
    ⟨fun ⟨e, _⟩ ↦ ⟨e⟩, fun ⟨e⟩ ↦ ⟨e, (edge_mem_smoothAffines_iff Y e).2 ⟨hy, hx⟩⟩⟩

/-- With smooth maps only, they go against the smooth maps of points. -/
theorem nonempty_edge_smoothAffinesSmoothMaps_iff {x y : Y.points _⦋0⦌}
    (hx : Prestack.IsSmoothPoint Y x) (hy : Prestack.IsSmoothPoint Y y) :
    Nonempty (SSet.Edge (X := (Prestack.smoothAffinesSmoothMaps Y : SSet.{u + 1}))
      ⟨opObjEquiv.symm x, (mem_smoothAffinesSmoothMaps_iff Y x).2 hx⟩
      ⟨opObjEquiv.symm y, (mem_smoothAffinesSmoothMaps_iff Y y).2 hy⟩) ↔
        ∃ e : SSet.Edge y x, animatedAlgebras.IsSmooth (Y.proj.app _ e.edge) :=
  (nonempty_edge_subcomplex_op_iff (Prestack.smoothAffinesSmoothMaps Y).unop _ _).trans
    (exists_congr fun e ↦ (edge_mem_smoothAffinesSmoothMaps_iff Y e).trans
      ⟨fun h ↦ h.2.2, fun h ↦ ⟨hy, hx, h⟩⟩)

/-- The diagram of points of a category `D` of affine schemes over `Y` takes the points whose affine
schemes lie in `D`. -/
theorem mem_range_ι_iff (D : Prestack.AffineSubcomplex Y) {n : SimplexCategoryᵒᵖ}
    (y : Y.points.obj n) : y ∈ Set.range (D.ι.app n) ↔ opObjEquiv.symm y ∈ D.obj n :=
  ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩

/-- The diagram of points of `D` is the opposite of the inclusion of `D`, each simplex of `D`
standing for itself. -/
theorem exists_iso_op_ι (D : Prestack.AffineSubcomplex Y) :
    ∃ e : (D : SSet.{u + 1}).op ≅ (D.unop : SSet.{u + 1}),
      (∀ n x, (e.hom.app n x).1 = opObjEquiv (opObjEquiv x).1) ∧ e.hom ≫ D.ι =
        opFunctor.map (Subcomplex.ι D) ≫ opFunctorCompOpFunctorIso.hom.app Y.points :=
  ⟨NatIso.ofComponents (fun n ↦ (opObjEquiv (X := (D : SSet.{u + 1})) (n := n)).toIso) fun f ↦ by
    ext x
    exact Subtype.ext (congrArg (fun g ↦ Y.points.map (Quiver.Hom.op g) (opObjEquiv x.1))
      (SimplexCategory.rev_map_rev_map f.unop)), fun _ _ ↦ rfl, rfl⟩

/-- An Artin stack has, for any two points over one algebra, a point under both. -/
theorem not_isArtinStack_of_separate (y y' : Y.points _⦋0⦌)
    (h : Y.proj.app _ y = Y.proj.app _ y')
    (hsep : ∀ x : Y.points _⦋0⦌, IsEmpty (SSet.Edge y x) ∨ IsEmpty (SSet.Edge y' x)) :
    ¬Prestack.IsArtinStack Y := fun hY ↦ by
  obtain ⟨c, -⟩ := hY.2.1 ⟨(y, y'), h⟩
  have e := slicePointEdge c.1.2
  rw [← show (diagonal Y.proj).app _ c.1.1 = _ from c.2] at e
  exact (hsep c.1.1).elim (fun h ↦ h.false (e.map ((fibreProduct _ _).ι ≫ fst _ _)))
    fun h ↦ h.false (e.map ((fibreProduct _ _).ι ≫ snd _ _))

/-- A prestack without points is no Artin stack: a derived stack has a point over the zero
algebra. -/
theorem not_isArtinStack_of_isEmpty (hY : IsEmpty (Y.points _⦋0⦌)) : ¬Prestack.IsArtinStack Y :=
  fun h ↦ by
    obtain ⟨Z, hZ⟩ := exists_isStronglyFinal_animatedAlgebras k
    obtain ⟨y, -⟩ := IsDerivedStack.exists_point_over h.1 hZ
    exact hY.false y

/-- The smooth atlases are the atlases by affines for the set of smooth maps of algebras. -/
theorem isSmoothAtlas_iff_isAffineAtlas {ι : Type (u + 1)} (v : ι → Y.points _⦋0⦌) :
    Prestack.IsSmoothAtlas Y v ↔ IsAffineAtlas (animatedAlgebras.piZero k) Y.proj v
      {e | animatedAlgebras.IsSmooth e} :=
  Iff.rfl

/-- The empty family is no smooth atlas when some point has a prime. -/
theorem not_isSmoothAtlas_empty {ι : Type (u + 1)} [IsEmpty ι] (v : ι → Y.points _⦋0⦌)
    (y : Y.points _⦋0⦌) (p : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) Y.proj y)) :
    ¬Prestack.IsSmoothAtlas Y v :=
  fun h ↦ (h.2 y p).elim fun i _ ↦ isEmptyElim i

/-- The empty family is no smooth atlas of the point over a nonzero ring. -/
theorem not_isSmoothAtlas_point_empty [Nontrivial k] {ι : Type (u + 1)} [IsEmpty ι]
    (v : ι → (Prestack.point k).points _⦋0⦌) : ¬Prestack.IsSmoothAtlas (Prestack.point k) v := by
  let x : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌ :=
    ComposableArrows.mk₀ (CommAlgCat.of k k)
  let y : (Prestack.point k).points _⦋0⦌ := HomotopyAlgebraSanity.discreteSimplex x
  have e : pointRing (animatedAlgebras.piZero k) (Prestack.point k).proj y ≅ CommAlgCat.of k k :=
    (HomotopyAlgebraSanity.piZeroDiscreteIso x).app (0 : Fin 1)
  have : Nontrivial (pointRing (animatedAlgebras.piZero k) (Prestack.point k).proj y) :=
    (CommAlgCat.algEquivOfIso e).toEquiv.nontrivial
  exact not_isSmoothAtlas_empty (Prestack.point k) v y Classical.ofNonempty

/-- Two points of different labels in the prestack with two points over every algebra map to no
common point. -/
theorem isEmpty_edge_twoPoints {y y' : (Prestack.twoPoints k).points _⦋0⦌} (h : y.2 ≠ y'.2)
    (x : (Prestack.twoPoints k).points _⦋0⦌) :
    IsEmpty (SSet.Edge y x) ∨ IsEmpty (SSet.Edge y' x) := by
  by_contra hx
  rw [not_or, not_isEmpty_iff, not_isEmpty_iff] at hx
  obtain ⟨⟨e⟩, ⟨e'⟩⟩ := hx
  exact h ((Prestack.twoPoints.label_eq_of_edge e).trans
    (Prestack.twoPoints.label_eq_of_edge e').symm)

/-- A constant family of two points over every algebra is no Artin stack. -/
theorem not_isArtinStack_twoPoints : ¬Prestack.IsArtinStack (Prestack.twoPoints k) := by
  let y (b : Bool) : (Prestack.twoPoints k).points _⦋0⦌ :=
    (animatedAlgebras.ofAlgebra (k := k) k, (⟨b⟩ : ULift.{u + 1} Bool))
  exact not_isArtinStack_of_separate _ (y false) (y true) rfl
    (isEmpty_edge_twoPoints fun h ↦ Bool.false_ne_true (congrArg ULift.down h))

/-- A point whose affine meets that of some other point nowhere is not smooth: the fibre product
of the two affines has no point at all. -/
theorem not_isSmoothPoint_of_separate (y y' : Y.points _⦋0⦌)
    (hsep : ∀ x : Y.points _⦋0⦌, IsEmpty (SSet.Edge y x) ∨ IsEmpty (SSet.Edge y' x)) :
    ¬Prestack.IsSmoothPoint Y y := fun h ↦ by
  obtain ⟨c, -⟩ := h.exists_initial y'
  have hc : (InfinityCat.altSlice.forget (SSet.const y : Δ[0] ⟶ Y.points)).app _ c.1.1 =
      (InfinityCat.altSlice.forget (SSet.const y' : Δ[0] ⟶ Y.points)).app _ c.1.2 := c.2
  have e := slicePointEdge c.1.1
  have e' := slicePointEdge c.1.2
  rw [hc] at e
  exact (hsep _).elim (fun h ↦ h.false e) fun h ↦ h.false e'

/-- Over a constant family of two points over every algebra the affine scheme of a point over the
ground algebra is not smooth. -/
theorem exists_not_mem_smoothAffines_twoPoints :
    ∃ y, y ∉ (Prestack.smoothAffines (Prestack.twoPoints k)).obj (op ⦋0⦌) := by
  let y : (Prestack.twoPoints k).points _⦋0⦌ :=
    (animatedAlgebras.ofAlgebra (k := k) k, (⟨false⟩ : ULift.{u + 1} Bool))
  obtain ⟨y', hy'⟩ := Prestack.twoPoints.exists_ne y
  exact ⟨opObjEquiv.symm y, fun h ↦ not_isSmoothPoint_of_separate _ y y'
    (isEmpty_edge_twoPoints hy') ((mem_smoothAffines_iff _ y).1 h)⟩

/-- Any map between simplicial sets with one simplex in each degree is an equivalence. -/
theorem isEquivalence_of_unique {X Y : SSet.{u}} [∀ n, Unique (X.obj n)] [∀ n, Unique (Y.obj n)]
    (F : X ⟶ Y) : InfinityCat.IsEquivalence F := by
  let G : Y ⟶ X :=
    { app := fun n ↦ ↾fun _ ↦ default
      naturality := fun _ _ _ ↦ by ext; exact Subsingleton.elim _ _ }
  have hq : ∀ {Z : SSet.{u}} [∀ n, Unique (Z.obj n)], Quasicategory Z := fun {Z} _ ↦
    ⟨fun n i σ _ _ ↦ ⟨yonedaEquiv.symm default, by ext d x; exact Subsingleton.elim _ _⟩⟩
  have ht : ∀ {Z : SSet.{u}} [∀ n, Unique (Z.obj n)] (f g : Z ⟶ Z),
      InfinityCat.AreNaturallyEquivalent f g := fun {Z} _ f g ↦
    ⟨fst Z Δ[1] ≫ f, by ext d x; exact Subsingleton.elim _ _,
      by ext d x; exact Subsingleton.elim _ _, fun v ↦
        ⟨.mk default (Subsingleton.elim _ _) (Subsingleton.elim _ _),
          .mk default (Subsingleton.elim _ _) (Subsingleton.elim _ _),
          ⟨.mk default (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩,
          ⟨.mk default (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩⟩⟩
  exact ⟨hq, hq, G, ht _ _, ht _ _⟩

/-- The identity left fibration is local along every map over the base. -/
theorem isLocalAlong_point {B : SSet.{u}} {T T' : Over B} (g : T ⟶ T') :
    SSet.IsLocalAlong g (Over.mk (𝟙 B)) := by
  have hu : ∀ (S : Over B) n, Unique ((SSet.overSHom S (Over.mk (𝟙 B))).obj n) := fun S n ↦
    { default := ⟨{ app := fun m _ ↦ S.hom.app m
                    naturality := fun φ _ ↦ S.hom.naturality φ }, fun _ _ ↦ rfl⟩
      uniq := fun σ ↦ Subtype.ext (Functor.HomObj.ext (funext fun m ↦ funext fun f ↦ σ.2 m f)) }
  have := hu T; have := hu T'
  exact isEquivalence_of_unique _

/-- The point is a derived stack. -/
theorem isDerivedStack_point : IsDerivedStack (Prestack.point k).obj :=
  ⟨(Prestack.point k).2, fun _ _ _ ↦ isLocalAlong_point _, fun _ _ _ _ _ _ _ ↦ isLocalAlong_point _⟩

/-- A strongly initial point of a prestack is a smooth atlas by itself: its base changes are
identities and it maps to every point. -/
theorem isSmoothAtlas_of_isStronglyInitial [Quasicategory Y.points] {a : Y.points _⦋0⦌}
    (ha : InfinityCat.IsStronglyInitial a) :
    Prestack.IsSmoothAtlas Y fun _ : PUnit.{u + 2} ↦ a := by
  refine ⟨fun _ ↦ SmoothPointsSanity.isSmoothPoint_of_isHomInitial Y ha.isHomInitial,
    fun y p ↦ ?_⟩
  obtain ⟨e⟩ := ha.nonempty_edge y
  refine ⟨PUnit.unit, y, SSet.Edge.id y, e, p, ?_⟩
  rw [show pointMap (animatedAlgebras.piZero k) Y.proj (SSet.Edge.id y) = 𝟙 _ by
    rw [pointMap, SSet.Edge.map_id]
    exact nerve.homEquiv_id _]
  rfl

/-- Example: `Spec A` has the smooth atlas by its identity point. -/
theorem isSmoothAtlas_identityPoint (A : (animatedAlgebras k) _⦋0⦌) :
    Prestack.IsSmoothAtlas (Prestack.Spec A) fun _ : PUnit.{u + 2} ↦
      Prestack.Spec.identityPoint A :=
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (Prestack.Spec A).points :=
    inferInstanceAs (Quasicategory
      (InfinityCat.altSlice (SSet.const A : Δ[0] ⟶ animatedAlgebras k)))
  isSmoothAtlas_of_isStronglyInitial _ (InfinityCat.HomInitial.isStronglyInitial_identity A)

/-- Example: the point `pt = Spec k` is an Artin stack, with the atlas by itself, over every
ring. -/
theorem isArtinStack_point : Prestack.IsArtinStack (Prestack.point k) := by
  obtain ⟨a, ha⟩ : ∃ a : (animatedAlgebras k) _⦋0⦌, InfinityCat.IsStronglyInitial a :=
    ⟨_, animatedAlgebras.isStronglyInitial_ofAlgebra⟩
  have : Quasicategory (Prestack.point k).points := animatedAlgebras.quasicategory k
  have : Mono (Prestack.point k).obj.hom := inferInstanceAs (Mono (𝟙 (animatedAlgebras k)))
  exact ⟨isDerivedStack_point, FurtherTheory.hasAffineDiagonal_of_mono _, PUnit.{u + 2},
    inferInstance, fun _ ↦ a, isSmoothAtlas_of_isStronglyInitial _ ha⟩

/-- Example without a hypothesis: the empty stack, whose points are the algebras with zero
components, is an Artin stack, with the atlas by no affines. -/
theorem isArtinStack_zeroLocus :
    Prestack.IsArtinStack (⟨zeroLocus k, leftFibrations_zeroLocus k⟩ : Prestack k) := by
  let Z : Prestack k := ⟨zeroLocus k, leftFibrations_zeroLocus k⟩
  have : Mono Z.obj.hom := inferInstanceAs (Mono (SSet.Subcomplex.ι _))
  refine ⟨isDerivedStack_zeroLocus, FurtherTheory.hasAffineDiagonal_of_mono Z, PEmpty.{u + 2},
    inferInstance, fun i ↦ i.elim, fun i ↦ i.elim, fun y p ↦ ?_⟩
  have : Subsingleton (pointRing (animatedAlgebras.piZero k) Z.proj y) :=
    vertex_mem_fullSubcomplex_iff_pred _ _ |>.1 y.2
  exact (p.isPrime.ne_top (Subsingleton.elim _ _)).elim

/-- Example: over the rationals every affine scheme is an Artin stack, with the atlas by itself. -/
theorem isArtinStack_spec [Algebra ℚ k] (A : (animatedAlgebras k) _⦋0⦌) :
    Prestack.IsArtinStack (Prestack.Spec A) :=
  ⟨SatakeTheory.AnimatedEquivalence.isDerivedStack_spec A,
    FurtherTheorems.PerfectStacks.hasAffineDiagonal_of_isStronglyInitial
      (InfinityCat.HomInitial.isStronglyInitial_identity A), PUnit.{u + 2}, inferInstance, _,
    isSmoothAtlas_identityPoint A⟩

/-- **Derived schemes with affine diagonal**, over the rationals, are Artin stacks, with the atlas
by affine opens that cover them. -/
theorem isArtinStack_of_isQuasiCompactScheme [Algebra ℚ k] (hY : Y.IsQuasiCompactScheme)
    (hd : HasAffineDiagonal Y.proj) : Prestack.IsArtinStack Y := by
  obtain ⟨hs, n, P, hP, hcov⟩ := hY
  choose v hv using fun i ↦ (hP i).2
  refine ⟨hs, hd, ULift.{u + 1} (Fin n), inferInstance, fun i ↦ (v i.down).1, fun i ↦
    Prestack.isSmoothPoint_of_isAffineOpenPoint
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hd
        ⟨_, (hP i.down).1, (v i.down).2, hv i.down⟩,
    isJointlySurjective_of_fields Y.property fun z hz ↦ ⟨z, hz, ⟨SSet.Edge.id _⟩, ?_⟩⟩
  obtain ⟨i, hi⟩ := hcov z.pt (MulEquiv.isField hz (CommAlgCat.algEquivOfIso z.ringIso).toMulEquiv)
  obtain ⟨d⟩ := (hv i).nonempty_edge ⟨z.pt, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hi⟩
  exact ⟨⟨i⟩, ⟨d.map (InfinityCat.fullSubcomplex Y.points (P i)).ι⟩⟩

/-- Example: two copies of `Spec k` glued where `x` is invertible, for `k = K[x]` the line with
doubled origin, are an Artin stack that is not affine. -/
theorem isArtinStack_doubledLine [IsDomain k] [Algebra ℚ k] {x : k} (hx : x ≠ 0)
    (hu : ¬IsUnit x) :
    let Y := FurtherNotions.doubledPrestack (PrimeSpectrum.basicOpen x)
    Prestack.IsArtinStack Y ∧ ¬∃ v : Y.points _⦋0⦌, InfinityCat.IsStronglyInitial v :=
  ⟨isArtinStack_of_isQuasiCompactScheme _ ⟨isDerivedStack_nerveElements_schemePoints _
      (InfinityCat.areNaturallyEquivalent_refl _),
        FurtherNotions.hasFiniteAffineOpenCover_doubledPrestack _⟩
      (FurtherNotions.hasAffineDiagonal_doubledPrestack rfl),
    (SmoothPointsSanity.exists_isSmoothPoint_doubledLine hx hu).1⟩

/-- Example: the torsors under a nontrivial finite group form an Artin stack that is no scheme, with
the atlas by the trivial torsor. -/
theorem isSmoothAtlas_trivialTorsor (K : Type u) [Field K] [Algebra ℚ K] (G : Type) [Fintype G]
    [DecidableEq G] [Group G] [Nontrivial G] :
    Prestack.IsArtinStack (finiteGroupTorsors K G) ∧
      ¬Prestack.IsQuasiCompactScheme (finiteGroupTorsors K G) ∧
      Prestack.IsSmoothAtlas (finiteGroupTorsors K G)
        fun _ : PUnit.{u + 2} ↦ torsorPrestack.trivialPoint K _ :=
  ⟨isArtinStack_finiteGroupTorsors K G, not_isQuasiCompactScheme_finiteGroupTorsors K G,
    torsorPrestack.isSmoothAtlas (torsorPrestack.isStronglyInitial_trivialPoint K _)⟩

/-- The identity of `Spec A` is initial in the opposite of the affine schemes smooth over it. -/
theorem isStronglyInitial_smoothAffines_spec (A : (animatedAlgebras k) _⦋0⦌) :
    InfinityCat.IsStronglyInitial
      (X := ((Prestack.smoothAffines (Prestack.Spec A)).unop : SSet.{u + 1}))
      ⟨Prestack.Spec.identityPoint A, (mem_smoothAffines_iff _ _).2
        (SmoothPointsSanity.isSmoothPoint_identityPoint A)⟩ :=
  have := animatedAlgebras.quasicategory k
  (InfinityCat.HomInitial.isStronglyInitial_identity A).fullSubcomplex _

/-- The stacks with affine diagonal that are Artin of some level are the Artin stacks here. -/
theorem isArtinStack_iff_isHigherArtinStack (h : HasAffineDiagonal Y.proj) :
    Prestack.IsArtinStack Y ↔ Prestack.IsHigherArtinStack Y :=
  Prestack.isArtinStack_iff.trans (and_iff_left h)

/-- Example: copies of the point, one for each element of `I`, form an Artin stack exactly when `I`
is small.  So infinitely many affines may be needed for an atlas, but never too many for a set in
the universe of the algebras. -/
theorem isArtinStack_pointCopies_iff [Nontrivial k] [Algebra ℚ k] (I : Type (u + 1)) :
    Prestack.IsArtinStack (pointCopies k I) ↔ Small.{u} I := by
  refine ⟨fun ⟨_, _, ι, _, v, hv⟩ ↦ ?_, fun _ ↦
    (isArtinStack_iff_isHigherArtinStack _ (hasAffineDiagonal_pointCopies k I)).2
      (Prestack.isHigherArtinStack_of_affineOpens (isDerivedStack_pointCopies k I)
        (isZariskiOpen_oneCopy k)
        (fun i ↦ FurtherNotions.isAffineSubprestack_elementsIn (map_oneCopy k i))
        fun _ ↦ exists_mem_oneCopy k)⟩
  obtain ⟨s, hs⟩ := exists_finset_of_isJointlySurjective k hv.2
  choose m hm using hs
  exact small_of_surjective (f := fun x : Σ m, s m ↦ x.2.1) fun i ↦ ⟨⟨m i, i, hm i⟩, rfl⟩

/-- Over an Artin stack the smooth atlases are the surjective families of affines that are smooth
over it, whatever the level. -/
theorem isSmoothAtlas_iff_isSmoothOver (h : Prestack.IsArtinStack Y) {ι : Type (u + 1)}
    (v : ι → Y.points _⦋0⦌) :
    Prestack.IsSmoothAtlas Y v ↔ (∀ i, Prestack.IsSmoothOver Y (v i)) ∧
      IsJointlySurjective (animatedAlgebras.piZero k) Y.proj v :=
  and_congr_left' (forall_congr' fun _ ↦ h.isSmoothOver_iff.symm)

/-- Over an Artin stack the affine schemes smooth over it are those whose map to it is smooth,
whatever the level. -/
theorem mem_smoothAffines_iff_isSmoothOver (h : Prestack.IsArtinStack Y)
    (y : Y.points _⦋0⦌) : opObjEquiv.symm y ∈ (Prestack.smoothAffines Y).obj (op ⦋0⦌) ↔
      Prestack.IsSmoothOver Y y :=
  (mem_smoothAffines_iff Y y).trans h.isSmoothOver_iff.symm

/-- **A derived stack with affine diagonal need not be Artin**: the formal completion of `Spec k`
along `c = 0` has no smooth atlas, for `c` neither a unit nor a zero divisor. -/
theorem not_isArtinStack_nilpotentLocus {c : k} (hc : c ∈ nonZeroDivisors k) (hu : ¬IsUnit c) :
    let Y := FurtherTheory.nilpotentLocus c
    IsDerivedStack Y.obj ∧ HasAffineDiagonal Y.proj ∧ ¬Prestack.IsArtinStack Y :=
  ⟨FurtherTheory.isDerivedStack_nilpotentLocus c, FurtherTheory.hasAffineDiagonal_nilpotentLocus c,
    Prestack.not_isArtinStack_nilpotentLocus hc hu⟩

/-- **Smooth atlases of an affine**, over the rationals: maps `A → C i` of animated algebras are a
smooth atlas of `Spec A` exactly when each is smooth and the spectra of the `π₀ (C i)` cover that
of `π₀ A`. -/
theorem isSmoothAtlas_spec_iff [Algebra ℚ k] {A : (animatedAlgebras k) _⦋0⦌} {ι : Type (u + 1)}
    {C : ι → (animatedAlgebras k) _⦋0⦌} (e : ∀ i, SSet.Edge A (C i)) :
    Prestack.IsSmoothAtlas (Prestack.Spec A) (fun i ↦ Prestack.Spec.edgePoint (e i)) ↔
      (∀ i, animatedAlgebras.IsSmooth (e i).edge) ∧
        ⋃ i, Set.range (PrimeSpectrum.comap
          (pointMap (animatedAlgebras.piZero k) (𝟙 _) (e i)).hom.toRingHom) = Set.univ := by
  refine and_congr (forall_congr' fun i ↦ ?_) (FurtherNotions.isJointlySurjective_edgePoint_iff e)
  have h : (Prestack.Spec A).proj.app _ (sliceEdgeOfEdge (e i)).edge = (e i).edge :=
    forget_sliceEdgeOfEdge (e i)
  exact ⟨fun hi => h ▸ Prestack.IsSmoothPoint.isSmooth_of_isStronglyInitial hi
      (InfinityCat.HomInitial.isStronglyInitial_identity A) (sliceEdgeOfEdge (e i)),
    fun hi => Prestack.IsSmoothPoint.of_isSmooth_edge
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)
      (SmoothPointsSanity.isSmoothPoint_identityPoint A) (sliceEdgeOfEdge (e i)) (h.symm ▸ hi)⟩

/-- A square with two invertible sides, read backwards. -/
theorem inv_comp_eq_comp_inv {D : Type*} [Category* D] {A A' B B' : D} (a : A ≅ A') (b : B ≅ B')
    {f : A ⟶ B} {g : A' ⟶ B'} (h : f ≫ b.hom = a.hom ≫ g) : a.inv ≫ f = g ≫ b.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h]

/-- An isomorphism does not change the primes that a map of algebras sees. -/
theorem range_comap_comp_of_isIso {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) [IsIso g] :
    Set.range (PrimeSpectrum.comap (f ≫ g).hom.toRingHom) =
      Set.range (PrimeSpectrum.comap f.hom.toRingHom) :=
  (PrimeSpectrum.comapEquiv (CommAlgCat.algEquivOfIso (asIso g)).toRingEquiv).symm.surjective
    |>.range_comp (PrimeSpectrum.comap f.hom.toRingHom)

/-- The ground ring is initial among the animated algebras. -/
theorem isStronglyInitial_ground : InfinityCat.IsStronglyInitial (X := (Prestack.point k).points)
    (discreteVertex (CommAlgCat.of k k)) :=
  Eq.mpr (congrArg InfinityCat.IsStronglyInitial (congrArg
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))
    (isStronglyInitial_ofAlgebraFunctor_ground k)

/-- The affine of an algebra is smooth over the point exactly when the algebra is smooth, over the
rationals. -/
theorem isSmoothPoint_point_iff [Algebra ℚ k] (R : CommAlgCat.{u} k) :
    Prestack.IsSmoothPoint (Prestack.point k) (discreteVertex R) ↔ (algebraMap k R).Smooth :=
  ⟨fun h ↦ (EtaleSanity.isSmooth_discreteEdge (CommAlgCat.ofHom (Algebra.ofId k R))).1
      (Prestack.IsSmoothPoint.isSmooth_of_isStronglyInitial h isStronglyInitial_ground
        (discreteEdge _)),
    SmoothPointsSanity.isSmoothPoint_point_discreteVertex⟩

/-- **Smooth atlases of the point**, over the rationals: algebras over `k` are a smooth atlas of
`Spec k` exactly when each is smooth over `k` and their spectra cover that of `k`. -/
theorem isSmoothAtlas_point_iff [Algebra ℚ k] {ι : Type (u + 1)} (C : ι → CommAlgCat.{u} k) :
    Prestack.IsSmoothAtlas (Prestack.point k) (fun i ↦ discreteVertex (C i)) ↔
      (∀ i, (algebraMap k (C i)).Smooth) ∧
        ⋃ i, Set.range (PrimeSpectrum.comap (algebraMap k (C i))) = Set.univ := by
  let φ i : CommAlgCat.of k k ⟶ C i := CommAlgCat.ofHom (Algebra.ofId k (C i))
  refine and_congr (forall_congr' fun i ↦ isSmoothPoint_point_iff (C i)) ?_
  refine (FurtherNotions.isJointlySurjective_iff_of_isStronglyInitial (Prestack.point k).2
    isStronglyInitial_ground fun i ↦ discreteEdge (φ i)).trans ?_
  refine (FurtherNotions.iUnion_range_comap_eq_univ_iff
    (m := (discreteRingIso (CommAlgCat.of k k)).inv) (Iso.isIso_inv _)
    (g := fun i ↦ φ i ≫ (discreteRingIso (C i)).inv) fun i ↦
      inv_comp_eq_comp_inv (discreteRingIso _) (discreteRingIso (C i))
        (edgeMap_discreteEdge (φ i))).trans ?_
  exact Iff.of_eq (congrArg (· = Set.univ) (Set.iUnion_congr fun i ↦
    range_comap_comp_of_isIso (φ i) (discreteRingIso (C i)).inv))

/-- Example: the affine line is a smooth atlas of the point. -/
theorem isSmoothAtlas_affineLine [Algebra ℚ k] :
    Prestack.IsSmoothAtlas (Prestack.point k) fun _ : PUnit.{u + 2} ↦
      discreteVertex (CommAlgCat.of k (Polynomial k)) :=
  (isSmoothAtlas_point_iff fun _ : PUnit.{u + 2} ↦ CommAlgCat.of k (Polynomial k)).2
    ⟨fun _ ↦ RingHom.smooth_algebraMap.2 {}, Set.eq_univ_of_forall fun p ↦
      Set.mem_iUnion.2 ⟨PUnit.unit, PrimeSpectrum.comap (Polynomial.evalRingHom 0) p,
        PrimeSpectrum.ext (Ideal.ext fun a ↦
          iff_of_eq (congrArg (· ∈ p.asIdeal) Polynomial.eval_C))⟩⟩

open Polynomial in
/-- The dual numbers are not smooth: no element `X + b X²` of `k[X] ⧸ (X³)` has square zero. -/
theorem not_smooth_dualNumber [Nontrivial k] : ¬(algebraMap k (DualNumber k)).Smooth := fun h ↦ by
  have := (RingHom.smooth_algebraMap.1 h).1
  let x : k[X] ⧸ Ideal.span {(X : k[X]) ^ 3} := Ideal.Quotient.mk _ X
  have hx : ∀ n, x ^ n = 0 ↔ 3 ≤ n := fun n ↦ by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨fun h ↦ not_lt.1 fun hn ↦ ?_, pow_dvd_pow X⟩
    simpa using X_pow_dvd_iff.1 h n hn
  let I := Ideal.span {x ^ 2}
  have hI : IsNilpotent I := ⟨2, by
    rw [Ideal.span_singleton_pow, ← pow_mul, (hx _).2 (by norm_num), Ideal.span_singleton_zero]
    rfl⟩
  have he : Ideal.Quotient.mk I x * Ideal.Quotient.mk I x = 0 := by
    rw [← map_mul, ← sq]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  let g : DualNumber k →ₐ[k] (k[X] ⧸ Ideal.span {(X : k[X]) ^ 3}) ⧸ I :=
    DualNumber.lift ⟨(Algebra.ofId _ _, Ideal.Quotient.mk I x), he, fun _ ↦
      Commute.all (S := (k[X] ⧸ Ideal.span {(X : k[X]) ^ 3}) ⧸ I) _ _⟩
  let y := Algebra.FormallySmooth.lift I hI g DualNumber.eps
  have hy : y * y = 0 := by rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1
    ((Algebra.FormallySmooth.mk_lift I hI g DualNumber.eps).trans (DualNumber.lift_apply_eps _)))
  have h₃ := (hx 3).2 le_rfl
  have h₂ : x ^ 2 = 0 := by
    rw [show y = b * x ^ 2 + x from eq_add_of_sub_eq hb.symm] at hy
    linear_combination hy - (2 * b + b ^ 2 * x) * h₃
  exact absurd ((hx 2).1 h₂) (by norm_num)

/-- The dual numbers, finite and free over `k`, are no smooth atlas of `Spec k`. -/
theorem not_isSmoothAtlas_dualNumber [Nontrivial k] [Algebra ℚ k] :
    ¬Prestack.IsSmoothAtlas (Prestack.point k) fun _ : PUnit.{u + 2} ↦
      discreteVertex (CommAlgCat.of k (DualNumber k)) :=
  fun h ↦ not_smooth_dualNumber
    (((isSmoothAtlas_point_iff fun _ : PUnit.{u + 2} ↦ _).1 h).1 PUnit.unit)

/-- The affines smooth over the point are the smooth algebras over `k`, over the rationals. -/
theorem discreteVertex_mem_smoothAffines_iff [Algebra ℚ k] (R : CommAlgCat.{u} k) :
    opObjEquiv.symm (discreteVertex R) ∈
        (Prestack.smoothAffines (Prestack.point k)).obj (op ⦋0⦌) ↔
      (algebraMap k R).Smooth :=
  (mem_smoothAffines_iff (Prestack.point k) (discreteVertex R)).trans (isSmoothPoint_point_iff R)

/-- The origin of the affine line, a map between affine schemes smooth over the point, belongs to
those with all maps. -/
theorem origin_mem_smoothAffines [Algebra ℚ k] :
    opObjEquiv.symm (discreteEdge (CommAlgCat.ofHom (Polynomial.aeval (0 : k)))).edge ∈
      (Prestack.smoothAffines (Prestack.point k)).obj (op ⦋1⦌) :=
  (edge_mem_smoothAffines_iff (Prestack.point k) _).2
    ⟨(isSmoothPoint_point_iff _).2 (RingHom.smooth_algebraMap.2 {}),
      (isSmoothPoint_point_iff _).2 (RingHom.smooth_algebraMap.2 inferInstance)⟩

/-- The origin of the affine line does not belong to those with the smooth maps only. -/
theorem origin_notMem_smoothAffinesSmoothMaps [Nontrivial k] :
    opObjEquiv.symm (discreteEdge (CommAlgCat.ofHom (Polynomial.aeval (0 : k)))).edge ∉
      (Prestack.smoothAffinesSmoothMaps (Prestack.point k)).obj (op ⦋1⦌) := fun h ↦
  EtaleSanity.not_isSmooth_evalZero
    ((edge_mem_smoothAffinesSmoothMaps_iff (Prestack.point k) _).1 h).2.2

end DerivedGeometry.ArtinStackSanity
