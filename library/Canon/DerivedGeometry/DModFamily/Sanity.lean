import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DModFamily
import Canon.DerivedGeometry.DeRham.Sanity
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.QCoh.Sanity
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.TwoPoints
import Canon.Lemmas.DerivedGeometry.DeRhamLine.PointClause
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscretePiZero
import Canon.Lemmas.DerivedGeometry.ReducedPoints.PointExtension
import Canon.Lemmas.FurtherTheory.DerivedGeometry.Sheaves.LaxSection
import Canon.Lemmas.InfinityCat.LeftAnodyneHomotopy
import Canon.Lemmas.InfinityCat.SectionsHomotopy
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.FurtherNotions.DModFamily.AllPoints
import Canon.Lemmas.FurtherNotions.DModFamily.FamilyArrow
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Tests for limits of D-modules over affine schemes over a prestack

* A pair in `arrowsFrom p` is a point `x` with a map out of `p x`; for a diagram of one algebra
  these pairs are the points of its `Spec`.
* For the points of a prestack `Y` the simplicial set `deRhamPointsOfFamily` is that of the dg
  points of `Y_dR`, and `deRhamPointsMap` is the map `f_dR`.  Its points lie over reduced discrete
  algebras.
* Over all affine schemes over `Y` the limit is `D-mod(Y)`.  Over one affine scheme `S → Y` it is
  `D-mod(S)`, which for the dual numbers are the complexes over the ground field.
* The limit over the empty diagram is terminal; every limit has an object.
* The limit is a symmetric monoidal infinity-category, and the module at a dg point is a symmetric
  monoidal functor.  Without the tensor product it is the infinity-category of coCartesian sections.
  A family of modules is no object of it if it does not respect base change, be it over one affine
  scheme or only along the maps of the diagram.
* Points extend along arrows, uniquely up to homotopy over the ends of the arrows, and the
  comparison does not depend on the extension up to natural equivalence.  It keeps the modules of a
  D-module at the given points.  On the two-point prestack an extension cannot name the other point.
* The comparison is compatible with the pullback of D-modules along maps of prestacks.  For a map
  `s : X → Y` it is the pullback `s†`, over all points of `X`, or over one if `X` is affine.
* For a map `s : Y → Z` the module at a dg point over `Y` is that of the D-module on `Z` at the
  image of the point, and over all points of `Y` the functor is `s†`.
-/

noncomputable section

namespace DerivedGeometry.DModFamilySanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Prestack
open InfinityCat (NFin homVertexEquiv)

variable {k : Type u} [CommRing k]

/-- The value of a curried map at a vertex. -/
theorem comp_evalAt {Z S L : SSet.{u}} (i : L _⦋0⦌) (h : Z ⟶ (ihom L).obj S) :
    h ≫ SSet.evalAt S i = lift (SSet.const i) (𝟙 Z) ≫ MonoidalClosed.uncurry h := by
  rw [SSet.evalAt, MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp,
    comp_lift_assoc, SSet.comp_const, Category.comp_id]

/-- The value at a vertex of a map seen as a vertex of maps. -/
theorem evalAt_homVertexEquiv {L S : SSet.{u}} (h : L ⟶ S) (i : L _⦋0⦌) :
    (SSet.evalAt S i).app _ (homVertexEquiv L S h) = h.app _ i := by
  rw [show homVertexEquiv L S h = yonedaEquiv (MonoidalClosed.curry (fst L Δ[0] ≫ h)) from by
    apply Functor.functorHom_ext
    intro Y f
    rfl]
  refine (yonedaEquiv_comp _ _).symm.trans ((congrArg yonedaEquiv ?_).trans
    (yonedaEquiv_const (h.app _ i)))
  rw [comp_evalAt, MonoidalClosed.uncurry_curry, lift_fst_assoc, SSet.const_comp]

/-- The value of the identity pair lies over the algebra of the point. -/
theorem identity_target {K : SSet.{u + 1}} (p : K ⟶ animatedAlgebras k) :
    arrowsFrom.identity p ≫ arrowsFrom.target p = p := by
  rw [arrowsFrom.identity, arrowsFrom.target, Subcomplex.lift_ι_assoc, lift_snd_assoc,
    Category.assoc, InfinityCat.constantArrows_arrowTarget, Category.comp_id]

/-- A map of `K` does not move the point of a pair. -/
theorem identity_fst {K : SSet.{u + 1}} (p : K ⟶ animatedAlgebras k) :
    arrowsFrom.identity p ≫ (arrowsFrom p).ι ≫ fst _ _ = 𝟙 K := by
  rw [arrowsFrom.identity, Subcomplex.lift_ι_assoc, lift_fst]

/-- There is a pair of a point `x` and an arrow to `B` exactly when there is an edge from `p x`
to `B`. -/
theorem exists_arrow_iff {K : SSet.{u + 1}} (p : K ⟶ animatedAlgebras k) (x : K _⦋0⦌)
    (B : (animatedAlgebras k) _⦋0⦌) :
    (∃ a : (arrowsFrom p : SSet.{u + 1}) _⦋0⦌, a.1.1 = x ∧ (arrowsFrom.target p).app _ a = B) ↔
      Nonempty (Edge (p.app _ x) B) := by
  constructor
  · rintro ⟨⟨⟨x, h⟩, hx⟩, rfl, rfl⟩
    obtain ⟨h, rfl⟩ := (homVertexEquiv Δ[1] (animatedAlgebras k)).surjective h
    refine ⟨Edge.mk (yonedaEquiv h) ?_ ?_⟩
    · rw [← InfinityCat.yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply]
      exact (evalAt_homVertexEquiv h _).symm.trans hx.symm
    · rw [← InfinityCat.yonedaEquiv_symm_app_one, Equiv.symm_apply_apply]
      exact (evalAt_homVertexEquiv h _).symm
  · rintro ⟨e⟩
    refine ⟨⟨(x, homVertexEquiv _ _ (yonedaEquiv.symm e.edge)), ?_⟩, rfl, ?_⟩
    · refine Eq.trans ?_ (evalAt_homVertexEquiv _ _).symm
      exact e.src_eq.symm.trans (InfinityCat.yonedaEquiv_symm_app_zero _).symm
    · exact (evalAt_homVertexEquiv _ _).trans
        ((InfinityCat.yonedaEquiv_symm_app_one _).trans e.tgt_eq)

/-- No edge goes from the zero algebra to the rationals. -/
theorem isEmpty_edge_zero_rationals :
    IsEmpty (Edge
      ((animatedAlgebras.ofAlgebraFunctor ℚ).app (op ⦋0⦌)
        (nerveEquiv.symm (CommAlgCat.of ℚ PUnit.{1})))
      ((animatedAlgebras.ofAlgebraFunctor ℚ).app (op ⦋0⦌)
        (nerveEquiv.symm (CommAlgCat.of ℚ ℚ)))) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨e₀⟩ := DerivedGeometry.nonempty_piZero_ofAlgebraFunctor_equiv (CommAlgCat.of ℚ PUnit.{1})
  obtain ⟨e₁⟩ := DerivedGeometry.nonempty_piZero_ofAlgebraFunctor_equiv (CommAlgCat.of ℚ ℚ)
  let c : ComposableArrows (CommAlgCat.{0} ℚ) 1 := (e.map (animatedAlgebras.piZero ℚ)).edge
  have h₀ : ((animatedAlgebras.piZero ℚ).app _ ((animatedAlgebras.ofAlgebraFunctor ℚ).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of ℚ PUnit.{1}))) :
        ComposableArrows (CommAlgCat.{0} ℚ) 0).obj 0 =
      c.obj 0 :=
    congrArg (fun z : ComposableArrows (CommAlgCat.{0} ℚ) 0 => z.obj 0)
      (e.map (animatedAlgebras.piZero ℚ)).src_eq.symm
  have h₁ : c.obj 1 = ((animatedAlgebras.piZero ℚ).app _ ((animatedAlgebras.ofAlgebraFunctor ℚ).app
      (op ⦋0⦌) (nerveEquiv.symm (CommAlgCat.of ℚ ℚ))) :
        ComposableArrows (CommAlgCat.{0} ℚ) 0).obj 0 :=
    congrArg (fun z : ComposableArrows (CommAlgCat.{0} ℚ) 0 => z.obj 0)
      (e.map (animatedAlgebras.piZero ℚ)).tgt_eq
  let g := (eqToHom h₀ ≫ c.map' 0 1 ≫ eqToHom h₁).hom
  have := e₀.subsingleton
  have := e₁.nontrivial
  exact zero_ne_one ((map_zero g).symm.trans
    ((congrArg g (Subsingleton.elim 0 1)).trans (map_one g)))

/-- A diagram at the zero algebra has no pair over the rationals. -/
theorem not_exists_arrow_zero_rationals :
    ¬ ∃ a : (arrowsFrom (SSet.const (X := (Δ[0] : SSet.{1}))
        ((animatedAlgebras.ofAlgebraFunctor ℚ).app (op ⦋0⦌)
          (nerveEquiv.symm (CommAlgCat.of ℚ PUnit.{1})))) : SSet.{1}) _⦋0⦌,
      (arrowsFrom.target _).app _ a =
        (animatedAlgebras.ofAlgebraFunctor ℚ).app (op ⦋0⦌)
          (nerveEquiv.symm (CommAlgCat.of ℚ ℚ)) := by
  rintro ⟨a, ha⟩
  obtain ⟨e⟩ := (exists_arrow_iff _ a.1.1 _).1 ⟨a, rfl, ha⟩
  rw [InfinityCat.const_app_zero] at e
  exact isEmpty_edge_zero_rationals.false e

/-- There is a dg point of the de Rham prestacks of the `Spec (p x)` over `x` and `R` exactly when
`p x` maps to the reduced algebra of `R`. -/
theorem exists_deRhamPoint_iff [Algebra ℚ k] {K : SSet.{u + 1}} (p : K ⟶ animatedAlgebras k)
    (x : K _⦋0⦌) (R : (DGAlgebra k) _⦋0⦌) :
    (∃ z : (deRhamPointsOfFamily (arrowsFrom.target p) : SSet.{u + 1}) _⦋0⦌,
      z.1.1.1.1 = x ∧ (deRhamPointsOfFamily.algebra (arrowsFrom.target p)).app _ z = R) ↔
      Nonempty (Edge (p.app _ x)
        ((animatedAlgebras.reducedPoints k).app _ ((toAnimated k).app _ R))) := by
  rw [← exists_arrow_iff]
  constructor
  · rintro ⟨⟨⟨a, R⟩, hz⟩, rfl, rfl⟩
    exact ⟨a, rfl, hz⟩
  · rintro ⟨a, rfl, ha⟩
    exact ⟨⟨(a, R), ha⟩, rfl, rfl⟩

/-- A dg point of `Y_dR` is a point of `Y` over a discrete algebra. -/
theorem subsingleton_homotopyGroup_deRhamPoint [Algebra ℚ k] {E : SSet.{u + 1}}
    (e : E ⟶ animatedAlgebras k) (z : (deRhamPointsOfFamily e : SSet.{u + 1}) _⦋0⦌) (n : ℕ) :
    Subsingleton (animatedAlgebras.homotopyGroup (n + 1) (e.app _ z.1.1) (0 : Fin 1)) := by
  rw [show e.app _ z.1.1 = _ from z.2]
  exact DeRhamSanity.subsingleton_homotopyGroup_reducedPoints n _ _

/-- That algebra is reduced. -/
theorem isReduced_deRhamPoint [Algebra ℚ k] {E : SSet.{u + 1}} (e : E ⟶ animatedAlgebras k)
    (z : (deRhamPointsOfFamily e : SSet.{u + 1}) _⦋0⦌) :
    IsReduced (((animatedAlgebras.piZero k).app _ (e.app _ z.1.1) :
      ComposableArrows (CommAlgCat.{u} k) 0).obj 0) := by
  rw [show e.app _ z.1.1 = _ from z.2]
  exact DeRhamSanity.isReduced_piZero_reducedPoints _ _

/-- An extension of points of the point can only be the end of the arrow. -/
theorem isPointExtension_point_iff {K : SSet.{u + 1}} (f : K ⟶ (point k).points)
    (ev : (arrowsFrom (f ≫ (point k).proj) : SSet.{u + 1}) ⟶ (point k).points) :
    IsPointExtension f ev ↔ ev = arrowsFrom.target (f ≫ (point k).proj) := by
  refine ⟨fun h => (Category.comp_id ev).symm.trans h.1, ?_⟩
  rintro rfl
  exact ⟨Category.comp_id _, (identity_target _).trans (Category.comp_id f)⟩

/-- The point of the two-point prestack named by `b` over a family of algebras. -/
def section₂ {Z : SSet.{u + 1}} (g : Z ⟶ animatedAlgebras k) (b : Bool) :
    Z ⟶ (twoPointPrestack k).points :=
  lift g (SSet.const (nerveEquiv.symm (Discrete.mk (ULift.up b))))

/-- An extension that sends a point to the other point over its algebra is none. -/
theorem not_isPointExtension_otherPoint (A : (animatedAlgebras k) _⦋0⦌) :
    ¬ IsPointExtension (section₂ (SSet.const (X := (Δ[0] : SSet.{u + 1})) A) false)
      (section₂ (arrowsFrom.target
        (section₂ (SSet.const (X := (Δ[0] : SSet.{u + 1})) A) false ≫
          (twoPointPrestack k).proj)) true) := by
  rintro ⟨-, h⟩
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (· ≫ snd _ _) h) (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.symm 0)
  exact Bool.false_ne_true (congrArg ULift.down (congrArg Discrete.as
    (congrArg nerveEquiv h'))).symm

/-- The map of a transported simplex. -/
theorem yonedaEquiv_symm_map' {X : SSet.{u}} {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) (a : X.obj m) :
    SSet.yonedaEquiv.symm (X.map φ a) =
      SSet.stdSimplex.map φ.unop ≫ SSet.yonedaEquiv.symm a :=
  SSet.yonedaEquiv.injective ((SSet.yonedaEquiv.apply_symm_apply _).trans
    ((congrArg (X.map φ) (SSet.yonedaEquiv.apply_symm_apply a).symm).trans
      (SSet.yonedaEquiv_naturality φ.unop _)))

section OnePoint

variable (p : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k)

/-- The unique map to a point. -/
abbrev toPt (Z : SSet.{u + 1}) : Z ⟶ (Δ[0] : SSet.{u + 1}) := stdSimplex.isTerminalObj₀.from Z

/-- The reordering of the factors of a cylinder on a simplex. -/
abbrev flipIn (Z : SSet.{u + 1}) : ((Δ[0] : SSet.{u + 1}) ⊗ Z) ⊗ Δ[1] ⟶ Δ[1] ⊗ Z :=
  lift (snd _ _) (fst _ _ ≫ snd _ _)

/-- Its inverse. -/
abbrev flipOut (Z : SSet.{u + 1}) : Δ[1] ⊗ Z ⟶ ((Δ[0] : SSet.{u + 1}) ⊗ Z) ⊗ Δ[1] :=
  lift (lift (toPt _) (snd _ _)) (fst _ _)

theorem flipOut_flipIn (Z : SSet.{u + 1}) : flipOut Z ≫ flipIn Z = 𝟙 _ := by
  ext <;> simp [flipIn, flipOut]

theorem flipIn_flipOut (Z : SSet.{u + 1}) : flipIn Z ≫ flipOut Z = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _
    (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_) ?_ <;> simp [flipIn, flipOut]

/-- A simplex of arrows out of the point of the diagram is a simplex of the slice under it. -/
def sliceSimplex {n : SimplexCategoryᵒᵖ} (x : (arrowsFrom p : SSet.{u + 1}).obj n) :
    (InfinityCat.altSlice p).obj n :=
  ⟨(flipIn _ ≫ MonoidalClosed.uncurry (yonedaEquiv.symm x.1.2),
    yonedaEquiv.symm x.1.2 ≫ InfinityCat.arrowTarget _), by
    constructor
    · have h : yonedaEquiv.symm x.1.2 ≫ InfinityCat.arrowSource (animatedAlgebras k) =
          toPt _ ≫ p := by
        apply yonedaEquiv.injective
        refine (yonedaEquiv_comp _ _).trans ((congrArg _ (yonedaEquiv.apply_symm_apply _)).trans
          (x.2.symm.trans ?_))
        refine (congrArg (p.app n) ?_).trans (yonedaEquiv_comp _ _).symm
        exact stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
      rw [InfinityCat.arrowSource_eq, comp_evalAt] at h
      rw [show (fst (Δ[0] : SSet.{u + 1}) _) = snd _ _ ≫ toPt _ from
        stdSimplex.isTerminalObj₀.hom_ext _ _, Category.assoc, ← h]
      simp [flipIn, ← Category.assoc, comp_lift, SSet.comp_const]
    · rw [InfinityCat.arrowTarget_eq, comp_evalAt]
      simp [flipIn, ← Category.assoc, comp_lift, SSet.comp_const]⟩

/-- The arrows out of the point of a one-point diagram map to the slice under it. -/
def toSlice : (arrowsFrom p : SSet.{u + 1}) ⟶ InfinityCat.altSlice p where
  app _ := ↾sliceSimplex p
  naturality m n φ := by
    ext x
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change flipIn _ ≫ MonoidalClosed.uncurry (yonedaEquiv.symm
          (((ihom (Δ[1] : SSet.{u + 1})).obj (animatedAlgebras k)).map φ x.1.2)) =
        (((Δ[0] : SSet.{u + 1}) ◁ SSet.stdSimplex.map φ.unop) ▷ Δ[1]) ≫ flipIn _ ≫
          MonoidalClosed.uncurry (yonedaEquiv.symm x.1.2)
      rw [yonedaEquiv_symm_map', MonoidalClosed.uncurry_natural_left, ← Category.assoc,
        ← Category.assoc]
      congr 1
    · change yonedaEquiv.symm (((ihom (Δ[1] : SSet.{u + 1})).obj (animatedAlgebras k)).map φ x.1.2)
          ≫ _ = SSet.stdSimplex.map φ.unop ≫ _ ≫ _
      rw [yonedaEquiv_symm_map', Category.assoc]

theorem toSlice_forget :
    toSlice p ≫ InfinityCat.altSlice.forget p = arrowsFrom.target p := by
  ext n x
  exact (yonedaEquiv_comp _ _).trans (congrArg _ (yonedaEquiv.apply_symm_apply _))

theorem bijective_toSlice (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((toSlice p).app n) := by
  refine ⟨fun x y h => ?_, fun s => ?_⟩
  · have h' := congrArg (fun z : (InfinityCat.altSlice p).obj n => flipOut _ ≫ z.1.1) h
    change flipOut _ ≫ flipIn _ ≫ _ = flipOut _ ≫ flipIn _ ≫ _ at h'
    rw [← Category.assoc, ← Category.assoc, flipOut_flipIn, Category.id_comp,
      Category.id_comp] at h'
    exact Subtype.ext (Prod.ext
      (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
      (yonedaEquiv.symm.injective (MonoidalClosed.uncurry_injective h')))
  · let h := MonoidalClosed.curry (flipOut _ ≫ s.1.1)
    have hs : h ≫ InfinityCat.arrowSource (animatedAlgebras k) = toPt _ ≫ p := by
      rw [InfinityCat.arrowSource_eq, comp_evalAt, MonoidalClosed.uncurry_curry, ← Category.assoc,
        show lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ flipOut _ =
          lift (toPt _) (𝟙 _) ≫ ι₀ by ext <;> simp [flipOut, comp_lift, SSet.comp_const],
        Category.assoc, s.2.1, ← Category.assoc]
      simp
    refine ⟨⟨(stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from _), yonedaEquiv h),
      ?_⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · have := congrArg yonedaEquiv hs
      rw [yonedaEquiv_comp, yonedaEquiv_comp] at this
      refine Eq.trans ?_ this.symm
      exact congrArg (p.app n)
        (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
    · change flipIn _ ≫ MonoidalClosed.uncurry (yonedaEquiv.symm (yonedaEquiv h)) = s.1.1
      rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry, ← Category.assoc, flipIn_flipOut,
        Category.id_comp]
    · change yonedaEquiv.symm (yonedaEquiv h) ≫ InfinityCat.arrowTarget _ = s.1.2
      rw [Equiv.symm_apply_apply, InfinityCat.arrowTarget_eq, comp_evalAt,
        MonoidalClosed.uncurry_curry, ← Category.assoc,
        show lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ flipOut _ =
          lift (toPt _) (𝟙 _) ≫ ι₁ by ext <;> simp [flipOut, comp_lift, SSet.comp_const],
        Category.assoc, s.2.2, ← Category.assoc]
      simp

/-- The arrows out of the point of a one-point diagram are the slice under it. -/
theorem isIso_toSlice : IsIso (toSlice p) :=
  have : ∀ n, IsIso ((toSlice p).app n) := fun n =>
    (isIso_iff_bijective _).2 (bijective_toSlice p n)
  NatIso.isIso_of_isIso_app _

end OnePoint

/-- An extension along an equal family of algebras gives an extension. -/
theorem exists_of_comp_eq {Y : Prestack k} {K : SSet.{u + 1}} (f : K ⟶ Y.points)
    (p : K ⟶ animatedAlgebras k) (hp : f ≫ Y.proj = p)
    (ev : (arrowsFrom p : SSet.{u + 1}) ⟶ Y.points) (h₁ : ev ≫ Y.proj = arrowsFrom.target p)
    (h₂ : arrowsFrom.identity p ≫ ev = f) [IsIso ev] :
    ∃ ev', IsPointExtension f ev' ∧ IsIso ev' := by
  subst hp
  exact ⟨ev, ⟨h₁, h₂⟩, inferInstance⟩

/-- For one algebra, the pairs of a point and an arrow are the points of its `Spec`, and this
identification extends the identity point. -/
theorem exists_isPointExtension_identityPoint (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ ev, IsPointExtension
      (SSet.const (X := (Δ[0] : SSet.{u + 1})) (Spec.identityPoint A)) ev ∧ IsIso ev := by
  have hf : SSet.const (X := (Δ[0] : SSet.{u + 1})) (Spec.identityPoint A) ≫ (Spec A).proj =
      SSet.const A :=
    (SSet.const_comp _ _).trans (congrArg SSet.const (Spec.proj_identityPoint A))
  have h : arrowsFrom.identity (SSet.const (X := (Δ[0] : SSet.{u + 1})) A) ≫
      toSlice (SSet.const A) = SSet.const (Spec.identityPoint A) := by
    apply yonedaEquiv.injective
    refine Eq.trans ?_ (yonedaEquiv_const _).symm
    have hv : SSet.yonedaEquiv.symm ((InfinityCat.constantArrows (animatedAlgebras k)).app
        (op ⦋0⦌) A) = MonoidalClosed.curry
          (snd (Δ[1] : SSet.{u + 1}) (SSet.stdSimplex.obj ⦋0⦌) ≫ SSet.const A) := by
      apply SSet.yonedaEquiv.injective
      rw [MonoidalClosed.curry_natural_right]
      refine (SSet.yonedaEquiv.apply_symm_apply _).trans ?_
      rw [← MonoidalClosed.curry_natural_right,
        show snd (Δ[1] : SSet.{u + 1}) (SSet.stdSimplex.obj ⦋0⦌) ≫ SSet.const A =
          (Δ[1] : SSet.{u + 1}) ◁ SSet.const A ≫ snd _ _ from (whiskerLeft_snd _ _).symm,
        MonoidalClosed.curry_natural_left]
      exact (congrArg ((InfinityCat.constantArrows (animatedAlgebras k)).app (op ⦋0⦌))
        (SSet.yonedaEquiv_const A).symm).trans (SSet.yonedaEquiv_comp _ _).symm
    have hA : ((SSet.const (X := (Δ[0] : SSet.{u + 1})) A).app (op ⦋0⦌)
        (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) = A :=
      SSet.yonedaEquiv_const A
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change flipIn _ ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
        ((InfinityCat.constantArrows (animatedAlgebras k)).app (op ⦋0⦌)
          ((SSet.const (X := (Δ[0] : SSet.{u + 1})) A).app (op ⦋0⦌)
            (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))))) =
          (fst _ _ ▷ Δ[1]) ≫ SSet.const A
      rw [hA, hv, MonoidalClosed.uncurry_curry]
      simp [flipIn, SSet.comp_const]
    · change SSet.yonedaEquiv.symm ((InfinityCat.constantArrows (animatedAlgebras k)).app
        (op ⦋0⦌) ((SSet.const (X := (Δ[0] : SSet.{u + 1})) A).app (op ⦋0⦌)
          (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))) ≫
          InfinityCat.arrowTarget _ = SSet.const A
      rw [hA, hv, InfinityCat.arrowTarget_eq, comp_evalAt, MonoidalClosed.uncurry_curry,
        lift_snd_assoc, Category.id_comp]
  exact @exists_of_comp_eq k _ _ _ _ _ hf (toSlice _) (toSlice_forget _) h (isIso_toSlice _)

section Extensions

variable {K : SSet.{u + 1}} {Y : Prestack k} {f : K ⟶ Y.points}
  {ev ev' : (arrowsFrom (f ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points}

/-- All points of a prestack extend along arrows. -/
theorem exists_extension (f : K ⟶ Y.points) : ∃ ev, IsPointExtension f ev :=
  exists_isPointExtension f

/-- Two extensions of the same points are homotopic over the ends of the arrows. -/
theorem exists_homotopy_of_isPointExtension (h : IsPointExtension f ev)
    (h' : IsPointExtension f ev') :
    ∃ H : (arrowsFrom (f ≫ Y.proj) : SSet.{u + 1}) ⊗ Δ[1] ⟶ Y.points,
      ι₀ ≫ H = ev ∧ ι₁ ≫ H = ev' ∧ H ≫ Y.proj = fst _ _ ≫ arrowsFrom.target _ ∧
        arrowsFrom.identity _ ▷ Δ[1] ≫ H = fst _ _ ≫ f := by
  have := mono_of_mono_fac (arrowsFrom.identity_base (f ≫ Y.proj))
  obtain ⟨H, H₀, H₁, hH, hi⟩ := Y.property.exists_homotopy_of_leftAnodyne _
    (arrowsFrom.leftAnodyne_identity (f ≫ Y.proj)) ev ev' (h.2.trans h'.2.symm)
    (h.1.trans h'.1.symm)
  exact ⟨H, H₀, H₁, by rw [hH, h.1], by rw [hi, h.2]⟩

/-- So they give homotopic maps of dg points, over the dg algebras. -/
theorem exists_homotopy_deRhamPointsMap [Algebra ℚ k] (h : IsPointExtension f ev)
    (h' : IsPointExtension f ev') :
    ∃ W : (deRhamPointsOfFamily (arrowsFrom.target (f ≫ Y.proj)) : SSet.{u + 1}) ⊗ Δ[1] ⟶
        dgPoints (deRham Y),
      ι₀ ≫ W = deRhamPointsMap ev h.1 ∧ ι₁ ≫ W = deRhamPointsMap ev' h'.1 ∧
        W ≫ dgPoints.algebra _ = fst _ _ ≫ deRhamPointsOfFamily.algebra _ := by
  obtain ⟨H, rfl, rfl, hH, -⟩ := exists_homotopy_of_isPointExtension h h'
  let P := deRhamPointsOfFamily (arrowsFrom.target (f ≫ Y.proj))
  let W₀ : (P : SSet.{u + 1}) ⊗ Δ[1] ⟶ (deRham Y).points := Subcomplex.lift
    (lift ((P.ι ≫ fst _ _) ▷ Δ[1] ≫ H) (fst _ _ ≫ P.ι ≫ snd _ _ ≫ toAnimated k)) (by
      rintro d _ ⟨z, rfl⟩
      have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hH d)
        (((P.ι ≫ fst _ _) ▷ Δ[1]).app d z)
      exact h₁.trans z.1.2)
  refine ⟨Subcomplex.lift (lift W₀ (fst _ _ ≫ deRhamPointsOfFamily.algebra _)) ?_, rfl, rfl, rfl⟩
  rintro d _ ⟨z, rfl⟩
  rfl

end Extensions

section Limit

variable [Algebra ℚ k] {K : SSet.{u + 1}} {Y : Prestack k}

/-- The maps `g_dR` compose with the maps `s_dR` of maps of prestacks. -/
theorem deRhamPointsMap_comp {X : Prestack k} {E : SSet.{u + 1}} {e : E ⟶ animatedAlgebras k}
    (g : E ⟶ X.points) (hg : g ≫ X.proj = e) (s : X ⟶ Y) :
    deRhamPointsMap (g ≫ Hom.points s) (by rw [Category.assoc, Hom.points_proj, hg]) =
      deRhamPointsMap g hg ≫ dgPointsMap (deRhamMap s) :=
  rfl

/-- The dg points over a part of a family, picked by `g`, are those of the family over it. -/
theorem deRhamPointsOfFamily_comp {E E' : SSet.{u + 1}} (g : E' ⟶ E)
    (e : E ⟶ animatedAlgebras k) :
    deRhamPointsOfFamily (g ≫ e) = (deRhamPointsOfFamily e).preimage (g ▷ DGAlgebra k) :=
  rfl

/-- The dg points of `X`, as a prestack with points `X.proj`, are those of `X_dR`, and the map of dg
points of a map `s : X ⟶ Y` is that of `s_dR`. -/
theorem exists_iso_dgPoints_deRham (X : Prestack k) :
    ∃ e : (deRhamPointsOfFamily X.proj : SSet.{u + 1}) ≅ (dgPoints (deRham X) : SSet.{u + 1}),
      e.hom ≫ dgPoints.algebra (deRham X) = deRhamPointsOfFamily.algebra X.proj ∧
        e.hom ≫ (dgPoints (deRham X)).ι ≫ fst _ _ ≫
            (fibreProduct X.proj (animatedAlgebras.reducedPoints k)).ι ≫ fst _ _ =
          (deRhamPointsOfFamily X.proj).ι ≫ fst _ _ ∧
        ∀ {Y : Prestack k} (s : X ⟶ Y), deRhamPointsMap (Hom.points s) (Hom.points_proj s) =
          e.hom ≫ dgPointsMap (deRhamMap s) := by
  have sq := isPullback_fibreProduct X.proj (toAnimated k ≫ animatedAlgebras.reducedPoints k)
  have sq' := FurtherNotions.DModFamily.isPullback_dgPoints_deRham X
  have h₁ := sq.isoIsPullback_hom_fst _ _ sq'
  have h₂ := sq.isoIsPullback_hom_snd _ _ sq'
  have he : (sq.isoIsPullback _ _ sq').hom = deRhamPointsMap (𝟙 X.points) (Category.id_comp _) :=
    sq'.hom_ext h₁ h₂
  refine ⟨sq.isoIsPullback _ _ sq', h₂, h₁, fun s => ?_⟩
  rw [he]
  rfl

/-- A family of modules is an object of the limit in one way only. -/
theorem mono_dmodLimitFamily (p : K ⟶ animatedAlgebras k) : Mono (dmodLimitFamily p) :=
  inferInstanceAs (Mono (Subcomplex.ι _))

/-- An object of the limit over a finite pointed set is a coCartesian section of modules over
the dg points of the de Rham prestacks of all the affine schemes. -/
theorem exists_vertex_iff (p : K ⟶ animatedAlgebras k)
    (s : (deRhamPointsOfFamily (arrowsFrom.target p) : SSet.{u + 1}) ⟶ moduleFamily k)
    (t : NFin.{u + 1} _⦋0⦌) :
    (∃ x : (DModLimit p) _⦋0⦌, (dmodLimitFamily p).app _ x = (homVertexEquiv _ _ s, t)) ↔
      s ≫ moduleFamilyToAlgebra k = deRhamPointsOfFamily.algebra (arrowsFrom.target p) ∧
        s ≫ moduleFamilyToNFin k = SSet.const t ∧
        ∀ e, InfinityCat.IsCoCartesianEdge (moduleFamilyProj k) (s.app _ e) := by
  refine Iff.trans ⟨fun ⟨x, h⟩ => h ▸ x.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
    ((InfinityCat.CoCartesianSectionsSanity.vertex_mem_coCartesianSections_iff
      (moduleFamilyProj k) (deRhamPointsOfFamily.algebra (arrowsFrom.target p) ▷ NFin.{u + 1})
      s t).trans ?_)
  rw [InfinityCat.IsCoCartesianSection, ← and_assoc]
  refine and_congr_left' ?_
  rw [moduleFamilyProj, comp_lift, lift_whiskerRight, Category.id_comp]
  exact ⟨fun h => ⟨by simpa using h =≫ fst _ _, by simpa using h =≫ snd _ _⟩,
    fun h => by rw [h.1, h.2]⟩

/-- The infinity-category of single objects of the limit is the limit of the infinity-categories of
modules at the dg points, without tensor products: the coCartesian sections of their family, with
the same values. -/
theorem exists_iso_underlying (p : K ⟶ animatedAlgebras k) :
    let D : SSet.{u + 1} := deRhamPointsOfFamily (arrowsFrom.target p)
    let a : D ⊗ Δ[0] ⟶ DGAlgebra k ⊗ NFin.{u + 1} :=
      fst D Δ[0] ≫ lift (deRhamPointsOfFamily.algebra _) (SSet.const (NFin.pt.{u + 1} 1))
    ∃ e : (InfinityCat.underlying (dmodLimitProj p) : SSet.{u + 1}) ≅
        InfinityCat.coCartesianSections (moduleFamilyProj k) a,
      ∀ z, e.hom ≫ InfinityCat.coCartesianSectionsEval (moduleFamilyProj k) a z =
        (InfinityCat.underlying (dmodLimitProj p)).ι ≫
          InfinityCat.coCartesianSectionsEval (moduleFamilyProj k) _ z := by
  intro D a
  let g := deRhamPointsOfFamily.algebra (arrowsFrom.target p) ▷ NFin.{u + 1}
  let o : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have h : InfinityCat.MarkedPair.baseAt g (NFin.pt 1) = InfinityCat.MarkedPair.baseAt a o := by
    rw [InfinityCat.MarkedPair.baseAt_fst, InfinityCat.MarkedPair.baseAt, lift_whiskerRight,
      Category.id_comp]
  obtain ⟨F, hF⟩ := InfinityCat.MarkedPair.exists_restrict (q := moduleFamilyProj k) (𝟙 D)
    ((Category.id_comp _).trans h)
  have := InfinityCat.MarkedPair.isIso_of_restrict_id h hF
  have := InfinityCat.isIso_fibre_ι_point
    (InfinityCat.coCartesianSectionsProj (moduleFamilyProj k) a) o
  let i := (InfinityCat.MarkedPair.sectionsAt (moduleFamilyProj k) a o).ι
  have hi : IsIso (F ≫ i) := inferInstance
  have key : ∀ {A B : SSet.{u + 1}} (x : A ⟶ B) (f : B ⟶ (ihom D).obj (moduleFamily k))
      (z : D _⦋0⦌), x ≫ lift (SSet.const z) (𝟙 B) ≫ MonoidalClosed.uncurry f =
        lift (SSet.const z) (𝟙 A) ≫ MonoidalClosed.uncurry (x ≫ f) := fun x f z => by
    rw [MonoidalClosed.uncurry_natural_left, lift_whiskerLeft_assoc, ← Category.assoc, comp_lift,
      SSet.comp_const, Category.comp_id, Category.id_comp]
  refine ⟨@asIso _ _ _ _ (F ≫ i) hi, fun z => ?_⟩
  rw [id_whiskerRight, Category.id_comp, ← MonoidalClosed.uncurry_natural_left] at hF
  refine (key _ _ z).trans (((congrArg (lift (SSet.const z) (𝟙 _) ≫ ·) ?_).trans
    (congrArg (lift (SSet.const z) (𝟙 _) ≫ ·) hF)).trans (key _ _ z).symm)
  exact congrArg MonoidalClosed.uncurry (Category.assoc _ _ _)

/-- The limit over an empty family has one object over each finite pointed set. -/
theorem existsUnique_vertex_of_isEmpty (p : K ⟶ animatedAlgebras k) (hK : ∀ d, IsEmpty (K.obj d))
    (t : NFin.{u + 1} _⦋0⦌) :
    ∃! x : (DModLimit p) _⦋0⦌, (dmodLimitProj p).app _ x = t := by
  let P := deRhamPointsOfFamily (arrowsFrom.target p)
  have h : ∀ d, IsEmpty ((P : SSet.{u + 1}).obj d) := fun d => ⟨fun x => (hK d).false x.1.1.1.1⟩
  let s : (P : SSet.{u + 1}) ⟶ moduleFamily k :=
    { app := fun d => ↾fun x => (h d).elim x
      naturality := fun d _ _ => by ext x; exact (h d).elim x }
  have huniq : ∀ {Z : SSet.{u + 1}} (f g : (P : SSet.{u + 1}) ⟶ Z), f = g := fun f g => by
    ext d x; exact (h d).elim x
  obtain ⟨x, hx⟩ := (exists_vertex_iff p s t).2
    ⟨huniq _ _, huniq _ _, fun e => (h _).elim e⟩
  refine ⟨x, congrArg Prod.snd hx, fun y hy => Subtype.ext (Eq.trans ?_ hx.symm)⟩
  refine Prod.ext ?_ hy
  obtain ⟨a, ha⟩ := (homVertexEquiv _ _).surjective y.1.1
  exact ha.symm.trans (congrArg _ (huniq a s))

/-- The comparison keeps the pointed finite set. -/
theorem dmodToLimit_proj (f : K ⟶ Y.points)
    (ev : (arrowsFrom (f ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points) (h : IsPointExtension f ev) :
    dmodToLimit f ev h ≫ dmodLimitProj (f ≫ Y.proj) = dmodProj Y := by
  rw [dmodToLimit_id]
  refine (Category.assoc _ _ _).trans ?_
  exact InfinityCat.coCartesianSectionsRestrict_proj _ _ _

/-- A dg point of the family goes to its extended point, with the same dg algebra. -/
theorem deRhamPointsMap_apply (f : K ⟶ Y.points)
    (ev : (arrowsFrom (f ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points) (h : IsPointExtension f ev)
    {d : SimplexCategoryᵒᵖ}
    (z : (deRhamPointsOfFamily (arrowsFrom.target (f ≫ Y.proj)) : SSet.{u + 1}).obj d) :
    ((deRhamPointsMap ev h.1).app d z).1.1.1.1 = ev.app d z.1.1 ∧
      ((deRhamPointsMap ev h.1).app d z).1.2 = (deRhamPointsOfFamily.algebra _).app d z :=
  ⟨rfl, rfl⟩

/-- The comparison restricts the families of modules along that map of points. -/
theorem dmodToLimit_ι (f : K ⟶ Y.points)
    (ev : (arrowsFrom (f ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points) (h : IsPointExtension f ev) :
    dmodToLimit f ev h ≫ dmodLimitFamily (f ≫ Y.proj) = (DModTensor Y).ι ≫
      (MonoidalClosed.pre (deRhamPointsMap ev h.1)).app (moduleFamily k) ▷ NFin.{u + 1} := by
  rw [dmodToLimit_id]
  refine (Category.assoc _ _ _).trans ?_
  exact Subcomplex.lift_ι _ _

/-- A D-module on `Y` is pulled back to every scheme: the module of the pulled back family at a dg
point is that of the D-module at the image of the point. -/
theorem dmodToLimit_evaluation (f : K ⟶ Y.points)
    (ev : (arrowsFrom (f ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points) (h : IsPointExtension f ev)
    (z : (deRhamPointsOfFamily (arrowsFrom.target (f ≫ Y.proj)) : SSet.{u + 1}) _⦋0⦌) :
    dmodToLimit f ev h ≫ InfinityCat.coCartesianSectionsEval (moduleFamilyProj k) _ z =
      evaluation (deRham Y) ((deRhamPointsMap ev h.1).app _ z) ≫ (Mod _).ι := by
  have key : ∀ (g : (deRhamPointsOfFamily (arrowsFrom.target (f ≫ Y.proj)) : SSet.{u + 1}) ⊗
      NFin.{u + 1} ⟶ DGAlgebra k ⊗ NFin.{u + 1})
      (e : deRhamPointsMap ev h.1 ▷ _ ≫ dgPoints.algebra (deRham Y) ▷ _ = g),
      InfinityCat.coCartesianSectionsRestrict (moduleFamilyProj k) _ (deRhamPointsMap ev h.1) ≫
        Subcomplex.homOfLE (le_of_eq (congrArg (InfinityCat.coCartesianSections _) e)) ≫
          InfinityCat.coCartesianSectionsEval (moduleFamilyProj k) g z =
        InfinityCat.coCartesianSectionsEval (moduleFamilyProj k) _
          ((deRhamPointsMap ev h.1).app _ z) := by
    rintro _ rfl
    exact InfinityCat.CoCartesianSectionsSanity.restrict_eval _ _ _ _
  rw [QCohSanity.evaluation_ι, dmodToLimit_id]
  refine (Category.assoc _ _ _).trans (key _ ?_)
  rw [← comp_whiskerRight, deRhamPointsMap_algebra]

/-- At the identity of the scheme `x` the pulled back module is that of the D-module at the point
`f x` of `Y`. -/
theorem dmodToLimit_evaluation_identity (f : K ⟶ Y.points)
    (ev : (arrowsFrom (f ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points) (h : IsPointExtension f ev)
    {x : K _⦋0⦌} {z : (deRhamPointsOfFamily (arrowsFrom.target (f ≫ Y.proj)) : SSet.{u + 1}) _⦋0⦌}
    (hz : z.1.1 = (arrowsFrom.identity (f ≫ Y.proj)).app _ x)
    {y : (dgPoints (deRham Y) : SSet.{u + 1}) _⦋0⦌} (hy : y.1.1.1.1 = f.app _ x)
    (hR : y.1.2 = z.1.2) :
    dmodToLimit f ev h ≫ InfinityCat.coCartesianSectionsEval (moduleFamilyProj k) _ z =
      evaluation (deRham Y) y ≫ (Mod _).ι := by
  have hy' : ev.app _ z.1.1 = y.1.1.1.1 := by
    rw [hz, hy]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h.2 _) x
  obtain rfl : (deRhamPointsMap ev h.1).app _ z = y := by
    obtain ⟨⟨⟨⟨y, A⟩, h₁⟩, R⟩, h₂⟩ := y
    obtain rfl : A = (toAnimated k).app _ R := h₂
    subst hR hy'
    rfl
  exact dmodToLimit_evaluation f ev h z

/-- So every value of a D-module at a dg point over `f x` is a value of the family. -/
theorem exists_dmodToLimit_evaluation (f : K ⟶ Y.points)
    (ev : (arrowsFrom (f ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points) (h : IsPointExtension f ev)
    {x : K _⦋0⦌} {y : (dgPoints (deRham Y) : SSet.{u + 1}) _⦋0⦌} (hy : y.1.1.1.1 = f.app _ x) :
    ∃ z, dmodToLimit f ev h ≫ InfinityCat.coCartesianSectionsEval (moduleFamilyProj k) _ z =
      evaluation (deRham Y) y ≫ (Mod _).ι := by
  have h₁ : Y.proj.app _ y.1.1.1.1 = (animatedAlgebras.reducedPoints k).app _ y.1.1.1.2 := y.1.1.2
  have h₂ : y.1.1.1.2 = (toAnimated k).app _ y.1.2 := y.2
  rw [hy, h₂] at h₁
  have hz : (arrowsFrom.target (f ≫ Y.proj)).app _ ((arrowsFrom.identity _).app _ x) =
      (toAnimated k ≫ animatedAlgebras.reducedPoints k).app _ y.1.2 := by
    rw [← NatTrans.comp_app_apply, identity_target, NatTrans.comp_app_apply,
      NatTrans.comp_app_apply, h₁]
  exact ⟨⟨(_, y.1.2), hz⟩, dmodToLimit_evaluation_identity f ev h rfl hy rfl⟩

/-- The comparison is a symmetric monoidal functor. -/
theorem isSymMonFunctor_dmodToLimit (f : K ⟶ Y.points)
    (ev : (arrowsFrom (f ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points) (h : IsPointExtension f ev) :
    InfinityCat.IsSymMonFunctor (dmodProj Y) (dmodLimitProj (f ≫ Y.proj)) (dmodToLimit f ev h) := by
  have := quasicategory_dgAlgebra k
  have key : ∀ (g : (deRhamPointsOfFamily (arrowsFrom.target (f ≫ Y.proj)) : SSet.{u + 1}) ⊗
      NFin.{u + 1} ⟶ DGAlgebra k ⊗ NFin.{u + 1})
      (e : deRhamPointsMap ev h.1 ▷ _ ≫ dgPoints.algebra (deRham Y) ▷ _ = g),
      InfinityCat.IsSymMonFunctor (dmodProj Y)
        (InfinityCat.coCartesianSectionsProj (moduleFamilyProj k) g)
        (InfinityCat.coCartesianSectionsRestrict _ _ (deRhamPointsMap ev h.1) ≫
          Subcomplex.homOfLE (le_of_eq (congrArg (InfinityCat.coCartesianSections _) e))) := by
    rintro _ rfl
    exact (Category.comp_id (InfinityCat.coCartesianSectionsRestrict (moduleFamilyProj k)
      (dgPoints.algebra (deRham Y) ▷ NFin.{u + 1}) (deRhamPointsMap ev h.1))).symm ▸
        (isCoCartesianFamily_moduleFamilyProj k).isSymMonFunctor_restrict
          (dgPoints.algebra (deRham Y)) (deRhamPointsMap ev h.1)
  rw [dmodToLimit_id]
  exact key _ (by rw [← comp_whiskerRight, deRhamPointsMap_algebra])

/-- Pullback to all affine schemes over `Y` is an equivalence. -/
theorem isEquivalence_dmodToLimit_all
    (ev : (arrowsFrom (𝟙 Y.points ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points)
    (h : IsPointExtension (𝟙 Y.points) ev) :
    InfinityCat.IsEquivalence (dmodToLimit (𝟙 Y.points) ev h) :=
  FurtherNotions.DModFamily.isEquivalence_dmodToLimit_id ev h

/-- **The limit over all affine schemes over `Y` is `D-mod(Y)`**, with its tensor product. -/
theorem exists_isEquivalence_dmodLimit_proj (Y : Prestack k) :
    ∃ e : (DModTensor Y : SSet.{u + 1}) ⟶ DModLimit Y.proj,
      InfinityCat.IsSymMonFunctor (dmodProj Y) (dmodLimitProj Y.proj) e ∧
        InfinityCat.IsEquivalence e := by
  obtain ⟨ev, h⟩ := exists_extension (𝟙 Y.points)
  have key : ∀ {p : Y.points ⟶ animatedAlgebras k}, 𝟙 Y.points ≫ Y.proj = p →
      ∃ e : (DModTensor Y : SSet.{u + 1}) ⟶ DModLimit p,
        InfinityCat.IsSymMonFunctor (dmodProj Y) (dmodLimitProj p) e ∧
          InfinityCat.IsEquivalence e := by
    rintro _ rfl
    exact ⟨_, isSymMonFunctor_dmodToLimit _ ev h, isEquivalence_dmodToLimit_all ev h⟩
  exact key (Category.id_comp _)

/-- Every limit has an object: the structure sheaf of the point, restricted. -/
theorem nonempty_dmodLimit (p : K ⟶ animatedAlgebras k) :
    ∃ x : (DModLimit p) _⦋0⦌, (dmodLimitProj p).app _ x = NFin.pt.{u + 1} 1 := by
  obtain ⟨x⟩ := QCohSanity.nonempty_QCoh (deRham (point k))
  obtain ⟨g, rfl⟩ : ∃ g : K ⟶ (point k).points, g ≫ (point k).proj = p :=
    ⟨p, Category.comp_id p⟩
  have h := dmodToLimit_proj g _ ((isPointExtension_point_iff g _).2 rfl)
  refine ⟨_, (ConcreteCategory.congr_hom (NatTrans.congr_app h _) x.1).trans ?_⟩
  exact (QCohSanity.mem_QCoh_iff _ _).1 x.2

/-- If the extension identifies the pairs with the points of `Y`, then the comparison is an
isomorphism. -/
theorem isIso_dmodToLimit (f : K ⟶ Y.points)
    (ev : (arrowsFrom (f ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points) (h : IsPointExtension f ev)
    [IsIso ev] : IsIso (dmodToLimit f ev h) := by
  have hb : ∀ n, IsIso ((deRhamPointsMap ev h.1).app n) := fun n => by
    have hev : Function.Bijective (ev.app n) := (isIso_iff_bijective _).1 inferInstance
    refine (isIso_iff_bijective _).2 ⟨fun z w e => ?_, ?_⟩
    · refine Subtype.ext (Prod.ext (hev.1 ?_) ?_)
      · exact congrArg (fun q => q.1.1.1.1) e
      · exact congrArg (fun q => q.1.2) e
    · rintro ⟨⟨⟨⟨y, B⟩, hy⟩, R⟩, hB⟩
      obtain ⟨a, rfl⟩ := hev.2 y
      obtain rfl : B = (toAnimated k).app n R := hB
      have ha : Y.proj.app n (ev.app n a) = (arrowsFrom.target (f ≫ Y.proj)).app n a :=
        ConcreteCategory.congr_hom (NatTrans.congr_app h.1 n) a
      exact ⟨⟨(a, R), ha.symm.trans hy⟩, rfl⟩
  have := NatIso.isIso_of_isIso_app (deRhamPointsMap ev h.1)
  let j := inv (deRhamPointsMap ev h.1)
  let back : DModLimit (f ≫ Y.proj) ⟶ DModTensor Y :=
    InfinityCat.coCartesianSectionsRestrict _ _ j ≫ Subcomplex.homOfLE (le_of_eq (by
      rw [← comp_whiskerRight, ← deRhamPointsMap_algebra ev h.1, IsIso.inv_hom_id_assoc]
      rfl))
  have hback : back ≫ (DModTensor Y).ι = dmodLimitFamily (f ≫ Y.proj) ≫
      (MonoidalClosed.pre j).app (moduleFamily k) ▷ NFin.{u + 1} := by
    refine (Category.assoc _ _ _).trans ?_
    exact Subcomplex.lift_ι _ _
  have := mono_dmodLimitFamily (f ≫ Y.proj)
  refine ⟨back, ?_, ?_⟩
  · rw [← cancel_mono (DModTensor Y).ι, Category.assoc, hback, reassoc_of% (dmodToLimit_ι f ev h),
      ← comp_whiskerRight, ← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.inv_hom_id,
      MonoidalClosed.pre_id, NatTrans.id_app, id_whiskerRight, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono (dmodLimitFamily (f ≫ Y.proj)), Category.assoc, dmodToLimit_ι,
      reassoc_of% hback, ← comp_whiskerRight, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
      IsIso.hom_inv_id, MonoidalClosed.pre_id, NatTrans.id_app, id_whiskerRight, Category.comp_id,
      Category.id_comp]

/-- **Over one affine scheme `Spec A` the limit is `D-mod(Spec A)`.** -/
theorem exists_iso_dmodLimit_const (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ e : (DModTensor (Spec A) : SSet.{u + 1}) ≅
        DModLimit (SSet.const (X := (Δ[0] : SSet.{u + 1})) A),
      e.hom ≫ dmodLimitProj _ = dmodProj _ := by
  obtain ⟨ev, h, _⟩ := exists_isPointExtension_identityPoint A
  have key : ∀ {p : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k},
      SSet.const (Spec.identityPoint A) ≫ (Spec A).proj = p →
      ∃ e : (DModTensor (Spec A) : SSet.{u + 1}) ≅ DModLimit p,
        e.hom ≫ dmodLimitProj p = dmodProj _ := by
    rintro _ rfl
    exact ⟨@asIso _ _ _ _ _ (isIso_dmodToLimit _ ev h), dmodToLimit_proj _ ev h⟩
  exact key (by rw [SSet.const_comp, Spec.proj_identityPoint])

/-- A map to the limit is the comparison if it restricts families along its map of dg points. -/
theorem exists_dmodToLimit_eq {f : K ⟶ Y.points} {p : K ⟶ animatedAlgebras k}
    (e : p = f ≫ Y.proj) (g : (arrowsFrom p : SSet.{u + 1}) ⟶ Y.points)
    (hg : g ≫ Y.proj = arrowsFrom.target p) (hi : arrowsFrom.identity p ≫ g = f)
    (F : (DModTensor Y : SSet.{u + 1}) ⟶ DModLimit p)
    (hF : F ≫ dmodLimitFamily p = (DModTensor Y).ι ≫
      (MonoidalClosed.pre (deRhamPointsMap g hg)).app (moduleFamily k) ▷ NFin.{u + 1}) :
    ∃ (ev : (arrowsFrom (f ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points) (h : IsPointExtension f ev),
      dmodToLimit f ev h = F ≫ eqToHom (congrArg DModLimit e) := by
  subst e
  refine ⟨g, ⟨hg, hi⟩, ?_⟩
  rw [eqToHom_refl, Category.comp_id]
  have := mono_dmodLimitFamily (f ≫ Y.proj)
  exact (cancel_mono (dmodLimitFamily (f ≫ Y.proj))).1
    ((dmodToLimit_ι f g ⟨hg, hi⟩).trans hF.symm)

/-- The comparison is compatible with the pullback `s†` along a map of prestacks. -/
theorem exists_dmodToLimit_comp {X : Prestack k} (f : K ⟶ X.points)
    (ev : (arrowsFrom (f ≫ X.proj) : SSet.{u + 1}) ⟶ X.points) (h : IsPointExtension f ev)
    (s : X ⟶ Y) (e : f ≫ X.proj = (f ≫ Hom.points s) ≫ Y.proj) :
    ∃ (ev' : (arrowsFrom ((f ≫ Hom.points s) ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points)
      (h' : IsPointExtension (f ≫ Hom.points s) ev'),
      dmodToLimit (f ≫ Hom.points s) ev' h' = (dmodPullback s ≫ dmodToLimit f ev h) ≫
        eqToHom (congrArg DModLimit e) := by
  refine exists_dmodToLimit_eq e (ev ≫ Hom.points s)
    (by rw [Category.assoc, Hom.points_proj, h.1]) (by rw [← Category.assoc, h.2]) _ ?_
  refine Eq.trans ?_ (congrArg (fun m => (DModTensor Y).ι ≫ (MonoidalClosed.pre m).app
    (moduleFamily k) ▷ NFin.{u + 1}) (deRhamPointsMap_comp ev h.1 s).symm)
  rw [Category.assoc, dmodToLimit_ι, dmodPullback, reassoc_of% (pullback_ι (deRhamMap s)),
    ← comp_whiskerRight, ← NatTrans.comp_app, ← MonoidalClosed.pre_map]

/-- **Over one affine scheme `s : Spec A ⟶ Y` the comparison is the pullback `s†`** to
`D-mod(Spec A)`, which is the limit. -/
theorem exists_dmodToLimit_eq_dmodPullback (A : (animatedAlgebras k) _⦋0⦌) (s : Spec A ⟶ Y) :
    let f : (Δ[0] : SSet.{u + 1}) ⟶ Y.points :=
      SSet.const (Spec.identityPoint A) ≫ Hom.points s
    ∃ (i : (DModTensor (Spec A) : SSet.{u + 1}) ≅ DModLimit (f ≫ Y.proj))
      (ev : (arrowsFrom (f ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points) (h : IsPointExtension f ev),
      i.hom ≫ dmodLimitProj _ = dmodProj _ ∧ dmodToLimit f ev h = dmodPullback s ≫ i.hom := by
  intro f
  obtain ⟨ev₀, h₀, _⟩ := exists_isPointExtension_identityPoint A
  have e : SSet.const (Spec.identityPoint A) ≫ (Spec A).proj = f ≫ Y.proj := by
    rw [Category.assoc, Hom.points_proj]
  obtain ⟨ev, h, H⟩ := exists_dmodToLimit_comp _ ev₀ h₀ s e
  have hi := isIso_dmodToLimit _ ev₀ h₀
  have key : ∀ {p q : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k} (e : p = q),
      eqToHom (congrArg DModLimit e) ≫ dmodLimitProj q =
        dmodLimitProj p := by
    rintro p _ rfl
    exact Category.id_comp _
  exact ⟨@asIso _ _ _ _ _ hi ≪≫ eqToIso (congrArg DModLimit e), ev, h,
    (Category.assoc _ _ _).trans ((congrArg _ (key e)).trans (dmodToLimit_proj _ ev₀ h₀)),
    H.trans (Category.assoc _ _ _)⟩

/-- **For a map `s : X ⟶ Y` of prestacks the comparison over all points of `X` is the pullback
`s†`**, followed by the equivalence of `D-mod(X)` with the limit. -/
theorem exists_dmodToLimit_eq_dmodPullback_all {X : Prestack k} (s : X ⟶ Y) :
    ∃ (i : (DModTensor X : SSet.{u + 1}) ⟶ DModLimit (Hom.points s ≫ Y.proj))
      (f : (arrowsFrom (Hom.points s ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points)
      (h : IsPointExtension (Hom.points s) f),
      InfinityCat.IsSymMonFunctor (dmodProj X) (dmodLimitProj _) i ∧ InfinityCat.IsEquivalence i ∧
        dmodToLimit (Hom.points s) f h = dmodPullback s ≫ i := by
  have key : ∀ {g : X.points ⟶ Y.points} (_ : 𝟙 X.points ≫ Hom.points s = g),
      ∃ (i : (DModTensor X : SSet.{u + 1}) ⟶ DModLimit (g ≫ Y.proj))
        (f : (arrowsFrom (g ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points) (h : IsPointExtension g f),
        InfinityCat.IsSymMonFunctor (dmodProj X) (dmodLimitProj _) i ∧
          InfinityCat.IsEquivalence i ∧ dmodToLimit g f h = dmodPullback s ≫ i := by
    rintro _ rfl
    obtain ⟨ev, h⟩ := exists_extension (𝟙 X.points)
    have e : 𝟙 X.points ≫ X.proj = (𝟙 X.points ≫ Hom.points s) ≫ Y.proj := by
      rw [Category.assoc, Hom.points_proj]
    obtain ⟨f, h', H⟩ := exists_dmodToLimit_comp _ ev h s e
    have hi : ∀ {p q : X.points ⟶ animatedAlgebras k} (e : p = q)
        {i : (DModTensor X : SSet.{u + 1}) ⟶ DModLimit p},
        InfinityCat.IsSymMonFunctor (dmodProj X) (dmodLimitProj p) i ∧ InfinityCat.IsEquivalence i →
          InfinityCat.IsSymMonFunctor (dmodProj X) (dmodLimitProj q)
              (i ≫ eqToHom (congrArg DModLimit e)) ∧
            InfinityCat.IsEquivalence (i ≫ eqToHom (congrArg DModLimit e)) := by
      rintro p _ rfl i hi
      rwa [eqToHom_refl, Category.comp_id]
    have hi := hi e ⟨isSymMonFunctor_dmodToLimit _ ev h, isEquivalence_dmodToLimit_all ev h⟩
    exact ⟨_, f, h', hi.1, hi.2, H.trans (Category.assoc _ _ _)⟩
  exact key (Category.id_comp _)

/-- Along a map `s : Y ⟶ Z` of prestacks D-modules on `Z` are pulled back to `Y` and from there to
the affine schemes. -/
theorem dmodToLimit_map (f : K ⟶ Y.points)
    (ev : (arrowsFrom (f ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points) (h : IsPointExtension f ev)
    {Z : Prestack k} (s : Y ⟶ Z) :
    dmodToLimit f ev h Z s = dmodPullback s ≫ dmodToLimit f ev h :=
  congrArg (dmodPullback s ≫ ·) (dmodToLimit_id f ev h).symm

/-- **The values of `s†`**: the module of the pulled back family at a dg point of one of the affine
schemes is that of the D-module on `Z` at the image of the point under `s`. -/
theorem dmodToLimit_map_evaluation (f : K ⟶ Y.points)
    (ev : (arrowsFrom (f ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points) (h : IsPointExtension f ev)
    {Z : Prestack k} (s : Y ⟶ Z)
    (z : (deRhamPointsOfFamily (arrowsFrom.target (f ≫ Y.proj)) : SSet.{u + 1}) _⦋0⦌) :
    dmodToLimit f ev h Z s ≫ InfinityCat.coCartesianSectionsEval (moduleFamilyProj k) _ z =
      evaluation (deRham Z) ((dgPointsMap (deRhamMap s)).app _ ((deRhamPointsMap ev h.1).app _ z)) ≫
        (Mod _).ι := by
  rw [dmodToLimit_map]
  exact (Category.assoc _ _ _).trans
    ((congrArg (dmodPullback s ≫ ·) (dmodToLimit_evaluation f ev h z)).trans
      (DeRhamSanity.dmodPullback_evaluation s _))

/-- **Over all points of `Y` the functor is `s†`**, for every map `s` of prestacks out of `Y`:
followed by one equivalence of `D-mod(Y)` with the limit, which keeps tensor products. -/
theorem exists_dmodToLimit_map_eq
    (ev : (arrowsFrom (𝟙 Y.points ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points)
    (h : IsPointExtension (𝟙 Y.points) ev) :
    ∃ i : (DModTensor Y : SSet.{u + 1}) ⟶ DModLimit (𝟙 Y.points ≫ Y.proj),
      InfinityCat.IsSymMonFunctor (dmodProj Y) (dmodLimitProj _) i ∧ InfinityCat.IsEquivalence i ∧
        ∀ {Z : Prestack k} (s : Y ⟶ Z),
          dmodToLimit (𝟙 Y.points) ev h Z s = dmodPullback s ≫ i :=
  ⟨_, isSymMonFunctor_dmodToLimit _ ev h, isEquivalence_dmodToLimit_all ev h,
    dmodToLimit_map _ ev h⟩

/-- The affine schemes over `Y` are, along `s : Y ⟶ Z`, affine schemes over `Z`, and D-modules on
`Z` are pulled back to them in the same way. -/
theorem exists_dmodToLimit_eq_map (f : K ⟶ Y.points)
    (ev : (arrowsFrom (f ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points) (h : IsPointExtension f ev)
    {Z : Prestack k} (s : Y ⟶ Z) (e : f ≫ Y.proj = (f ≫ Hom.points s) ≫ Z.proj) :
    ∃ (ev' : (arrowsFrom ((f ≫ Hom.points s) ≫ Z.proj) : SSet.{u + 1}) ⟶ Z.points)
      (h' : IsPointExtension (f ≫ Hom.points s) ev'),
      dmodToLimit (f ≫ Hom.points s) ev' h' =
        dmodToLimit f ev h Z s ≫ eqToHom (congrArg DModLimit e) := by
  rw [dmodToLimit_map]
  exact exists_dmodToLimit_comp f ev h s e

/-- On the dual numbers the limit is the complexes over the ground field, though the quasi-coherent
sheaves are not: D-modules do not see a tangent vector. -/
theorem exists_trivialFibration_dmodLimit_and_not_qcoh {F : Type u} [Field F] [Algebra ℚ F] :
    let A := (animatedAlgebras.ofAlgebraFunctor F).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (DeRhamSanity.dualNumbers F))
    (∃ e : DModLimit (SSet.const (X := (Δ[0] : SSet.{u + 1})) A) ⟶ Vect F,
      trivialFibrations e ∧ e ≫ vectProj F = dmodLimitProj _) ∧
    ¬ ∃ e : (QCohTensor (Spec A) : SSet.{u + 1}) ⟶ Vect F,
      trivialFibrations e ∧ e ≫ vectProj F = qcohProj _ := by
  intro A
  obtain ⟨i, hi⟩ := exists_iso_dmodLimit_const A
  obtain ⟨⟨e, he, h⟩, h'⟩ := DeRhamSanity.exists_trivialFibration_dmod_and_not_qcoh (K := F)
  refine ⟨⟨i.inv ≫ e, ?_, ?_⟩, h'⟩
  · exact (MorphismProperty.monomorphisms SSet.{u + 1}).rlp.comp_mem _ _
      (MorphismProperty.rlp_of_isIso _ _) he
  · rw [Category.assoc, h, Iso.inv_comp_eq, hi]

/-- The comparison depends on the extension only up to natural equivalence. -/
theorem areNaturallyEquivalent_dmodToLimit {f : K ⟶ Y.points}
    {ev ev' : (arrowsFrom (f ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points} (h : IsPointExtension f ev)
    (h' : IsPointExtension f ev') :
    InfinityCat.AreNaturallyEquivalent (dmodToLimit f ev h) (dmodToLimit f ev' h') := by
  obtain ⟨W, h₀, h₁, hW⟩ := exists_homotopy_deRhamPointsMap h h'
  have := quasicategory_dgAlgebra k
  have := InfinityCat.quasicategory_tensor_NFin (DGAlgebra k)
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  refine InfinityCat.areNaturallyEquivalent_of_familyOf_eq W ?_ (dmodToLimit_proj f ev h)
    (dmodToLimit_proj f ev' h') ?_ ?_
  · exact congrArg (InfinityCat.TwoCells.timesHomotopy · NFin.{u + 1}) hW
  · rw [h₀]
    exact InfinityCat.familyOf_coCartesianSectionsRestrict _ _
  · rw [h₁]
    exact InfinityCat.familyOf_coCartesianSectionsRestrict _ _

/-- The limit is a symmetric monoidal infinity-category: its map to pointed finite sets is a
coCartesian fibration with the Segal property.  The module at a dg point is a symmetric monoidal
functor of the family. -/
theorem isSymmetricMonoidal_dmodLimitProj (p : K ⟶ animatedAlgebras k) :
    InfinityCat.IsSymmetricMonoidal (dmodLimitProj p) ∧
      ∀ z : (deRhamPointsOfFamily (arrowsFrom.target p) : SSet.{u + 1}) _⦋0⦌,
        ∃ ev : DModLimit p ⟶ Mod ((deRhamPointsOfFamily.algebra _).app _ z),
          ev ≫ (Mod _).ι = InfinityCat.coCartesianSectionsEval (moduleFamilyProj k) _ z ∧
            InfinityCat.IsSymMonFunctor (dmodLimitProj p) (modProj _) ev :=
  ⟨FurtherNotions.DModFamily.isSymmetricMonoidal_sections _, fun z =>
    let ⟨ev, h, h', _⟩ := FurtherNotions.DModFamily.exists_value
      (deRhamPointsOfFamily.algebra (arrowsFrom.target p)) z
    ⟨ev, h, h'⟩⟩

/-- The spectrum of the ground ring, as a family of affine schemes. -/
abbrev groundDiagram (k : Type u) [CommRing k] : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k :=
  SSet.const ((toAnimated k).app _ (groundVertex k))

/-- Each dg algebra has one dg point over the ground ring, up to a contractible choice. -/
theorem trivialFibrations_algebra_ground :
    SSet.trivialFibrations
      (deRhamPointsOfFamily.algebra (arrowsFrom.target (groundDiagram k))) := by
  have := isIso_toSlice (groundDiagram k)
  have h : SSet.trivialFibrations (arrowsFrom.target (groundDiagram k)) := by
    rw [← toSlice_forget]
    exact (MorphismProperty.monomorphisms SSet.{u + 1}).rlp.comp_mem _ _
      (MorphismProperty.rlp_of_isIso _ _)
      (trivialFibrations_spec_ground (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k))
  exact MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
    (isPullback_fibreProduct _ _) h

/-- **D-modules on the spectrum of the ground ring are its modules**, with their tensor product:
the module at a dg point over the ground ring determines the family. -/
theorem exists_isEquivalence_dmodLimit_ground :
    ∃ z : (deRhamPointsOfFamily (arrowsFrom.target (groundDiagram k)) : SSet.{u + 1}) _⦋0⦌,
      (deRhamPointsOfFamily.algebra _).app _ z = groundVertex k ∧
        ∃ ev : DModLimit (groundDiagram k) ⟶ Mod _,
          ev ≫ (Mod ((deRhamPointsOfFamily.algebra _).app _ z)).ι =
              InfinityCat.coCartesianSectionsEval (moduleFamilyProj k) _ z ∧
            InfinityCat.IsSymMonFunctor (dmodLimitProj (groundDiagram k)) (modProj _) ev ∧
            InfinityCat.IsEquivalence ev := by
  have h := trivialFibrations_algebra_ground (k := k)
  obtain ⟨s, hs⟩ := exists_section_of_trivialFibrations h
  have hz : (deRhamPointsOfFamily.algebra _).app _ (s.app _ (groundVertex k)) = groundVertex k :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hs _) _
  obtain ⟨ev, h₁, h₂, h₃⟩ := FurtherNotions.DModFamily.exists_value
    (deRhamPointsOfFamily.algebra (arrowsFrom.target (groundDiagram k)))
    (s.app _ (groundVertex k))
  refine ⟨_, hz, ev, h₁, h₂, h₃ ?_⟩
  rw [← InfinityCat.isStronglyInitial_app_iff_of_trivialFibration h, hz]
  exact isStronglyInitial_groundSemifree k

/-- So they are equivalent to the modules over the ground ring as a symmetric monoidal
infinity-category. -/
theorem exists_isSymMonFunctor_ground :
    ∃ ev : DModLimit (groundDiagram k) ⟶ Mod (groundVertex k),
      InfinityCat.IsSymMonFunctor (dmodLimitProj (groundDiagram k)) (modProj _) ev ∧
        InfinityCat.IsEquivalence ev := by
  obtain ⟨z, hz, ev, -, h⟩ := exists_isEquivalence_dmodLimit_ground (k := k)
  exact hz ▸ ⟨ev, h⟩

/-- Not every family of modules at the dg points is an object of the limit: over `ℚ` there is one by
single modules that does not respect base change. -/
theorem exists_family_not_mem_dmodLimit :
    ∃ s : (deRhamPointsOfFamily (arrowsFrom.target (groundDiagram ℚ)) : SSet.{1}) ⟶ moduleFamily ℚ,
      s ≫ moduleFamilyToAlgebra ℚ = deRhamPointsOfFamily.algebra _ ∧
        s ≫ moduleFamilyToNFin ℚ = SSet.const (NFin.pt.{1} 1) ∧
        ¬ ∃ x : (DModLimit (groundDiagram ℚ)) _⦋0⦌,
          (dmodLimitFamily (groundDiagram ℚ)).app _ x =
            (homVertexEquiv _ _ s, NFin.pt.{1} 1) := by
  obtain ⟨s, h₁, h₂, e, he⟩ := FurtherTheory.exists_section_not_isCoCartesianEdge
  obtain ⟨t, ht⟩ := exists_section_of_trivialFibrations (trivialFibrations_algebra_ground (k := ℚ))
  refine ⟨deRhamPointsOfFamily.algebra _ ≫ s, by rw [Category.assoc, h₁, Category.comp_id],
    by rw [Category.assoc, h₂, SSet.comp_const], ?_⟩
  intro hx
  have h := ((exists_vertex_iff _ _ _).1 hx).2.2 (t.app _ e)
  have h₃ : (deRhamPointsOfFamily.algebra (arrowsFrom.target (groundDiagram ℚ))).app _
      (t.app _ e) = e :=
    ConcreteCategory.congr_hom (NatTrans.congr_app ht _) e
  exact he (h₃ ▸ h)

/-- The maps of the diagram count: over an arrow of affine schemes there is a family of modules that
respects base change over both ends, but not along the arrow, and so is no object of the limit. -/
theorem exists_family_not_mem_of_arrow [Nontrivial k] :
    let p : (Δ[1] : SSet.{u + 1}) ⟶ animatedAlgebras k :=
      SSet.const ((toAnimated k).app _ (groundVertex k))
    ∃ s : (deRhamPointsOfFamily (arrowsFrom.target p) : SSet.{u + 1}) ⟶ moduleFamily k,
      s ≫ moduleFamilyToAlgebra k = deRhamPointsOfFamily.algebra _ ∧
        s ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) ∧
        (∀ e : (deRhamPointsOfFamily (arrowsFrom.target p) : SSet.{u + 1}) _⦋1⦌,
          e.1.1.1.1 ∈ Set.range (Δ[1].σ 0) →
            InfinityCat.IsCoCartesianEdge (moduleFamilyProj k) (s.app _ e)) ∧
        ¬ ∃ x : (DModLimit p) _⦋0⦌,
          (dmodLimitFamily p).app _ x = (homVertexEquiv _ _ s, NFin.pt.{u + 1} 1) := by
  intro p
  obtain ⟨E, h₁, h₂, h₃, h₄⟩ := FurtherNotions.DModFamily.exists_arrow_of_families (k := k)
  let D := deRhamPointsOfFamily (arrowsFrom.target p)
  let x : (D : SSet.{u + 1}) ⟶ Δ[1] := D.ι ≫ fst _ _ ≫ (arrowsFrom p).ι ≫ fst _ _
  refine ⟨lift (deRhamPointsOfFamily.algebra _) x ≫ E, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, h₁, lift_fst]
  · rw [Category.assoc, h₂, SSet.comp_const]
  · rintro e ⟨i, hi⟩
    have := h₃ ((deRhamPointsOfFamily.algebra _).app _ e) i
    rw [hi] at this
    exact this
  · intro hx
    obtain ⟨t, ht⟩ := exists_section_of_trivialFibrations
      (trivialFibrations_algebra_ground (k := k))
    obtain ⟨⟨⟨⟨⟨o, a⟩, ha⟩, R⟩, hR⟩, rfl⟩ : ∃ z : (deRhamPointsOfFamily (arrowsFrom.target
        (groundDiagram k)) : SSet.{u + 1}) _⦋0⦌, z.1.2 = groundVertex k :=
      ⟨t.app _ (groundVertex k), ConcreteCategory.congr_hom (NatTrans.congr_app ht _) _⟩
    let A := (ihom (Δ[1] : SSet.{u + 1})).obj (animatedAlgebras k)
    let y : (Δ[1] ⊗ A : SSet.{u + 1}) _⦋1⦌ := (SSet.yonedaEquiv (𝟙 _), A.σ 0 a)
    have ha' : y ∈ (arrowsFrom p).obj (op ⦋1⦌) := by
      change p.app _ (SSet.yonedaEquiv (𝟙 _)) =
        (InfinityCat.arrowSource (animatedAlgebras k)).app _ (A.σ 0 a)
      rw [InfinityCat.const_app_one, SSet.σ_naturality_apply]
      exact congrArg _ ((InfinityCat.const_app_zero _ _).symm.trans ha)
    have hR' : (((⟨y, ha'⟩, (DGAlgebra k).σ 0 (groundVertex k)) :
        ((arrowsFrom p : SSet.{u + 1}) ⊗ DGAlgebra k : SSet.{u + 1}) _⦋1⦌)) ∈ D.obj (op ⦋1⦌) := by
      change (InfinityCat.arrowTarget (animatedAlgebras k)).app _ (A.σ 0 a) =
        (toAnimated k ≫ animatedAlgebras.reducedPoints k).app _ ((DGAlgebra k).σ 0 (groundVertex k))
      rw [SSet.σ_naturality_apply, SSet.σ_naturality_apply]
      exact congrArg _ hR
    exact h₄ (((exists_vertex_iff _ _ _).1 hx).2.2 ⟨_, hR'⟩)

end Limit

end DerivedGeometry.DModFamilySanity

end
