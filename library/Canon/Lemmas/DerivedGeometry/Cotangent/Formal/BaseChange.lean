import Canon.DerivedGeometry.CotangentComplex
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.DerivationMaps
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.IdentityArrows
import Canon.Lemmas.InfinityCat.CoCartesianOfPushout
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.Stable.DegenerateSquare
import Canon.Lemmas.InfinityCat.Stable.ExtensionTransfer
import Canon.Lemmas.InfinityCat.Stable.SquareTransfer

/-!
# Base change of cotangent complexes

Square-zero triangles turn pushouts of triangles of algebras whose corners have initial arrows
into pushouts of pairs, which are then pushouts of algebras as well.  Applied to the triangles of
the arrows of a pushout square of algebras this shows that a map of cotangent complexes over the
square is coCartesian.

## Main results

* `DerivedGeometry.Cotangent.isInitialExtension_fst`,
  `DerivedGeometry.Cotangent.isPushoutSquare_fst_toAlgebra`.
* `DerivedGeometry.Cotangent.isCoCartesianEdge_of_isPushout`: base change.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits

noncomputable section

namespace DerivedGeometry.Cotangent

open InfinityCat Prism CoCartesianOfPushout

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable (k : Type u) [CommRing k]

/-- The last vertex of a square-zero triangle is the algebra. -/
theorem squareZeroTriangle_evalAt_two :
    squareZeroTriangle k ≫ SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm 2) =
      animatedModules.toAlgebra k ≫ animatedAlgebras.ι k :=
  (squareZeroTriangle_vertex k 2).trans (toAlgebra_ι k).symm

variable {k} {B : SSet.{u + 1}}

/-- The value of a constant map at a vertex. -/
theorem const_app_vertex {X Y : SSet.{u + 1}} (x : X _⦋0⦌) (v : Y _⦋0⦌) :
    (SSet.const x : Y ⟶ X).app _ v = x := by
  simp [SSet.const, show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _]

/-- The value at a vertex is natural. -/
theorem map_evalAt {K X Y : SSet.{u + 1}} (f : X ⟶ Y) (v : K _⦋0⦌) :
    (ihom K).map f ≫ SSet.evalAt Y v = SSet.evalAt X v ≫ f := by
  have h : ∀ {T : SSet.{u + 1}} (g : T ⟶ (ihom K).obj X),
      (g ≫ (ihom K).map f) ≫ SSet.evalAt Y v = (g ≫ SSet.evalAt X v) ≫ f := fun g => by
    rw [InfinityCat.comp_evalAt, uncurry_natural_right, InfinityCat.comp_evalAt, Category.assoc]
  simpa using h (𝟙 _)

/-- A diagram of triangles of presheaves with values in algebras is one of triangles of
algebras. -/
theorem exists_algebraTriangles {T : SSet.{u + 1}}
    (g : T ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k))
    (hg : ∀ (v : T _⦋0⦌) (i : Fin 3), ∃ a, (animatedAlgebras.ι k).app _ a =
      (g ≫ SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm i)).app _ v) :
    ∃ g' : T ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj (animatedAlgebras k),
      g' ≫ (ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k) = g := by
  refine ⟨curry (SSet.Subcomplex.lift (uncurry g) (InfinityCat.range_le_fullSubcomplex _
    fun x => ?_)), ?_⟩
  · obtain ⟨i, v⟩ := x
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective i
    obtain ⟨a, ha⟩ := hg v i
    have h := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 a.2
    rw [show a.1 = _ from ha, InfinityCat.comp_evalAt] at h
    exact h
  · refine (curry_natural_right _ _).symm.trans ?_
    exact (congrArg curry (SSet.Subcomplex.lift_ι _ _)).trans (curry_uncurry _)

/-- **Pushouts of triangles whose arrows are initial give pushouts of pairs.** -/
theorem isInitialExtension_fst {S : B.Subcomplex} (w : B ⟶ triangleArrows k)
    (w' : B ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj (animatedAlgebras k))
    (hw : w ≫ arrowsBase k = w' ≫ (ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k))
    (hinit : ∀ x, IsInitialOver (arrowsBase k) (w.app _ x))
    (h : ∀ i : Fin 3,
      IsInitialExtension S.ι (w' ≫ SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm i))) :
    IsInitialExtension S.ι (w ≫ pullback.fst _ _) := by
  have hev : ∀ i : (Δ[2] : SSet.{u + 1}) _⦋0⦌, IsInitialExtension S.ι (w' ≫ SSet.evalAt _ i) :=
    fun i => by
      obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective i
      exact h i
  have : Mono (animatedAlgebras.ι k) := inferInstanceAs (Mono (InfinityCat.fullSubcomplex _ _).ι)
  have : Mono ((ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k)) :=
    (ihom (Δ[2] : SSet.{u + 1})).map_mono _
  refine IsInitialExtension.map_of_initial_vertices
    ((ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k)) (fun {T} g hg => ?_) hw hinit
    (IsInitialExtension.of_evalAt hev) fun y => ⟨(identityArrows k).app _ y, ?_, ?_, ?_⟩
  · refine exists_algebraTriangles g fun v i => ?_
    obtain ⟨v', hv'⟩ := hg v
    refine ⟨(SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm i)).app _ v', ?_⟩
    rw [NatTrans.comp_app_apply, ← hv', ← NatTrans.comp_app_apply,
      ← NatTrans.comp_app_apply ((ihom (Δ[2] : SSet.{u + 1})).map _), map_evalAt]
  · exact congrArg (fun φ => φ.app _ y) (identityArrows_fst k)
  · exact isFinalOver_identityArrows y
  · obtain ⟨g', hg'⟩ := exists_algebraTriangles (T := Δ[0])
      (SSet.const ((squareZeroTriangle k).app _ y)) fun v i => by
        rw [SSet.const_comp, const_app_vertex]
        obtain rfl : v = SSet.stdSimplex.obj₀Equiv.symm 0 :=
          SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
        obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
        exacts [⟨(animatedModules.toAlgebra k).app _ y,
            (congrArg (fun φ => φ.app _ y) (squareZeroTriangle_evalAt_zero k)).symm.trans
              rfl⟩,
          ⟨(animatedModules.trivialSquareZero k).app _ y,
            (congrArg (fun φ => φ.app _ y) (squareZeroTriangle_vertex_one k)).symm.trans
              rfl⟩,
          ⟨(animatedModules.toAlgebra k).app _ y,
            (congrArg (fun φ => φ.app _ y) (squareZeroTriangle_evalAt_two k)).symm.trans
              rfl⟩]
    refine ⟨g'.app _ (SSet.stdSimplex.obj₀Equiv.symm 0), ?_⟩
    refine (congrArg (fun φ => φ.app _ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) hg').trans ?_
    refine Eq.trans ?_ (congrArg (fun φ => φ.app _ y) (identityArrows_base k)).symm
    simp

/-- A homotopy of squares that is constant at the vertices joins two squares of which both or
neither are pushouts. -/
theorem isInitialExtension_iff_of_constant_components {C : SSet.{u}} [SSet.Quasicategory C]
    {q z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (K : (Δ[1] : SSet.{u}) ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C)
    (h₀ : HomInitial.endMap 0 _ ≫ K = q) (h₁ : HomInitial.endMap 1 _ ≫ K = z)
    (hK : ∀ b, ∃ a, lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const b) ≫ K = SSet.const a) :
    IsInitialExtension squareSpan.ι q ↔ IsInitialExtension squareSpan.ι z := by
  let K' := (β_ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) Δ[1]).hom ≫ K
  have hc : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C).IsInvertibleEdge
      (SSet.yonedaEquiv (curry K')) := isInvertibleEdge_curry_of_components K' fun b => by
    obtain ⟨a, ha⟩ := hK b
    rw [lift_braiding_hom_assoc, ha, SSet.yonedaEquiv_const_one]
    exact ⟨(SSet.Edge.InvStruct.invStructId a).ofEq (SSet.Edge.id_edge _)⟩
  have hend : ∀ (i : Fin 2) (g : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C),
      HomInitial.endMap i _ ≫ K = g →
        (curry K').app _ (SSet.stdSimplex.obj₀Equiv.symm i) = homVertexEquiv _ C g :=
    fun i g hg => by
    refine (Equiv.symm_apply_eq _).1 ?_
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, uncurry_curry, lift_braiding_hom_assoc]
    exact hg
  have hz₀ : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C).δ 1 (SSet.yonedaEquiv (curry K')) =
      homVertexEquiv _ C q := (δ_one_yonedaEquiv _).trans (hend 0 q h₀)
  have hz₁ : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C).δ 0 (SSet.yonedaEquiv (curry K')) =
      homVertexEquiv _ C z := (δ_zero_yonedaEquiv _).trans (hend 1 z h₁)
  let e : SSet.Edge (homVertexEquiv _ C q) (homVertexEquiv _ C z) :=
    SSet.Edge.mk (SSet.yonedaEquiv (curry K')) hz₀ hz₁
  obtain ⟨I⟩ : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C).IsInvertibleEdge e.edge := hc
  rw [← isPushoutSquare_iff_isInitialExtension, ← isPushoutSquare_iff_isInitialExtension]
  exact ⟨isPushoutSquare_of_invertible (I.inv.ofEq hz₁ hz₀) ⟨I.invStructInv.ofEq rfl⟩,
    isPushoutSquare_of_invertible e ⟨I.ofEq rfl⟩⟩

variable (k) in
/-- The arrows of the triangles at their last vertex. -/
abbrev lastArrows :
    triangleArrows k ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (algebraPresheaves k) :=
  pullback.snd _ _ ≫ (ihom (Δ[1] : SSet.{u + 1})).map
    (SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm 2))

variable (k) in
/-- The constant arrows at the targets of the arrows of the triangles at their last vertex. -/
abbrev constantLast :
    triangleArrows k ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (algebraPresheaves k) :=
  lastArrows k ≫ arrowTarget _ ≫ constantArrows _

/-- A family of arrows that is a family of constant arrows is that at its targets. -/
theorem lastArrows_eq {T : SSet.{u + 1}} {w : T ⟶ triangleArrows k}
    (G : T ⟶ algebraPresheaves k) (h : w ≫ lastArrows k = G ≫ constantArrows _) :
    w ≫ lastArrows k = w ≫ constantLast k := by
  refine h.trans (Eq.trans ?_
    ((congrArg (fun φ => φ ≫ arrowTarget _ ≫ constantArrows _) h).symm.trans
      (Category.assoc _ _ _)))
  rw [Category.assoc, constantArrows_arrowTarget_assoc]

variable (k) in
/-- The arrow of a derivation is constant at the last vertex of the triangles. -/
theorem derivationArrows_lastArrows :
    derivationArrows k ≫ lastArrows k = derivationArrows k ≫ constantLast k := by
  let D := derivations k
  let t : (nerve (ULift.{u + 1} DerivationShape) : SSet.{u + 1}) _⦋0⦌ :=
    collapse.app _ (SSet.stdSimplex.obj₀Equiv.symm 2, SSet.stdSimplex.obj₀Equiv.symm 1)
  refine lastArrows_eq (lift (SSet.const t) (𝟙 _) ≫ uncurry (D.ι ≫ derivationData.diagram k)) ?_
  rw [derivationArrows, lastArrows]
  refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
  refine uncurry_injective ?_
  rw [uncurry_natural_right, uncurry_natural_left, constantArrows, uncurry_curry, whiskerLeft_snd,
    arrowsOfPrism, uncurry_curry, InfinityCat.comp_evalAt, uncurry_curry, derivationPrism]
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
  refine congrArg (fun z => (uncurry (D.ι ≫ derivationData.diagram k)).app d (z, p.2)) ?_
  refine shape_ext fun i => ?_
  have key : ∀ b : Fin 2, vertexMap 2 b = vertexMap 2 1 := by decide
  exact key _

variable (k) in
/-- An identity arrow is constant at the last vertex of the triangles. -/
theorem identityArrows_lastArrows :
    identityArrows k ≫ lastArrows k = identityArrows k ≫ constantLast k := by
  refine lastArrows_eq
    (squareZeroTriangle k ≫ SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm 2)) ?_
  rw [identityArrows, lastArrows, pullback.lift_snd_assoc, Category.assoc, Category.assoc]
  refine congrArg (squareZeroTriangle k ≫ ·) ?_
  rw [constantArrows, constantArrows, ← curry_natural_right, ← curry_natural_left, whiskerLeft_snd]

/-- A family of arrows into square-zero triangles over triangles of algebras gives a homotopy
from the last vertices of the triangles to the algebras of the pairs, constant where the arrows
are constant at the last vertex. -/
theorem exists_algebraHomotopy (w : B ⟶ triangleArrows k)
    (w' : B ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj (animatedAlgebras k))
    (hw : w ≫ arrowsBase k = w' ≫ (ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k)) :
    ∃ K : (Δ[1] : SSet.{u + 1}) ⊗ B ⟶ animatedAlgebras k,
      HomInitial.endMap 0 B ≫ K = w' ≫ SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm 2) ∧
      HomInitial.endMap 1 B ≫ K = (w ≫ pullback.fst _ _) ≫ animatedModules.toAlgebra k ∧
      ∀ {T : SSet.{u + 1}} (j : T ⟶ B), j ≫ w ≫ lastArrows k = j ≫ w ≫ constantLast k →
        (Δ[1] : SSet.{u + 1}) ◁ j ≫ K =
          snd _ _ ≫ j ≫ (w ≫ pullback.fst _ _) ≫ animatedModules.toAlgebra k := by
  have : Mono (animatedAlgebras.ι k) := inferInstanceAs (Mono (InfinityCat.fullSubcomplex _ _).ι)
  have hend : ∀ i : Fin 2, HomInitial.endMap i B ≫ uncurry (w ≫ lastArrows k) =
      w ≫ pullback.snd _ _ ≫ SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm i) ≫
        SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm 2) := fun i => by
    refine (InfinityCat.comp_evalAt _ _).symm.trans ?_
    rw [lastArrows, Category.assoc, Category.assoc, map_evalAt]
  have h₀ : HomInitial.endMap 0 B ≫ uncurry (w ≫ lastArrows k) =
      (w' ≫ SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm 2)) ≫ animatedAlgebras.ι k := by
    rw [hend, Category.assoc, ← map_evalAt (animatedAlgebras.ι k), ← reassoc_of% hw]
    rfl
  have h₁ : HomInitial.endMap 1 B ≫ uncurry (w ≫ lastArrows k) =
      ((w ≫ pullback.fst _ _) ≫ animatedModules.toAlgebra k) ≫ animatedAlgebras.ι k := by
    rw [hend, ← arrowTarget_eq, ← pullback.condition_assoc, squareZeroTriangle_evalAt_two]
    simp only [Category.assoc]
  have hH : SSet.Subcomplex.range (uncurry (w ≫ lastArrows k)) ≤ InfinityCat.fullSubcomplex _
      {F | IsProductPreservingAlgebra k (SSet.homOfVertex F)} :=
    InfinityCat.range_le_fullSubcomplex _ fun x => by
      obtain ⟨i, b, rfl⟩ : ∃ (i : Fin 2) (b : B _⦋0⦌),
          (HomInitial.endMap i B).app _ b = x :=
        ⟨SSet.stdSimplex.obj₀Equiv x.1, x.2,
          Prod.ext (SSet.stdSimplex.obj₀Equiv.symm_apply_apply x.1) rfl⟩
      rw [← NatTrans.comp_app_apply]
      obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
      · rw [h₀]
        exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1
          ((w' ≫ SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm 2)).app _ b).2
      · rw [h₁]
        exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1
          (((w ≫ pullback.fst _ _) ≫ animatedModules.toAlgebra k).app _ b).2
  have hι : SSet.Subcomplex.lift _ hH ≫ animatedAlgebras.ι k = uncurry (w ≫ lastArrows k) :=
    SSet.Subcomplex.lift_ι _ _
  refine ⟨SSet.Subcomplex.lift _ hH, (cancel_mono (animatedAlgebras.ι k)).1 ?_,
    (cancel_mono (animatedAlgebras.ι k)).1 ?_,
    fun {T} j hj => (cancel_mono (animatedAlgebras.ι k)).1 ?_⟩
  · rw [Category.assoc, hι, h₀]
  · rw [Category.assoc, hι, h₁]
  · rw [Category.assoc, hι, ← uncurry_natural_left, hj, constantLast, constantArrows,
      ← curry_natural_left, ← curry_natural_left, ← curry_natural_left, ← curry_natural_left,
      uncurry_curry]
    simp only [whiskerLeft_snd, whiskerLeft_snd_assoc]
    rw [lastArrows, Category.assoc, arrowTarget_eq (algebraPresheaves k), map_evalAt,
      ← arrowTarget_eq, ← pullback.condition_assoc,
      squareZeroTriangle_evalAt_two]
    simp only [Category.assoc]

/-- **The algebras of such a pushout of pairs are the last vertices of the triangles.** -/
theorem isPushoutSquare_fst_toAlgebra (w : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ triangleArrows k)
    (w' : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj (animatedAlgebras k))
    (hw : w ≫ arrowsBase k = w' ≫ (ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k))
    (hc : ∀ b : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌,
      (lastArrows k).app _ (w.app _ b) = (constantLast k).app _ (w.app _ b))
    (h : IsInitialExtension squareSpan.ι
      (w' ≫ SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm 2))) :
    IsInitialExtension squareSpan.ι ((w ≫ pullback.fst _ _) ≫ animatedModules.toAlgebra k) := by
  obtain ⟨K, h₀, h₁, hK⟩ := exists_algebraHomotopy w w' hw
  refine (isInitialExtension_iff_of_constant_components K h₀ h₁ fun b => ?_).1 h
  let j : (Δ[0] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] := SSet.const b
  have e : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const b) =
      lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ Δ[1] ◁ j := by
    rw [lift_whiskerLeft, SSet.comp_const]
  refine ⟨((w ≫ pullback.fst _ _) ≫ animatedModules.toAlgebra k).app _ b, ?_⟩
  rw [e, Category.assoc, hK j (by
      rw [SSet.const_comp, SSet.const_comp]
      exact congrArg (fun x => SSet.const x) (hc b)),
    lift_snd_assoc, SSet.const_comp, SSet.comp_const]

/-- The projection to the interval that is the start of the interval at the first vertex of the
triangle and the given point at the others. -/
def arrowTriangle : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Δ[1] :=
  mapOfPair ⟨fun p => if p.1 = 0 then 0 else p.2, fun x y h => by
    obtain ⟨a, b⟩ := x
    obtain ⟨a', b'⟩ := y
    obtain ⟨h₁, h₂⟩ := Prod.mk_le_mk.1 h
    revert h₁ h₂
    revert a a' b b'
    decide⟩

/-- The triangles of the arrows of a square of algebras, the first coordinate along the
arrows. -/
def squareTriangles (q : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k) :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj (animatedAlgebras k) :=
  curry (lift (Δ[2] ◁ fst _ _ ≫ arrowTriangle) (snd _ _ ≫ snd _ _) ≫ q)

variable {q : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k}

/-- The first vertices of the triangles form the first column. -/
theorem squareTriangles_evalAt_zero :
    squareTriangles q ≫ SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm 0) =
      snd _ _ ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ q := by
  rw [InfinityCat.comp_evalAt, squareTriangles, uncurry_curry]
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
  exact congrArg (fun z => q.app d (z, p.2)) (SSet.stdSimplex.ext _ _ fun i => rfl)

/-- The other vertices of the triangles form the square. -/
theorem squareTriangles_evalAt (i : Fin 3) (hi : i ≠ 0) :
    squareTriangles q ≫ SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm i) = q := by
  rw [InfinityCat.comp_evalAt, squareTriangles, uncurry_curry]
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
  refine congrArg (fun z => q.app d (z, p.2)) (SSet.stdSimplex.ext _ _ fun l => ?_)
  exact if_neg hi

/-- At the start of the arrows the triangles are constant. -/
theorem squareTriangles_start :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ squareTriangles q =
      (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ q) ≫ curry (snd _ _) := by
  refine uncurry_injective ?_
  rw [uncurry_natural_left, squareTriangles, uncurry_curry, uncurry_natural_left, uncurry_curry,
    whiskerLeft_snd]
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
  exact congrArg (fun z => q.app d (z, p.2)) (SSet.stdSimplex.ext _ _ fun l => ite_self _)

/-- At the end of the arrows the triangles are those of the arrows. -/
theorem squareTriangles_stop :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ squareTriangles q ≫
      (ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k) = curry q ≫ mapTriangle k := by
  rw [mapTriangle, ← curry_natural_right_assoc, curry_pre_app, squareTriangles,
    ← curry_natural_right, ← curry_natural_left]
  refine congrArg curry (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_))
  refine congrArg (fun z => (animatedAlgebras.ι k).app d (q.app d (z, p.2)))
    (SSet.stdSimplex.ext _ _ fun l => ?_)
  have key : ∀ a : Fin 3, (if a = 0 then (0 : Fin 2) else 1) = Fin.predAbove (1 : Fin 2) a := by
    decide
  exact key _

/-- A simplex of a square all of whose arrow coordinates are `i` is on the side `i`. -/
theorem side_eq {i : Fin 2} {d} {x : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}).obj d}
    (hx : x.1 ∈ (vertexPart 1 i).obj d) :
    (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u + 1}))).app d x.2 =
      x :=
  Prod.ext (SSet.stdSimplex.ext _ _ fun l => (hx l).symm) rfl

/-- **Base change.**  A map of cotangent complexes over a pushout square of algebras is
coCartesian on modules. -/
theorem isCoCartesianEdge_of_isPushout
    (hu : ∀ U, ∃ x : (underObjects (squareZeroTriangle k) U) _⦋0⦌, IsStronglyInitial x)
    (hq : animatedAlgebras.IsPushout q)
    (d : (derivationsOf ((animatedAlgebraMaps k).δ 1 (SSet.yonedaEquiv (curry q)))) _⦋0⦌)
    (d' : (derivationsOf ((animatedAlgebraMaps k).δ 0 (SSet.yonedaEquiv (curry q)))) _⦋0⦌)
    (hd : IsCotangentComplex _ d) (hd' : IsCotangentComplex _ d')
    (e : (derivations k : SSet.{u + 1}) _⦋1⦌)
    (he : derivations.IsMapOver (SSet.yonedaEquiv (curry q)) d d' e) :
    IsCoCartesianEdge (animatedModules.toAlgebra k) ((derivations.toPair k).app _ e) := by
  have : SSet.Quasicategory (animatedAlgebras k) := inferInstance
  let sq : SSet.{u + 1} := (Δ[1] : SSet.{u + 1}) ⊗ Δ[1]
  let γ : (Δ[1] : SSet.{u + 1}) ⟶ (derivations k : SSet.{u + 1}) := SSet.yonedaEquiv.symm e
  let c₀ : (Δ[1] : SSet.{u + 1}) ⟶ animatedAlgebras k :=
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ q
  let D₀ : sq.Subcomplex := (vertexPart 1 0).preimage (fst _ _)
  let D₁ : sq.Subcomplex := (vertexPart 1 1).preimage (fst _ _)
  let a₀ : (Δ[1] : SSet.{u + 1}) ⟶ triangleArrows k := c₀ ≫ zeroSection k ≫ identityArrows k
  let a₁ : (Δ[1] : SSet.{u + 1}) ⟶ triangleArrows k := γ ≫ derivationArrows k
  obtain ⟨g, hg₀, hg₁⟩ := exists_glue D₀ D₁ (D₀ ⊔ D₁) le_rfl (D₀.ι ≫ snd _ _ ≫ a₀)
    (D₁.ι ≫ snd _ _ ≫ a₁) (fun d x h h' => absurd ((h 0).symm.trans (h' 0)) (by decide))
  have hγ : γ ≫ derivations.toMap k = curry q := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, he.1]
  have hb₀ : a₀ ≫ arrowsBase k = lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      squareTriangles q ≫ (ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k) := by
    have e : curry (snd (Δ[2] : SSet.{u + 1}) (animatedAlgebras k)) ≫
        (ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k) =
          animatedAlgebras.ι k ≫ curry (snd _ _) := by
      rw [← curry_natural_right, ← curry_natural_left, whiskerLeft_snd]
    rw [← Category.assoc (lift _ _), squareTriangles_start, Category.assoc, Category.assoc,
      Category.assoc, identityArrows_base, zeroSection_squareZeroTriangle]
    refine Eq.trans ?_ ((congrArg (c₀ ≫ ·) e).symm.trans (Category.assoc _ _ _).symm)
    exact (Category.assoc _ _ _).symm
  have hb₁ : a₁ ≫ arrowsBase k = lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      squareTriangles q ≫ (ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k) := by
    rw [squareTriangles_stop, Category.assoc, derivationArrows_base, reassoc_of% hγ]
  have hD : ∀ b : sq _⦋0⦌, b ∈ (D₀ ⊔ D₁).obj (op ⦋0⦌) := fun b => by
    obtain h | h := (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) (SSet.stdSimplex.asOrderHom b.1 0)
    · exact Or.inl fun l => (congrArg _ (Subsingleton.elim (α := Fin 1) l 0)).trans h
    · exact Or.inr fun l => (congrArg _ (Subsingleton.elim (α := Fin 1) l 0)).trans h
  obtain ⟨w, hwD, hw⟩ := IsInitialOver.exists_extension (π := arrowsBase k) (D₀ ⊔ D₁) hD g
    (squareTriangles q ≫ (ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k))
    (by
      ext d ⟨x, hx⟩
      rcases hx with h | h
      · refine (congrArg ((arrowsBase k).app d) (hg₀ d x _ h)).trans ?_
        exact (congrArg (fun φ => φ.app d x.2) hb₀).trans (congrArg ((squareTriangles q ≫
          (ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k)).app d) (side_eq h))
      · refine (congrArg ((arrowsBase k).app d) (hg₁ d x _ h)).trans ?_
        exact (congrArg (fun φ => φ.app d x.2) hb₁).trans (congrArg ((squareTriangles q ≫
          (ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k)).app d) (side_eq h)))
    (fun n b _ hb => by
      have h0 : SSet.stdSimplex.asOrderHom b.1 0 = 0 := by
        by_contra h
        exact hb (Or.inr fun l => le_antisymm (Fin.le_last _)
          (((by decide : ∀ a : Fin 2, a ≠ 0 → a = 1) _ h).symm.le.trans
            ((SSet.stdSimplex.asOrderHom b.1).monotone (Fin.zero_le l))))
      have h₀ : sq.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b ∈ D₀.obj (op ⦋0⦌) := fun _ => h0
      refine (congrArg (IsInitialOver _) (hg₀ _ _ _ h₀)).mpr ?_
      exact isInitialOver_identityArrows _)
  have hw₀ : ∀ x : sq _⦋0⦌, x ∈ D₀.obj (op ⦋0⦌) → w.app _ x = a₀.app _ x.2 := fun x hx =>
    (congrArg (fun φ => φ.app _ ⟨x, Or.inl hx⟩) hwD).trans (hg₀ _ x (Or.inl hx) hx)
  have hw₁ : ∀ x : sq _⦋0⦌, x ∈ D₁.obj (op ⦋0⦌) → w.app _ x = a₁.app _ x.2 := fun x hx =>
    (congrArg (fun φ => φ.app _ ⟨x, Or.inr hx⟩) hwD).trans (hg₁ _ x (Or.inr hx) hx)
  -- the arrows at the vertices are initial
  have hinit : ∀ x : sq _⦋0⦌, IsInitialOver (arrowsBase k) (w.app _ x) := fun x => by
    rcases hD x with h | h
    · rw [hw₀ x h]
      exact isInitialOver_identityArrows _
    · rw [hw₁ x h]
      obtain ⟨i, hi⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x.2
      rw [← hi]
      obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
      · convert isInitialOver_derivationArrows hu hd using 1
        refine congrArg ((derivationArrows k).app _) ?_
        exact ((δ_one_yonedaEquiv γ).symm.trans
          (congrArg _ (Equiv.apply_symm_apply _ e))).trans he.2.1
      · convert isInitialOver_derivationArrows hu hd' using 1
        refine congrArg ((derivationArrows k).app _) ?_
        exact ((δ_zero_yonedaEquiv γ).symm.trans
          (congrArg _ (Equiv.apply_symm_apply _ e))).trans he.2.2
  -- both squares are pushouts
  have hqi : IsInitialExtension squareSpan.ι q :=
    (isPushoutSquare_iff_isInitialExtension q).1 ((isPushoutSquareMap_iff q).1 hq)
  have hz := isInitialExtension_fst (S := squareSpan) w (squareTriangles q) hw hinit fun i => by
    by_cases hi : i = 0
    · subst hi
      rw [squareTriangles_evalAt_zero]
      exact isInitialExtension_firstColumn_span c₀
    · rw [squareTriangles_evalAt i hi]
      exact hqi
  have hzp := isPushoutSquare_fst_toAlgebra w (squareTriangles q) hw (fun b => by
      rcases hD b with h | h
      · rw [hw₀ b h]
        exact congrArg (fun φ => φ.app _ ((zeroSection k).app _ (c₀.app _ b.2)))
          (identityArrows_lastArrows k)
      · rw [hw₁ b h]
        exact congrArg (fun φ => φ.app _ (γ.app _ b.2)) (derivationArrows_lastArrows k))
    (by rw [squareTriangles_evalAt 2 (by decide)]; exact hqi)
  have := innerFibration_toAlgebra (k := k)
  have hside : pushoutSide ≫ w = a₁ := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_)
    have h : (pushoutSide.app d t) ∈ D₁.obj d := fun _ => rfl
    exact (congrArg (fun φ => φ.app d ⟨_, Or.inr h⟩) hwD).trans (hg₁ d _ (Or.inr h) h)
  have hp := isCoCartesianEdge_of_isPushoutSquare (p := animatedModules.toAlgebra k)
    (w ≫ pullback.fst _ _) hz hzp fun i => by
      refine (congrArg (IsInitialOver _) (congrArg ((pullback.fst _ _ : triangleArrows k ⟶ _).app _)
        (hw₀ (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm i)
          fun _ => rfl))).mpr ?_
      convert isInitialOver_zeroSection (c₀.app _ (SSet.stdSimplex.obj₀Equiv.symm i)) using 1
      exact congrArg (fun φ => φ.app _ ((zeroSection k).app _
        (c₀.app _ (SSet.stdSimplex.obj₀Equiv.symm i)))) (identityArrows_fst k)
  rw [← Category.assoc, hside, Category.assoc, derivationArrows_fst, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply] at hp
  exact hp

end DerivedGeometry.Cotangent
