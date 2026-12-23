import Canon.Lemmas.DerivedGeometry.EtaleLift.StandardModel
import Canon.Lemmas.DerivedGeometry.Postnikov.CoverDescent
import Canon.Lemmas.DerivedGeometry.Postnikov.SchemeLocality.LevelEdges
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.IdempotentCover
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex
import Mathlib.RingTheory.RingHom.Etale

/-!
# The cone of semifree algebras of an idempotent

An idempotent `e` of `H₀` of a semifree algebra is split off by a flat extension, and so is its
complement.  The cone on the two extensions goes to a product of animated algebras at every level
of a family of cones whose units keep flat maps flat and give pushouts on `H₀`, so a left
fibration that takes finite products to products of spaces is local along it at every level.

## Main definitions and results

* `DerivedGeometry.productCone`: the cone.
* `DerivedGeometry.exists_idempotentExtension`: the extension.
* `DerivedGeometry.restricts_productCone`: the locality.
-/

universe u

open CategoryTheory Limits Opposite Simplicial InfinityCat InfinityCat.LeftLocalization
open CommDGAlgCat MonoidalCategory CartesianMonoidalCategory
open SSet (leftFibrations Edge)

noncomputable section

namespace DerivedGeometry

/-- A complementary pair of idempotents goes to one under a map and an isomorphism. -/
theorem isIdempotentElem_and_map_one_sub {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    (u : R →+* A) (a : A ≃+* B) {e : R} (he : IsIdempotentElem e) :
    IsIdempotentElem (a (u e)) ∧ a (u (1 - e)) = 1 - a (u e) :=
  ⟨(he.map u).map a.toRingHom, by rw [map_sub, map_sub, map_one, map_one]⟩

variable {k : Type u} [CommRing k] [Algebra ℚ k] {S₀ : StrictSemifree k}

/-- **An idempotent of `H₀` is split off by a flat extension.** -/
theorem exists_idempotentExtension (S : Under S₀) {e : S.right.obj.homologyZero}
    (he : IsIdempotentElem e) :
    ∃ (T : Under S₀) (b : S ⟶ T), IsFlatMap b.right.hom ∧
      SplitsOff (C := S.right.obj.homologyZero) (C' := T.right.obj.homologyZero)
        (homologyZeroMap b.right.hom) e := by
  let L := Localization.Away e
  have het : (algebraMap S.right.obj.homologyZero L).Etale :=
    RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway e)
  have hsplit : SplitsOff (algebraMap S.right.obj.homologyZero L) e := splitsOff_of_away he <| by
    rw [show (algebraMap S.right.obj.homologyZero L).toAlgebra =
      (inferInstance : Algebra S.right.obj.homologyZero L) from
        Algebra.algebra_ext _ _ fun _ => rfl]
    infer_instance
  obtain ⟨n, f, E, F, r, hr, hF, P, -⟩ :=
    exists_standard_model (algebraMap S.right.obj.homologyZero L) het
  let T : StrictSemifree k := ⟨E, P.isSemifree S.right.property⟩
  refine ⟨Under.mk (S.hom ≫ (ObjectProperty.homMk F : S.right ⟶ T)),
    Under.homMk (ObjectProperty.homMk F) rfl, hF, ?_⟩
  exact SplitsOff.map_equiv (RingEquiv.refl _) r (fun x => (hr x).symm) hsplit

/-- The cone of two algebras under an algebra. -/
def productCone {S : Under S₀} (T : Fin 2 → Under S₀) (b : ∀ i, S ⟶ T i) :
    (ProductShape.{u} 2)ᵒᵖ ⥤ AsSmall.{u + 1} (Under S₀) :=
  (WithTerminal.lift (Z := op (AsSmall.up.{u, u + 1, u + 1}.obj S))
    (Discrete.functor fun i : ULift.{u + 1} (Fin 2) =>
      op (AsSmall.up.{u, u + 1, u + 1}.obj (T i.down)))
    (fun j => (AsSmall.up.{u, u + 1, u + 1}.map (b j.as.down)).op) fun x y f => by
      obtain rfl := Discrete.ext (Discrete.eq_of_hom f)
      rw [Subsingleton.elim f (𝟙 x), CategoryTheory.Functor.map_id, Category.id_comp]).leftOp

omit [Algebra ℚ k] in
/-- The cone point of the cone is the algebra. -/
theorem productCone_coneVertex {S : Under S₀} (T : Fin 2 → Under S₀) (b : ∀ i, S ⟶ T i) :
    (nerveMap (productCone T b)).app (op ⦋0⦌) (coneVertex 2) =
      ComposableArrows.mk₀ (AsSmall.up.obj S) :=
  ComposableArrows.ext₀ rfl

/-- The value of a family on a map. -/
theorem valueDiagram_edge (F : Under S₀ ⥤ CommDGAlgCat.{u} k) {X Y : Under S₀} (g : X ⟶ Y) :
    (valueDiagram F).app (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map g)) =
      (resolutionEdge (F.map g)).edge :=
  congrArg (fun v => (toAnimated k).app _ ((CoherentNerve.ofNerve _).app _ v))
    (ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm))

variable {J : Type} [SmallCategory J] (C : Under S₀ ⥤ (WithInitial J ⥤ CommDGAlgCat.{u} k))

/-- A level of a family of cones on a diagram of parameters. -/
theorem lift_const_comp_coneFamily {X : SSet.{u + 1}} (f : X ⟶ semifreeIndex S₀)
    (o : WithInitial J) :
    lift (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj o) :
        (nerve (AsSmall.{u + 1} (WithInitial J))) _⦋0⦌)) f ≫ coneFamily C =
      f ≫ valueDiagram (C.flip.obj o) := by
  rw [← valueDiagram_eq_section C o, ← Category.assoc]
  exact congrArg (· ≫ coneFamily C) (CartesianMonoidalCategory.hom_ext _ _
    ((lift_fst _ _).trans ((SSet.comp_const _ _).symm.trans
      ((congrArg (f ≫ ·) (lift_fst _ _)).symm.trans (Category.assoc _ _ _).symm)))
    (by simp))

variable (η : underInclusion S₀ ⟶ C.flip.obj WithInitial.star)
  (hconn : ∀ l (c : Under S₀), ∀ i < 0, ((C.flip.obj l).obj c).obj.deg i = ⊥)
  (hpush : ∀ l {c c' : Under S₀} (f : c ⟶ c'), IsFlatMap f.right.hom →
    IsPushout (zeroRingMap ((levelUnit η l).app c)) (zeroRingMap f.right.hom)
      (zeroRingMap ((C.flip.obj l).map f)) (zeroRingMap ((levelUnit η l).app c')))
  (hflat : ∀ l {c c' : Under S₀} (f : c ⟶ c'),
    IsFlatMap f.right.hom → IsFlatMap ((C.flip.obj l).map f))

omit [Algebra ℚ k] in
include hpush in
/-- A level keeps splitting off idempotents. -/
theorem splitsOff_level (l : WithInitial J) {S T : Under S₀} (b : S ⟶ T)
    (hb : IsFlatMap b.right.hom) {e : S.right.obj.homologyZero} (he : IsIdempotentElem e)
    (hs : SplitsOff (C := S.right.obj.homologyZero) (C' := T.right.obj.homologyZero)
      (homologyZeroMap b.right.hom) e) :
    SplitsOff (C := ((C.flip.obj l).obj S).homologyZero)
      (C' := ((C.flip.obj l).obj T).homologyZero) (homologyZeroMap ((C.flip.obj l).map b))
      (homologyZeroMap ((levelUnit η l).app S) e) :=
  splitsOff_of_isPushout (hpush l b hb) he hs

omit [Algebra ℚ k] in
/-- A map into a nerve on the leg of a cone of two algebras. -/
theorem productCone_leg {S : Under S₀} (T : Fin 2 → Under S₀) (b : ∀ i, S ⟶ T i) (i : Fin 2) :
    (nerveMap (productCone T b)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (WithTerminal.starTerminal.from
          (WithTerminal.incl.obj (Discrete.mk ⟨i⟩) : ProductShape.{u} 2)).op :
            (nerve (ProductShape.{u} 2)ᵒᵖ : SSet.{u + 1}) _⦋1⦌) =
      ComposableArrows.mk₁ (AsSmall.up.{u, u + 1, u + 1}.map (b i)) :=
  CategoryTheory.nerveMap_app_mk₁ (productCone T b) _

/-- A diagram on maps of connective algebras that are flat and split off complementary idempotents
on `H₀` is a product of animated algebras. -/
theorem isProductDiagram_of_resolutionEdges (hT : InfinityCat.IsEquivalence (toAnimated k))
    {X : SSet.{u + 1}} (σ : nerve (ProductShape.{u} 2)ᵒᵖ ⟶ X) (q : X ⟶ animatedAlgebras k)
    {P : CommDGAlgCat.{u} k} (hP : ∀ i < 0, P.obj.deg i = ⊥)
    (hs : q.app (op ⦋0⦌) (σ.app (op ⦋0⦌) (coneVertex 2)) = resolvedPoint P)
    {Q : Fin 2 → CommDGAlgCat.{u} k} (hQ : ∀ j, ∀ i < 0, (Q j).obj.deg i = ⊥)
    (g : ∀ j, P ⟶ Q j) (hleg : ∀ j, (((coneLeg ⟨j⟩).map σ).map q).edge =
      (resolutionEdge (g j)).edge) (hg : ∀ j, IsFlatMap (g j))
    {e e' : P.homologyZero} (he : IsIdempotentElem e) (hee : e' = 1 - e)
    (h₀ : SplitsOff (C := P.homologyZero) (C' := (Q 0).homologyZero) (homologyZeroMap (g 0)) e)
    (h₁ : SplitsOff (C := P.homologyZero) (C' := (Q 1).homologyZero) (homologyZeroMap (g 1)) e') :
    IsProductDiagram (σ ≫ q) := by
  obtain ⟨a, ha⟩ := exists_piZeroEquiv hP hs
  have hea := isIdempotentElem_and_map_one_sub (RingHom.id _) a he
  have l0 := ha (g 0) (hQ 0) _ (hleg 0) h₀
  have l1 := ha (g 1) (hQ 1) _ (hleg 1) h₁
  refine isProductDiagram_of_splitsOff hT σ q (e := a e) (e' := a e') hea.1
    ((congrArg a hee).trans hea.2) (fun i => ?_) l0 l1
  rw [hleg i.down]
  exact isFlat_resolutionEdge hP (hQ i.down) _ (hg i.down)

include hconn hpush hflat in
/-- **The cone of an idempotent goes to products.** -/
theorem isProductDiagram_productCone (hT : InfinityCat.IsEquivalence (toAnimated k))
    {S : Under S₀} (T : Fin 2 → Under S₀) (b : ∀ i, S ⟶ T i) (hb : ∀ i, IsFlatMap (b i).right.hom)
    {e : S.right.obj.homologyZero} (he : IsIdempotentElem e)
    (h₀ : SplitsOff (C := S.right.obj.homologyZero) (C' := (T 0).right.obj.homologyZero)
      (homologyZeroMap (b 0).right.hom) e)
    (h₁ : SplitsOff (C := S.right.obj.homologyZero) (C' := (T 1).right.obj.homologyZero)
      (homologyZeroMap (b 1).right.hom) (1 - e))
    (l : WithInitial J) :
    IsProductDiagram (nerveMap (productCone T b) ≫ valueDiagram (C.flip.obj l)) := by
  let F := C.flip.obj l
  rw [← Category.id_comp (nerveMap (productCone T b) ≫ valueDiagram (C.flip.obj l))]
  refine isProductDiagram_of_resolutionEdges hT (𝟙 _) _ (hconn l S) ?_
    (Q := fun i => F.obj (T i))
    (fun i => hconn l _) (fun i => F.map (b i))
    (fun i => (congrArg ((valueDiagram F).app (op ⦋1⦌)) (productCone_leg T b i)).trans
      (valueDiagram_edge F (b i)))
    (fun i => hflat l _ (hb i)) (he.map (homologyZeroMap ((levelUnit η l).app S))) ?_
    (splitsOff_level C η hpush l (b 0) (hb 0) he h₀)
    (splitsOff_level C η hpush l (b 1) (hb 1) he.one_sub h₁)
  · show (valueDiagram F).app (op ⦋0⦌)
      ((nerveMap (productCone T b)).app (op ⦋0⦌) (coneVertex 2)) = _
    rw [productCone_coneVertex]
    exact congrArg (fun v => (toAnimated k).app _ ((CoherentNerve.ofNerve _).app _ v))
      (ComposableArrows.ext₀ rfl)
  · exact (map_sub (homologyZeroMap ((levelUnit η l).app S)) 1 e).trans
      (congrArg (· - _) (map_one _))

include hconn hpush hflat in
/-- **Locality along the cone of an idempotent.** -/
theorem restricts_productCone (hT : InfinityCat.IsEquivalence (toAnimated k))
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : leftFibrations W.hom)
    (hWp : PreservesFiniteProductsOfPoints W) {S : Under S₀} (T : Fin 2 → Under S₀)
    (b : ∀ i, S ⟶ T i) (hb : ∀ i, IsFlatMap (b i).right.hom) {e : S.right.obj.homologyZero}
    (he : IsIdempotentElem e)
    (h₀ : SplitsOff (C := S.right.obj.homologyZero) (C' := (T 0).right.obj.homologyZero)
      (homologyZeroMap (b 0).right.hom) e)
    (h₁ : SplitsOff (C := S.right.obj.homologyZero) (C' := (T 1).right.obj.homologyZero)
      (homologyZeroMap (b 1).right.hom) (1 - e))
    (o : (nerve (AsSmall.{u + 1} (WithInitial J))) _⦋0⦌) :
    Restricts (Over.homMk (nerveMap (WithTerminal.incl
        (C := Discrete (ULift.{u + 1} (Fin 2)))).op) rfl :
      Over.mk (nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin 2)))).op ≫
        lift (SSet.const o) (nerveMap (productCone T b)) ≫ coneFamily C) ⟶
      Over.mk (lift (SSet.const o) (nerveMap (productCone T b)) ≫ coneFamily C)) W := by
  obtain ⟨⟨l⟩, rfl⟩ := ComposableArrows.mk₀_surjective o
  have hmono : Mono (nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin 2)))).op) := by
    have : (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin 2)))).op.Faithful :=
      ⟨fun {_ _} _ _ _ => Quiver.Hom.unop_inj (Subsingleton.elim _ _)⟩
    exact SSet.mono_nerveMap_of_injective _ fun x y h =>
      Opposite.unop_injective (WithTerminal.of.inj (congrArg Opposite.unop h))
  have hl := hWp 2 _ (isProductDiagram_productCone C η hconn hpush hflat hT T b hb he h₀ h₁ l)
  rw [← lift_const_comp_coneFamily C (nerveMap (productCone T b)) l] at hl
  exact (SSet.restricts_iff_isLocalAlong hW _).2 hl

end DerivedGeometry

end
