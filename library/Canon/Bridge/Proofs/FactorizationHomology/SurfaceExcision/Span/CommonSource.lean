/-
A common source for two sections agreeing on some vertices, in any universe.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Span.Extension
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.CocartesianEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.Quasicategory

/-!
# Transformations from a common source to two sections

For two total sections over a quasicategory of any size over the nerve of a category, which agree
on the simplices with all vertices having a property, the second with colimit cocones at the
other vertices, there are transformations over the nerve from one map into the relative nerve to
the maps of both sections. The one to the second is invertible, the one to the first is invertible
at the vertices with the property and wherever the first has a colimit cocone.

## Main definitions

* `Canon.RelativeExtension.Span.legMap`

## Main results

* `Canon.RelativeExtension.Span.exists_commonSource`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst)
open InfinityCat (IsInvertibleTransformation isInvertibleTransformation_iff_edges)

universe u

namespace Canon.RelativeExtension.Span

variable {I : Type} [SmallCategory I] {X : SSet.{u}}
  {p : X ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I)} {F : I ⥤ SSet.{u}} {P : X _⦋0⦌ → Prop}

/-- The edge of the map of a section at an edge is coCartesian exactly when the value there is an
equivalence. -/
theorem isCocartesianEdge_toMap_iff (Φ : PartialSection p F fun {_} _ ↦ True) (e : X _⦋1⦌) :
    RelativeNerve.IsCocartesianEdge (Φ.toMap.app (op ⦋1⦌) e) ↔
      SSet.IsEquivalenceEdge_o
        (SSet.Edge.mk' (Φ.val _ (mk p (m := op ⦋1⦌) e (𝟙 _)) trivial)) := by
  have key : ∀ y, y = e → ∀ c (h : (baseChain p y).obj (Fin.last 1) = c),
      (SSet.IsEquivalenceEdge_o
          (SSet.Edge.mk' (Φ.val c (mk p (m := op ⦋1⦌) y (eqToHom h)) trivial)) ↔
        SSet.IsEquivalenceEdge_o
          (SSet.Edge.mk' (Φ.val _ (mk p (m := op ⦋1⦌) e (𝟙 _)) trivial))) := by
    rintro y rfl c rfl
    rfl
  exact key _ ((congrArg (fun k ↦ X.map k e) (congrArg Quiver.Hom.op
    (show RelativeNerve.initialSegment (1 : Fin 2) = 𝟙 ⦋1⦌ from
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)))).trans (X.map_id_apply _ e)) _ _

/-- A leg as a map of cylinders. -/
abbrev legMap (X : SSet.{u}) {b : WalkingSpan} (j : WalkingSpan.zero ⟶ b) :
    X ⊗ Δ[1] ⟶ X ⊗ upSpan.{u} :=
  X ◁ SSet.yonedaEquiv.symm (⟨legChain j⟩ : upSpan.{u} _⦋1⦌)

theorem ι₀_legMap {b b' : WalkingSpan} (j : WalkingSpan.zero ⟶ b)
    (j' : WalkingSpan.zero ⟶ b') :
    SSet.ι₀ ≫ legMap X j = SSet.ι₀ ≫ legMap X j' :=
  SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext (C := Type u) _ _ fun _ ↦ by
    refine Prod.ext rfl ?_
    exact ULift.ext _ _ (spanChain_ext fun _ ↦ rfl)

/-- On a vertex the leg is the edge along it. -/
theorem legMap_app {b : WalkingSpan} (j : WalkingSpan.zero ⟶ b) (x : X _⦋0⦌) :
    (legMap X j).app (op ⦋1⦌) (X.σ 0 x, SSet.stdSimplex.objMk₁ 1) = legEdge x j := by
  refine Prod.ext (congrArg (fun k ↦ X.map k x) ?_) (ULift.ext _ _ (spanChain_ext fun i ↦ ?_))
  · exact congrArg Quiver.Hom.op (Subsingleton.elim _ _)
  · fin_cases i <;> rfl

variable (Ψ : PartialSection (fst X upSpan.{u} ≫ p) F fun {_} _ ↦ True) {b : WalkingSpan}
  (j : WalkingSpan.zero ⟶ b) (Φ : PartialSection p F fun {_} _ ↦ True)

/-- Along a leg the transformation ends at the map of the section agreeing at that end. -/
theorem ι₁_legMap_toMap (hb : b ≠ WalkingSpan.zero)
    (hval : ∀ {c : I} {m : SimplexCategoryᵒᵖ}
      (y : (over (fst X upSpan.{u} ≫ p) c : SSet.{u}).obj m),
      under y ∈ ((X ⊗ upSpan.{u}).fullSubcomplex_o (IsFixed P)).obj m →
      (lastPlace (under y) = b ∨ lastPlace (under y) = WalkingSpan.zero) →
        Ψ.val c y trivial = (Φ.pullTotal (fst _ _)).val c y trivial) :
    SSet.ι₁ ≫ legMap X j ≫ Ψ.toMap = Φ.toMap := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
  refine RelativeNerve.Simplex.ext rfl (heq_of_eq (funext fun i ↦ ?_))
  refine (hval _ ?_ ?_).trans (Φ.val_congr rfl _ _)
  · exact fun k ↦ Or.inr hb
  · exact Or.inl rfl

variable [∀ i, SSet.Quasicategory (F.obj i)]

omit [∀ i, SSet.Quasicategory (F.obj i)] in
/-- The transformation along a leg is invertible at a vertex where the value at the edge along
the leg is an equivalence. -/
theorem isEquivalenceEdge_legMap_toMap (x : X _⦋0⦌)
    (h : SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      (Ψ.val _ (mk _ (m := op ⦋1⦌) (legEdge x j) (𝟙 _)) trivial))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      ((legMap X j ≫ Ψ.toMap).app (op ⦋1⦌) (X.σ 0 x, SSet.stdSimplex.objMk₁ 1))) := by
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
    (congrArg (fun z ↦ Ψ.toMap.app (op ⦋1⦌) z) (legMap_app j x).symm) ?_
  refine (RelativeNerve.isEquivalenceEdge_iff_isCocartesianEdge
    (c := (baseChain p x).obj 0) _ ?_).2 ((isCocartesianEdge_toMap_iff Ψ _).2 h)
  refine (baseChain_map p (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x).trans ?_
  exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦
    heq_of_eq ((baseChain p x).map_id 0)

variable (Φs Φt : PartialSection p F fun {_} _ ↦ True)
  (hagree : ∀ {c : I} {m : SimplexCategoryᵒᵖ} (x : (over p c : SSet.{u}).obj m),
    under x ∈ (X.fullSubcomplex_o P).obj m → Φs.val c x trivial = Φt.val c x trivial)

include hagree in
/-- Two sections agreeing at the vertices with a property, the second with colimit cocones at the
others, receive transformations over the nerve from one map: an invertible one to the second, one
to the first which is invertible at the vertices with the property and those where the first has a
colimit cocone. -/
theorem exists_commonSource [SSet.Quasicategory X]
    (hcol : ∀ x : X _⦋0⦌, ¬ P x → ∀ (c : I) (h : vertexObj p x ⟶ c),
      SSet.IsColimitCylinder (sliceCocone p (P := P) Φt x h) (vertexValue p Φt x h)) :
    ∃ Hs Ht : X ⊗ Δ[1] ⟶ relativeNerve F,
      SSet.ι₀ ≫ Hs = SSet.ι₀ ≫ Ht ∧ SSet.ι₁ ≫ Hs = Φs.toMap ∧ SSet.ι₁ ≫ Ht = Φt.toMap ∧
      Hs ≫ RelativeNerve.baseNerve F = fst X Δ[1] ≫ p ∧
      Ht ≫ RelativeNerve.baseNerve F = fst X Δ[1] ≫ p ∧
      IsInvertibleTransformation Ht ∧
      ∀ x : X _⦋0⦌, (¬ P x → SSet.IsColimitCylinder (sliceCocone p (P := P) Φs x (𝟙 _))
          (vertexValue p Φs x (𝟙 _))) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
          (Hs.app (op ⦋1⦌) (X.σ 0 x, SSet.stdSimplex.objMk₁ 1))) := by
  obtain ⟨Ψ, hs, ht, het, hes⟩ := exists_legExtension Φs Φt hagree hcol
  have hl : WalkingSpan.left ≠ WalkingSpan.zero := fun e ↦ nomatch e
  have hr : WalkingSpan.right ≠ WalkingSpan.zero := fun e ↦ nomatch e
  have : SSet.Quasicategory (relativeNerve F) :=
    RelativeNerve.quasicategory_relativeNerve F inferInstance
  refine ⟨legMap X WalkingSpan.Hom.fst ≫ Ψ.toMap, legMap X WalkingSpan.Hom.snd ≫ Ψ.toMap,
    congrArg (· ≫ Ψ.toMap) (ι₀_legMap WalkingSpan.Hom.fst WalkingSpan.Hom.snd),
    ι₁_legMap_toMap Ψ _ Φs hl hs, ι₁_legMap_toMap Ψ _ Φt hr ht, rfl, rfl,
    (isInvertibleTransformation_iff_edges _).2 fun x ↦
      isEquivalenceEdge_legMap_toMap Ψ _ x (het x),
    fun x hx ↦ isEquivalenceEdge_legMap_toMap Ψ _ x (hes x hx)⟩

end Canon.RelativeExtension.Span
