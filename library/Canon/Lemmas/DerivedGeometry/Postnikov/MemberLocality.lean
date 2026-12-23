import Canon.Lemmas.DerivedGeometry.Postnikov.CoverDescent
import Canon.Lemmas.InfinityCat.DiagramPointsLocal
import Canon.Lemmas.InfinityCat.TowerLifts

/-!
# Locality along a family of cones from a part that is everything locally

Let `C` be a family of cones over the semifree algebras under `S₀` and `Tr` a set of points of a
left fibration `W`, closed under targets and local along each cone of the family.  If a diagram
with its value at `c` in `Tr` lies in `Tr` and each point at the apex or at `c` is the apex of a
descent cone that lands in `Tr`, then `W` is local along each cone of the family.

## Main results

* `InfinityCat.LeftLocalization.isLocalAlong_homMk_iff_of_eq`: presentations of diagrams.
* `DerivedGeometry.isLocalAlong_member_of_locally_mem`: the criterion.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.LeftLocalization CommDGAlgCat
open SSet (leftFibrations Edge)

noncomputable section

/-- Locality along an inclusion of diagrams does not depend on how the diagram is presented. -/
theorem InfinityCat.LeftLocalization.isLocalAlong_homMk_iff_of_eq {S J L : SSet.{u}} (i : J ⟶ L)
    {f g : L ⟶ S} (h : f = g) (W : Over S) :
    SSet.IsLocalAlong (Over.homMk i rfl : Over.mk (i ≫ f) ⟶ Over.mk f) W ↔
      SSet.IsLocalAlong (Over.homMk i rfl : Over.mk (i ≫ g) ⟶ Over.mk g) W := by
  subst h
  rfl

/-- A lifting property of diagrams does not depend on how the diagram is presented. -/
theorem InfinityCat.LeftLocalization.exists_lift_of_eq {S J L : SSet.{u}} {E W : Over S}
    (i : J ⟶ L) (p : E ⟶ W) {f g : L ⟶ S} (h : f = g) (P : (J ⟶ W.left) → Prop)
    (H : ∀ y : Over.mk (i ≫ g) ⟶ W, P y.left → ∃ e, e ≫ p = y) (y : Over.mk (i ≫ f) ⟶ W)
    (hy : P y.left) : ∃ e, e ≫ p = y := by
  subst h
  exact H y hy

/-- A property of diagrams does not depend on how the diagram is presented. -/
theorem InfinityCat.LeftLocalization.forall_of_eq {S J L : SSet.{u}} {W : Over S} (i : J ⟶ L)
    {f g : L ⟶ S} (h : f = g) (P Q : (J ⟶ W.left) → Prop)
    (H : ∀ y : Over.mk (i ≫ g) ⟶ W, P y.left → Q y.left) (y : Over.mk (i ≫ f) ⟶ W)
    (hy : P y.left) : Q y.left := by
  subst h
  exact H y hy

namespace DerivedGeometry

/-- The inclusion of the shape of a diagram in that of its cones is injective on simplices. -/
theorem mono_nerveMap_shapeIncl (J : Type) [SmallCategory J] :
    Mono (nerveMap (shapeIncl.{u} J)) := by
  have : (shapeIncl.{u} J).Faithful :=
    ⟨fun {_ _} f g h => ULift.ext _ _ (WithInitial.incl.map_injective (congrArg ULift.down h))⟩
  exact SSet.mono_nerveMap_of_injective _ fun a b h =>
    ULift.ext _ _ (WithInitial.of.inj (congrArg ULift.down h))

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **The criterion at a family of cones.** -/
theorem isLocalAlong_member_of_locally_mem {J : Type} [SmallCategory J] {S₀ : StrictSemifree k}
    (C : Under S₀ ⥤ (WithInitial J ⥤ CommDGAlgCat.{u} k)) (c : J)
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : leftFibrations W.hom)
    (Tr : Set (W.left _⦋0⦌)) (hTr : ∀ x y, Edge x y → x ∈ Tr → y ∈ Tr)
    (hloc : ∀ S, SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
        Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj S)) ⟶
          Over.mk (resolvedDiagram (C.obj S)))
      (Over.mk ((InfinityCat.fullSubcomplex W.left Tr).ι ≫ W.hom)))
    (hc : ∀ S (y : Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj S)) ⟶ W),
      y.left.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj c) :
          (nerve (AsSmall.{u + 1} J)) _⦋0⦌) ∈ Tr → ∀ j, y.left.app _ j ∈ Tr)
    (hdesc : ∀ (S : Under S₀) (l : WithInitial J),
      l = WithInitial.star ∨ l = WithInitial.of c → ∀ x : W.left _⦋0⦌,
        W.hom.app _ x = (coneFamily C).app (op ⦋0⦌)
          ((ComposableArrows.mk₀ (AsSmall.up.obj l) :
              (nerve (AsSmall.{u + 1} (WithInitial J))) _⦋0⦌),
            (ComposableArrows.mk₀ (AsSmall.up.obj S) : (semifreeIndex S₀) _⦋0⦌)) →
        ∃ (K K' : Over (semifreeIndex S₀)) (g : K ⟶ K') (_ : Mono g.left) (a : K'.left _⦋0⦌),
          SSet.leftAnodyne (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ K'.left) ∧
            K'.hom.app _ a = ComposableArrows.mk₀ (AsSmall.up.obj S) ∧
            (∀ l', Restricts (Over.homMk g.left rfl :
              Over.mk (g.left ≫ lift (SSet.const l') K'.hom ≫ coneFamily C) ⟶
                Over.mk (lift (SSet.const l') K'.hom ≫ coneFamily C)) W) ∧
            ∀ β : K'.left ⟶ W.left, β ≫ W.hom = lift
                (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj l) :
                  (nerve (AsSmall.{u + 1} (WithInitial J))) _⦋0⦌)) K'.hom ≫ coneFamily C →
              β.app _ a = x → ∀ j, (g.left ≫ β).app _ j ∈ Tr)
    (S : Under S₀) :
    SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
        Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj S)) ⟶
          Over.mk (resolvedDiagram (C.obj S))) W := by
  have := mono_nerveMap_shapeIncl.{u} J
  let i := nerveMap (shapeIncl.{u} J)
  let ψ := coneFamily C
  have hψ : ∀ T : Under S₀, lift (𝟙 _) (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj T) :
      (semifreeIndex S₀) _⦋0⦌)) ≫ ψ = resolvedDiagram (C.obj T) := coneFamily_at C
  have hM : leftFibrations ((InfinityCat.fullSubcomplex W.left Tr).ι ≫ W.hom) :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
      (leftFibrations_fullSubcomplex_ι Tr hTr) hW
  let t : (nerve (AsSmall.{u + 1} (WithInitial J))) _⦋0⦌ :=
    ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star)
  let c₀ : (nerve (AsSmall.{u + 1} J)) _⦋0⦌ := ComposableArrows.mk₀ (AsSmall.up.obj c)
  refine (isLocalAlong_homMk_iff_of_eq i (hψ S) W).1
    (SSet.isLocalAlong_of_restricts hW (restricts_of_locally_mem (ψ := ψ) (i := i) hW t
      (leftAnodyne_const_asSmall WithInitial.starInitial) c₀ Tr hTr (fun b => ?_)
      (fun b y hy => ?_) (fun b l hb x hx => ?_) _))
  all_goals obtain ⟨⟨T⟩, rfl⟩ := ComposableArrows.mk₀_surjective b
  · exact (SSet.isLocalAlong_iff_restricts _ hM).1
      ((isLocalAlong_homMk_iff_of_eq i (hψ T) _).2 (hloc T))
  · exact forall_of_eq i (hψ T) (fun v => v.app (op ⦋0⦌) c₀ ∈ Tr)
      (fun v => ∀ j, v.app (op ⦋0⦌) j ∈ Tr) (hc T) y hy
  · obtain ⟨⟨o⟩, rfl⟩ := ComposableArrows.mk₀_surjective l
    refine hdesc T o ?_ x hx
    rcases hb with h | h
    · exact Or.inl (congrArg (fun v : (nerve (AsSmall.{u + 1} (WithInitial J))) _⦋0⦌ =>
        AsSmall.down.obj ((v : ComposableArrows _ 0).obj 0)) h)
    · exact Or.inr (congrArg (fun v : (nerve (AsSmall.{u + 1} (WithInitial J))) _⦋0⦌ =>
        AsSmall.down.obj ((v : ComposableArrows _ 0).obj 0)) h)

end DerivedGeometry

end
