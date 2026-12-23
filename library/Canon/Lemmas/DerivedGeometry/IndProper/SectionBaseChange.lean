import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductSquares
import Canon.Lemmas.InfinityCat.PathFibreProductMapFirst

/-!
# Base change of a section of a trivial fibration along a left fibration

A section of a trivial fibration is pulled back along a left fibration to a map inducing an
equivalence of sheaves: over the base of the trivial fibration the pullback is joined to the
total space by a span of trivial fibrations through the fibre product by paths.

## Main results

* `InfinityCat.pathFibreProduct.exists_trivialSpan_section`: the span.
* `DerivedGeometry.Prestack.isEquivalence_qcohHo_map_of_isPullback_section`: the equivalence.
-/

universe u

open CategoryTheory Limits SSet Simplicial

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {B E E' Y : SSet.{u}} {p : Y ⟶ B} {s : B ⟶ Y} {φ : E ⟶ Y} {a : E' ⟶ E} {b : E' ⟶ B}

/-- The pullback of a section of a trivial fibration along a left fibration is joined to the total
space by a span of trivial fibrations, the first with a section. -/
theorem exists_trivialSpan_section (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p)
    (hφ : SSet.leftFibrations φ) (hs : s ≫ p = 𝟙 B) (h : IsPullback a b φ s) :
    ∃ (Q : SSet.{u}) (p' : Q ⟶ E') (q : Q ⟶ E) (c : E' ⟶ Q),
      (MorphismProperty.monomorphisms SSet.{u}).rlp p' ∧
      (MorphismProperty.monomorphisms SSet.{u}).rlp q ∧ c ≫ p' = 𝟙 E' ∧ c ≫ q = a ∧
      q ≫ φ ≫ p = p' ≫ b := by
  have hpl : SSet.leftFibrations p := fun _ _ i hi => hp i (by
    cases hi; exact MorphismProperty.monomorphisms.infer_property _)
  have hid : SSet.leftFibrations (𝟙 B) :=
    MorphismProperty.id_mem SSet.leftHornInclusions.{u}.rlp B
  let V : Over B := Over.mk p
  let U : Over B := Over.mk (𝟙 B)
  let X : Over B := Over.mk (φ ≫ p)
  let g : U ⟶ V := Over.homMk s hs
  let f : X ⟶ V := Over.homMk φ rfl
  let a' : Over.mk b ⟶ X := Over.homMk a (by
    change a ≫ φ ≫ p = b
    rw [h.w_assoc, hs, Category.comp_id])
  let b' : Over.mk b ⟶ U := Over.homMk b (Category.comp_id b)
  obtain ⟨Q, p', q, c, hp', hq, hcp, hcq⟩ := exists_trivialSpan_left (f := f) (g := g) a' b'
    (SSet.leftHornInclusions.rlp.comp_mem _ _ hφ hpl) hpl hφ h (Over.OverMorphism.ext h.w)
  have hfst : (MorphismProperty.monomorphisms SSet.{u}).rlp (fst (𝟙 V) g).left := by
    refine SSet.leftFibrations.rlp_monomorphisms_of_comp_eq
      (leftFibrations_fst_id g hid hpl) ?_ (trivialFibrations_snd_id g hpl) hp
    exact (Over.w (fst (𝟙 V) g)).trans ((Over.w (snd (𝟙 V) g)).symm.trans (Category.comp_id _))
  refine ⟨Q.left, p'.left, q.left ≫ (fst f g).left, c.left, hp',
    MorphismProperty.comp_mem _ _ _ hq
      (MorphismProperty.of_isPullback (isPullback_mapFirst f g) hfst),
    congrArg (·.left) hcp, ?_, (Over.w (q ≫ fst f g)).trans (Over.w p').symm⟩
  rw [← Category.assoc]
  refine (congrArg (· ≫ (fst f g).left) (congrArg (·.left) hcq)).trans ?_
  exact (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)

end InfinityCat.pathFibreProduct

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)] {T X U Y : Prestack k}

/-- Pullback along the base change of a section of a trivial fibration along a left fibration is
an equivalence of sheaves. -/
theorem isEquivalence_qcohHo_map_of_isPullback_section (a : T ⟶ X) (b : T ⟶ U) (φ : X ⟶ Y)
    (s : U ⟶ Y) (p : Y ⟶ U) (hs : s ≫ p = 𝟙 U)
    (hp : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp p.hom.left)
    (hφ : SSet.leftFibrations φ.hom.left)
    (h : IsPullback a.hom.left b.hom.left φ.hom.left s.hom.left) :
    (qcohHo.map a.op).toFunctor.IsEquivalence := by
  obtain ⟨Q, p', q, c, hp', hq, hcp, hcq, hw⟩ :=
    InfinityCat.pathFibreProduct.exists_trivialSpan_section
    hp hφ (fibreProduct.left_congr hs) h
  have hQ : SSet.leftFibrations (p' ≫ T.obj.hom) :=
    leftHornInclusions.rlp.comp_mem _ _ (fun _ _ i hi => hp' i (by
      cases hi; exact MorphismProperty.monomorphisms.infer_property _)) T.property
  let Q' : Prestack k := ⟨Over.mk (p' ≫ T.obj.hom), hQ⟩
  let u : Q' ⟶ T := ObjectProperty.homMk (Over.homMk p' rfl)
  let w : Q' ⟶ X := ObjectProperty.homMk (Over.homMk q (by
    change q ≫ X.obj.hom = p' ≫ T.obj.hom
    rw [← Over.w φ.hom, ← Over.w p.hom, reassoc_of% hw, Over.w b.hom]))
  let c' : T ⟶ Q' := ObjectProperty.homMk (Over.homMk c (by
    change c ≫ p' ≫ T.obj.hom = T.obj.hom
    rw [reassoc_of% hcp]))
  have := isEquivalence_qcohHo_map_of_rlp w hq
  have := isEquivalence_qcohHo_map_of_section u c'
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext hcp)) hp'
  have e : a = c' ≫ w := ObjectProperty.hom_ext _ (Over.OverMorphism.ext hcq.symm)
  rw [e, op_comp, qcohHo.map_comp, Cat.Hom.comp_toFunctor]
  infer_instance

end DerivedGeometry.Prestack
