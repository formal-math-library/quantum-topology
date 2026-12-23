import Canon.DerivedGeometry.QuotientStack
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre.Model
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres

/-!
# Quotient stacks are invariant under equivalence

A map of prestacks that is equivalent to the projection to a quotient stack is one.

## Main results

* `SSet.leftFibrations.exists_lift_of_areNaturallyEquivalentOver`: lifting along a left fibration
  up to equivalence over the base.
* `DerivedGeometry.exists_isEquivalence_basePointFibre`: the fibres at the base point.
* `DerivedGeometry.IsQuotientStack.of_isEquivalence`: the invariance.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat InfinityCat.CatTransfer

noncomputable section

/-- A map to the target of a left fibration that is equivalent over the base to one that lifts has
an equivalent lift. -/
theorem SSet.leftFibrations.exists_lift_of_areNaturallyEquivalentOver {B : SSet.{u}}
    [Quasicategory B] {T F W : Over B} {p : F ⟶ W} (hp : leftFibrations p.left)
    (hW : leftFibrations W.hom) {a : T ⟶ F} {c : T ⟶ W}
    (h : AreNaturallyEquivalentOver W.hom (a ≫ p).left c.left) :
    ∃ a' : T ⟶ F, a' ≫ p = c ∧ AreNaturallyEquivalentOver F.hom a.left a'.left := by
  obtain ⟨K, K₀, K₁, hK, -⟩ := h.exists_invertibleTransformation
  have := leftAnodyne_ι₀ T.left p.left hp
  have sq : CommSq a.left ι₀ p.left K := ⟨by rw [K₀, Over.comp_left]⟩
  have hF : leftFibrations F.hom := by
    rw [← Over.w p]
    exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hp hW
  have hl : sq.lift ≫ F.hom = fst _ _ ≫ T.hom := by
    rw [← Over.w p, sq.fac_right_assoc, hK, Over.w (a ≫ p)]
  refine ⟨Over.homMk (ι₁ ≫ sq.lift) (by rw [Category.assoc, hl, ι₁_fst_assoc]), ?_,
    areNaturallyEquivalentOver_of_overHomotopy hF sq.lift sq.fac_left rfl hl⟩
  exact Over.OverMorphism.ext ((Category.assoc _ _ _).trans
    ((congrArg (ι₁ ≫ ·) sq.fac_right).trans K₁))

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The fibre at the base point fibres over the source. -/
theorem leftFibrations_basePointFibre_fst {Z BG : Over (animatedAlgebras k)}
    (hBG : leftFibrations BG.hom) (f : Z ⟶ BG) (b : BG.left _⦋0⦌) :
    leftFibrations (basePointFibre.fst f b).left := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory BG.left := quasicategory_of_leftFibrations hBG
  exact MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp)
    (isPullback_fibreProduct f.left (altSlice.forget (SSet.const b : Δ[0] ⟶ BG.left))).flip
    (altSlice.leftFibrations_forget _)

/-- The fibres at the base point of a map and of its composite with an equivalence. -/
theorem exists_isPullback_basePointFibre {Z W BG : Over (animatedAlgebras k)}
    (g : Z ⟶ W) (f : W ⟶ BG) (b : BG.left _⦋0⦌) :
    ∃ t : basePointFibre (g ≫ f) b ⟶ basePointFibre f b,
      IsPullback t.left (basePointFibre.fst (g ≫ f) b).left (basePointFibre.fst f b).left
        g.left := by
  let σ := altSlice.forget (SSet.const b : Δ[0] ⟶ BG.left)
  have sqW := isPullback_fibreProduct f.left σ
  have sqZ := isPullback_fibreProduct (g ≫ f).left σ
  let t := sqW.lift (((fibreProduct (g ≫ f).left σ).ι ≫ fst _ _) ≫ g.left)
    ((fibreProduct (g ≫ f).left σ).ι ≫ snd _ _) ((Category.assoc _ _ _).trans sqZ.w)
  have ht : t ≫ (fibreProduct f.left σ).ι ≫ fst _ _ =
    ((fibreProduct (g ≫ f).left σ).ι ≫ fst _ _) ≫ g.left := sqW.lift_fst _ _ _
  have sq : IsPullback t ((fibreProduct (g ≫ f).left σ).ι ≫ fst _ _)
      ((fibreProduct f.left σ).ι ≫ fst _ _) g.left := by
    refine IsPullback.of_right (h₁₂ := (fibreProduct f.left σ).ι ≫ snd _ _) (h₂₂ := f.left)
      (v₁₃ := σ) ?_ ht sqW.flip
    rw [sqW.lift_snd]
    exact sqZ.flip
  refine ⟨Over.homMk t ?_, sq⟩
  change t ≫ (fibreProduct f.left σ).ι ≫ fst _ _ ≫ W.hom = (fibreProduct (g ≫ f).left σ).ι ≫
    fst _ _ ≫ Z.hom
  rw [← Over.w g, ← Category.assoc (fibreProduct f.left σ).ι, ← Category.assoc t, ht]
  simp only [Category.assoc]

/-- **Fibres at the base point along equivalences.** A map equivalent to the projection of the fibre
of `f` at a point is the projection of the fibre of the composite of `f` with the equivalence. -/
theorem exists_isEquivalence_basePointFibre {X P Z W BG : Over (animatedAlgebras k)}
    (hBG : leftFibrations BG.hom) (hW : leftFibrations W.hom) {q : X ⟶ Z} {q' : P ⟶ W} {f : W ⟶ BG}
    {b : BG.left _⦋0⦌} {e₁ : P ⟶ basePointFibre f b} (he₁ : InfinityCat.IsEquivalence e₁.left)
    (h₁ : e₁ ≫ basePointFibre.fst f b = q') (e : X ⟶ P) (g : Z ⟶ W)
    (he : InfinityCat.IsEquivalence e.left) (hg : InfinityCat.IsEquivalence g.left)
    (hs : AreNaturallyEquivalentOver W.hom (e ≫ q').left (q ≫ g).left) :
    ∃ e' : X ⟶ basePointFibre (g ≫ f) b, InfinityCat.IsEquivalence e'.left ∧
      e' ≫ basePointFibre.fst (g ≫ f) b = q := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory W.left := quasicategory_of_leftFibrations hW
  have hp := leftFibrations_basePointFibre_fst hBG f b
  obtain ⟨t, sq⟩ := exists_isPullback_basePointFibre g f b
  have hte : InfinityCat.IsEquivalence t.left := by
    obtain ⟨-, -, G, -, hG⟩ := id hg
    exact ((leftFibrations.isCoCartesianFibration hp).exists_isEquivalence_lift_of_isPullback sq hg
      hG.symm).1
  obtain ⟨a, ha, hae⟩ := hp.exists_lift_of_areNaturallyEquivalentOver hW (a := e ≫ e₁)
    (c := q ≫ g) (by rwa [Category.assoc, h₁])
  have hw : a.left ≫ (basePointFibre.fst f b).left = q.left ≫ g.left :=
    congrArg (fun m => Over.Hom.left m) ha
  refine ⟨Over.homMk (sq.lift a.left q.left hw) ?_, ?_, Over.OverMorphism.ext (sq.lift_snd _ _ _)⟩
  · rw [← Over.w (basePointFibre.fst (g ≫ f) b), ← Category.assoc]
    exact (congrArg (· ≫ Z.hom) (sq.lift_snd _ _ _)).trans (Over.w q)
  · refine IsEquivalence.of_comp_right hte ?_
    exact (congrArg IsEquivalence (sq.lift_fst _ _ hw)).mpr
      ((he.comp he₁).of_areNaturallyEquivalent hae.areNaturallyEquivalent)

/-- Quotient stacks are invariant under equivalence. -/
theorem IsQuotientStack.of_isEquivalence {X P Z W : Prestack k} {q : X ⟶ Z} {q' : P ⟶ W}
    (h : IsQuotientStack k H q') (e : X ⟶ P) (g : Z ⟶ W)
    (he : InfinityCat.IsEquivalence e.hom.left) (hg : InfinityCat.IsEquivalence g.hom.left)
    (hZ : IsDerivedStack Z.obj)
    (hs : AreNaturallyEquivalentOver W.obj.hom (e.hom ≫ q'.hom).left (q.hom ≫ g.hom).left) :
    IsQuotientStack k H q := by
  obtain ⟨-, BG, η, f, e₁, hη, he₁, h₁⟩ := h
  obtain ⟨e', he', h'⟩ :=
    exists_isEquivalence_basePointFibre BG.property W.property he₁ h₁ e.hom g.hom he hg hs
  exact ⟨hZ, BG, η, g.hom ≫ f, e', hη, he', h'⟩

end DerivedGeometry
