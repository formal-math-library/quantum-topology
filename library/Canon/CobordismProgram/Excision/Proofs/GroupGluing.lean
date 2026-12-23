import Canon.CobordismLow.Structured.Proofs.Assembly.TwoMembers
import Canon.CobordismProgram.Excision.Proofs.GroupLocal
import Canon.Lemmas.CobordismProgram.Excision.HomotopyPullbackGap

/-!
# Gluing up to group-local maps from homotopy pullbacks of coherent transformations

The union of two subdiagrams is the pushout over their intersection, which coherent
transformations turn into a pullback along fibrations.  So the union maps group-locally to a
bigger subdiagram as soon as coherent transformations out of the four members into grouplike
targets form homotopy pullback squares.

## Main results

* `CobordismProgram.Excision.isGroupLocal_union_of_isHomotopyPullback`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace CobordismProgram.Excision

variable {N : ℕ} {F : Local.Diagram N}

/-- **Gluing from homotopy pullbacks.** The union of two members maps group-locally to a bigger
one when coherent transformations into grouplike targets turn the square of inclusions into a
homotopy pullback square, read on isomorphic diagrams. -/
theorem isGroupLocal_union_of_isHomotopyPullback {p q r s : Local.Sub F} (hq : q ≤ s) (hr : r ≤ s)
    (hpq : p ≤ q) (hpr : p ≤ r) (hp : Local.Sub.inter q r ≤ p) {P Q R S : Local.Diagram N}
    (eP : P ≅ p.toDiagram) (eQ : Q ≅ q.toDiagram) (eR : R ≅ r.toDiagram) (eS : S ≅ s.toDiagram)
    {mQ : Q ⟶ S} {mR : R ⟶ S} {mPQ : P ⟶ Q} {mPR : P ⟶ R}
    (cQ : mQ ≫ eS.hom = eQ.hom ≫ Local.Sub.homOfLE hq)
    (cR : mR ≫ eS.hom = eR.hom ≫ Local.Sub.homOfLE hr)
    (cPQ : mPQ ≫ eQ.hom = eP.hom ≫ Local.Sub.homOfLE hpq)
    (cPR : mPR ≫ eR.hom = eP.hom ≫ Local.Sub.homOfLE hpr)
    (h : ∀ C, IsGrouplikeTarget C → IsHomotopyPullback
      (coherentNat.precomp mQ (Functor.uncurry.obj C))
      (coherentNat.precomp mR (Functor.uncurry.obj C))
      (coherentNat.precomp mPQ (Functor.uncurry.obj C))
      (coherentNat.precomp mPR (Functor.uncurry.obj C)))
    (hle : Local.Sub.union q r ≤ s) : IsGroupLocal (Local.Sub.homOfLE hle) := by
  obtain rfl : p = Local.Sub.inter q r := le_antisymm (fun _ _ z hz => ⟨hpq z hz, hpr z hz⟩) hp
  intro C hC
  have hkan := hC.target.kan
  have := HigherCat.Bridge.fibration_precomp (Local.Sub.homOfLE hpq) hkan
  have := HigherCat.Bridge.kanComplex_coherentNat q.toDiagram hkan
  have := HigherCat.Bridge.kanComplex_coherentNat r.toDiagram hkan
  have := HigherCat.Bridge.kanComplex_coherentNat (Local.Sub.inter q r).toDiagram hkan
  let Z := Functor.uncurry.obj C
  have sq := Local.Sub.isPushout_union q r
  have w : coherentNat.precomp (Local.Sub.homOfLE hq) Z ≫
      coherentNat.precomp (Local.Sub.homOfLE hpq) Z =
      coherentNat.precomp (Local.Sub.homOfLE hr) Z ≫
        coherentNat.precomp (Local.Sub.homOfLE hpr) Z := by
    rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp]
    rfl
  have hm := Canon.mapSpace.isPullback_precomp sq (Local.model C)
  have hi : ∀ {A B : Local.Diagram N} (α : A ⟶ B),
      Canon.mapSpace.precomp α (Local.model C) ≫ (HigherCat.Bridge.coherentNatIso A Z).inv =
        (HigherCat.Bridge.coherentNatIso B Z).inv ≫ coherentNat.precomp α Z := fun α => by
    rw [HigherCat.Bridge.precomp_eq α Z, Iso.inv_hom_id_assoc]
  have hu : IsPullback
      (coherentNat.precomp (Local.Sub.homOfLE (Local.Sub.le_union_left q r)) Z)
      (coherentNat.precomp (Local.Sub.homOfLE (Local.Sub.le_union_right q r)) Z)
      (coherentNat.precomp (Local.Sub.homOfLE hpq) Z)
      (coherentNat.precomp (Local.Sub.homOfLE hpr) Z) :=
    hm.of_iso (HigherCat.Bridge.coherentNatIso _ Z).symm
      (HigherCat.Bridge.coherentNatIso _ Z).symm (HigherCat.Bridge.coherentNatIso _ Z).symm
      (HigherCat.Bridge.coherentNatIso _ Z).symm (hi _) (hi _) (hi _) (hi _)
  refine IsWeakEquivalence.of_comp_right (g := hu.isoPullback.hom) (isWeakEquivalence_of_isIso _) ?_
  have e : coherentNat.precomp (Local.Sub.homOfLE hle) Z ≫ hu.isoPullback.hom =
      pullback.lift _ _ w := by
    apply pullback.hom_ext
    · rw [Category.assoc, IsPullback.isoPullback_hom_fst, pullback.lift_fst,
        ← coherentNat.precomp_comp]
      rfl
    · rw [Category.assoc, IsPullback.isoPullback_hom_snd, pullback.lift_snd,
        ← coherentNat.precomp_comp]
      rfl
  rw [e]
  have hwe : ∀ {A B : Local.Diagram N} (i : A ≅ B),
      IsWeakEquivalence (coherentNat.precomp i.hom Z) := fun i =>
    HigherCat.Bridge.isWeakEquivalence_precomp (fun d => isWeakEquivalence_of_isIso _) hkan
  refine (isHomotopyPullback_iff_pullbackLift w).1
    ((isHomotopyPullback_iff_of_isWeakEquivalence (hwe eS) (hwe eQ) (hwe eR) (hwe eP) ?_ ?_ ?_ ?_ w
      (h C hC).w).2 (h C hC)) <;>
    simp only [Z, ← coherentNat.precomp_comp, cQ, cR, cPQ, cPR]

end CobordismProgram.Excision
