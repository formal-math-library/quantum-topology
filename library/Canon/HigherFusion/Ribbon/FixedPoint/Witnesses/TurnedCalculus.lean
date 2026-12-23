/-
Turned graphical calculi.
-/
import Canon.HigherCat.HomotopyRightKan.Witnesses.Criterion
import Canon.HigherFusion.Ribbon.Calculus
import Canon.Lemmas.FurtherTheory.RibbonTurns.Action
import Canon.Lemmas.HigherFusion.Condensation.SourceInvariance

/-!
# Turned graphical calculi

The action of paths of rotations on framed pictures fixes the operators of cells and is by
automorphisms, so it carries homotopy right Kan extensions from the cells to such extensions: it
turns each graphical calculus of a category into a calculus of the same category.  The rotations
therefore act on the calculi of every category, whether it has a fixed point or not.

## Main results

* `FurtherTheory.RibbonTurns.exists_turnedCalculus`: the turned calculus.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion

noncomputable section

namespace FurtherTheory.RibbonTurns

variable {A D : Type} [SmallCategory A] [SmallCategory D] {f : A ⥤ D} {Φ Ψ : D ⥤ D}

/-- A coherent comparison is carried along an automorphism of the shape that fixes the cells. -/
theorem exists_comparison_of_fixes (h : f ⋙ Φ = f) {G : Dᵒᵖ ⥤ SSet.{0}} {F : Aᵒᵖ ⥤ SSet.{0}}
    (c : (coherentNat (f.op ⋙ G) F) _⦋0⦌)
    (hc : ∀ J, IsWeakEquivalence (coherentNat.component c J)) :
    ∃ c' : (coherentNat (f.op ⋙ Φ.op ⋙ G) F) _⦋0⦌,
      ∀ J, IsWeakEquivalence (coherentNat.component c' J) := by
  have key : ∀ f' : A ⥤ D, f' = f → ∃ c' : (coherentNat (f'.op ⋙ G) F) _⦋0⦌,
      ∀ J, IsWeakEquivalence (coherentNat.component c' J) := by
    rintro f' rfl
    exact ⟨c, hc⟩
  exact key (f ⋙ Φ) h

/-- Restriction along an automorphism of the shape that fixes the cells keeps homotopy right Kan
extensions from the cells. -/
theorem isHomotopyRightKanExtension_of_fixes (hinv : Ψ ⋙ Φ = 𝟭 D) (hinv' : Φ ⋙ Ψ = 𝟭 D)
    (h : f ⋙ Φ = f) {G : Dᵒᵖ ⥤ SSet.{0}} (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hK : IsHomotopyRightKanExtension f (𝟙 (f.op ⋙ G))) :
    IsHomotopyRightKanExtension f (𝟙 (f.op ⋙ Φ.op ⋙ G)) := by
  refine (isHomotopyRightKanExtension_id_iff (f := f) (G := Φ.op ⋙ G)
    fun d => hG _).2 fun K => ?_
  let P := yoneda.obj (Φ.obj K) ⋙ SimplicialObject.const Type
  have hP : IsWeakEquivalence (coherentNat.reindex f.op P G) :=
    (isHomotopyRightKanExtension_id_iff hG).1 hK _
  have hΦ : IsIso (coherentNat.reindex Φ.op P G) :=
    isIso_reindex_of_inverse Φ.op Ψ.op (congrArg Functor.op hinv) (congrArg Functor.op hinv') P G
  have hab : IsWeakEquivalence (coherentNat.reindex Φ.op P G ≫
      coherentNat.reindex f.op (Φ.op ⋙ P) (Φ.op ⋙ G)) := by
    have key : ∀ f' : A ⥤ D, f' = f → IsWeakEquivalence (coherentNat.reindex f'.op P G) := by
      rintro f' rfl
      exact hP
    exact key (f ⋙ Φ) h
  have hb : IsWeakEquivalence (coherentNat.reindex f.op (Φ.op ⋙ P) (Φ.op ⋙ G)) :=
    (isWeakEquivalence_of_isIso (coherentNat.reindex Φ.op P G)).of_comp_left hab
  have : Φ.IsEquivalence := (CategoryTheory.Equivalence.mk Φ Ψ (eqToIso hinv'.symm)
    (eqToIso hinv)).isEquivalence_functor
  let α : yoneda.obj K ≅ Φ.op ⋙ yoneda.obj (Φ.obj K) :=
    NatIso.ofComponents (fun J => ((Functor.FullyFaithful.ofFullyFaithful Φ).homEquiv).toIso)
      fun u => by
        ext g
        exact Φ.map_comp u.unop g
  set β := Functor.whiskerRight α.hom (SimplicialObject.const Type)
  have h1 : IsWeakEquivalence (coherentNat.precomp β (Φ.op ⋙ G)) :=
    HigherFusion.coherentNat.isWeakEquivalence_precomp _
      (fun d => isWeakEquivalence_of_isIso _) fun d => hG _
  have h2 : IsWeakEquivalence (coherentNat.precomp (Functor.whiskerLeft f.op β)
      (f.op ⋙ Φ.op ⋙ G)) :=
    HigherFusion.coherentNat.isWeakEquivalence_precomp _
      (fun d => isWeakEquivalence_of_isIso _) fun d => hG _
  refine h1.of_comp_left ?_
  rw [coherentNat.precomp_reindex]
  exact hb.comp h2

/-- A turned calculus: turning carries each graphical calculus of a triple simplicial space to a
graphical calculus of the same space. -/
theorem exists_turnedCalculus {Y : NUpleSimplicialSpace.{0} 3} (Γ : FramedPictureKanExtension Y)
    (q : framePaths) :
    ∃ Γ' : FramedPictureKanExtension Y, Γ'.G = (turnFramed q).op ⋙ Γ.G := by
  obtain ⟨c, hc⟩ := exists_comparison_of_fixes (toFramed_comp_turnFramed q) Γ.comparison
    Γ.isWeakEquivalence_comparison
  have hinv : turnFramed q⁻¹ ⋙ turnFramed q = 𝟭 FramedPictureCell := by
    rw [← turnFramed_mul, mul_inv_cancel, turnFramed_one]
  have hinv' : turnFramed q ⋙ turnFramed q⁻¹ = 𝟭 FramedPictureCell := by
    rw [← turnFramed_mul, inv_mul_cancel, turnFramed_one]
  exact ⟨⟨(turnFramed q).op ⋙ Γ.G, fun _ => Γ.kanComplex _, c, hc,
    isHomotopyRightKanExtension_of_fixes hinv hinv' (toFramed_comp_turnFramed q) Γ.kanComplex
      Γ.isRightKanExtension⟩, rfl⟩

end FurtherTheory.RibbonTurns

end
