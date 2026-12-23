/-
Surfaces between states, read on relabelled codes.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.BigonEntries
import Canon.Bridge.Proofs.ClarkMorrisonWalker.RelabelledEntries

/-!
# Surfaces read on relabelled codes

A surface between states of two diagrams that is, on their codes, the surface with given seams and
joins is, between copies of the states under relabellings, the surface with the seams and joins
carried along, times the signs of the relabellings at the states.

## Main results

* `ClarkMorrisonWalker.relabelledHom_surface`, `eulerChar_surface`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker.DisorientedSurface

attribute [local instance] ClarkMorrisonWalker.DisorientedSmoothing.circleFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sourceFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sinkFintype

/-- Relabelling keeps the Euler characteristic. -/
theorem eulerChar_relabel {S T S' T' : DisorientedSmoothing} (Y : DisorientedSurface S T)
    (α : Relabelling S S') (β : Relabelling T T') : (Y.relabel α β).eulerChar = Y.eulerChar := by
  simp [eulerChar, relabel, Multiset.map_map]

end Canon.ClarkMorrisonWalker.DisorientedSurface

namespace ClarkMorrisonWalker

open BarNatan CategoryTheory
open Canon.ClarkMorrisonWalker (EndPoint StateHom StateMark copyMark dottedMap pointEquiv stateHom)

variable {X Y : OrientedTangleDiagram []} {P Q : Canon.LinkDiagram}
  (M : X.linkCode.Relabelling P) (N : Y.linkCode.Relabelling Q) (a : X.State) (b : Y.State)

/-- The sign of both relabellings at two states. -/
def copySign : ℤ :=
  Canon.LinkHomology.MovieStep.relabelSign M.crossing (X.stateSet a) *
    Canon.LinkHomology.MovieStep.relabelSign N.crossing (Y.stateSet b)

theorem copySign_mul_self : copySign M N a b * copySign M N a b = 1 := by
  unfold copySign Canon.LinkHomology.MovieStep.relabelSign
  rw [← pow_add, ← pow_add]
  exact Even.neg_one_pow ⟨_, rfl⟩

theorem copySign_comm : copySign N M b a = copySign M N a b :=
  mul_comm _ _

/-- The marks of two states as those of their copies. -/
def imageMark :
    StateMark X.linkCode (X.stateSet a) ⊕ StateMark Y.linkCode (Y.stateSet b) ≃
      StateMark P (imageState M a) ⊕ StateMark Q (imageState N b) :=
  Equiv.sumCongr
    (copyMark M (B := X.stateSet a) fun _ => M.crossing.injective.mem_finset_image)
    (copyMark N (B := Y.stateSet b) fun _ => N.crossing.injective.mem_finset_image)

variable {M N a b}
  {S : DisorientedSurface (X.toCode.1.disorientedSmoothing X.toCode.2 a)
    (Y.toCode.1.disorientedSmoothing Y.toCode.2 b)}
  {μ : StateMark X.linkCode (X.stateSet a) ⊕ StateMark Y.linkCode (Y.stateSet b) →
    StateMark X.linkCode (X.stateSet a) ⊕ StateMark Y.linkCode (Y.stateSet b)}
  {hμ : Canon.ClarkMorrisonWalker.IsSeamPairing
    (S := Canon.ClarkMorrisonWalker.disorientedSmoothing X.linkCode (X.stateSet a))
    (T := Canon.ClarkMorrisonWalker.disorientedSmoothing Y.linkCode (Y.stateSet b)) μ}
  {joined : EndPoint X.linkCode Y.linkCode → EndPoint X.linkCode Y.linkCode → Prop}
  (hS : (S.toOther.relabel (X.toCode.1.codeRelabelling _ (X.toCode.1.mem_stateFinset a))
      (Y.toCode.1.codeRelabelling _ (Y.toCode.1.mem_stateFinset b))).IsHomeomorphic
    (Canon.ClarkMorrisonWalker.stateSurface hμ joined))
  {μ₁ : StateMark P (imageState M a) ⊕ StateMark Q (imageState N b) →
    StateMark P (imageState M a) ⊕ StateMark Q (imageState N b)}
  (hm₁ : Canon.ClarkMorrisonWalker.IsSeamPairing
    (S := Canon.ClarkMorrisonWalker.disorientedSmoothing P (imageState M a))
    (T := Canon.ClarkMorrisonWalker.disorientedSmoothing Q (imageState N b)) μ₁)
  (hm : ∀ z, μ₁ (imageMark M N a b z) = imageMark M N a b (μ z))
  {join : EndPoint P Q → EndPoint P Q → Prop}
  (hj : ∀ p q, join (Sum.map (pointEquiv M) (pointEquiv N) p)
    (Sum.map (pointEquiv M) (pointEquiv N) q) ↔ joined p q)

include hS hm hj

/-- **A multiple of such a surface, between the copies.** -/
theorem relabelledHom_surface {R : Type} [CommRing R] {ω : Rˣ} (k : R) :
    relabelledHom R ω M N a b (k • DisCob.ofSurface S) =
      dottedMap (((copySign M N a b : R) * k) • stateHom R ω hm₁ join) := by
  have hrec : recordHom R ω X Y a b (k • DisCob.ofSurface S) =
      dottedMap (k • stateHom R ω hμ joined) := by
    rw [Canon.ClarkMorrisonWalker.dottedMap_smul]
    refine (map_smul _ _ _).trans ?_
    exact congrArg (k • ·) ((homEquivOfRelabellings_ofSurface _ _ _).trans
      (congrArg otherClass (Quotient.sound hS)))
  have hback : X.toCode.1.stateFinset a = (imageState M a).image M.inverse.crossing :=
    ((Finset.image_image ..).trans ((Finset.image_congr fun x _ =>
      M.crossing.symm_apply_apply x).trans Finset.image_id)).symm
  have key : ∀ z : EndPoint X.linkCode Y.linkCode,
      Sum.map (pointEquiv M.inverse).symm (pointEquiv N) z =
        Sum.map (pointEquiv M) (pointEquiv N) z := by
    rintro ((⟨c, i⟩ | l) | z) <;> rfl
  have hval := Canon.ClarkMorrisonWalker.relabelEntry_comp_smul_comp (R := R) (ω := ω)
    M.inverse N (B := imageState M a) hback (C₁ := imageState N b) rfl k hm₁ hμ
    (join := join) (join' := joined)
    (fun z => by
      rcases z with n | n
      exacts [hm (Sum.inl n), hm (Sum.inr n)])
    (fun p q => by rw [key, key]; exact hj p q)
  rw [relabelledHom_apply, hrec, imageIso_inv]
  refine ((congrArg (_ ≫ ·) (Canon.ClarkMorrisonWalker.dottedMap_comp _ _).symm).trans
    (Canon.ClarkMorrisonWalker.dottedMap_comp _ _).symm).trans
      ((congrArg dottedMap hval).trans ?_)
  refine congrArg dottedMap (congrArg (· • _) ?_)
  rw [show Canon.LinkHomology.MovieStep.relabelSign M.inverse.crossing (imageState M a) =
    Canon.LinkHomology.MovieStep.relabelSign M.crossing (X.stateSet a) from
      Canon.ClarkMorrisonWalker.relabelSign_inverse M _]
  unfold copySign
  push_cast
  exact mul_right_comm _ _ _

/-- The copy has the Euler characteristic of the surface. -/
theorem eulerChar_surface :
    S.eulerChar = (Canon.ClarkMorrisonWalker.stateSurface hm₁ join).eulerChar := by
  refine ((DisorientedSurface.eulerChar_toOther _).symm.trans
    (Canon.ClarkMorrisonWalker.DisorientedSurface.eulerChar_relabel _ _ _).symm).trans
      (hS.eulerChar_eq.trans ?_)
  exact (Canon.ClarkMorrisonWalker.DisorientedSurface.eulerChar_relabel _ _ _).symm.trans
    (Canon.ClarkMorrisonWalker.isHomeomorphic_relabel_stateSurface
      (α := Canon.ClarkMorrisonWalker.stateRelabelling M
        (B := X.stateSet a) (B₁ := imageState M a)
        fun _ => M.crossing.injective.mem_finset_image)
      (β := Canon.ClarkMorrisonWalker.stateRelabelling N
        (B := Y.stateSet b) (B₁ := imageState N b)
        fun _ => N.crossing.injective.mem_finset_image)
      (φ := pointEquiv M) (ψ := pointEquiv N)
      (Canon.ClarkMorrisonWalker.liesOn_stateRelabelling M _)
      (Canon.ClarkMorrisonWalker.liesOn_stateRelabelling N _) hμ hm₁ hm hj).eulerChar_eq

end ClarkMorrisonWalker

end
