/-
The points of a row before and after a seam put inside it.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.RowNecks
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Tracks
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Join

/-!
# A seam put inside a row

A row of `k` handles moved before a seam and put back with `q` handles after it keeps, up to a
homotopy, each handle and each neck at its place, and the points of the handles after the seam are
moved exactly.

## Main results

* `BordismPresentation.StandardPiece.exists_rowCylinders`.
-/

open scoped unitInterval
open Set Function Topology BordismB BordismB.TwoBordism
open CategoryTheory Bicategory
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.StandardPiece

open Generation Model

variable {J : BuildInput}

private theorem slide_trans {M N P : ClosedOrientedManifold 1} {h : BordismB M N}
    {R : BordismB N P} {A A' : BordismB M N} {B B' : BordismB M P} (r₁ : CollarDiffeo h A)
    (a : CollarDiffeo A A') (r₂ : CollarDiffeo (glue h R) B) (b : CollarDiffeo B B')
    (z : A.carrier) :
    (r₂.trans b) (glueL h R ((r₁.trans a).symm (a z))) = b (r₂ (glueL h R (r₁.symm z))) := by
  refine (CollarDiffeo.trans_apply r₂ b _).trans ?_
  exact congrArg (fun y => b (r₂ (glueL h R (r₁.symm y)))) (CollarDiffeo.symm_apply_apply a z)

/-- A homotopy from the image of one map to another map, moved by commuting maps. -/
private theorem exists_homotopy_step {A A' B B' X : Type*} [TopologicalSpace B]
    [TopologicalSpace B'] [TopologicalSpace X] (a : A → A') {b : B → B'} (hb : Continuous b)
    {Φ : A → B} {Φ' : A' → B'} (hΦ : ∀ z, Φ' (a z) = b (Φ z)) {u : X → A} {v : X → B}
    (h : ∃ G : X × I → B, Continuous G ∧ ∀ x, G (x, 0) = Φ (u x) ∧ G (x, 1) = v x)
    {u' : X → A'} {v' : X → B'} (hu : ∀ x, a (u x) = u' x) (hv : ∀ x, b (v x) = v' x) :
    ∃ G : X × I → B', Continuous G ∧ ∀ x, G (x, 0) = Φ' (u' x) ∧ G (x, 1) = v' x :=
  let ⟨G, hG, hG'⟩ := h
  ⟨b ∘ G, hb.comp hG, fun x =>
    ⟨(congrArg b (hG' x).1).trans ((hΦ _).symm.trans (congrArg Φ' (hu x))),
      (congrArg b (hG' x).2).trans (hv x)⟩⟩

/-- A homotopy restricted. -/
private theorem exists_homotopy_comp {B X Y : Type*} [TopologicalSpace B] [TopologicalSpace X]
    [TopologicalSpace Y] {f f' : X → B}
    (h : ∃ G : X × I → B, Continuous G ∧ ∀ x, G (x, 0) = f x ∧ G (x, 1) = f' x)
    {g : Y → X} (hg : Continuous g) :
    ∃ G : Y × I → B, Continuous G ∧ ∀ y, G (y, 0) = f (g y) ∧ G (y, 1) = f' (g y) :=
  let ⟨G, hG, hG'⟩ := h
  ⟨fun p => G (g p.1, p.2), hG.comp (hg.prodMap continuous_id), fun y => hG' (g y)⟩

/-- Where a neck lies. -/
private theorem glueR_inCollar {M : ClosedOrientedManifold 1} (V : BordismB M circle)
    (R : BordismB circle circle) (w : circle.carrier) :
    glueR V R (R.inCollar (halfLineMk 0, w)) = glueL V R (V.outCollar (halfLineMk 0, w)) :=
  (((isGluing_glueL_glueR V R).eq_iff _ _).2 ⟨w, rfl, rfl⟩).symm

/-- **The cylinders of a seam inside a row.** -/
theorem exists_rowCylinders : ∀ (S : BinarySentence RibbonGen₁.{0} .unit RibbonGen₁.A) (k q : ℕ),
    let V := valueBordism (fun _ => J.data.obj) (dataHom J.data) S
    let h := valueBordism (fun _ => J.data.obj) (dataHom J.data) (shift S k)
    ∃ (r₁ : CollarDiffeo h (glue V (handlesValue J k)))
      (r₂ : CollarDiffeo (glue h (handlesValue J q)) (glue V (handlesValue J (q + k)))),
      IsCylinderOf (prefixIso J.data S k) r₁ ∧ IsCylinderOf (shiftIso J.data S k q) r₂ ∧
      (∀ x, r₂ (glueR _ _ x) = glueR _ _ (suffixPiece J k q x)) ∧
      (∃ G : V.carrier × I → (glue V (handlesValue J (q + k))).carrier, Continuous G ∧ ∀ y,
        G (y, 0) = r₂ (glueL _ _ (r₁.symm (glueL V (handlesValue J k) y))) ∧
        G (y, 1) = glueL _ _ y) ∧
      (∀ i : Fin k, ∃ G : (handleBordism J).carrier × I → (glue V (handlesValue J (q + k))).carrier,
        Continuous G ∧ ∀ w,
          G (w, 0) = r₂ (glueL _ _ (r₁.symm (glueR V _ (handlesPiece J k i w)))) ∧
          G (w, 1) = glueR _ _ (handlesPiece J (q + k) ⟨i, by omega⟩ w)) ∧
      ∀ j : Fin (k + 1), ∃ G : circle.carrier × I → (glue V (handlesValue J (q + k))).carrier,
        Continuous G ∧ ∀ w,
          G (w, 0) = r₂ (glueL _ _ (r₁.symm (glueR V _ (rowNeck J k j w)))) ∧
          G (w, 1) = glueR _ _ (rowNeck J (q + k) ⟨j, by omega⟩ w)
  | S, 0, q => by
    intro V h
    obtain ⟨G, hG, h₀, h₁⟩ := exists_homotopy_rightUnit V one_pos
    let F : V.carrier × I → (glue V (handlesValue J q)).carrier := fun p =>
      glueL V (handlesValue J q) (G (p.1, σ p.2))
    have hF : Continuous F := (isGluing_glueL_glueR V (handlesValue J q)).continuous_left.comp
      (hG.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)))
    have hF₀ : ∀ y, F (y, 0) = glueL V _ (rightUnitDiffeo V 1 one_pos (glueL V _ y)) :=
      fun y => congrArg (glueL V _)
        ((congrArg (fun t => G (y, t)) unitInterval.symm_zero).trans (h₁ y))
    have hF₁ : ∀ y, F (y, 1) = glueL V _ y :=
      fun y => congrArg (glueL V _)
        ((congrArg (fun t => G (y, t)) unitInterval.symm_one).trans (h₀ y))
    refine ⟨(rightUnitDiffeo V 1 one_pos).symm, CollarDiffeo.refl _,
      (isCylinderOf_rightUnitor (valueBordism (fun _ => J.data.obj) (dataHom J.data) S :
        (BordismBicat 1).monoidal.tensorUnit.unit ⟶ J.data.obj)).symm, isCylinderOf_refl _,
      fun _ => rfl, ⟨F, hF, fun y => ⟨hF₀ y, hF₁ y⟩⟩, fun i => i.elim0, fun j => ?_⟩
    obtain rfl : j = 0 := Fin.eq_zero j
    refine ⟨fun p => F (V.outCollar (halfLineMk 0, p.1), p.2), hF.comp
      ((V.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
        (continuous_const.prodMk continuous_fst)).prodMk continuous_snd), fun w => ⟨?_, ?_⟩⟩
    · refine (hF₀ _).trans ?_
      exact congrArg (fun z => glueL V _ (rightUnitDiffeo V 1 one_pos z))
        (glueR_inCollar V (handlesValue J 0) w).symm
    · refine (hF₁ _).trans ?_
      exact (glueR_inCollar V (handlesValue J q) w).symm.trans
        (congrArg (glueR V _) (rowNeck_zero q w).symm)
  | S, k + 1, q => by
    intro V h
    obtain ⟨r₁, r₂, h₁, h₂, hs, hS, hh, hn⟩ :=
      exists_rowCylinders ((RibbonGen₁.m.comp RibbonGen₁.Δ).comp S) k q
    let a := assocDiffeo V (handleBordism J) (handlesValue J k)
    let b := assocDiffeo V (handleBordism J) (handlesValue J (q + k))
    have hb : Continuous fun z => b z := b.toDiffeomorph.continuous
    let Φ := fun z => r₂ (glueL _ (handlesValue J q) (r₁.symm.toDiffeomorph z))
    let Φ' := fun z =>
      (r₂.trans b) (glueL _ (handlesValue J q) ((r₁.trans a).symm.toDiffeomorph z))
    have hΦ : ∀ z, Φ' (a z) = b (Φ z) := slide_trans r₁ a r₂ b
    have hL := (isGluing_glueL_glueR V (handleBordism J)).continuous_left
    have hR := (isGluing_glueL_glueR V (handleBordism J)).continuous_right
    have hV := exists_homotopy_step (Φ := Φ) (Φ' := Φ') (fun z => a z) hb hΦ
      (exists_homotopy_comp hS hL)
      (assocDiffeo_left V (handleBordism J) (handlesValue J k))
      (assocDiffeo_left V (handleBordism J) (handlesValue J (q + k)))
    refine ⟨r₁.trans a, r₂.trans b, h₁.trans (isCylinderOf_associator _ _ _),
      h₂.trans (isCylinderOf_associator _ _ _), fun x => (CollarDiffeo.trans_apply r₂ b _).trans
        ((congrArg (fun z => b z) (hs x)).trans (assocDiffeo_right _ _ _ _)), hV,
      fun i => ?_, fun j => ?_⟩
    · induction i using Fin.cases with
      | zero =>
        exact exists_homotopy_step (Φ := Φ) (Φ' := Φ') (fun z => a z) hb hΦ
          (exists_homotopy_comp hS hR)
          (assocDiffeo_middle V (handleBordism J) (handlesValue J k))
          (assocDiffeo_middle V (handleBordism J) (handlesValue J (q + k)))
      | succ i =>
        exact exists_homotopy_step (Φ := Φ) (Φ' := Φ') (fun z => a z) hb hΦ (hh i)
          (fun w => assocDiffeo_right V (handleBordism J) (handlesValue J k) _)
          fun w => assocDiffeo_right V (handleBordism J) (handlesValue J (q + k)) _
    · induction j using Fin.cases with
      | zero =>
        obtain ⟨G, hG, hG'⟩ := exists_homotopy_comp hV
          (g := fun w => V.outCollar (halfLineMk 0, w))
          (V.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
            (continuous_const.prodMk continuous_id))
        refine ⟨G, hG, fun w => ⟨(hG' w).1.trans ?_, (hG' w).2.trans ?_⟩⟩
        · exact congrArg
            (fun z => (r₂.trans b) (glueL _ (handlesValue J q) ((r₁.trans a).symm.toDiffeomorph z)))
            (glueR_inCollar V (handlesValue J (k + 1)) w).symm
        · exact (glueR_inCollar V (handlesValue J (q + (k + 1))) w).symm.trans
            (congrArg (glueR V _) (rowNeck_zero (q + (k + 1)) w).symm)
      | succ j =>
        exact exists_homotopy_step (Φ := Φ) (Φ' := Φ') (fun z => a z) hb hΦ (hn j)
          (fun w => assocDiffeo_right V (handleBordism J) (handlesValue J k) _)
          fun w => assocDiffeo_right V (handleBordism J) (handlesValue J (q + k)) _

end BordismPresentation.StandardPiece
