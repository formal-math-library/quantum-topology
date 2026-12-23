/-
The seam between the handles of a standard component.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.ChainCurves
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Belts
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Paragraphs

/-!
# The neck of a standard component

In a standard component with `b + a` handles the neck between the first `a` and the others is the
incoming end of the handle `a`, and the end of the component when there is none.  It meets a
handle only at the end of that handle on the neck.  Moving handles before the neck one by one by
associators carries the incoming end of a row to the neck exactly.

## Main definitions

* `BordismPresentation.StandardPiece.suffixPiece`: the last handles of a row.
* `BordismPresentation.StandardPiece.componentNeck`: the neck.

## Main results

* `componentNeck_eq`: the neck as the end of a handle.
* `componentHandle_mem_componentNeck`: the handles meet the neck only at their ends there.
* `disjoint_componentNeck`: inner curves of handles miss the neck.
* `exists_shiftCylinder`: moving the handles is exact on the points after the neck.
-/

open scoped Manifold ContDiff
open Set Function Topology BordismB BordismB.TwoBordism
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.StandardPiece

open Generation Model

variable (J : BuildInput)

/-- The value of the last `q` handles inside a row of `q + k`. -/
def suffixPiece : ∀ k q : ℕ, (handlesValue J q).carrier → (handlesValue J (q + k)).carrier
  | 0, _ => id
  | k + 1, q => glueR (handleBordism J) (handlesValue J (q + k)) ∘ suffixPiece k q

/-- The neck of the component with `b + a` handles between the first `a` and the other `b`. -/
def componentNeck (a b : ℕ) : Set (valueBordism (fun _ => J.data.obj) (dataHom J.data)
    (closedComponentSentence.{0} (b + a))).carrier :=
  range fun w : Circle => glueR J.unit _ (glueL (handlesValue J (b + a)) (BordismB.reverse J.unit)
    (suffixPiece J a b ((handlesValue J b).inCollar (halfLineMk 0, w))))

variable {J}

/-- The last handles keep their numbering, shifted. -/
theorem suffixPiece_handlesPiece : ∀ (k q i : ℕ) (hi : i < q) (hki : i + k < q + k)
    (w : (handleBordism J).carrier),
    suffixPiece J k q (handlesPiece J q ⟨i, hi⟩ w) = handlesPiece J (q + k) ⟨i + k, hki⟩ w
  | 0, _, _, _, _, _ => rfl
  | k + 1, q, i, hi, hki, w => congrArg (glueR (handleBordism J) (handlesValue J (q + k)))
      (suffixPiece_handlesPiece k q i hi (Nat.lt_of_succ_lt_succ hki) w)

/-- The start of the last handles is the start of the row only when they are all of it. -/
theorem suffixPiece_succ_ne_inEnd (k q : ℕ) (y z : circle.carrier) :
    suffixPiece J (k + 1) q ((handlesValue J q).inCollar (halfLineMk 0, y)) ≠
      (handlesValue J (q + (k + 1))).inCollar (halfLineMk 0, z) := by
  intro e
  obtain ⟨u, hu, -⟩ :=
    ((isGluing_glueL_glueR (handleBordism J) (handlesValue J (q + k))).eq_iff _ _).1 e.symm
  exact Set.disjoint_left.1 (handleBordism J).disjoint_range ⟨_, rfl⟩ ⟨_, hu.symm⟩

/-- A handle meets the start of the last `q` handles only at its ends next to it. -/
theorem handlesPiece_eq_suffixPiece : ∀ (k q i : ℕ) (hi : i < q + k)
    (w : (handleBordism J).carrier) (y : circle.carrier),
    handlesPiece J (q + k) ⟨i, hi⟩ w =
      suffixPiece J k q ((handlesValue J q).inCollar (halfLineMk 0, y)) →
    (i = k ∧ ∃ z, w = (handleBordism J).inCollar (halfLineMk 0, z)) ∨
      (i + 1 = k ∧ ∃ z, w = (handleBordism J).outCollar (halfLineMk 0, z))
  | 0, 0, _, hi, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | 0, q + 1, 0, _, w, y, e =>
    .inl ⟨rfl, y, (isGluing_glueL_glueR (handleBordism J) (handlesValue J q)).injective_left e⟩
  | 0, q + 1, i + 1, hi, w, y, e => by
    have e' : glueL (handleBordism J) (handlesValue J q)
        ((handleBordism J).inCollar (halfLineMk 0, y)) =
          glueR (handleBordism J) (handlesValue J q)
            (handlesPiece J q ⟨i, Nat.lt_of_succ_lt_succ hi⟩ w) := e.symm
    obtain ⟨u, hu, -⟩ :=
      ((isGluing_glueL_glueR (handleBordism J) (handlesValue J q)).eq_iff _ _).1 e'
    exact absurd ⟨_, rfl⟩ (Set.disjoint_right.1 (handleBordism J).disjoint_range ⟨_, hu.symm⟩)
  | k + 1, q, 0, hi, w, y, e => by
    obtain ⟨u, hu, hu'⟩ :=
      ((isGluing_glueL_glueR (handleBordism J) (handlesValue J (q + k))).eq_iff _ _).1 e
    rcases k with _ | k
    · exact .inr ⟨rfl, u, hu⟩
    · exact absurd hu' (suffixPiece_succ_ne_inEnd k q y u)
  | k + 1, q, i + 1, hi, w, y, e => by
    rcases handlesPiece_eq_suffixPiece k q i (Nat.lt_of_succ_lt_succ hi) w y
      ((isGluing_glueL_glueR (handleBordism J) (handlesValue J (q + k))).injective_right e) with
      ⟨h, hz⟩ | ⟨h, hz⟩
    · exact .inl ⟨congrArg (· + 1) h, hz⟩
    · exact .inr ⟨congrArg (· + 1) h, hz⟩

/-- **The handles meet the neck only at their ends next to it.** -/
theorem componentHandle_mem_componentNeck {a b : ℕ} {i : Fin (b + a)}
    {w : (handleBordism J).carrier} (h : componentHandle J (b + a) i w ∈ componentNeck J a b) :
    ((i : ℕ) = a ∧ ∃ z, w = (handleBordism J).inCollar (halfLineMk 0, z)) ∨
      ((i : ℕ) + 1 = a ∧ ∃ z, w = (handleBordism J).outCollar (halfLineMk 0, z)) := by
  obtain ⟨y, hy⟩ := h
  exact handlesPiece_eq_suffixPiece a b i i.2 w y
    ((isGluing_glueL_glueR _ _).injective_left
      ((isGluing_glueL_glueR _ _).injective_right hy.symm))

/-- A curve inside a handle misses the neck. -/
theorem disjoint_componentNeck {a b : ℕ} {i : Fin (b + a)} {S : Set (handleBordism J).carrier}
    (hS : ∀ w ∈ S, (𝓡∂ 2).IsInteriorPoint w) :
    Disjoint (componentHandle J (b + a) i '' S) (componentNeck J a b) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨w, hw, rfl⟩ h
  obtain ⟨hin, hout⟩ := (isInteriorPoint_iff_notMem _ _).1 (hS w hw)
  rcases componentHandle_mem_componentNeck h with ⟨-, z, rfl⟩ | ⟨-, z, rfl⟩
  · exact hin z rfl
  · exact hout z rfl

/-- With handles after it the neck is the incoming end of the next one. -/
theorem componentNeck_eq (a b : ℕ) :
    componentNeck J a (b + 1) = componentHandle J (b + 1 + a) ⟨a, by omega⟩ ''
      range fun w : Circle => (handleBordism J).inCollar (halfLineMk 0, w) := by
  rw [← range_comp]
  refine congrArg range (funext fun w => ?_)
  have h := suffixPiece_handlesPiece (J := J) a (b + 1) 0 (Nat.succ_pos b) (by omega)
    ((handleBordism J).inCollar (halfLineMk 0, w))
  simp only [Nat.zero_add] at h
  exact congrArg (fun v => glueR J.unit _ (glueL _ _ v)) h

open CategoryTheory Bicategory in
/-- **Moving handles before the neck is exact on the points after it.** -/
theorem exists_shiftCylinder : ∀ (S : BinarySentence RibbonGen₁.{0} .unit RibbonGen₁.A)
    (k q : ℕ),
    ∃ p : CollarDiffeo
        (glue (valueBordism (fun _ => J.data.obj) (dataHom J.data) (shift S k)) (handlesValue J q))
        (glue (valueBordism (fun _ => J.data.obj) (dataHom J.data) S) (handlesValue J (q + k))),
      IsCylinderOf (shiftIso J.data S k q) p ∧
      ∀ x, p (glueR _ _ x) = glueR _ _ (suffixPiece J k q x)
  | _, 0, _ => ⟨CollarDiffeo.refl _, isCylinderOf_refl _, fun _ => rfl⟩
  | S, k + 1, q => by
    obtain ⟨p, hp, hx⟩ :=
      exists_shiftCylinder ((RibbonGen₁.m.comp RibbonGen₁.Δ).comp S) k q
    refine ⟨p.trans (assocDiffeo _ (handleBordism J) (handlesValue J (q + k))),
      hp.trans (isCylinderOf_associator _ _ _), fun x => ?_⟩
    refine (CollarDiffeo.trans_apply p _ _).trans ?_
    exact (congrArg _ (hx x)).trans (assocDiffeo_right _ _ _ _)

end BordismPresentation.StandardPiece
