/-
Diagrams moved by shears of the depth and slides across.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.CutLevels

/-!
# Moves at the cuts of a whole diagram

A shear of the depth and a slide across by functions of the place in front, which rest near the
faces, increase on every line across and keep a diagram in the cube, give a diagram with the same
value.

## Main results

* `FurtherProofs.Orbifold.exists_cutMoved`: the moved diagram.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT.FRS FieldTheoryResults.Orbifold
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {A B : Boundary C}

/-- The derivative along a line across of a function of the place in front. -/
theorem hasDerivAt_across {ξ : ℝ × ℝ → ℝ} (hξ : Differentiable ℝ ξ) (u h : ℝ) :
    HasDerivAt (fun v => ξ (v, h)) (fderiv ℝ ξ (u, h) (1, 0)) u :=
  (hξ (u, h)).hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const _ _))

/-- Along a line across a slide of positive slope, in any proportion, increases. -/
theorem strictMono_slide {ξ : ℝ × ℝ → ℝ} (hξ : Differentiable ℝ ξ)
    (hslope : ∀ p, 0 < 1 + fderiv ℝ ξ p (1, 0)) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (h : ℝ) :
    StrictMono fun v => v + l * ξ (v, h) :=
  strictMono_of_hasDerivAt_pos (f' := fun v => 1 + l * fderiv ℝ ξ (v, h) (1, 0))
    (fun v => (hasDerivAt_id' v).add ((hasDerivAt_across hξ v h).const_mul l)) fun v => by
      rcases le_or_gt 0 (fderiv ℝ ξ (v, h) (1, 0)) with h' | h'
      · nlinarith [hl.1]
      · nlinarith [hslope (v, h), hl.2]

/-- **A diagram moved by a shear of the depth and a slide across** has the same value. -/
theorem exists_cutMoved (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred)
    (D : Diagram A B) {β ξ : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hξ : ContDiff ℝ ∞ ξ)
    (hslope : ∀ p, 0 < 1 + fderiv ℝ ξ p (1, 0)) (hends : ∀ h, ξ (0, h) = 0 ∧ ξ (1, h) = 0)
    (hface : ∀ y top, β =ᶠ[𝓝 ((y, level top) : ℝ × ℝ)] 0 ∧ ξ =ᶠ[𝓝 (y, level top)] 0)
    (hdepth : ∀ x ∈ D.support, x.1 ∈ Ioo (0 : ℝ) 1 →
      ∀ l ∈ Icc (0 : ℝ) 1, x.1 + l * β x.2 ∈ Ioo (0 : ℝ) 1) :
    ∃ E : Diagram A B, E.shape = Shape.mk D.graph D.colouring
        (fun r s => cutMove β ξ 1 (D.strand r s))
        (fun r s => fderiv ℝ (cutMove β ξ 1) (D.strand r s) (D.framing r s))
        (fun c q => cutMove β ξ 1 (D.plaque c q)) ∧
      E.presentedVal hθ hA hB = D.presentedVal hθ hA hB := by
  have hβd : Differentiable ℝ β := hβ.differentiable (by simp)
  have hξd : Differentiable ℝ ξ := hξ.differentiable (by simp)
  have hpos : ∀ l ∈ Icc (0 : ℝ) 1, ∀ p, 0 < 1 + l * fderiv ℝ ξ p (1, 0) := fun l hl p => by
    rcases le_or_gt 0 (fderiv ℝ ξ p (1, 0)) with h | h
    · nlinarith [hl.1]
    · nlinarith [hslope p, hl.2]
  have hmono := fun l (hl : l ∈ Icc (0 : ℝ) 1) => strictMono_slide hξd hslope hl
  have hinj : ∀ l ∈ Icc (0 : ℝ) 1, Function.Injective (cutMove β ξ l) := by
    rintro l hl ⟨x₁, x₂, x₃⟩ ⟨y₁, y₂, y₃⟩ e
    simp only [cutMove, Prod.mk.injEq] at e
    obtain ⟨e₁, e₂, rfl⟩ := e
    obtain rfl := (hmono l hl x₃).injective e₂
    simp only [add_left_inj] at e₁
    rw [e₁]
  have hcube : ∀ l ∈ Icc (0 : ℝ) 1, ∀ x ∈ D.support, x ∈ openCube → cutMove β ξ l x ∈ openCube :=
    fun l hl x hx hxc => by
      obtain ⟨⟨hx₁, hx₂⟩, hx₃⟩ := hxc
      refine ⟨⟨hdepth x hx hx₁ l hl, ?_, ?_⟩, hx₃⟩
      · simpa [cutMove, (hends x.2.2).1] using hmono l hl x.2.2 hx₂.1
      · simpa [cutMove, (hends x.2.2).2] using hmono l hl x.2.2 hx₂.2
  have hrest : ∀ p : ℝ × ℝ × ℝ, ∀ top, p.2.2 = level top →
      ∀ᶠ y in 𝓝 p, ∀ l, cutMove β ξ l y = y := fun p top e => by
    obtain ⟨h₁, h₂⟩ := hface p.2.1 top
    rw [← e] at h₁ h₂
    filter_upwards [(continuous_snd.tendsto p).eventually h₁,
      (continuous_snd.tendsto p).eventually h₂] with y hy₁ hy₂ l
    simp [cutMove, hy₁, hy₂]
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsmooth : ContDiff ℝ ∞ (Function.uncurry (cutMove β ξ)) :=
    (contDiff_snd.fst.add (contDiff_fst.mul (hβ.comp contDiff_snd.snd))).prodMk
      ((contDiff_snd.snd.fst.add (contDiff_fst.mul (hξ.comp contDiff_snd.snd))).prodMk
        contDiff_snd.snd.snd)
  have hΦ : ContDiff ℝ ∞ (cutMove β ξ 1) := hsmooth.comp (contDiff_const.prodMk contDiff_id)
  have hdet : ∀ l ∈ Icc (0 : ℝ) 1, ∀ x, 0 < det3 (fderiv ℝ (cutMove β ξ l) x (1, 0, 0))
      (fderiv ℝ (cutMove β ξ l) x (0, 1, 0)) (fderiv ℝ (cutMove β ξ l) x (0, 0, 1)) :=
    fun l hl x => by rw [det3_fderiv_cutMove hβd hξd]; exact hpos l hl _
  set E := D.mapSpace hΦ (hinj 1 h01).injOn (hcube 1 h01)
    (fun top a _ => (hrest (a.1.1, a.1.2, level top) top rfl).mono fun y hy => hy 1)
    (fun r s hs => LinearIndependent.pair_iff.2 fun a b h => by
      rw [← map_smul, ← map_smul, ← map_add] at h
      exact LinearIndependent.pair_iff.1 (D.framing_independent r s hs) a b
        (injective_of_det3_pos _ (hdet 1 h01 _) (h.trans (map_zero _).symm)))
    (fun c q _ => hdet 1 h01 _)
    (fun c q hq => by
      rw [fderiv_cutMove hβd hξd]
      exact D.plaque_upward c q hq)
  obtain ⟨D', hD', hval⟩ := exists_levelMoved hθ hA hB D isOpen_univ
    (F := cutMove β ξ) hsmooth.contDiffOn (fun _ _ _ _ => rfl)
    (fun l hl => (hinj l hl).injOn) (fun l hl x _ => (hdet l hl x).ne')
    (T := D.figure) D.isCompact_support (subset_univ _)
    ⟨fun x hx => D.fst_mem_support_of_mem_figure hx,
      fun q hq e => D.apply_mem_support_of_mem_figure hq e⟩
    (by rw [cutMove_zero]; simp [Figure.map])
    (fun l hl x hx hxc => hcube l hl x hx (by simpa [cutMove_zero] using hxc))
    (fun top a _ e _ he => by
      rw [cutMove_zero] at he
      refine (hrest e top ?_).mono fun y hy l _ => by rw [hy l, cutMove_zero]; rfl
      rw [show e = _ from he])
  exact ⟨E, rfl, (presentedVal_eq_of_figure_eq hθ hA hB
    ((figure_mapSpace D _ _ _ _ _ _ _).trans hD'.symm)).trans hval⟩

end FurtherProofs.Orbifold

end
