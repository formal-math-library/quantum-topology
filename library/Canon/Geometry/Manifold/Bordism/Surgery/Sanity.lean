import Canon.Geometry.Manifold.Bordism.Surgery
import Mathlib.Geometry.Manifold.Instances.Icc

namespace Diffeomorph.PseudoIsotopic.Tests

open Set
open scoped Manifold ContDiff

/-- The reflection `t ↦ 1 - t` of the unit interval. -/
def iccFlipFun (t : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨1 - t, sub_nonneg.2 t.2.2, sub_le_self 1 t.2.1⟩

theorem contMDiff_iccFlipFun : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ iccFlipFun := by
  rw [contMDiff_iff_comp_subtypeVal_Icc]
  refine ⟨?_, ?_⟩
  · unfold iccFlipFun
    fun_prop
  · exact (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ ∞ fun x : ℝ ↦ 1 - x)).comp
      contMDiff_subtypeVal_Icc

/-- The reflection `t ↦ 1 - t` of the unit interval, as a diffeomorphism. -/
def iccFlip : Diffeomorph (𝓡∂ 1) (𝓡∂ 1) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) ∞ where
  toFun := iccFlipFun
  invFun := iccFlipFun
  left_inv t := Subtype.ext (sub_sub_cancel 1 (t : ℝ))
  right_inv t := Subtype.ext (sub_sub_cancel 1 (t : ℝ))
  contMDiff_toFun := contMDiff_iccFlipFun
  contMDiff_invFun := contMDiff_iccFlipFun

theorem iccFlip_zero : iccFlip ⟨0, left_mem_Icc.2 zero_le_one⟩ = ⟨1, right_mem_Icc.2 zero_le_one⟩ :=
  Subtype.ext (sub_zero 1)

theorem iccFlip_one : iccFlip ⟨1, right_mem_Icc.2 zero_le_one⟩ = ⟨0, left_mem_Icc.2 zero_le_one⟩ :=
  Subtype.ext (sub_self 1)

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M M' M'' : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H M'] [TopologicalSpace M''] [ChartedSpace H M'']

/-- Every diffeomorphism is pseudo-isotopic to itself, by `g = h × id`. -/
theorem refl (h : Diffeomorph I I M M' ∞) : h.PseudoIsotopic h :=
  ⟨h.prodCongr (Diffeomorph.refl _ _ _), fun _ => ⟨rfl, rfl⟩⟩

/-- Composition on the left with a diffeomorphism `k` keeps pseudo-isotopy, by `(k × id) ∘ g`. -/
theorem trans_right (k : Diffeomorph I I M' M'' ∞) {h h' : Diffeomorph I I M M' ∞}
    (hh : h.PseudoIsotopic h') : (h.trans k).PseudoIsotopic (h'.trans k) := by
  obtain ⟨g, hg⟩ := hh
  refine ⟨g.trans (k.prodCongr (Diffeomorph.refl _ _ _)), fun x => ⟨?_, ?_⟩⟩
  · change (k.prodCongr (Diffeomorph.refl _ _ _)) (g (x, _)) = _
    rw [(hg x).1]
    rfl
  · change (k.prodCongr (Diffeomorph.refl _ _ _)) (g (x, _)) = _
    rw [(hg x).2]
    rfl

/-- Composition on the right with a diffeomorphism `k` keeps pseudo-isotopy, by `g ∘ (k × id)`. -/
theorem trans_left (k : Diffeomorph I I M'' M ∞) {h h' : Diffeomorph I I M M' ∞}
    (hh : h.PseudoIsotopic h') : (k.trans h).PseudoIsotopic (k.trans h') := by
  obtain ⟨g, hg⟩ := hh
  exact ⟨(k.prodCongr (Diffeomorph.refl _ _ _)).trans g, fun x => ⟨(hg (k x)).1, (hg (k x)).2⟩⟩

/-- The inverses of pseudo-isotopic diffeomorphisms are pseudo-isotopic, by `g⁻¹`. -/
theorem symm_symm {h h' : Diffeomorph I I M M' ∞} (hh : h.PseudoIsotopic h') :
    h.symm.PseudoIsotopic h'.symm := by
  obtain ⟨g, hg⟩ := hh
  refine ⟨g.symm, fun y => ⟨?_, ?_⟩⟩
  · have h1 := (hg (h.symm y)).1
    rw [h.apply_symm_apply] at h1
    exact g.toEquiv.symm_apply_eq.2 h1.symm
  · have h1 := (hg (h'.symm y)).2
    rw [h'.apply_symm_apply] at h1
    exact g.toEquiv.symm_apply_eq.2 h1.symm

/-- Pseudo-isotopy is symmetric: turn `g` upside down, `(id × r) ∘ g ∘ (id × r)` with
`r t = 1 - t`. -/
theorem symm {h h' : Diffeomorph I I M M' ∞} (hh : h.PseudoIsotopic h') :
    h'.PseudoIsotopic h := by
  obtain ⟨g, hg⟩ := hh
  refine ⟨(((Diffeomorph.refl I M ∞).prodCongr iccFlip).trans g).trans
    ((Diffeomorph.refl I M' ∞).prodCongr iccFlip), fun x => ⟨?_, ?_⟩⟩
  · change ((Diffeomorph.refl I M' ∞).prodCongr iccFlip) (g (x, iccFlip _)) = _
    rw [iccFlip_zero, (hg x).2]
    exact Prod.ext rfl iccFlip_one
  · change ((Diffeomorph.refl I M' ∞).prodCongr iccFlip) (g (x, iccFlip _)) = _
    rw [iccFlip_one, (hg x).1]
    exact Prod.ext rfl iccFlip_zero

/-- An isotopy gives a pseudo-isotopy: a smooth family `F (·, t)` of diffeomorphisms with smooth
family of inverses `G (·, t)`, from `h` at `t = 0` to `h'` at `t = 1`, gives the level-preserving
`g (x, t) = (F (x, t), t)`. -/
theorem of_isotopy (h h' : Diffeomorph I I M M' ∞) (F : M × Icc (0 : ℝ) 1 → M')
    (G : M' × Icc (0 : ℝ) 1 → M) (hF : ContMDiff (I.prod (𝓡∂ 1)) I ∞ F)
    (hG : ContMDiff (I.prod (𝓡∂ 1)) I ∞ G) (hGF : ∀ x t, G (F (x, t), t) = x)
    (hFG : ∀ y t, F (G (y, t), t) = y)
    (h0 : ∀ x, F (x, ⟨0, left_mem_Icc.2 zero_le_one⟩) = h x)
    (h1 : ∀ x, F (x, ⟨1, right_mem_Icc.2 zero_le_one⟩) = h' x) : h.PseudoIsotopic h' :=
  ⟨{ toFun := fun p => (F p, p.2)
     invFun := fun p => (G p, p.2)
     left_inv := fun p => Prod.ext (hGF p.1 p.2) rfl
     right_inv := fun p => Prod.ext (hFG p.1 p.2) rfl
     contMDiff_toFun := hF.prodMk contMDiff_snd
     contMDiff_invFun := hG.prodMk contMDiff_snd },
    fun x => ⟨Prod.ext (h0 x) rfl, Prod.ext (h1 x) rfl⟩⟩

/-- Pseudo-isotopic diffeomorphisms carry each point into the same connected component: the
path `t ↦ g (x, t)` joins `(h x, 0)` to `(h' x, 1)`. -/
theorem connectedComponent_eq {h h' : Diffeomorph I I M M' ∞} (hh : h.PseudoIsotopic h')
    (x : M) : connectedComponent (h x) = connectedComponent (h' x) := by
  obtain ⟨g, hg⟩ := hh
  have hc : Continuous fun t : Icc (0 : ℝ) 1 => (g (x, t)).1 :=
    continuous_fst.comp (g.continuous.comp (Continuous.prodMk_right _))
  have h0 : h x ∈ range fun t : Icc (0 : ℝ) 1 => (g (x, t)).1 :=
    ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, congrArg Prod.fst (hg x).1⟩
  have h1 : h' x ∈ range fun t : Icc (0 : ℝ) 1 => (g (x, t)).1 :=
    ⟨⟨1, right_mem_Icc.2 zero_le_one⟩, congrArg Prod.fst (hg x).2⟩
  exact _root_.connectedComponent_eq ((isPreconnected_range hc).subset_connectedComponent h0 h1)

end General

/-- The translation `x ↦ x + a` of the real line, as a diffeomorphism. -/
def realTranslation (a : ℝ) : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ where
  toEquiv := Equiv.addRight a
  contMDiff_toFun := contMDiff_iff_contDiff.2 (by change ContDiff ℝ ∞ fun x : ℝ ↦ x + a; fun_prop)
  contMDiff_invFun :=
    contMDiff_iff_contDiff.2 (by change ContDiff ℝ ∞ fun x : ℝ ↦ x + -a; fun_prop)

/-- Example: any two translations of the real line are pseudo-isotopic, through the isotopy
`(x, t) ↦ x + (a + t * (b - a))`. In particular the translation by `1` is pseudo-isotopic to the
identity. -/
theorem realTranslation_pseudoIsotopic (a b : ℝ) :
    (realTranslation a).PseudoIsotopic (realTranslation b) := by
  refine of_isotopy _ _ (fun p => p.1 + (a + (p.2 : ℝ) * (b - a)))
    (fun p => p.1 - (a + (p.2 : ℝ) * (b - a))) ?_ ?_ (fun x t => by simp) (fun y t => by simp)
    (fun x => ?_) (fun x => ?_)
  · exact contMDiff_fst.add ((contMDiff_iff_contDiff.2
      (by fun_prop : ContDiff ℝ ∞ fun s : ℝ ↦ a + s * (b - a))).comp
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd))
  · exact contMDiff_fst.sub ((contMDiff_iff_contDiff.2
      (by fun_prop : ContDiff ℝ ∞ fun s : ℝ ↦ a + s * (b - a))).comp
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd))
  · change x + (a + 0 * (b - a)) = x + a
    ring
  · change x + (a + 1 * (b - a)) = x + b
    ring

/-- Non-example: on the disjoint union of two real lines, the identity and the exchange of the
two lines are not pseudo-isotopic. A pseudo-isotopy would carry the connected set `{x} × [0, 1]`
to a connected set meeting both `ℝ ⊕ ∅` and `∅ ⊕ ℝ`. -/
theorem not_refl_pseudoIsotopic_sumComm :
    ¬ (Diffeomorph.refl 𝓘(ℝ, ℝ) (ℝ ⊕ ℝ) ∞).PseudoIsotopic (Diffeomorph.sumComm 𝓘(ℝ, ℝ) ℝ ∞ ℝ) := by
  rintro ⟨g, hg⟩
  have hc : Continuous fun t : Icc (0 : ℝ) 1 => (g (Sum.inl 0, t)).1.isLeft :=
    (continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩ :
      Continuous (Sum.isLeft : ℝ ⊕ ℝ → Bool)).comp
      (continuous_fst.comp (g.continuous.comp (Continuous.prodMk_right _)))
  have h01 := PreconnectedSpace.constant inferInstance hc
    (x := ⟨0, left_mem_Icc.2 zero_le_one⟩) (y := ⟨1, right_mem_Icc.2 zero_le_one⟩)
  rw [(hg (Sum.inl 0)).1, (hg (Sum.inl 0)).2] at h01
  exact Bool.noConfusion h01

end Diffeomorph.PseudoIsotopic.Tests
