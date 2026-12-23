/-
The figure of the graph of the pants.
-/
import Canon.CGP.Pants
import Canon.Lemmas.CGP.Pants.SigmaRibbons

/-!
# The figure of the graph of the pants from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_{k+l}`

The chart in space carries the kept ribbons and the coupon of the drawing onto those of
`CGP.pantsFigure`, with their directions, framings and colours, and over a model of the pants
the decorated cobordism with weight `0` is the pants.

## Main results

* `CGP.Pants.Model.image_figure_keptGraph`: the figure of the graph in space.
* `CGP.Pants.Model.isPants_keptCobordism`, `CGP.Pants.Model.isPants_sigmaCobordism`: the cobordism
  with weight `0` is the pants.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory
  MonoidalCategory Set Filter

noncomputable section

namespace CGP.Pants

variable {r : ℕ} [NeZero r] {k l j : ℤ}

namespace Model

variable (B : Model) {h : j = k + l} (K : Keeping r k l j h)

/-- The image in space of the figure of the graph is the figure of the pants. -/
theorem image_figure_keptGraph (hK : ∀ c, Arrow.mk (K.coupon c) = pantsCoupon k l j h) :
    (B.keptGraph K).figure.image B.ι = pantsFigure k l j h := by
  have hne : sigmaNhd.Nonempty :=
    ⟨_, Or.inl (Or.inl (Or.inl (strand_zero_mem_leftNhd (s := 1 / 2) (by norm_num))))⟩
  have hfig : (B.keptGraph K).figure = ManifoldFigure.ofChart B.sigmaEmb
      ({z ∈ K.diagram.figure.1 | z.1 ∈ openCube}, K.diagram.figure.2) :=
    iSup_pos (f := fun h' => ManifoldFigure.ofChart ((B.keptGraph K).chart h')
      ({z ∈ K.diagram.figure.1 | z.1 ∈ openCube}, K.diagram.figure.2)) hne
  have himg : ∀ (ρ : Fin 6) (s : ℝ), s ∈ sigmaInterval ρ → ∀ a b c β : ℝ,
      fderiv ℝ sigmaChart (sigmaStrand ρ s) (sigmaFraming ρ) =
        β • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) →
      ((B.ι (B.sigmaEmb (sigmaStrand ρ s)),
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι (B.sigmaEmb (sigmaStrand ρ s))
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.sigmaEmb (sigmaStrand ρ s)
            ((a * outward (sigmaGraph.dir ρ)) • deriv (sigmaStrand ρ) s)),
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι (B.sigmaEmb (sigmaStrand ρ s))
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.sigmaEmb (sigmaStrand ρ s)
            (b • sigmaFraming ρ + (c * outward (sigmaGraph.dir ρ)) • deriv (sigmaStrand ρ) s)),
        sigmaColour r k l j ρ) :
          (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r) =
      (sigmaTarget ρ (sigmaParam ρ s), a • deriv (sigmaTarget ρ) (sigmaParam ρ s),
        (b * β) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + c • deriv (sigmaTarget ρ) (sigmaParam ρ s),
        sigmaColour r k l j ρ) := by
    intro ρ s hs a b c β hf
    obtain ⟨hx, hv, hd, -⟩ := sigmaChart_ribbon ρ hs
    rw [B.mfderiv_ι_sigmaEmb hx, B.mfderiv_ι_sigmaEmb hx, B.ι_sigmaEmb hx, hv, mul_smul,
      mul_smul, map_smul, map_add, map_smul (fderiv ℝ sigmaChart (sigmaStrand ρ s)) b,
      map_smul (fderiv ℝ sigmaChart (sigmaStrand ρ s)) c, hd, hf, smul_smul]
  have hout : ∀ ρ : Fin 6, outward (sigmaGraph.dir ρ) * outward (sigmaGraph.dir ρ) = 1 := fun ρ =>
    by cases sigmaGraph.dir ρ <;> simp [outward]
  -- the kept ribbons
  have hset : ∀ z, z ∈ ((B.keptGraph K).figure.image B.ι).1 ↔
      ∃ i, z ∈ planarRibbon (sigmaInterval (K.kept.ι i)) (sigmaTarget (K.kept.ι i))
        (sigmaColour r k l j (K.kept.ι i)) := by
    intro z
    rw [hfig]
    constructor
    · rintro ⟨_, ⟨_, ⟨⟨i, s, hs, a, ha, b, hb, c, rfl⟩, hz⟩, rfl⟩, rfl⟩
      have hs' := (sigmaStrand_mem_openCube_iff (ρ := K.kept.ι i) hs).1 hz
      obtain ⟨-, -, -, β, hβ, hf⟩ := sigmaChart_ribbon (K.kept.ι i) hs'
      have hc : c * outward (sigmaGraph.dir (K.kept.ι i)) * outward (sigmaGraph.dir (K.kept.ι i)) =
          c := by
        rw [mul_assoc]
        exact (congrArg (c * ·) (hout (K.kept.ι i))).trans (mul_one c)
      have e := himg _ s hs' a b (c * outward (sigmaGraph.dir (K.kept.ι i))) β hf
      rw [hc] at e
      exact ⟨i, sigmaParam (K.kept.ι i) s, (sigmaParam_spec _ s).1.2 hs', a, ha, b * β,
        mul_pos hb hβ, c * outward (sigmaGraph.dir (K.kept.ι i)), e⟩
    · rintro ⟨i, s', hs', a, ha, b, hb, c, rfl⟩
      obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin 6, ρ = K.kept.ι i := ⟨_, rfl⟩
      rw [← hρ] at hs' ⊢
      have hs := (sigmaParam_spec ρ s').1.2 hs'
      obtain ⟨-, -, -, β, hβ, hf⟩ := sigmaChart_ribbon ρ hs
      have e := himg ρ (sigmaParam ρ s') hs a (b / β) c β hf
      rw [div_mul_cancel₀ b hβ.ne', (sigmaParam_spec ρ s').2] at e
      subst hρ
      refine ⟨_, ⟨(sigmaStrand (K.kept.ι i) (sigmaParam (K.kept.ι i) s'),
        (a * outward (sigmaGraph.dir (K.kept.ι i))) •
          deriv (sigmaStrand (K.kept.ι i)) (sigmaParam (K.kept.ι i) s'),
        (b / β) • sigmaFraming (K.kept.ι i) + (c * outward (sigmaGraph.dir (K.kept.ι i))) •
          deriv (sigmaStrand (K.kept.ι i)) (sigmaParam (K.kept.ι i) s'),
        sigmaColour r k l j (K.kept.ι i)),
        ⟨⟨i, sigmaParam (K.kept.ι i) s', sigmaInterval_subset _ hs, a, ha, b / β, div_pos hb hβ,
          c * outward (sigmaGraph.dir (K.kept.ι i)), rfl⟩,
          (sigmaStrand_mem_openCube_iff (sigmaInterval_subset _ hs)).2 hs⟩, rfl⟩, e⟩
  refine Prod.ext (Set.ext fun z => (hset z).trans ⟨?_, ?_⟩) ?_
  · rintro ⟨i, hz⟩
    have hi := (K.exists_ι_eq_iff (K.kept.ι i)).1 ⟨i, rfl⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin 6, ρ = K.kept.ι i := ⟨_, rfl⟩
    rw [← hρ] at hz hi
    clear hρ
    fin_cases ρ
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hz))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hz)))
    · exact Or.inl (Or.inl (Or.inr ⟨hi, hz⟩))
    · exact Or.inl (Or.inr ⟨hi, hz⟩)
    · exact Or.inr ⟨hi, hz⟩
  · have key : ∀ {ρ : Fin 6}, sigmaExponent k l j ρ ≠ 0 →
        z ∈ planarRibbon (sigmaInterval ρ) (sigmaTarget ρ) (sigmaColour r k l j ρ) →
        ∃ i, z ∈ planarRibbon (sigmaInterval (K.kept.ι i)) (sigmaTarget (K.kept.ι i))
          (sigmaColour r k l j (K.kept.ι i)) := by
      intro ρ hρ hz
      obtain ⟨i, rfl⟩ := K.exists_ι_eq hρ
      exact ⟨i, hz⟩
    rintro (((((hz | hz) | hz) | ⟨hk, hz⟩) | ⟨hl, hz⟩) | ⟨hj, hz⟩)
    exacts [key (ρ := 0) one_ne_zero hz, key (ρ := 1) one_ne_zero hz, key (ρ := 2) one_ne_zero hz,
      key (ρ := 3) hk hz, key (ρ := 4) hl hz, key (ρ := 5) hj hz]
  · rw [hfig]
    have hcoupon : K.diagram.figure.2 =
        {(unitSquare.domRestrict sigmaPlaque, pantsCoupon k l j h)} := by
      ext w
      rw [mem_singleton_iff]
      constructor
      · rintro ⟨c, rfl⟩
        exact Prod.ext rfl (hK c)
      · rintro rfl
        exact ⟨(0 : Fin 1), Prod.ext rfl (hK 0)⟩
    simp only [ManifoldFigure.image, ManifoldFigure.ofChart, hcoupon, image_singleton, pantsFigure]
    refine congrArg _ (Prod.ext (funext fun q => ?_) rfl)
    · change B.ι (B.sigmaEmb (sigmaPlaque q.1)) = _
      have hT : sigmaPlaque q.1 ∈ sigmaTree := Or.inr ⟨q.1, q.2, rfl⟩
      have hN := treeNhd_spec.2.2.2.1 _ hT
        (by have := q.2.2.1; show 0 < 1 / 3 + q.1.2 / 3; linarith)
        (by have := q.2.2.2; show 1 / 3 + q.1.2 / 3 < 1; linarith)
      obtain ⟨hm, he⟩ := mem_sigmaNhd_of_mem_treeNhd hN
      rw [B.ι_sigmaEmb hm, he, sigmaSpace_tree hT]
      simp only [sigmaPlaque, Set.domRestrict_apply, Prod.mk.injEq]
      exact ⟨by ring, trivial, by ring⟩

/-- **Over a model of the pants the cobordism with weight `0` is the pants.** -/
theorem isPants_keptCobordism (hK : ∀ c, Arrow.mk (K.coupon c) = pantsCoupon k l j h) :
    (B.keptCobordism K 0).IsPants k l j h := by
  refine ⟨B.ι, B.isSpaceModel, ⟨1 / 32, by norm_num, fun u hu x => ?_⟩,
    B.image_figure_keptGraph K hK, B.evalPath_keptClass, rfl⟩
  obtain ⟨h1, h2, h3⟩ := B.ι_collar u hu x
  refine ⟨h1, h2, h3.trans ?_⟩
  simp [spherePoint]

/-- For non-zero exponents the pants has all six ribbons. -/
theorem isPants_sigmaCobordism {hk : k ≠ 0} {hl : l ≠ 0} {hj : j ≠ 0} :
    (B.sigmaCobordism r k l j h hk hl hj 0).IsPants k l j h :=
  B.isPants_keptCobordism _ fun _ => by
    show Arrow.mk (WeightModuleB.sigmaTensorIso k l j h).hom = _
    simp [pantsCoupon, hk, hl, hj]

end Model

end CGP.Pants
