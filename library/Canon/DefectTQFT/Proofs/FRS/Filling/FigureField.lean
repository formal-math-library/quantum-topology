/-
The framings of a carried network near a point of its figure.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.Carried
import Canon.DefectTQFT.Proofs.FRS.Filling.Figure
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The framings of a carried figure

Near each of its points the figure of a carried network is one curve, and its classes of framings
are those of a smooth vector field.

## Main results

* `DefectTQFT.FRS.exists_framingField`.
-/

open CategoryTheory MonoidalCategory Set Filter Function DGGPR Manifold Bundle
open RibbonGraphB (level outward openCube)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {M : DecoratedCobordism DecoratedSurface.empty D.surface}
  {e : M.toBordismB.carrier → X.carrier × ℝ} {N : Network X}

/-- A smooth curve of space is inverted smoothly near a point of non-zero velocity. -/
private theorem exists_leftInverse {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) {s₀ : ℝ}
    (h0 : deriv γ s₀ ≠ 0) :
    ∃ (I : Set ℝ) (O : Set (ℝ × ℝ × ℝ)) (σ : ℝ × ℝ × ℝ → ℝ), IsOpen I ∧ s₀ ∈ I ∧ IsOpen O ∧
      γ s₀ ∈ O ∧ ContDiffOn ℝ ∞ σ O ∧ ∀ t ∈ I, σ (γ t) = t := by
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) h0
  set f : ℝ → ℝ := fun t => ℓ (γ t)
  have hf : ContDiff ℝ ∞ f := ℓ.contDiff.comp hγ
  have hd : ∀ t, deriv f t = ℓ (deriv γ t) := fun t =>
    (ℓ.hasFDerivAt.comp_hasDerivAt t ((hγ.differentiable (by simp)) t).hasDerivAt).deriv
  have hf' : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) s₀ := by
    refine ((hf.differentiable (by simp)) s₀).hasDerivAt.hasFDerivAt.congr_fderiv ?_
    rw [hd, hℓ]
    ext
    simp
  set Ξ := hf.contDiffAt.toOpenPartialHomeomorph f hf' (by simp)
  have hsrc : s₀ ∈ Ξ.source := hf.contDiffAt.mem_toOpenPartialHomeomorph_source hf' (by simp)
  have hco : ⇑Ξ = f := hf.contDiffAt.toOpenPartialHomeomorph_coe hf' (by simp)
  set I : Set ℝ := Ξ.source ∩ deriv f ⁻¹' Ioi 0
  have hI : IsOpen I :=
    Ξ.open_source.inter (isOpen_Ioi.preimage (hf.continuous_deriv (by simp)))
  have hs₀ : s₀ ∈ I := ⟨hsrc, by rw [mem_preimage, hd, hℓ]; exact mem_Ioi.2 one_pos⟩
  have himg : IsOpen (Ξ '' I) := Ξ.isOpen_image_of_subset_source hI inter_subset_left
  refine ⟨I, ℓ ⁻¹' (Ξ '' I), fun x => Ξ.symm (ℓ x), hI, hs₀, himg.preimage ℓ.continuous,
    ⟨s₀, hs₀, congrFun hco s₀⟩, fun x hx => ?_, fun t ht => ?_⟩
  · obtain ⟨t, ht, htx⟩ := hx
    have htgt : ℓ x ∈ Ξ.target := htx ▸ Ξ.map_source ht.1
    have hsymm : Ξ.symm (ℓ x) = t := by rw [← htx]; exact Ξ.left_inv ht.1
    refine ((Ξ.contDiffAt_symm htgt
      (f₀' := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv f t) ht.2.ne')) ?_ ?_).comp x
        ℓ.contDiff.contDiffAt).contDiffWithinAt
    · rw [hsymm, hco]
      refine ((hf.differentiable (by simp)) t).hasDerivAt.hasFDerivAt.congr_fderiv ?_
      ext
      simp
    · rw [hco]
      exact hf.contDiffAt
  · show Ξ.symm (f t) = t
    rw [← hco]
    exact Ξ.left_inv ht.1

/-- **Near a point of the figure the classes of framings are those of a smooth field.** -/
theorem exists_framingField (he : D.IsConnectingManifold M.toBordismB e)
    (hf : HasFigureOf M e N) {p₀ : X.carrier × ℝ} {v₀ n₀ : EuclideanSpace ℝ (Fin 2) × ℝ} {c₀ : C}
    (h₀ : (⟨p₀, v₀, n₀, c₀⟩ : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ∈ N.strandFigure D.height) :
    ∃ (Ω : Set (X.carrier × ℝ)) (Φ : X.carrier × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ),
      IsOpen Ω ∧ p₀ ∈ Ω ∧ ContMDiffOn ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).tangent ∞
        (fun q => (⟨q, Φ q⟩ : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ))) Ω ∧
      ∀ (p : X.carrier × ℝ) (v n : EuclideanSpace ℝ (Fin 2) × ℝ) (c : C),
        (⟨p, v, n, c⟩ : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
          TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ∈ N.strandFigure D.height →
        p ∈ Ω → ∃ β γ : ℝ, 0 < β ∧ n = β • Φ p + γ • v := by
  set G := M.graph.diagram with hG
  obtain ⟨hne, ρ₀, s₀, hs₀, hc₀, _, _, _, _, _, heq₀⟩ := (mem_strandFigure_iff he hf).1 h₀
  have hp₀ : p₀ = readMap M e hne (G.strand ρ₀ s₀) := congrArg Sigma.fst heq₀
  have hnhd : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, G.strand ρ s ∈ openCube → G.strand ρ s ∈ M.graph.nhd :=
    fun ρ s hs hc => M.graph.support_subset_nhd
      ⟨Or.inl (mem_iUnion.2 ⟨ρ, mem_image_of_mem _ hs⟩), hc⟩
  set E := readMap M e hne
  have hx₀ := hnhd ρ₀ s₀ hs₀ hc₀
  have hint := isInteriorPoint_chart hne hx₀
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ E
      (G.strand ρ₀ s₀) :=
    (chart_isLocalDiffeomorphAt hne hx₀).comp _ _
      (IsFitted.isLocalDiffeomorphAt_of_interior he hint)
  obtain ⟨I, O, σ, hI, hs₀I, hO, hx₀O, hσ, hσγ⟩ := exists_leftInverse (G.strand_contDiff ρ₀)
    ((G.framing_independent ρ₀ s₀ hs₀).ne_zero (0 : Fin 2))
  -- parameters away from the curve through the point
  set good : Fin G.graph.ribbons → Set ℝ := fun ρ => {s | ρ = ρ₀ ∧ (s ∈ I ∨
    G.graph.annular ρ₀ = true ∧ (s + 1 ∈ I ∨ s - 1 ∈ I))}
  have hgood : ∀ ρ, IsOpen (good ρ) := fun ρ => by
    by_cases h : ρ = ρ₀
    · have : good ρ = I ∪ {s | G.graph.annular ρ₀ = true} ∩
          ((fun s => s + 1) ⁻¹' I ∪ (fun s => s - 1) ⁻¹' I) := by
        ext s
        simp [good, h]
      rw [this]
      exact hI.union (isOpen_const.inter
        ((hI.preimage (by fun_prop)).union (hI.preimage (by fun_prop))))
    · have : good ρ = ∅ := eq_empty_of_forall_notMem fun s hs => h hs.1
      rw [this]
      exact isOpen_empty
  set K : Set (ℝ × ℝ × ℝ) := ⋃ ρ, G.strand ρ '' (Icc 0 1 \ good ρ)
  have hK : IsCompact K := isCompact_iUnion fun ρ =>
    (isCompact_Icc.diff (hgood ρ)).image (G.strand_contDiff ρ).continuous
  have hx₀K : G.strand ρ₀ s₀ ∉ K := fun h => by
    obtain ⟨ρ, s, ⟨hs, hbad⟩, heq⟩ := mem_iUnion.1 h
    obtain ⟨rfl, h | ⟨ha, h⟩⟩ := G.strand_injective ρ ρ₀ s s₀ hs hs₀ heq
    · exact hbad ⟨rfl, Or.inl (h ▸ hs₀I)⟩
    · refine hbad ⟨rfl, Or.inr ⟨ha, ?_⟩⟩
      rcases abs_choice (s - s₀) with h' | h' <;> rw [h'] at h
      · exact Or.inr (show s - 1 ∈ I by rwa [show s - 1 = s₀ by linarith])
      · exact Or.inl (show s + 1 ∈ I by rwa [show s + 1 = s₀ by linarith])
  set U : Set (ℝ × ℝ × ℝ) := M.graph.nhd ∩ (O \ K)
  have hU : IsOpen U := M.graph.isOpen_nhd.inter (hO.sdiff hK.isClosed)
  set Ω : Set (X.carrier × ℝ) := hloc.localInverse.source ∩ hloc.localInverse ⁻¹' U
  have hΩ : IsOpen Ω :=
    hloc.localInverse.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
      hloc.localInverse.open_source hU
  let dE : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ) := fun x =>
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) E x
  refine ⟨Ω, fun q => dE (hloc.localInverse q) (G.framing ρ₀ (σ (hloc.localInverse q))), hΩ,
    ⟨hp₀ ▸ hloc.localInverse_mem_source, ?_⟩, ?_, ?_⟩
  · show hloc.localInverse p₀ ∈ U
    rw [hp₀, show hloc.localInverse (E (G.strand ρ₀ s₀)) = G.strand ρ₀ s₀ from
      hloc.localInverse_eventuallyEq_left.self_of_nhds]
    exact ⟨hx₀, hx₀O, hx₀K⟩
  · have hv : ContDiffOn ℝ ∞ (fun x => G.framing ρ₀ (σ x)) U :=
      (G.framing_contDiff ρ₀).comp_contDiffOn (hσ.mono fun x hx => hx.2.1)
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞
        (fun x => (⟨x, G.framing ρ₀ (σ x)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))) U :=
      Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.2 ⟨contMDiffOn_id, hv.contMDiffOn⟩
    have hE : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ E M.graph.nhd := fun x hx =>
      (contMDiffAt_readMap he hne hx).contMDiffWithinAt
    have h2 := hE.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
      M.graph.isOpen_nhd.uniqueMDiffOn
    have h3 := (h2.comp h1 fun x hx => hx.1).comp
      (hloc.localInverse.contMDiffOn_toFun.mono inter_subset_left) fun q hq => hq.2
    refine h3.congr fun q hq => ?_
    refine TotalSpace.ext ?_ (heq_of_eq ?_)
    · exact (hloc.localInverse_right_inv hq.1).symm
    · show dE (hloc.localInverse q) _ = mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) E
        M.graph.nhd (hloc.localInverse q) _
      rw [mfderivWithin_of_isOpen M.graph.isOpen_nhd hq.2.1]
      rfl
  rintro p v n c hz ⟨hp, hpU⟩
  obtain ⟨_, ρ, s, hs, hc, a, ha, b, hb, c', heq⟩ := (mem_strandFigure_iff he hf).1 hz
  have hpx : p = E (G.strand ρ s) := congrArg Sigma.fst heq
  subst hpx
  have hψ : hloc.localInverse (E (G.strand ρ s)) = G.strand ρ s :=
    M.graph.injOn_chart hne hpU.1 (hnhd ρ s hs hc)
      (he.injective (hloc.localInverse_right_inv hp))
  replace hpU : G.strand ρ s ∈ U := hψ ▸ (hpU : hloc.localInverse (E (G.strand ρ s)) ∈ U)
  obtain ⟨rfl, hgd⟩ : s ∈ good ρ := by_contra fun h =>
    hpU.2.2 (mem_iUnion.2 ⟨ρ, mem_image_of_mem _ ⟨hs, h⟩⟩)
  obtain ⟨t, ht, hts, htf⟩ : ∃ t ∈ I, G.strand ρ t = G.strand ρ s ∧
      G.framing ρ t = G.framing ρ s := by
    rcases hgd with h | ⟨han, h | h⟩
    · exact ⟨s, h, rfl, rfl⟩
    · exact ⟨s + 1, h, (G.annular_periodic ρ han).1 s, (G.annular_periodic ρ han).2 s⟩
    · exact ⟨s - 1, h, (G.annular_periodic ρ han).1.sub_eq s,
        (G.annular_periodic ρ han).2.sub_eq s⟩
  have hσs : σ (G.strand ρ s) = t := hts ▸ hσγ t ht
  obtain ⟨hv, hn, -⟩ : v = dE (G.strand ρ s) ((a * outward (G.graph.dir ρ)) •
        deriv (G.strand ρ) s) ∧
      n = dE (G.strand ρ s) (b • G.framing ρ s + c' • deriv (G.strand ρ) s) ∧ True := by
    have h := eq_of_heq (Sigma.mk.inj_iff.1 heq).2
    exact ⟨congrArg Prod.fst h, congrArg (fun z => z.2.1) h, trivial⟩
  refine ⟨b, c' * outward (G.graph.dir ρ) / a, hb, ?_⟩
  show n = b • dE (hloc.localInverse (E (G.strand ρ s)))
    (G.framing ρ (σ (hloc.localInverse (E (G.strand ρ s))))) + _
  rw [hψ, hσs, htf, hn, hv, map_add, map_smul, map_smul, map_smul, smul_smul]
  congr 2
  have : outward (G.graph.dir ρ) * outward (G.graph.dir ρ) = 1 := by
    cases G.graph.dir ρ <;> norm_num [outward]
  field_simp
  linear_combination -c' * this

end DefectTQFT.FRS

end
