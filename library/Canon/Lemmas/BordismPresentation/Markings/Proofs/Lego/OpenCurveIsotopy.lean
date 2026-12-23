/-
Homotopic curves in an open subset of a closed surface: isotopies with compact support.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.MinimalPosition
import Canon.Bridge.Proofs.Surface.CutSystem.Curves
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Skein.RogerYang.Independence.AmbientIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.OpensDifferential
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap

/-!
# Homotopic curves in an open subset of a closed surface

Freely homotopic smooth simple closed curves of an open subset `W` of a closed oriented surface,
not null-homotopic in `W`, are smoothly isotopic in `W`.  The moving curve stays in a compact
subset of `W`, so an isotopy of the closed surface which is the identity outside a compact subset
of `W` carries one onto the other.

## Main result

* `BordismPresentation.Markings.exists_family_supported_of_isHomotopicTo`: the isotopy.
-/

noncomputable section

open Set Function Topology Surface FurtherProofs
open scoped Manifold ContDiff unitInterval

namespace BordismPresentation.Markings

open Canon (SimpleClosedCurve)

variable {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] [CompactSpace F] [IsManifold (𝓡 2) ∞ F] in
/-- The inclusion of an open subset has injective differentials. -/
private theorem injective_mfderiv_val (W : TopologicalSpace.Opens F) (x : W) :
    Injective (mfderiv (𝓡 2) (𝓡 2) (Subtype.val : W → F) x) := by
  rw [Canon.mfderiv_subtypeVal_opens]
  exact fun _ _ h => h

/-- Homotopic curves of an open subset of a closed surface, one not null-homotopic there, are
carried to each other by an isotopy of the surface supported in a compact subset of it. -/
theorem exists_family_supported_of_isHomotopicTo (o : Manifold.Orientation (𝓡 2) F)
    {W : TopologicalSpace.Opens F} {a c : SimpleClosedCurve (𝓡 2) W}
    (ha : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z) (h : a.IsHomotopicTo c) :
    ∃ G : I → F ≃ₜ F, Continuous (fun p : I × F => G p.1 p.2) ∧ G 0 = Homeomorph.refl F ∧
      (∃ K, IsCompact K ∧ K ⊆ (W : Set F) ∧ ∀ t, ∀ z ∉ K, G t z = z) ∧
      G 1 '' (Subtype.val '' a.range) = Subtype.val '' c.range := by
  obtain ⟨ε, hε, hh⟩ := h
  obtain ⟨M, _, _, _, o', Φ, -⟩ := Manifold.exists_overHalfSpace (m := 2)
    finrank_euclideanSpace_fin (o.restrictOpens W)
  have : T2Space M := Φ.toHomeomorph.t2Space
  have : BoundarylessManifold (𝓡∂ 2) M := ⟨fun p =>
    ((Φ.symm.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)).2
      BoundarylessManifold.isInteriorPoint⟩
  have hsys : ∀ (d : SimpleClosedCurve (𝓡 2) W) (δ : ℝ), (δ = 1 ∨ δ = -1) →
      IsCurveSystem fun (_ : Fin 1) s => Φ (d (δ * s)) := fun d δ hδ =>
    Canon.isCurveSystem_comp Φ (z := fun _ : Fin 1 => d)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (δ := fun _ => δ) fun _ => hδ
  obtain ⟨-, hiso⟩ := CurveIsotopy.smoothIsotopic_of_forall_not_loopHomotopic o'
    (hsys a 1 (.inl rfl)) (hsys c ε hε) (fun _ y hy => ha (Φ.symm y) (by
      have := hy.comp Φ.symm.continuous
      simpa [Function.comp_def] using this))
    fun _ => by simpa [Function.comp_def] using hh.comp Φ.continuous
  simp only [iUnion_const, a.range_comp_mul Φ (.inl rfl), c.range_comp_mul Φ hε] at hiso
  -- an isotopy of the closed surface fixing the other points
  let ι₀ : M → F := fun y => (Φ.symm y : F)
  have hι : IsOpenEmbedding ι₀ :=
    W.isOpen.isOpenEmbedding_subtypeVal.comp Φ.symm.toHomeomorph.isOpenEmbedding
  have hιd : ∀ y, Injective (mfderiv (𝓡∂ 2) (𝓡 2) ι₀ y) := fun y => by
    rw [show ι₀ = Subtype.val ∘ Φ.symm from rfl,
      mfderiv_comp y ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        (Φ.symm.mdifferentiable (by simp) y)]
    exact (injective_mfderiv_val W _).comp
      (Φ.symm.mfderivToContinuousLinearEquiv (by simp) y).injective
  have hC : IsSmoothSimpleClosedCurve (Φ '' a.range) := by
    have := CurveIsotopy.isSmoothSimpleClosedCurve (hsys a 1 (.inl rfl)) 0
    rwa [a.range_comp_mul Φ (.inl rfl)] at this
  obtain ⟨D, hD, hD0, hDfix, hD1⟩ := Skein.RogerYang.ArcDetermined.exists_ambient_of_smoothIsotopic
    hι (contMDiff_subtype_val.comp Φ.symm.contMDiff) hιd (C := fun _ : Fin 1 => Φ '' a.range)
    (fun _ => hC) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (by simpa only [iUnion_const] using hiso)
  have himg : ∀ T : Set W, ι₀ '' (Φ '' T) = Subtype.val '' T := fun T => by
    simp [ι₀, image_image]
  rw [iUnion_const, himg, himg] at hD1
  -- the moving curve stays in a compact part
  let b : SimpleClosedCurve (𝓡 2) F :=
    a.map contMDiff_subtype_val Subtype.val_injective (injective_mfderiv_val W)
  have hbW : ∀ u s, D u (b s) ∈ (W : Set F) := fun u s => by
    by_contra hn
    have e : D u (b s) = b s :=
      (D u).injective (hDfix u _ fun ⟨y, hy⟩ => hn (hy ▸ (Φ.symm y).2))
    exact hn (e.symm ▸ (a s).2)
  set T : Set F := (fun p : ℝ × ℝ => D p.1 (b p.2)) '' (Icc 0 1 ×ˢ Icc 0 1)
  have hT : IsCompact T := (isCompact_Icc.prod isCompact_Icc).image
    (hD.continuous.comp (continuous_fst.prodMk (b.contMDiff_toFun.continuous.comp continuous_snd)))
  obtain ⟨K, hK, hTK, hKW⟩ := exists_compact_between hT W.isOpen
    (by rintro _ ⟨p, -, rfl⟩; exact hbW _ _)
  have h2π : (2 * Real.pi) ≠ 0 := by positivity
  let L : ℝ → Knot.Link (𝓡 2) F 1 := fun u =>
    { toFun := fun _ t => D u (b (t / (2 * Real.pi)))
      contMDiff' := fun _ => (D u).contMDiff.comp
        (b.contMDiff_toFun.comp (contDiff_id.div_const _).contMDiff)
      periodic' := fun _ t => by
        show D u (b ((t + 2 * Real.pi) / (2 * Real.pi))) = _
        rw [add_div, div_self h2π]
        exact congrArg (D u) (b.periodic _)
      mfderiv_ne_zero' := fun _ t h0 => by
        have e : (fun t => D u (b (t / (2 * Real.pi)))) =
            fun s => b.mapDiffeomorph (D u) ((2 * Real.pi)⁻¹ * s + 0) := funext fun s => by
          simp [div_eq_inv_mul]
        rw [e] at h0
        have h1 := (b.mapDiffeomorph (D u)).mfderiv_affine_comp (2 * Real.pi)⁻¹ 0 t
        rw [h0] at h1
        rcases smul_eq_zero.1 h1.symm with h2 | h2
        · exact h2π (inv_eq_zero.1 h2)
        · exact (b.mapDiffeomorph (D u)).immersion _ h2
      injective' := fun i j s t e => by
        obtain ⟨k, hk⟩ := b.injective_mod _ _ ((D u).injective e)
        refine ⟨Subsingleton.elim _ _, -k, ?_⟩
        field_simp at hk
        push_cast
        linarith }
  have hLs : Knot.Link.IsSmoothFamily L := fun _ =>
    hD.comp (contMDiff_fst.prodMk (b.contMDiff_toFun.comp
      ((contDiff_id.div_const _).contMDiff.comp contMDiff_snd)))
  have hper : ∀ s, b s = b (Int.fract s) := fun s => by
    have := b.periodic.sub_int_mul_eq ⌊s⌋ (x := s)
    rw [mul_one] at this
    exact this.symm
  obtain ⟨g, hg, hg0, hgfix, hg1⟩ :=
    Skein.RogerYang.ArcDetermined.exists_diffeomorph_family_of_links
    L hLs isOpen_interior (U := interior K) fun u hu i t => hTK ⟨(u, Int.fract (t / (2 * Real.pi))),
      ⟨hu, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, (congrArg (D u) (hper _)).symm⟩
  refine ⟨fun t => (g t).toHomeomorph, hg.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd),
    Homeomorph.ext fun z => hg0 z,
    ⟨K, hK, hKW, fun t z hz => hgfix _ z fun h => hz (interior_subset h)⟩, ?_⟩
  have hb : b.range = Subtype.val '' a.range :=
    a.range_map contMDiff_subtype_val Subtype.val_injective (injective_mfderiv_val W)
  rw [← hb] at hD1 ⊢
  rw [← hD1]
  show g (1 : ℝ) '' range b.toFun = D 1 '' range b.toFun
  rw [← range_comp, ← range_comp]
  refine congrArg range (funext fun s => ?_)
  have := hg1 0 (s * (2 * Real.pi))
  simpa [L, hD0, mul_div_cancel_right₀ _ h2π] using this

end BordismPresentation.Markings

end
