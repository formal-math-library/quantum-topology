/-
A network agreeing with a carried one away from a closed set is carried.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.CollarEnd
import Canon.DefectTQFT.Proofs.FRS.Filling.FigureField
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Agree
import Canon.Lemmas.DefectTQFT.Manifold.CurveFields

/-!
# Carrying is local

Let a filling carry the network `N` and let the figure of `N'` agree with that of `N` away from a
closed set `K` which contains no mark.  If the ribbons of `N'` lie in the region, meeting the
double only at free ends outside `K`, and have smooth framings in their classes over `K`, then
`N'` is fitted to the connecting manifold of the filling, so a filling carries it.

## Main results

* `DefectTQFT.FRS.isFitted_of_agreeOn`, `DefectTQFT.FRS.exists_isCarried_of_agreeOn`.
-/

open CategoryTheory MonoidalCategory Set Filter Function DGGPR Manifold Bundle
open RibbonGraphB (level outward)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {M : DecoratedCobordism DecoratedSurface.empty D.surface} {N N' : Network X}

/-- The ribbon `r` of `N` has near the parameter `s` a smooth framing in its class. -/
def HasSmoothFramingAt (N : Network X) (r : Fin N.graph.ribbons) (s : ℝ) : Prop :=
  ∃ U ∈ 𝓝 s, ∃ ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ,
    ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun t => (⟨N.strand r t, ν t⟩ : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ)))
      (U ∩ Icc 0 1) ∧
    ∀ t ∈ U ∩ Icc (0 : ℝ) 1, ∃ β γ : ℝ, 0 < β ∧
      ν t = β • N.framing r t + γ • curveVelocity (N.strand r) t

/-- Local smooth framings in the classes of a ribbon give one along the whole ribbon. -/
theorem exists_smoothFraming_of_local {r : Fin N.graph.ribbons}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, HasSmoothFramingAt N r s) :
    ∃ ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ,
      ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).tangent ∞
        (fun s => (⟨N.strand r s, ν s⟩ : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ)))
        (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∃ β γ : ℝ, 0 < β ∧
        ν s = β • N.framing r s + γ • curveVelocity (N.strand r) s :=
  exists_curveField_of_local (N.strand_contMDiffOn r)
    (P := fun t => {v | ∃ β γ : ℝ, 0 < β ∧
      v = β • N.framing r t + γ • curveVelocity (N.strand r) t})
    (fun t v ⟨β, γ, hβ, hv⟩ w ⟨β', γ', hβ', hw⟩ =>
      ⟨β + β', γ + γ', add_pos hβ hβ', by rw [hv, hw]; module⟩)
    (fun t a ha v ⟨β, γ, hβ, hv⟩ => ⟨a * β, a * γ, mul_pos ha hβ, by rw [hv]; module⟩) h

/-- Where the figure of `N'` is part of that of a network with the figure of a filling, its
ribbons have smooth framings in their classes. -/
theorem hasSmoothFramingAt_of_subset {e : M.toBordismB.carrier → X.carrier × ℝ}
    (he : D.IsConnectingManifold M.toBordismB e) (hf : HasFigureOf M e N) {O : Set X.carrier}
    (hO : IsOpen O) {r : Fin N'.graph.ribbons} {s : ℝ} (hsO : (N'.strand r s).1 ∈ O)
    (hto : ∀ z ∈ N'.strandFigure D.height, z.1.1 ∈ O → z ∈ N.strandFigure D.height)
    (hs : s ∈ Icc (0 : ℝ) 1) (hlt : (N'.strand r s).2 ^ 2 < D.height (N'.strand r s).1) :
    HasSmoothFramingAt N' r s := by
  obtain ⟨Ω, Φ, hΩ, hpΩ, hΦ, hclass⟩ := exists_framingField he hf
    (hto _ (mem_strandFigure_self hs hlt) hsO)
  obtain ⟨U, hU, hUsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (((N'.strand_contMDiffOn r).continuousOn s hs).eventually_mem
      (inter_mem (inter_mem (hΩ.mem_nhds hpΩ)
        ((hO.preimage continuous_fst).mem_nhds hsO))
        ((isOpen_lt (continuous_snd.pow 2)
          (D.isBoundaryDefining.contMDiff.continuous.comp continuous_fst)).mem_nhds hlt)))
  refine ⟨U, hU, fun t => Φ (N'.strand r t),
    hΦ.comp ((N'.strand_contMDiffOn r).mono inter_subset_right) fun t ht => (hUsub ht).1.1,
    fun t ht => ?_⟩
  obtain ⟨⟨hΩt, hKt⟩, hltt⟩ := hUsub ht
  obtain ⟨β, γ, hβ, hn⟩ := hclass _ _ _ _ (hto _ (mem_strandFigure_self ht.2 hltt) hKt) hΩt
  refine ⟨β⁻¹, -(β⁻¹ * γ), inv_pos.2 hβ, ?_⟩
  show Φ (N'.strand r t) = _
  rw [hn, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]
  module

/-- **A network agreeing with a carried one away from `K`** is fitted to the manifold of the
filling. -/
theorem isFitted_of_agreeOn {e : M.toBordismB.carrier → X.carrier × ℝ}
    (he : D.IsConnectingManifold M.toBordismB e) (hf : HasFigureOf M e N) {K : Set X.carrier}
    (hK : IsClosed K) (hagree : Network.AgreeOn D.height N' N Kᶜ)
    (hregion : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N'.strand r s).2 ^ 2 ≤ D.height (N'.strand r s).1)
    (hopen : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (∀ b, N'.graph.IsFree (r, b) → s ≠ level b) →
      (N'.strand r s).2 ^ 2 < D.height (N'.strand r s).1)
    (hfree : ∀ b, N'.graph.IsFree b → (N'.strand b.1 (level b.2)).1 ∉ K ∧
      (N'.strand b.1 (level b.2)).2 ^ 2 = D.height (N'.strand b.1 (level b.2)).1)
    (hmarks : ∀ m ∈ D.surface.marks, (D.incl m.pt).1 ∉ K)
    (hsmooth : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N'.strand r s).1 ∈ K → HasSmoothFramingAt N' r s) :
    IsFitted D M.toBordismB e N' := by
  have hto : ∀ z ∈ N'.strandFigure D.height, z.1.1 ∉ K → z ∈ N.strandFigure D.height :=
    fun z hz hzK => (Set.ext_iff.1 hagree.1 z).1 ⟨hz, hzK⟩ |>.1
  have hinner : ∀ r, ∀ s ∈ Ioo (0 : ℝ) 1, (N'.strand r s).2 ^ 2 < D.height (N'.strand r s).1 :=
    fun r s hs => hopen r s (Ioo_subset_Icc_self hs) fun b _ h => by
      cases b <;> simp [level] at h <;> linarith [hs.1, hs.2]
  have hend : ∀ b, N'.graph.IsFree b → ∃ m ∈ D.surface.marks,
      m.colour = N'.colouring.ribbon b.1 ∧ m.positive = N'.graph.upward b true ∧
      N'.strand b.1 (level b.2) = D.incl m.pt ∧
      ∃ U ∈ 𝓝 (level b.2), ∃ u : ℝ → ℝ,
        ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (fun t => halfLineMk (u t)) (U ∩ Icc 0 1) ∧
        ∀ t ∈ U ∩ Icc (0 : ℝ) 1,
          N'.strand b.1 t = e (M.toBordismB.outCollar (halfLineMk (u t), m.pt)) ∧
          ∃ β γ : ℝ, 0 < β ∧ N'.framing b.1 t = β • pushedVec M.toBordismB e m (u t) +
            γ • curveVelocity (N'.strand b.1) t := fun b hb =>
    exists_collarEnd he hf hK hto hregion (hinner b.1) (hfree b hb).1 (hfree b hb).2
  have hlocal : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, HasSmoothFramingAt N' r s := by
    intro r s hs
    by_cases hsK : (N'.strand r s).1 ∈ K
    · exact hsmooth r s hs hsK
    by_cases hb : ∃ b, N'.graph.IsFree (r, b) ∧ s = level b
    · obtain ⟨b, hb, rfl⟩ := hb
      obtain ⟨m, -, -, -, -, U, hU, u, hu, hdata⟩ := hend (r, b) hb
      refine ⟨U, hU, fun t => pushedVec M.toBordismB e m (u t), fun t ht => ?_, fun t ht => ?_⟩
      · refine (contMDiffWithinAt_vector_collar
          (he.contMDiff.comp M.toBordismB.isLocalDiffeomorph_outCollar.contMDiff) (hu t ht)
          m.pt m.vec).congr (fun x hx => ?_) ?_
        · exact TotalSpace.ext (hdata x hx).1 (heq_of_eq (pushedVec_eq he m _))
        · exact TotalSpace.ext (hdata t ht).1 (heq_of_eq (pushedVec_eq he m _))
      · obtain ⟨-, β, γ, hβ, hn⟩ := hdata t ht
        refine ⟨β⁻¹, -(β⁻¹ * γ), inv_pos.2 hβ, ?_⟩
        show pushedVec M.toBordismB e m (u t) = _
        rw [hn, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]
        module
    · push Not at hb
      exact hasSmoothFramingAt_of_subset he hf hK.isOpen_compl hsK (fun z hz hzK => hto z hz hzK)
        hs (hopen r s hs hb)
  refine ⟨fun r => exists_smoothFraming_of_local (hlocal r), hregion, hopen, fun b hb => ?_,
    fun m hm => ?_⟩
  · obtain ⟨m, hm, hcol, hpos, hpt, U, hU, u, -, hdata⟩ := hend b hb
    refine ⟨m, hm, hcol, hpos, hpt, ?_⟩
    filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin] with t ht
    obtain ⟨hstr, β, γ, hβ, hn⟩ := hdata t ht
    exact ⟨u t, β, γ, hβ, hstr, hn⟩
  · by_contra hno
    set S : Set (X.carrier × ℝ) := ⋃ r, N'.strand r '' Icc 0 1
    have hS : IsCompact S := isCompact_iUnion fun r =>
      isCompact_Icc.image_of_continuousOn (N'.strand_contMDiffOn r).continuousOn
    have hmS : D.incl m.pt ∉ S := fun h => by
      obtain ⟨r, s, hs, hsm⟩ := mem_iUnion.1 h
      have hsq : (N'.strand r s).2 ^ 2 = D.height (N'.strand r s).1 := by
        rw [hsm]
        exact (D.range_incl ▸ mem_range_self m.pt :
          D.incl m.pt ∈ {q : X.carrier × ℝ | q.2 ^ 2 = D.height q.1})
      refine (hopen r s hs fun b hb hsb => hno ?_).ne hsq
      exact ⟨(r, b), hb, by rw [← hsb]; exact hsm⟩
    obtain ⟨z, hz, hzS, hzK⟩ := exists_near_mark he hf hm (inter_mem
      (hS.isClosed.isOpen_compl.mem_nhds hmS)
      ((hK.isOpen_compl.preimage continuous_fst).mem_nhds (hmarks m hm)))
    obtain ⟨⟨r, s, hs, -, a, -, b, -, c, rfl⟩, -⟩ := (Set.ext_iff.1 hagree.1 z).2 ⟨hz, hzK⟩
    exact hzS (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩)

/-- **Carrying is local**: a network agreeing with a carried one away from a closed set without
marks, lying in the region with its free ends on the double and with smooth framings over that
set, is carried. -/
theorem exists_isCarried_of_agreeOn (hM : IsCarried D N M) {K : Set X.carrier}
    (hK : IsClosed K) (hagree : Network.AgreeOn D.height N' N Kᶜ)
    (hregion : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N'.strand r s).2 ^ 2 ≤ D.height (N'.strand r s).1)
    (hopen : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (∀ b, N'.graph.IsFree (r, b) → s ≠ level b) →
      (N'.strand r s).2 ^ 2 < D.height (N'.strand r s).1)
    (hfree : ∀ b, N'.graph.IsFree b → (N'.strand b.1 (level b.2)).1 ∉ K ∧
      (N'.strand b.1 (level b.2)).2 ^ 2 = D.height (N'.strand b.1 (level b.2)).1)
    (hmarks : ∀ m ∈ D.surface.marks, (D.incl m.pt).1 ∉ K)
    (hsmooth : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N'.strand r s).1 ∈ K → HasSmoothFramingAt N' r s) :
    ∃ M', IsCarried D N' M' := by
  obtain ⟨-, e, he, hf, -⟩ := hM
  obtain ⟨G, hG⟩ := IsFitted.exists_isCarried he
    (isFitted_of_agreeOn he hf hK hagree hregion hopen hfree hmarks hsmooth)
  exact ⟨_, hG⟩

/-- Ribbons in the slice with the vertical framing have smooth framings. -/
theorem HasSmoothFramingAt.of_vertical {r : Fin N.graph.ribbons} {s : ℝ} {U : Set ℝ}
    (hU : U ∈ 𝓝 s) (h : ∀ t ∈ U ∩ Icc (0 : ℝ) 1, N.framing r t = (0, 1)) :
    HasSmoothFramingAt N r s := by
  refine ⟨U, hU, fun _ => (0, 1), fun t ht => ?_, fun t ht => ⟨1, 0, one_pos, by simp [h t ht]⟩⟩
  have hs := (N.strand_contMDiffOn r t ht.2).mono (inter_subset_right : U ∩ Icc 0 1 ⊆ Icc 0 1)
  refine (contMDiff_equivTangentBundleProd_symm (I := 𝓡∂ 2) (M := X.carrier)
    (I' := 𝓘(ℝ, ℝ)) (M' := ℝ)).contMDiffAt.comp_contMDiffWithinAt t
    (((Bundle.contMDiff_zeroSection (IB := 𝓡∂ 2) ℝ (TangentSpace (𝓡∂ 2) : X.carrier → Type _)
      (n := ∞)).contMDiffAt.comp_contMDiffWithinAt t
        (contMDiff_fst.contMDiffAt.comp_contMDiffWithinAt t hs)).prodMk
      (g := fun x => (⟨(N.strand r x).2, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) ?_)
  exact Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.2
    ⟨contMDiff_snd.comp_contMDiffOn
      ((N.strand_contMDiffOn r).mono (inter_subset_right : U ∩ Icc 0 1 ⊆ Icc 0 1)),
      contMDiffOn_const⟩ t ht

end DefectTQFT.FRS

end
