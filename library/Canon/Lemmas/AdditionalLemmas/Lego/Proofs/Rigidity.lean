/-
Homeomorphisms of surfaces with boundary are determined up to isotopy by what they do to paths.
-/
import Canon.Lemmas.Bordism.CompactSurfaceDiffeomorph
import Canon.Lemmas.BordismPresentation.Model.Proofs.CylinderOfHomeomorph
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Proofs.Rigidity
import Canon.Surface.ToHomeoMod

/-!
# Rigidity of homeomorphisms of surfaces with boundary

A homeomorphism of a compact connected oriented surface with boundary, the identity on the boundary,
is isotopic relative to the boundary to a diffeomorphism which is the identity near the boundary.
So it is isotopic to the identity if it keeps the classes of the paths between boundary points.

## Main results

* `AdditionalLemmas.Lego.exists_nearFixing_isotopicThrough`: smoothing.
* `AdditionalLemmas.Lego.mk_eq_mk_of_isotopicThrough`.
* `AdditionalLemmas.Lego.mk_eq_one_of_keepsPaths`: rigidity.
-/

open Set Function Filter Topology Manifold StableMappingClass StatementNotions.OpenModuli
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace AdditionalLemmas.Lego

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- **Smoothing relative to the boundary.**  A homeomorphism which fixes the boundary is isotopic
relative to the boundary to a diffeomorphism which is the identity near it. -/
theorem exists_nearFixing_isotopicThrough [ConnectedSpace S] (hb : ((𝓡∂ 2).boundary S).Nonempty)
    {h : S ≃ₜ S} (hh : h ∈ Homeomorph.fixing ((𝓡∂ 2).boundary S)) :
    ∃ k ∈ nearFixing o, Homeomorph.IsotopicThrough (Homeomorph.fixing ((𝓡∂ 2).boundary S)) h k := by
  obtain ⟨L, V, e, he⟩ := BordismB.exists_bordism_diffeomorph_of_compact o
  have hbd : e '' (𝓡∂ 2).boundary V.carrier = (𝓡∂ 2).boundary S :=
    e.isLocalDiffeomorph.image_boundary (by simp) e.surjective
  have hend (z) : e (BordismPresentation.Model.endsCollar V (halfLineMk 0, z)) ∈
      (𝓡∂ 2).boundary S := by
    rw [← hbd, BordismPresentation.Model.boundary_eq_range_endsCollar]
    exact mem_image_of_mem _ (mem_range_self z)
  have hex {b} (hb : b ∈ (𝓡∂ 2).boundary S) :
      ∃ z, e (BordismPresentation.Model.endsCollar V (halfLineMk 0, z)) = b := by
    rw [← hbd, BordismPresentation.Model.boundary_eq_range_endsCollar] at hb
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hb
    exact ⟨z, hz⟩
  have : ConnectedSpace V.carrier := e.toHomeomorph.connectedSpace_iff.2 inferInstance
  obtain ⟨b₀, hb₀⟩ := hb
  obtain ⟨z₀, -⟩ := hex hb₀
  obtain ⟨p, G, hG, hGb, hG0, hG1, hGe⟩ :=
    BordismPresentation.Model.exists_collarDiffeo_isotopic (S := V) (T := V)
      (e.toHomeomorph.trans (h.trans e.toHomeomorph.symm))
      (fun z => (e.toHomeomorph.symm_apply_eq).2 (hh _ (hend z)))
      fun p => ⟨z₀, by simp [PreconnectedSpace.connectedComponent_eq_univ]⟩
  let k : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S := e.symm.trans (p.symm.toDiffeomorph.trans e)
  have hk (x) : k (e x) = e (p.symm x) := congrArg (fun y => e (p.symm y)) (e.symm_apply_apply x)
  have hnear {b} (hb : b ∈ (𝓡∂ 2).boundary S) : ∀ᶠ x in 𝓝 b, k x = x := by
    obtain ⟨z, rfl⟩ := hex hb
    rcases z with x | y
    · exact isEmptyElim x
    · obtain ⟨ε, hε, hp⟩ := p.symm.outCollar
      have hc := (e.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap.comp
        V.isOpenEmbedding_outCollar.isOpenMap).image_mem_nhds
        ((isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const).mem_nhds
          (show halfLineCoord (halfLineMk 0, y).1 < ε by
            simpa [halfLineCoord_mk_of_nonneg le_rfl] using hε))
      refine mem_of_superset hc ?_
      rintro _ ⟨q, hq, rfl⟩
      exact (hk _).trans (congrArg e (hp q hq))
  refine ⟨k.toHomeomorph, ⟨⟨⟨⟨k.contMDiff, k.symm.contMDiff, ?_⟩, fun b hb =>
    (hnear hb).self_of_nhds⟩, image_empty _⟩, fun b hb => hnear hb⟩, ?_⟩
  · exact (he.comp p.symm.preserves (e.mdifferentiable (by simp))
      (p.symm.toDiffeomorph.mdifferentiable (by simp))).comp
        (he.of_inverse e.apply_symm_apply (e.mdifferentiable (by simp))
          (e.symm.mdifferentiable (by simp)))
        ((e.contMDiff.comp p.symm.toDiffeomorph.contMDiff).mdifferentiable (by simp))
        (e.symm.mdifferentiable (by simp))
  · refine Homeomorph.isotopicThrough_iff.2 ⟨⟨fun q => e (G q.1 (e.symm q.2)),
      e.continuous.comp (hG.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))⟩,
      fun x => ?_, fun x => ?_, fun t => ?_⟩
    · refine (congrArg e (hG0 _)).trans ?_
      exact (e.apply_symm_apply _).trans (congrArg h (e.apply_symm_apply x))
    · exact congrArg e (hG1 _)
    · have hb : Bijective fun x => e (G t (e.symm x)) :=
        e.bijective.comp ((hGb t).comp e.symm.bijective)
      refine ⟨(show Continuous (Equiv.ofBijective _ hb) from e.continuous.comp
        ((hG.comp (Continuous.prodMk_right t)).comp e.symm.continuous)).homeoOfEquivCompactToT2,
        fun b hb => ?_, fun x => rfl⟩
      obtain ⟨z, rfl⟩ := hex hb
      refine congrArg e ((congrArg (G t) (e.symm_apply_apply _)).trans (hGe t z))

omit [CompactSpace S] in
/-- Isotopy relative to the boundary is equality of mapping classes. -/
theorem mk_eq_mk_of_isotopicThrough {f g : Surface.homeoGroup o (∅ : Set S)}
    (h : Homeomorph.IsotopicThrough (Homeomorph.fixing ((𝓡∂ 2).boundary S)) (f : S ≃ₜ S) g) :
    Surface.HomeoMod.mk f = Surface.HomeoMod.mk g := by
  have h1 := h.symm.mul (Homeomorph.IsotopicThrough.refl (inv_mem f.2.2.1))
  rw [mul_inv_cancel] at h1
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h1.symm
  choose k hk hkF using hF
  have hk0 : k 0 = 1 := Homeomorph.ext fun x => (hkF 0 x).trans (h0 x)
  have hmem (t) : k t ∈ Surface.homeoGroup o (∅ : Set S) :=
    Surface.mem_homeoGroup_of_isotopy (by simpa only [hkF] using F.continuous) hk0 hk t
  refine Surface.HomeoMod.mk_eq_mk_iff.2 (Homeomorph.isotopicThrough_iff.2
    ⟨F.comp ⟨fun q => (q.1, (f : S ≃ₜ S) q.2), by fun_prop⟩, fun x => h0 _, fun x => ?_, fun t =>
      ⟨k t * f, mul_mem (hmem t) f.2, fun x => hkF t _⟩⟩)
  exact (h1 _).trans (congrArg _ ((f : S ≃ₜ S).symm_apply_apply x))

/-- **Rigidity.**  A homeomorphism which fixes the boundary and keeps the classes of the paths
between boundary points is isotopic to the identity relative to the boundary. -/
theorem mk_eq_one_of_keepsPaths {g n : ℕ} (hS : Surface.IsOfType S g (n + 1) 0)
    {h : Surface.homeoGroup o (∅ : Set S)} (hh : KeepsPaths (h : S ≃ₜ S)) :
    Surface.HomeoMod.mk h = 1 := by
  have := hS.connectedSpace
  obtain ⟨k, hk, hhk⟩ := exists_nearFixing_isotopicThrough (o := o)
    (boundary_nonempty_of_isOfType hS) h.2.2.1
  have hk' : KeepsPaths k := by
    obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hhk
    have hf {x} (hx : x ∈ (𝓡∂ 2).boundary S) (t) : F (t, x) = x := by
      obtain ⟨m, hm, hmF⟩ := hF t
      exact (hmF x).symm.trans (hm x hx)
    intro x hx y hy hkx hky P
    refine (mapClass_eq_of_homotopicRel ⟨⟨⟨F, h0, h1⟩, fun t z hz => ?_⟩⟩ (h.2.2.1 x hx)
      (h.2.2.1 y hy) hkx hky P).symm.trans (hh hx hy _ _ P)
    rcases hz with rfl | rfl
    · exact (hf hx t).trans (h.2.2.1 _ hx).symm
    · exact (hf hy t).trans (h.2.2.1 _ hy).symm
  refine (mk_eq_mk_of_isotopicThrough
    (g := ⟨k, Surface.diffeoGroup_le_homeoGroup _ (nearFixing_le hk)⟩) hhk).trans ?_
  have := congrArg (Surface.Mod.toHomeoMod o ∅)
    (KeepsPaths.classHom_eq_one n hS (k := ⟨k, hk⟩) hk')
  exact this.trans (map_one _)

end AdditionalLemmas.Lego
