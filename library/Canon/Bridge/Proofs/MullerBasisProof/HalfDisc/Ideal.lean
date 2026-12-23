/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.HalfDisc.Arc
import Canon.Lemmas.Surface.IdealRealization.BoundarySideKept
import Canon.Lemmas.Surface.IdealRealization.Separated
import Canon.Lemmas.Surface.IdealRealization.Hausdorff
import Canon.Lemmas.Surface.NormalCurve
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Trivial arcs and discs in a surface of glued ideal triangles

In a surface glued from finitely many ideal triangles each component of the boundary is a line, a
side glued to no other side.  So a simple arc that is homotopic into the boundary, the ends
staying fixed, is trivial (`Skein.isTrivialArc_of_homotopic_boundary`), and a simple closed curve
given by a periodic parametrisation that is null-homotopic bounds a disc.

## Main results

* `Surface.isEmbedding_of_injective_boundary`: a continuous injection of the line into the
  boundary of a surface is an embedding.
* `Surface.IdealRealization.isTrivialArc_image_of_homotopy_boundary`: an arc homotopic into the
  boundary of a surface of glued triangles is trivial.
* `Surface.boundsDisk_range_of_loopHomotopic_const`: a null-homotopic simple periodic curve of a
  surface with boundary bounds a disc.
-/

open Set Topology
open scoped Manifold unitInterval

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- A continuous injection of the line into the boundary of a surface is an embedding. -/
theorem isEmbedding_of_injective_boundary {β : ℝ → S} (hβ : Continuous β)
    (hβi : Function.Injective β) (hβb : ∀ t, β t ∈ (𝓡∂ 2).boundary S) : IsEmbedding β := by
  refine ⟨isInducing_iff_nhds.2 fun t => le_antisymm (hβ.tendsto t).le_comap ?_, hβi⟩
  refine (nhds_basis_Ioo t).ge_iff.2 fun ab hab => ?_
  obtain ⟨O, hO, hOB⟩ := Skein.exists_isOpen_inter_boundary_eq hβ hβi hβb ab.1 ab.2
  refine Filter.mem_comap.2 ⟨O, hO.mem_nhds (hOB.ge ⟨t, hab, rfl⟩).1, fun s hs => ?_⟩
  obtain ⟨s', hs', he⟩ := hOB.le ⟨hs, hβb s⟩
  rwa [← hβi he]

variable [T2Space S] [SecondCountableTopology S]

/-- A simple curve of period one in a surface with boundary that is null-homotopic through such
curves bounds a disc. -/
theorem boundsDisk_range_of_loopHomotopic_const {ρ : ℝ → S} {c : S}
    (hρ : ∀ t t', ρ t = ρ t' → ∃ k : ℤ, t' = t + k) (h : LoopHomotopic ρ fun _ => c) :
    BoundsDisk (range ρ) := by
  obtain ⟨H, hH, h0, h1, hper⟩ := h
  let G : ℝ × AddCircle (1 : ℝ) → S := fun q =>
    Function.Periodic.lift (f := fun t => H (q.1, t)) (c := 1) (hper q.1) q.2
  have hG : ∀ u t : ℝ, G (u, (t : AddCircle (1 : ℝ))) = H (u, t) := fun u t => rfl
  have hGc : Continuous G :=
    (IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk).continuous_comp_iff.1 hH
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let γ : C(Circle, S) := ⟨fun z => G (0, e.symm z), hGc.comp (by fun_prop)⟩
  have hγi : Function.Injective γ := fun z z' he => by
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (e.symm z)
    obtain ⟨t', ht'⟩ := QuotientAddGroup.mk_surjective (e.symm z')
    have he' : G (0, e.symm z) = G (0, e.symm z') := he
    rw [← ht, ← ht', hG, hG, h0, h0] at he'
    obtain ⟨k, hk⟩ := hρ t t' he'
    refine e.symm.injective ?_
    rw [← ht, ← ht']
    exact QuotientAddGroup.eq.2 ⟨k, by simp [hk]⟩
  refine IsContractibleCurve.boundsDisk_halfSpace ⟨γ,
    (γ.continuous.isClosedEmbedding hγi).isEmbedding, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (e.symm z)
      exact ⟨t, by show ρ t = G (0, e.symm z); rw [← ht, hG, h0]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨e (t : AddCircle (1 : ℝ)),
        by show G (0, e.symm (e _)) = ρ t; rw [e.symm_apply_apply, hG, h0]⟩
  · refine ⟨c, ⟨{
      toFun := fun q => G ((q.1 : ℝ), e.symm q.2)
      continuous_toFun := hGc.comp (by fun_prop)
      map_zero_left := fun z => rfl
      map_one_left := fun z => by
        obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (e.symm z)
        show G (1, e.symm z) = c
        rw [← ht, hG, h1] }⟩⟩

namespace IdealRealization

variable {F E : Type*} [Finite F] {side : F → Fin 3 → E} [hs : Fact (SideLeTwo side)]

/-- In a surface of glued ideal triangles a simple arc that meets the boundary exactly at its ends
and is homotopic into the boundary, the ends staying fixed, is trivial. -/
theorem isTrivialArc_image_of_homotopy_boundary (hsurj : ∀ e, ∃ f k, side f k = e)
    {γ : ℝ → IdealRealization side} (hγ : ContinuousOn γ (Icc 0 1))
    (hγi : InjOn γ (Icc 0 1))
    (hγb : ∀ t ∈ Icc (0 : ℝ) 1,
      γ t ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ t = 0 ∨ t = 1)
    {H : ℝ × ℝ → IdealRealization side} (hH : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = γ t)
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, H (1, t) ∈ (𝓡∂ 2).boundary (IdealRealization side))
    (hend : ∀ u ∈ Icc (0 : ℝ) 1, H (u, 0) = γ 0 ∧ H (u, 1) = γ 1) :
    Skein.IsTrivialArc (𝓡∂ 2) (γ '' Icc 0 1) := by
  have : T2Space (IdealRealization side) := t2Space hs.out
  have : SecondCountableTopology (IdealRealization side) :=
    (IdealTriangulation.ofSide side hsurj hs.out).secondCountableTopology
  let g : Path (γ 0) (γ 1) :=
    { toFun := fun t => γ t
      continuous_toFun := hγ.comp_continuous continuous_subtype_val fun t => t.2
      source' := rfl
      target' := rfl }
  let r : Path (γ 0) (γ 1) :=
    { toFun := fun t => H (1, t)
      continuous_toFun := hH.comp_continuous (by fun_prop) fun t => ⟨⟨zero_le_one, le_rfl⟩, t.2⟩
      source' := (hend 1 ⟨zero_le_one, le_rfl⟩).1
      target' := (hend 1 ⟨zero_le_one, le_rfl⟩).2 }
  have hgr : g.Homotopic r := ⟨{
    toFun := fun q => H ((q.1 : ℝ), (q.2 : ℝ))
    continuous_toFun := hH.comp_continuous (by fun_prop) fun q => ⟨q.1.2, q.2.2⟩
    map_zero_left := fun t => h0 t t.2
    map_one_left := fun t => rfl
    prop' := fun u t ht => by
      rcases ht with rfl | rfl
      · exact (hend u u.2).1
      · exact (hend u u.2).2 }⟩
  -- the path in the boundary runs in one side
  have hside : ∀ z ∈ range r, ∃ (a : F) (k : Fin 3),
      IsBoundarySide side a k ∧ z ∈ sideSet side a k := by
    rintro _ ⟨t, rfl⟩
    refine (mem_boundary_iff_exists_sideSet hs.out).1 ?_
    rw [TopManifold.boundary_eq_modelBoundary]
    exact h1 t t.2
  obtain ⟨a, k, hak, hz⟩ := hside _ ⟨0, rfl⟩
  have hsub : range r ⊆ sideSet side a k :=
    subset_sideSet_of_isPreconnected hs.out (isPreconnected_range r.continuous)
      (fun z hz => let ⟨a', k', _, h⟩ := hside z hz; ⟨a', k', h⟩) ⟨0, rfl⟩ hz
  let pt : ℝ → idealTriangle := fun x =>
    ⟨sideAt k (Real.sigmoid x), sideAt_mem k (Real.sigmoid_pos x) (Real.sigmoid_lt_one x)⟩
  have hpt : Continuous pt := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have := continuous_sigmoid
    unfold sideAt
    split_ifs <;> fun_prop
  let β : ℝ → IdealRealization side := fun x => mk side a (pt x)
  have hβi : Function.Injective β := fun x x' h => by
    rcases (mk_eq_mk_iff hs.out).1 h with ⟨-, e⟩ | ⟨k', l', hne, -, hx, hx', -, -⟩
    · have e' := congrArg (fun v : idealTriangle => (v : Fin 3 → ℝ) (k + 1)) e
      simp only [pt, sideAt_add_one] at e'
      exact Real.sigmoid_injective e'
    · have e1 : k' = k := side_unique (pt x).2 hx (sideAt_add_two k _)
      have e2 : l' = k := side_unique (pt x').2 hx' (sideAt_add_two k _)
      exact absurd (by rw [e1, e2]) hne
  have hβb : ∀ x, β x ∈ (𝓡∂ 2).boundary (IdealRealization side) := fun x => by
    rw [boundary_eq]
    exact ⟨a, pt x, k, rfl, sideAt_add_two k _, hak⟩
  have hβr : sideSet side a k ⊆ range β := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : (x : Fin 3 → ℝ) (k + 2) = 0 := hx
    have hsum := idealTriangle_sum x.2 k
    have hnn := (mem_idealTriangle_iff.1 x.2).1
    have hlt := (mem_idealTriangle_iff.1 x.2).2.2
    have h₁ : (x : Fin 3 → ℝ) (k + 1) ∈ range Real.sigmoid := by
      rw [Real.range_sigmoid]
      exact ⟨lt_of_le_of_ne (hnn _) fun e => hlt k (by linarith),
        lt_of_le_of_ne (by linarith [hnn k]) (hlt _)⟩
    obtain ⟨s, hs'⟩ := h₁
    refine ⟨s, congrArg (mk side a) ?_⟩
    refine Subtype.ext (fin3_ext_cyclic k ?_ ?_ ?_)
    · show sideAt k _ k = _
      rw [sideAt_self, hs']
      linarith
    · show sideAt k _ (k + 1) = _
      rw [sideAt_add_one, hs']
    · show sideAt k _ (k + 2) = _
      rw [sideAt_add_two, hx']
  have hrange : range g = γ '' Icc 0 1 := by
    ext z
    exact ⟨fun ⟨t, ht⟩ => ⟨t, t.2, ht⟩, fun ⟨t, ht, he⟩ => ⟨⟨t, ht⟩, he⟩⟩
  rw [← hrange]
  refine Skein.isTrivialArc_of_homotopic_boundary (fun t t' h => Subtype.ext (hγi t.2 t'.2 h))
    (fun t => ?_) (isEmbedding_of_injective_boundary ((continuous_mk side a).comp hpt) hβi hβb)
    hβb (hsub.trans hβr) hgr
  refine (hγb t t.2).trans ?_
  simp

end IdealRealization

end Surface
