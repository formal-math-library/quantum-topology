/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FareySet.LiftedArc
import Canon.Other.Proofs.Lemmas.Manifold.IdealFlip.Faces
import Canon.Other.Proofs.Lemmas.Manifold.IdealFlip.QuadRadii
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Smooth quadrilaterals in the universal cover

Let a homeomorphism carry a marked surface to a surface whose complement of the marked points has
a triangulation in a universal cover with its Farey set.  A smooth quadrilateral of two adjacent
faces, without its four corners, is simply connected, so it lifts, and the lift runs into one
cusp at each corner.  So every path in the quadrilateral between corners has a lifted arc between
the cusps of its two corners.

## Main results

* `Canon.IdealTriangulation.IsSmoothQuad.exists_cusp_of_corner`: the cusps of the corners.
* `Canon.IdealArc.exists_smul_pair_eq`: the pair of cusps of an ideal arc depends only on the
  open arc.
-/

noncomputable section

open Set Filter FareySet
open scoped Topology unitInterval

namespace Canon

/-- The corners of the quadrilateral in coordinates. -/
def quadCorners : Set (ℝ × ℝ) := {(1, 0), (0, 1), (-1, 0), (0, -1)}

/-- A corner is on the unit circle. -/
lemma sq_add_sq_of_mem_quadCorners {q : ℝ × ℝ} (hq : q ∈ quadCorners) :
    q.1 ^ 2 + q.2 ^ 2 = 1 := by
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num

/-- The closed disc without the four corners. -/
def quadBody : Set (ℝ × ℝ) := seamClosedDisc \ quadCorners

/-- The open disc lies in the quadrilateral without its corners. -/
lemma seamDisc_subset_quadBody : seamDisc ⊆ quadBody := fun q hq =>
  ⟨seamDisc_subset_closed hq, fun h =>
    (show q.1 ^ 2 + q.2 ^ 2 < 1 from hq).ne (sq_add_sq_of_mem_quadCorners h)⟩

/-- A quarter arc misses the corners. -/
lemma quarterArc_subset_quadBody (a b : ℝ) : quarterArc a b ⊆ quadBody := fun q hq =>
  ⟨quarterArc_subset a b hq, fun h => by
    rcases h with rfl | rfl | rfl | rfl <;> simp [quarterArc] at hq⟩

/-- The quadrilateral without its corners is convex. -/
lemma convex_quadBody : Convex ℝ quadBody := by
  intro p hp q hq a b ha hb hab
  rcases eq_or_ne p q with rfl | hne
  · rwa [← add_smul, hab, one_smul]
  rcases ha.eq_or_lt with rfl | ha'
  · rwa [zero_smul, zero_add, (zero_add b).symm.trans hab, one_smul]
  rcases hb.eq_or_lt with rfl | hb'
  · rwa [zero_smul, add_zero, (add_zero a).symm.trans hab, one_smul]
  refine seamDisc_subset_quadBody ?_
  show (a • p + b • q).1 ^ 2 + (a • p + b • q).2 ^ 2 < 1
  have hp' : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp.1
  have hq' : q.1 ^ 2 + q.2 ^ 2 ≤ 1 := hq.1
  have hd : 0 < (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
    by_contra h
    push Not at h
    exact hne (Prod.ext
      (by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)])
      (by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]))
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_pos (mul_pos ha' hb') hd, mul_le_mul_of_nonneg_left hp' ha,
    mul_le_mul_of_nonneg_left hq' hb]

/-- A corner is a limit of points of the open disc. -/
lemma mem_closure_quadBody {q : ℝ × ℝ} (hq : q ∈ quadCorners) : q ∈ closure quadBody := by
  refine closure_mono seamDisc_subset_quadBody
    (mem_closure_of_tendsto (b := 𝓝[<] (1 : ℝ)) (f := fun t : ℝ => t • q) ?_ ?_)
  · have h : Continuous fun t : ℝ => t • q := by fun_prop
    simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have h := sq_add_sq_of_mem_quadCorners hq
    show (t • q).1 ^ 2 + (t • q).2 ^ 2 < 1
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [show (t * q.1) ^ 2 + (t * q.2) ^ 2 = t ^ 2 * (q.1 ^ 2 + q.2 ^ 2) by ring, h, mul_one]
    nlinarith [ht.1, ht.2]

/-- Near every point the quadrilateral without its corners has small connected pieces. -/
lemma exists_isPreconnected_comap_quadBody (e : ℝ × ℝ) {s : Set quadBody}
    (hs : s ∈ comap Subtype.val (𝓝 e)) :
    ∃ t ∈ comap (Subtype.val : quadBody → ℝ × ℝ) (𝓝 e), t ⊆ s ∧ IsPreconnected t := by
  obtain ⟨U, hU, hUs⟩ := mem_comap.1 hs
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨Subtype.val ⁻¹' Metric.ball e ε, preimage_mem_comap (Metric.ball_mem_nhds e hε),
    fun x hx => hUs (hεU hx), ?_⟩
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
  exact (convex_quadBody.inter (convex_ball e ε)).isPreconnected

/-- A continuous path takes the closed interval into the closure of the image of the open one,
onto it in a Hausdorff space. -/
lemma image_Icc_eq_closure_image_Ioo {Y : Type*} [TopologicalSpace Y] [T2Space Y] {ψ : ℝ → Y}
    (hψ : ContinuousOn ψ (Icc 0 1)) : ψ '' Icc (0 : ℝ) 1 = closure (ψ '' Ioo 0 1) := by
  refine Subset.antisymm ?_
    (closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image_of_continuousOn hψ).isClosed)
  have h := closure_Ioo (show (0 : ℝ) ≠ 1 by norm_num)
  rw [← h] at hψ ⊢
  exact hψ.image_closure

variable {S : Type*} [TopologicalSpace S] {M : Finset S}
  {G C E ι : Type*} [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E]
  [MulAction G E] [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}}
  {cusp : C → Filter E} {X : MarkedSurface} {h : X.carrier ≃ₜ S}

/-- A homeomorphism that carries the marked points onto those of the other surface carries no
other point to one. -/
lemma apply_mem_iff_of_image_marked (hM : h '' (X.marked : Set X.carrier) = ↑M) (x : X.carrier) :
    h x ∈ M ↔ x ∈ X.marked := by
  rw [← Finset.mem_coe, ← hM, h.injective.mem_set_image, Finset.mem_coe]

namespace IdealTriangulation.IsSmoothQuad

variable {U : IdealTriangulation X} {f₁ f₂ : Fin U.numFaces} {k₁ k₂ : Fin 3}
  {Φ : ℝ × ℝ → X.carrier}

/-- A point of the quadrilateral other than a corner is not marked. -/
lemma notMem_marked_of_mem_quadBody (hQ : U.IsSmoothQuad f₁ k₁ f₂ k₂ Φ) {q : ℝ × ℝ}
    (hq : q ∈ quadBody) : Φ q ∉ X.marked := by
  have hedge : ∀ {i x}, x ∈ (U.edge i).inner → x ∉ X.marked := by
    rintro i _ ⟨t, ht, rfl⟩
    exact (U.edge i).notMem_marked t ht
  obtain ⟨hd, hc⟩ := hq
  rcases (show q.1 ^ 2 + q.2 ^ 2 ≤ 1 from hd).lt_or_eq with hlt | heq
  · rcases hQ.image_disc.subset (mem_image_of_mem Φ (show q ∈ seamDisc from hlt)) with
      (⟨z, hz, e⟩ | ⟨z, hz, e⟩) | he
    · exact e ▸ U.notMem_marked f₁ z hz
    · exact e ▸ U.notMem_marked f₂ z hz
    · exact hedge he
  · have h1 : q.1 ≠ 0 := fun e => hc (by
      have : (q.2 - 1) * (q.2 + 1) = 0 := by rw [e] at heq; linear_combination heq
      rcases mul_eq_zero.1 this with h | h
      · exact .inr (.inl (Prod.ext e (by linarith)))
      · exact .inr (.inr (.inr (Prod.ext e (by linarith)))))
    have h2 : q.2 ≠ 0 := fun e => hc (by
      have : (q.1 - 1) * (q.1 + 1) = 0 := by rw [e] at heq; linear_combination heq
      rcases mul_eq_zero.1 this with h | h
      · exact .inl (Prod.ext (by linarith) e)
      · exact .inr (.inr (.inl (Prod.ext (by linarith) e))))
    rcases lt_or_gt_of_ne h1 with a | a <;> rcases lt_or_gt_of_ne h2 with b | b
    · exact hedge (hQ.southWest.mapsTo ⟨by linarith, by linarith, heq⟩)
    · exact hedge (hQ.northWest.mapsTo ⟨by linarith, by linarith, heq⟩)
    · exact hedge (hQ.southEast.mapsTo ⟨by linarith, by linarith, heq⟩)
    · exact hedge (hQ.northEast.mapsTo ⟨by linarith, by linarith, heq⟩)

/-- The corners of the quadrilateral are marked. -/
lemma apply_mem_marked_of_mem_quadCorners (hQ : U.IsSmoothQuad f₁ k₁ f₂ k₂ Φ) {q : ℝ × ℝ}
    (hq : q ∈ quadCorners) : Φ q ∈ X.marked := by
  rcases hq with rfl | rfl | rfl | rfl
  · simpa [spineDir] using hQ.corner_mem_marked 0
  · simpa [spineDir] using hQ.corner_mem_marked 1
  · simpa [spineDir] using hQ.corner_mem_marked 2
  · simpa [spineDir] using hQ.corner_mem_marked 3

/-- **The cusps of the corners.**  A lift of the quadrilateral runs into one cusp at each corner,
and each path in it between corners has a lifted arc between their cusps. -/
theorem exists_cusp_of_corner [T2Space S] [CompactSpace S]
    (hQ : U.IsSmoothQuad f₁ k₁ f₂ k₂ Φ) (hM : h '' (X.marked : Set X.carrier) = ↑M)
    (T : FareySet.IdealTriangulation G p cusp ι) :
    ∃ cu : ℝ × ℝ → C, ∀ c : ℝ → ℝ × ℝ, Continuous c → c 0 ∈ quadCorners → c 1 ∈ quadCorners →
      MapsTo c (Ioo 0 1) quadBody →
      ∃ u, IsLiftedArc p cusp (fun t : I => h (Φ (c t))) u (cu (c 0)) (cu (c 1)) := by
  classical
  have : LocallyPathConnectedSpace quadBody := convex_quadBody.locallyPathConnectedSpace
  have : ContractibleSpace quadBody := convex_quadBody.contractibleSpace
    ⟨0, seamDisc_subset_quadBody (show (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < 1 by norm_num)⟩
  have hcont : ContinuousOn (fun q => h (Φ q)) seamClosedDisc :=
    h.continuous.comp_continuousOn hQ.continuousOn
  obtain ⟨L, hL, hLp⟩ := T.exists_lift (A := quadBody)
    (f := fun q => ⟨h (Φ q.1), fun hm => hQ.notMem_marked_of_mem_quadBody q.2
      ((apply_mem_iff_of_image_marked hM _).1 hm)⟩)
    ((hcont.comp_continuous continuous_subtype_val fun q => q.2.1).subtype_mk _)
  have hex : ∀ e ∈ quadCorners,
      ∃ a, Tendsto L (comap Subtype.val (𝓝 e)) (cusp a) := fun e he => by
    have := mem_closure_iff_comap_neBot.1 (mem_closure_quadBody he)
    refine (T.existsUnique_tendsto_cusp (fun _ => exists_isPreconnected_comap_quadBody e) hL
      (tendsto_cocompact_of_tendsto (m := h (Φ e))
        ((apply_mem_iff_of_image_marked hM _).2 (hQ.apply_mem_marked_of_mem_quadCorners he))
        ?_)).exists
    simp only [hLp]
    exact ((hcont e (sq_add_sq_of_mem_quadCorners he).le).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_comap, Eventually.of_forall fun q => q.2.1⟩))
  have : Nonempty C := ⟨T.exists_three.choose⟩
  choose! cu hcu using hex
  refine ⟨cu, fun c hc h0 h1 hm => ?_⟩
  let d : Ioo (0 : ℝ) 1 → quadBody := fun t => ⟨c t, hm t.2⟩
  have hd : ∀ x : ℝ, Tendsto d (comap Subtype.val (𝓝 x)) (comap Subtype.val (𝓝 (c x))) :=
    fun x => tendsto_comap_iff.2 ((hc.tendsto x).comp tendsto_comap)
  exact ⟨L ∘ d, hL.comp ((hc.comp continuous_subtype_val).subtype_mk _),
    fun t => congrArg Subtype.val (hLp (d t)), (hcu _ h0).comp (hd 0), (hcu _ h1).comp (hd 1)⟩

end IdealTriangulation.IsSmoothQuad

/-- **The pair of cusps of an ideal arc depends only on the open arc.** -/
theorem IdealArc.exists_smul_pair_eq [T2Space S] [CompactSpace S]
    (hM : h '' (X.marked : Set X.carrier) = ↑M) (T : FareySet.IdealTriangulation G p cusp ι)
    (e : IdealArc X) {ψ : ℝ → X.carrier} (hψ : ContinuousOn ψ (Icc 0 1))
    (h0 : ψ 0 ∈ X.marked) (h1 : ψ 1 ∈ X.marked) (hinj : InjOn ψ (Ioo 0 1))
    (himg : ψ '' Ioo (0 : ℝ) 1 = e.inner) {u u' : Ioo (0 : ℝ) 1 → E} {a b a' b' : C}
    (hu : IsLiftedArc p cusp (fun t : I => h (e t)) u a b)
    (hu' : IsLiftedArc p cusp (fun t : I => h (ψ t)) u' a' b') :
    ∃ g : G, Sym2.map (fun x => g • x) s(a, b) = s(a', b') := by
  have hmem : ∀ {x}, x ∈ X.marked → h x ∈ M := fun hx => (apply_mem_iff_of_image_marked hM _).2 hx
  have hr : ∀ τ : ℝ → X.carrier,
      range (fun t : I => h (τ t)) = h '' (τ '' Icc (0 : ℝ) 1) := fun τ => by
    rw [image_image, image_eq_range]
  exact T.exists_smul_eq_of_range_eq M.finite_toSet
    (h.continuous.comp (continuousOn_iff_continuous_domRestrict.1 e.continuousOn))
    (h.continuous.comp (continuousOn_iff_continuous_domRestrict.1 hψ))
    (hmem e.zero_mem) (hmem e.one_mem) (hmem h0) (hmem h1)
    (fun s t q => Subtype.ext (e.injOn s.2 t.2 (h.injective q)))
    (fun s t q => Subtype.ext (hinj s.2 t.2 (h.injective q)))
    (by
      show range (fun t : I => h (e t)) = range fun t : I => h (ψ t)
      rw [hr, hr, image_Icc_eq_closure_image_Ioo e.continuousOn,
        image_Icc_eq_closure_image_Ioo hψ, himg]
      rfl) hu hu'

end Canon

end
