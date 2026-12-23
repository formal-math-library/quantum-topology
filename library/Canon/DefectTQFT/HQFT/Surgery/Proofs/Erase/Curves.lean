/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Erase.Slots
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Erase.Sphere
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Erase.Viewed
import Canon.Lemmas.Knot.Stereographic

/-!
# Curves in the pages of a drawing and of that of its kept strands

In a presentation without link a point of a page about the angle `0` above or below the line of
the slots misses the graph.  So a curve of such a page of the drawing of the kept strands, pulled
back by the diffeomorphism of the sphere, can be moved along segments to a curve of the whole
drawing wherever both stay below the line or the two agree.

## Main results

* `ShortProofs.SurgeryHQFT.im_eq_zero_of_mem_support`: the graph in the pages about the angle `0`.
* `ShortProofs.SurgeryHQFT.exists_pullback_square`: the segments to the curve pulled back.
* `ShortProofs.SurgeryHQFT.homotopic_of_square`, `homotopic_loop_of_trans`: their paths.
-/

open Set Function CategoryTheory TensorCat DefectTQFT HQFT Braid Braid.ClosedBraid
open FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

/-- Points of the pages of a drawing left of the axis are told apart by place and angle. -/
theorem spacePoint_eq_spacePoint {n : ℕ} {p q : ℂ} {θ θ' : ℝ} (hp : p.re < n) (hq : q.re < n)
    (h : spacePoint n p θ = spacePoint n q θ') :
    p = q ∧ ∃ m : ℤ, θ = θ' + m * (2 * Real.pi) := by
  obtain ⟨e, m, hm⟩ := cyl_eq_cyl (p := pagePos n p) (p' := pagePos n q)
    (by simp only [pagePos]; linarith) (by simp only [pagePos]; linarith) h
  exact ⟨pagePos_injective n e, m, by linarith⟩

/-- Homotopic paths after a common tail are homotopic. -/
theorem homotopic_loop_of_trans {X : Type*} [TopologicalSpace X] {x a a' b b' : X} (ha : a = x)
    (ha' : a' = x) (e : b = b') {q₁ : Path x a} {q : Path x a'} {h : Path a b} {h' : Path a' b'}
    (h1 : (((Path.refl x).cast rfl ha).trans h).Homotopic
      ((((Path.refl x).cast rfl ha').trans h').cast rfl e))
    (h2 : (q₁.trans h).Homotopic ((q.trans h').cast rfl e)) :
    (q₁.cast rfl ha.symm).Homotopic (q.cast rfl ha'.symm) := by
  subst ha ha' e
  simp only [Path.cast_rfl_rfl] at h1 h2 ⊢
  have hh : h.Homotopic h' := (Path.Homotopic.symm ⟨Path.Homotopy.reflTrans h⟩).trans
    (h1.trans ⟨Path.Homotopy.reflTrans h'⟩)
  refine (Path.Homotopic.symm ⟨Path.Homotopy.transRefl q₁⟩).trans ?_
  refine ((Path.Homotopic.refl q₁).hcomp ⟨Path.Homotopy.reflTransSymm h⟩).trans ?_
  refine (Path.Homotopic.symm ⟨Path.Homotopy.transAssoc q₁ h h.symm⟩).trans ?_
  refine (h2.hcomp hh.symm₂).trans ?_
  refine (Path.Homotopic.trans ⟨Path.Homotopy.transAssoc q h' h'.symm⟩ ?_)
  exact ((Path.Homotopic.refl q).hcomp (Path.Homotopic.symm ⟨Path.Homotopy.reflTransSymm h'⟩)).trans
    ⟨Path.Homotopy.transRefl q⟩

/-- The images of the sides of a square whose ends are constant are homotopic paths. -/
theorem homotopic_of_square {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] (g : C(M, X))
    (F : C(I × I, M)) {x y : X} (h0 : ∀ u, g (F (u, 0)) = x) (h1 : ∀ u, g (F (u, 1)) = y)
    (p p' : Path x y) (hp : ∀ s, p s = g (F (0, s))) (hp' : ∀ s, p' s = g (F (1, s))) :
    p.Homotopic p' :=
  ⟨{ toFun := fun z => g (F z)
     continuous_toFun := g.continuous.comp F.continuous
     map_zero_left := fun s => (hp s).symm
     map_one_left := fun s => (hp' s).symm
     prop' := fun u s hs => by
       rcases hs with rfl | rfl
       · exact (h0 u).trans p.source.symm
       · exact (h1 u).trans p.target.symm }⟩

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {Pu : Filling S φ}
  (Q : SurgeryPresentation Pu) (hQ : Q.components = 0)

include hQ in
/-- Without a link the surgery map is continuous and one to one. -/
theorem continuous_injective_surgery : Continuous Q.surgery ∧ Injective Q.surgery := by
  have he : IsEmpty (Fin Q.components) := hQ ▸ inferInstance
  have hcompl : ∀ y, y ∈ Q.link.toSphere.complement := fun y => by
    rw [Knot.Link.mem_complement]
    exact fun i => isEmptyElim i
  obtain ⟨_, -, _, _, _, hemb, -⟩ := Q.isSurgeryMap
  exact ⟨hemb.continuous.comp (continuous_id.subtype_mk hcompl), fun y y' h =>
    congrArg Subtype.val (hemb.injective (a₁ := ⟨y, hcompl y⟩) (a₂ := ⟨y', hcompl y'⟩) h)⟩

include hQ in
/-- **About the angle `0` the graph lies on the line of the slots.** -/
theorem im_eq_zero_of_mem_support {q : ℂ} (hq : q.re < Q.slots) {θ : ℝ} (hθ : |θ| ≤ Real.pi / 2)
    (h : Q.surgery (Knot.stereoInv (spacePoint Q.slots q θ)) ∈ Pu.graph.support) : q.im = 0 := by
  have hinj : ∀ {y}, Q.surgery (Knot.stereoInv (spacePoint Q.slots q θ)) =
      Q.surgery (Knot.stereoInv y) → spacePoint Q.slots q θ = y := fun e =>
    Knot.stereoInv_injective ((continuous_injective_surgery Q hQ).2 e)
  rcases h with h | h <;> simp only [mem_iUnion, mem_image] at h <;>
    obtain ⟨c, ⟨s, t, z⟩, hp, e⟩ := h
  · obtain ⟨hs, ht, rfl : z = 0⟩ := hp
    have hb : (s, t, (0 : ℝ)) ∈ box := ⟨hs, ht, by norm_num, by norm_num⟩
    have hlt : (Pu.firstSlot Q.segments c : ℝ) + Pu.graph.size c ≤ Q.slots := by
      have hsz := Pu.graph.size_pos c
      have := Q.slot_eq ⟨c, Pu.graph.size c - 1, by omega⟩
      have := (Q.slot ⟨c, Pu.graph.size c - 1, by omega⟩).isLt
      simp only at *
      exact_mod_cast (show Pu.firstSlot Q.segments c + Pu.graph.size c ≤ Q.slots by omega)
    have hsz : (1 : ℝ) ≤ Pu.graph.size c := by exact_mod_cast Pu.graph.size_pos c
    have e' := hinj (e.symm.trans (Q.coupon_eq c _ hb))
    simp only [drawnCoupon] at e'
    obtain ⟨rfl, -⟩ := spacePoint_eq_spacePoint hq (by simp; nlinarith [hs.1, hs.2]) e'
    simp
  · obtain ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩ := hp
    have hb : ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ box :=
      ⟨⟨by norm_num, by norm_num⟩, ht, by norm_num, by norm_num⟩
    have e' := hinj (e.symm.trans (Q.arc_eq c _ hb))
    simp only [drawnArc] at e'
    have hre := (Exact.drawnPoint_re_mem Q.word (Q.slot c)
      (drawnAngle (Q.turns c) (1 - t))).2
    obtain ⟨rfl, m, hm⟩ := spacePoint_eq_spacePoint hq (by simp; linarith) e'
    have hpt : drawnPoint Q.word (Q.slot c) (drawnAngle (Q.turns c) (1 - t)) =
        ((((strandPerm Q.word ^ (-m)) (Q.slot c)).val : ℕ) : ℂ) := by
      rw [show drawnAngle (Q.turns c) (1 - t) = θ + ((-m : ℤ) : ℝ) * (2 * Real.pi) by
        push_cast; linarith, Exact.drawnPoint_add_int_mul, Exact.drawnPoint_of_abs_le _ _ hθ]
    simp [hpt]

variable {K : Fin Q.slots → Bool} {n' : ℕ}
  (Ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

include hQ in
/-- **The segments to a curve pulled back.**  A curve `c` of the page at `θ` of the drawing of the
kept strands is the image of a curve, and the segments from `c₀` to this curve miss the graph,
where both stay below the line of the slots or `c₀` is that curve. -/
theorem exists_pullback_square {θ : ℝ} (hθ : |θ| ≤ Real.pi / 2)
    (hpage : ∀ z : ℂ, z.re < n' → ∃ q : ℂ, q.re < Q.slots ∧ q.im = z.im ∧
      Ξ (Knot.stereoInv (spacePoint Q.slots q θ)) = Knot.stereoInv (spacePoint n' z θ))
    {c₀ c : ℝ → ℂ} (hc₀ : Continuous c₀) (hc : Continuous c)
    (hre₀ : ∀ s ∈ I, (c₀ s).re < Q.slots) (hre : ∀ s ∈ I, (c s).re < n')
    (hmiss : ∀ s ∈ I, Q.surgery (Knot.stereoInv (spacePoint Q.slots (c₀ s) θ)) ∈
      Pu.graph.supportᶜ)
    (hgood : ∀ s ∈ I, (c₀ s).im < 0 ∧ (c s).im < 0 ∨
      Ξ (Knot.stereoInv (spacePoint Q.slots (c₀ s) θ)) = Knot.stereoInv (spacePoint n' (c s) θ)) :
    ∃ (l : ℝ → EuclideanSpace ℝ (Fin 3)) (F : C(I × I, ↥Pu.graph.supportᶜ)) (q : ℝ → ℂ),
      Continuous l ∧
      (∀ s : I, l s = spacePoint Q.slots (q s) θ ∧ (q s).im = (c s).im ∧
        Ξ (Knot.stereoInv (l s)) = Knot.stereoInv (spacePoint n' (c s) θ) ∧
        (Ξ (Knot.stereoInv (spacePoint Q.slots (c₀ s) θ)) =
          Knot.stereoInv (spacePoint n' (c s) θ) → q s = c₀ s)) ∧
      ∀ u s : I, (F (u, s) : Pu.bare.W) = Q.surgery (Knot.stereoInv
        (spacePoint Q.slots ((1 - (u : ℝ)) • c₀ s + (u : ℝ) • q s) θ)) := by
  let π : ℝ → I := Set.projIcc 0 1 zero_le_one
  have hπ : Continuous π := continuous_projIcc
  let y : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun s =>
    Ξ.symm (Knot.stereoInv (spacePoint n' (c (π s)) θ))
  have hy : Continuous y := by
    refine Ξ.symm.continuous.comp (Knot.continuous_stereoInv.comp ?_)
    unfold spacePoint cyl pagePos
    fun_prop
  choose qf hqre hqim hqΞ using fun s : ℝ => hpage (c (π s)) (hre _ (π s).2)
  have hyq : ∀ s, y s = Knot.stereoInv (spacePoint Q.slots (qf s) θ) := fun s => by
    simp only [y, ← hqΞ s, Diffeomorph.symm_apply_apply]
  let l : ℝ → EuclideanSpace ℝ (Fin 3) := fun s =>
    Knot.stereoProj (y s : EuclideanSpace ℝ (Fin 4))
  have hl : ∀ s, l s = spacePoint Q.slots (qf s) θ := fun s => by
    simp only [l, hyq, Knot.stereoProj_stereoInv]
  have hlc : Continuous l := continuous_iff_continuousAt.2 fun s => by
    refine ContinuousAt.comp (g := Knot.stereoProj) ?_
      (continuous_subtype_val.comp hy).continuousAt
    refine (Knot.differentiableAt_stereoProj ?_).continuousAt
    simp only [hyq]
    exact Knot.stereoInv_apply_three_ne_one _
  let q : ℝ → ℂ := fun s => ⟨(Q.slots : ℝ) - (l s 0 * Real.cos θ + l s 1 * Real.sin θ), -l s 2⟩
  have hqq : ∀ s, q s = qf s := fun s => by
    refine Complex.ext ?_ ?_ <;> simp [q, hl, spacePoint, cyl, pagePos]
    linear_combination (-((Q.slots : ℝ) - (qf s).re)) * Real.cos_sq_add_sin_sq θ
  have hqc : Continuous q := by
    have e : q = fun s => (((Q.slots : ℝ) - (l s 0 * Real.cos θ + l s 1 * Real.sin θ) : ℝ) : ℂ) +
        ((-l s 2 : ℝ) : ℂ) * Complex.I := funext fun s => by
      refine Complex.ext ?_ ?_
      · simp only [q, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      · simp only [q, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
    rw [e]
    fun_prop
  have hπI : ∀ s : I, π s = s := fun s => Set.projIcc_val zero_le_one s
  have hsame : ∀ s : I, Ξ (Knot.stereoInv (spacePoint Q.slots (c₀ s) θ)) =
      Knot.stereoInv (spacePoint n' (c s) θ) → q s = c₀ s := fun s e => by
    have e' := hqΞ s
    rw [hπI, ← e] at e'
    rw [hqq]
    exact (spacePoint_eq_spacePoint (hqre _) (hre₀ _ s.2)
      (Knot.stereoInv_injective (Ξ.injective e'))).1
  have hfree : ∀ u s : I, Q.surgery (Knot.stereoInv (spacePoint Q.slots
      ((1 - (u : ℝ)) • c₀ s + (u : ℝ) • q s) θ)) ∈ Pu.graph.supportᶜ := fun u s => by
    rcases hgood s s.2 with h | h
    · intro hmem
      have hqi : (q s).im = (c s).im := by rw [hqq, hqim, hπI]
      have hre' : ((1 - (u : ℝ)) • c₀ s + (u : ℝ) • q s).re < Q.slots := by
        simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
        have h1 := hqre s
        rw [← hqq] at h1
        rcases u.2.1.eq_or_lt with hu | hu
        · rw [← hu]; linarith [hre₀ s s.2]
        · nlinarith [hre₀ s s.2, u.2.2]
      have h0 := im_eq_zero_of_mem_support Q hQ hre' hθ hmem
      simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, hqi] at h0
      rcases u.2.1.eq_or_lt with hu | hu
      · rw [← hu] at h0; linarith [h.1]
      · nlinarith [h.1, h.2, u.2.2]
    · rw [hsame s h, ← add_smul, sub_add_cancel, one_smul]
      exact hmiss s s.2
  refine ⟨l, ⟨fun z => ⟨_, hfree z.1 z.2⟩, ?_⟩, q, hlc, fun s => ⟨?_, ?_, ?_, hsame s⟩,
    fun u s => rfl⟩
  · refine Continuous.subtype_mk ((continuous_injective_surgery Q hQ).1.comp
      (Knot.continuous_stereoInv.comp ?_)) _
    unfold spacePoint cyl pagePos
    fun_prop
  · rw [hqq, hl]
  · rw [hqq, hqim, hπI]
  · rw [hl, hqΞ, hπI]

end ShortProofs.SurgeryHQFT
