/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Recognition.Basic
import Canon.Lemmas.Skein.MullerBasisProof.Corners.CornerCurve
import Canon.Lemmas.Skein.MullerBasisProof.Corners.Cusps
import Canon.Lemmas.Skein.MullerBasisProof.Straighten.ArcMove
import Canon.Lemmas.Surface.NormalRealisation.Defs

/-!
# The arcs around a cusp

A path is *around* the cusp which a boundary side leaves when it is homotopic with fixed ends to
a path around the fan of this cusp.  An embedded arc which is around a cusp, in one of its two
directions, is a corner curve at the cusp, and a corner curve is around some cusp.

## Main definitions

* `Surface.IdealRealization.IsAroundCusp`: the paths around a cusp.

## Main statements

* `Surface.IdealRealization.IsAroundCusp.of_homotopic`: it is kept by homotopies with fixed
  ends.
* `Surface.IdealRealization.IsAroundCusp.isCornerCurveAt`: arcs around a cusp are corner curves.
* `Surface.IdealRealization.exists_isAroundCusp_of_isCornerCurveAt`: corner curves are around
  cusps.
* `Surface.IdealRealization.exists_forall_isAroundCusp`: one chart, one cusp.
-/

open scoped Manifold Topology unitInterval
open Set Skein Skein.MullerSmoothing Skein.PuncturedHalfPlane

noncomputable section

namespace Surface.IdealRealization

open ClosurePattern IdealTriangulation

universe u v

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E} [Finite F] [hs : Fact (SideLeTwo side)]

/-- The path `g` on `[0, 1]` is homotopic with fixed ends to a path around the fan of the cusp
which the boundary side `b` leaves, read from this side. -/
def IsAroundCusp (b : BoundarySide side) (g : ℝ → IdealRealization side) : Prop :=
  ∃ (c₀ : (F ⊕ F) × Fin 3) (n : ℕ) (a : ℕ → F) (k : ℕ → Fin 3)
    (g' : ℝ → IdealRealization side) (h₁ h₂ : C(I, IdealRealization side)),
    IsBoundaryFan hs.out c₀ n a k ∧ (a 0, k 0) = b.1 ∧ IsFanPath side n a k g' ∧
      (∀ s : I, h₁ s = g' s) ∧ (∀ s : I, h₂ s = g s) ∧ h₁.HomotopicRel h₂ {0, 1}

omit [Finite F] hs in
/-- Homotopic paths with fixed ends give homotopic paths read from either end. -/
theorem exists_homotopicRel_arcEnd {m : ℕ} {γ γ' : Fin m → ℝ → IdealRealization side}
    (q : Fin m × Bool) (h : HomotopicRelEnds (γ q.1) (γ' q.1)) :
    ∃ k₀ k₁ : C(I, IdealRealization side), (∀ s : I, k₀ s = arcEnd γ q s) ∧
      (∀ s : I, k₁ s = arcEnd γ' q s) ∧ k₀.HomotopicRel k₁ {0, 1} := by
  obtain ⟨G, hG, hG0, hG1, hGe⟩ := h
  have harc : ∀ s : I, (if q.2 then 1 - (s : ℝ) else s) ∈ Icc (0 : ℝ) 1 := by
    intro s
    split_ifs
    · exact ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
    · exact s.2
  have hcont : ∀ u : ℝ, Continuous fun s : I => G (u, if q.2 then 1 - (s : ℝ) else s) := fun u =>
    hG.comp_continuous (continuous_const.prodMk (Continuous.if_const _ (by fun_prop) (by fun_prop)))
      fun s => ⟨mem_univ _, harc s⟩
  refine ⟨⟨_, hcont 0⟩, ⟨_, hcont 1⟩, fun s => hG0 _ (harc s), fun s => hG1 _ (harc s),
    ⟨{ toFun := fun p : I × I => G ((p.1 : ℝ), if q.2 then 1 - (p.2 : ℝ) else p.2)
       continuous_toFun := hG.comp_continuous
          ((continuous_subtype_val.comp continuous_fst).prodMk
            (Continuous.if_const _ (by fun_prop) (by fun_prop))) fun p => ⟨mem_univ _, harc p.2⟩
       map_zero_left := fun s => by simp
       map_one_left := fun s => by simp
       prop' := fun u s hs => ?_ }⟩⟩
  change G ((u : ℝ), if q.2 then 1 - (s : ℝ) else s) = G ((0 : ℝ), if q.2 then 1 - (s : ℝ) else s)
  rcases hs with rfl | rfl <;> split_ifs <;> simp [hGe]

/-- Being around a cusp is kept by homotopies with fixed ends. -/
theorem IsAroundCusp.of_homotopic {b : BoundarySide side} {g g₁ : ℝ → IdealRealization side}
    (h : IsAroundCusp b g) {k₀ k₁ : C(I, IdealRealization side)} (e₀ : ∀ s : I, k₀ s = g s)
    (e₁ : ∀ s : I, k₁ s = g₁ s) (hh : k₀.HomotopicRel k₁ {0, 1}) : IsAroundCusp b g₁ := by
  obtain ⟨c₀, n, a, k, g', h₁, h₂, hfan, hb, hg', i₁, i₂, hh'⟩ := h
  obtain rfl : h₂ = k₀ := ContinuousMap.ext fun s => (i₂ s).trans (e₀ s).symm
  exact ⟨c₀, n, a, k, g', h₁, k₁, hfan, hb, hg', i₁, e₁, hh'.trans hh⟩

/-- Being around a cusp depends only on the homotopy class of the arc with fixed ends. -/
theorem isAroundCusp_arcEnd_iff {m : ℕ} {γ γ' : Fin m → ℝ → IdealRealization side}
    (b : BoundarySide side) (q : Fin m × Bool) (h : HomotopicRelEnds (γ q.1) (γ' q.1)) :
    IsAroundCusp b (arcEnd γ q) ↔ IsAroundCusp b (arcEnd γ' q) := by
  obtain ⟨k₀, k₁, e₀, e₁, hh⟩ := exists_homotopicRel_arcEnd q h
  exact ⟨fun H => H.of_homotopic e₀ e₁ hh, fun H => H.of_homotopic e₁ e₀ hh.symm⟩

/-- A path around a cusp starts on the side which leaves it. -/
theorem IsAroundCusp.mem_sideSet {b : BoundarySide side} {g : ℝ → IdealRealization side}
    (h : IsAroundCusp b g) : g 0 ∈ ClosurePattern.sideSet b := by
  obtain ⟨c₀, n, a, k, g', h₁, h₂, hfan, hb, ⟨t, x, hch, -, hx0, -⟩, i₁, i₂, ⟨H⟩⟩ := h
  have e : h₂ 0 = h₁ 0 := (H.apply_one 0).symm.trans (H.eq_fst 1 (Or.inl rfl))
  rw [i₁, i₂, Icc.coe_zero] at e
  refine ⟨x 0 0, ?_, ?_⟩
  · rw [← (Prod.mk.inj hb).2]
    exact hx0
  · rw [e, hch.eq_mk 0 (Nat.zero_le _) 0 ⟨hch.start.le, (hch.time_mem (by omega)).1⟩,
      ← (Prod.mk.inj hb).1]

variable [Nonempty F] {c : ℝ} {ψ : EuclideanHalfSpace 2 → IdealRealization side}

/-- A chart at the cusp which a boundary side leaves is a corner chart. -/
theorem IsCuspCorner.isCornerChart {f : F} {k : Fin 3} (h : IsCuspCorner f k c ψ)
    (hb : IsBoundarySide side f k) (hc : 0 < c) (hc' : c ≤ 1 / 16) :
    IsCornerChart (𝓡∂ 2) ψ :=
  ⟨(h.contMDiffOn hb hc.le).continuousOn, h.isClosedEmbedding hb hc hc',
    fun _ hx => h.mem_boundary_iff hb hc hx⟩

/-- **An embedded arc around a cusp is a corner curve at the cusp.** -/
theorem IsAroundCusp.isCornerCurveAt {b : BoundarySide side} {m : ℕ}
    {γ : Fin m → ℝ → IdealRealization side} {q : Fin m × Bool}
    (h : IsAroundCusp b (arcEnd γ q)) (hψ : IsCuspCorner b.1.1 b.1.2 c ψ) (hc : 0 < c)
    (hc' : c ≤ 1 / 16) (hγ : ContinuousOn (γ q.1) (Icc 0 1)) (hγi : InjOn (γ q.1) (Icc 0 1))
    (hγb : ∀ s ∈ Icc (0 : ℝ) 1,
      (γ q.1 s ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ s = 0 ∨ s = 1)) :
    IsCornerCurveAt (𝓡∂ 2) ψ (γ q.1 '' Icc 0 1) := by
  obtain ⟨c₀, n, a, k, g', h₁, h₂, hfan, hb, hg', i₁, i₂, hh⟩ := h
  obtain ⟨j, d⟩ := q
  have harc : MapsTo (fun s : ℝ => if d then 1 - s else s) (Icc 0 1) (Icc 0 1) := by
    intro s hs
    dsimp only
    split_ifs
    · exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · exact hs
  have himg : arcEnd γ (j, d) '' Icc 0 1 = γ j '' Icc 0 1 := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨_, harc hs, rfl⟩
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨_, harc hs, ?_⟩
      cases d <;> simp [arcEnd]
  rw [← himg]
  obtain ⟨e1, e2⟩ := Prod.mk.inj hb
  refine isCornerCurveAt_of_homotopicRel_fanPath hfan (e1 ▸ e2 ▸ hψ) hc hc'
    (hγ.comp (by cases d <;> simp <;> fun_prop) harc)
    (hγi.comp (fun s _ s' _ e => by cases d <;> simp_all) harc) (fun s hs => ?_) hg'
    i₂ i₁ hh.symm
  refine (hγb _ (harc hs)).trans ?_
  cases d <;> simp <;> constructor <;> rintro (h | h) <;>
    first | exact Or.inl (by linarith) | exact Or.inr (by linarith)

/-- **A corner curve is around some cusp.** -/
theorem exists_isAroundCusp_of_isCornerCurveAt (hsurj : ∀ e : E, ∃ f k, side f k = e) {m : ℕ}
    {γ : Fin m → ℝ → IdealRealization side} {j : Fin m}
    (h : IsCornerCurveAt (𝓡∂ 2) ψ (γ j '' Icc 0 1)) (hγ : ContinuousOn (γ j) (Icc 0 1))
    (hγi : InjOn (γ j) (Icc 0 1))
    (hγb : ∀ s ∈ Icc (0 : ℝ) 1,
      (γ j s ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ s = 0 ∨ s = 1)) :
    ∃ (b : BoundarySide side) (d : Bool), IsAroundCusp b (arcEnd γ (j, d)) ∧
      ∃ (c₀ : (F ⊕ F) × Fin 3) (n : ℕ) (a : ℕ → F) (k : ℕ → Fin 3)
        (ψ' : EuclideanHalfSpace 2 → IdealRealization side) (f : F) (i : Fin 3),
        IsBoundaryFan hs.out c₀ n a k ∧ (a 0, k 0) = b.1 ∧ c₀ = (Sum.inl f, i) ∧
        IsCornerChart (𝓡∂ 2) ψ' ∧
        (∀ᶠ x in 𝓝[≠] (0 : EuclideanHalfSpace 2), ψ' x ∈ ψ '' (standardHalfDisc \ {0})) ∧
        ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ x : EuclideanHalfSpace 2,
          x ≠ 0 → x.1 0 < δ → |x.1 1| < δ →
            ‖bCuspMapC hs.out (ψ' x) - bCuspCentre hs.out (Sum.inl f, i)‖ < ρ := by
  have := (IdealTriangulation.ofSide side hsurj hs.out).t2Space
  obtain ⟨ψ', hψ', hnear, himg⟩ := h
  obtain ⟨f, i, n, a, k, τ, -, hlim, hfan, hτ, hp⟩ := exists_fanPath_of_isCornerChart hsurj hψ'
  -- the standard curve in the direction `τ`
  set w : ℝ → IdealRealization side := fun t => ψ' (arch (fun t => 2 * t - 1) (τ t)) with hw
  have hτc : Continuous τ := by rcases hτ with rfl | rfl <;> fun_prop
  have hτm : ∀ t ∈ Icc (0 : ℝ) 1, τ t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    rcases hτ with rfl | rfl
    · exact ht
    · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hwc : Continuous fun t : I => w t := by
    refine hψ'.1.comp_continuous ?_ fun t => arch_ne_zero _
    exact (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by
      fin_cases j <;> simp <;> fun_prop)).subtype_mk _ : Continuous (arch fun t : ℝ => 2 * t - 1))
        |>.comp (hτc.comp continuous_subtype_val)
  -- the parameters of its points on the arc
  let e : C(I, IdealRealization side) :=
    ⟨fun s => γ j s, hγ.comp_continuous continuous_subtype_val fun s => s.2⟩
  have hei : Function.Injective e := fun s s' hs => Subtype.ext (hγi s.2 s'.2 hs)
  have hee : Topology.IsEmbedding e := (e.continuous.isClosedEmbedding hei).isEmbedding
  have hmem : ∀ t : I, w t ∈ range e := fun t => by
    obtain ⟨s, hs, hse⟩ := himg.subset ⟨_, by
      rw [TwoPunctures.cornerCurve_eq_image_arch]
      exact ⟨τ t, hτm _ t.2, rfl⟩, rfl⟩
    exact ⟨⟨s, hs⟩, hse⟩
  choose φ hφ using hmem
  have hφc : Continuous φ := hee.continuous_iff.2 (hwc.congr fun t => (hφ t).symm)
  have hφb : ∀ t : I, t = 0 ∨ t = 1 → φ t = 0 ∨ φ t = 1 := fun t ht => by
    have hb : e (φ t) ∈ (𝓡∂ 2).boundary (IdealRealization side) := by
      rw [hφ]
      refine (hψ'.2.2 _ (arch_ne_zero _)).2 ?_
      rw [arch_val_zero]
      rcases hτ with rfl | rfl <;> rcases ht with rfl | rfl <;> simp
    exact ((hγb _ (φ t).2).1 hb).imp Subtype.ext Subtype.ext
  have hφne : φ 0 ≠ φ 1 := fun he => by
    have e1 : w (0 : I) = w (1 : I) := by rw [← hφ, ← hφ, he]
    have hstd : ∀ t : I, arch (fun t => 2 * t - 1) (τ t) ∈ standardHalfDisc \ {0} := fun t =>
      ⟨arch_mem_standardHalfDisc (hτm _ t.2), arch_ne_zero _⟩
    have e2 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) (congrArg Subtype.val
      (hψ'.2.1.injective (a₁ := ⟨_, hstd 0⟩) (a₂ := ⟨_, hstd 1⟩) e1))
    rcases hτ with rfl | rfl <;> norm_num [arch_val_one] at e2
  -- the end at which it starts
  obtain ⟨d, hd0, hd1⟩ : ∃ d : Bool, (φ 0 : ℝ) = (if d then 1 else 0) ∧
      (φ 1 : ℝ) = (if d then 0 else 1) := by
    rcases hφb 0 (Or.inl rfl) with h0 | h0 <;> rcases hφb 1 (Or.inr rfl) with h1 | h1
    · exact absurd (h0.trans h1.symm) hφne
    · exact ⟨false, by simp [h0], by simp [h1]⟩
    · exact ⟨true, by simp [h0], by simp [h1]⟩
    · exact absurd (h0.trans h1.symm) hφne
  refine ⟨⟨(a 0, k 0), hfan.first⟩, d, ?_⟩
  have harc : ∀ s : I, (if d then 1 - (s : ℝ) else s) ∈ Icc (0 : ℝ) 1 := by
    intro s
    split_ifs
    · exact ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
    · exact s.2
  let φ' : I → I := fun t => if d then σ (φ t) else φ t
  have hφ'c : Continuous φ' := by cases d <;> simp [φ'] <;> fun_prop
  have hφ'0 : φ' 0 = 0 := by cases d <;> simp [φ'] <;> exact Subtype.ext (by simp_all)
  have hφ'1 : φ' 1 = 1 := by cases d <;> simp [φ'] <;> exact Subtype.ext (by simp_all)
  let c₁ : Path (arcEnd γ (j, d) 0) (arcEnd γ (j, d) 1) :=
    ⟨⟨fun s : I => arcEnd γ (j, d) s, hγ.comp_continuous
      (Continuous.if_const _ (by fun_prop) (by fun_prop)) harc⟩, rfl, rfl⟩
  let p : Path (arcEnd γ (j, d) 0) (arcEnd γ (j, d) 1) := c₁.reparam φ' hφ'c hφ'0 hφ'1
  have hpw : ∀ t : I, p t = ψ' (arch (fun t => 2 * t - 1) (τ t)) := fun t => by
    change γ j (if d then 1 - ((φ' t : I) : ℝ) else (φ' t : I)) = _
    rw [show ψ' (arch (fun t => 2 * t - 1) (τ t)) = w t from rfl, ← hφ t]
    cases d <;> simp [φ', e]
  obtain ⟨g, hg, hpg⟩ := hp p hpw
  exact ⟨⟨_, n, a, k, g.extend, g.toContinuousMap, c₁.toContinuousMap, hfan, rfl, hg,
    fun s => (Path.extend_extends' g s).symm, fun s => rfl,
    (Path.Homotopic.trans hpg.symm ⟨(Path.Homotopy.reparam c₁ φ' hφ'c hφ'0 hφ'1).symm⟩)⟩,
    _, n, a, k, ψ', f, i, hfan, rfl, rfl, hψ', hnear, hlim⟩

/-- **The corner curves at one chart are around one cusp.** -/
theorem exists_forall_isAroundCusp (hsurj : ∀ e : E, ∃ f k, side f k = e)
    (hψ : IsCornerChart (𝓡∂ 2) ψ) :
    ∃ b : BoundarySide side, ∀ {m : ℕ} {γ : Fin m → ℝ → IdealRealization side} {j : Fin m},
      IsCornerCurveAt (𝓡∂ 2) ψ (γ j '' Icc 0 1) → ContinuousOn (γ j) (Icc 0 1) →
      InjOn (γ j) (Icc 0 1) → (∀ s ∈ Icc (0 : ℝ) 1,
        (γ j s ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ s = 0 ∨ s = 1)) →
      ∃ d : Bool, IsAroundCusp b (arcEnd γ (j, d)) := by
  obtain ⟨f, i, n, a, k, τ, -, hlim, hfan, -, -⟩ := exists_fanPath_of_isCornerChart hsurj hψ
  refine ⟨⟨(a 0, k 0), hfan.first⟩, fun {m γ j} h hγ hγi hγb => ?_⟩
  obtain ⟨b, d, hd, c₀, n', a', k', ψ', f', i', hfan', hb, rfl, hψ', hnear, hlim'⟩ :=
    exists_isAroundCusp_of_isCornerCurveAt hsurj h hγ hγi hγb
  refine ⟨d, ?_⟩
  obtain ⟨-, heq⟩ := hfan.eq_of_base_eq hfan' hfan.pos hfan'.pos (by
    rw [hfan.base_eq 0 hfan.pos, hfan'.base_eq 0 hfan'.pos]
    exact base_eq_of_eventually_mem hψ hψ' hnear hlim hlim')
  rwa [show (⟨(a 0, k 0), hfan.first⟩ : BoundarySide side) = b from Subtype.ext
    ((Prod.ext (heq 0 hfan.pos).1 (heq 0 hfan.pos).2).trans hb)]

end Surface.IdealRealization
