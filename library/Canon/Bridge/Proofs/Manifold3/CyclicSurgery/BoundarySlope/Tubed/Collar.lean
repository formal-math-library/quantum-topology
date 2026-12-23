/-
The collar of a tubed surface whose straight surface is locally flat.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Tubed.Position
import Canon.Other.Proofs.Lemmas.Manifold.Bicollar.Sides
import Canon.Other.Proofs.Lemmas.Manifold.FlatSurface
import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides

/-!
# The collar of a tubed surface

In the chart about the torus the tubed surface is the zero set of `min h (-sin (num * b))`, with
the two sides where this is nonnegative and nonpositive, and one piecewise linear change of
coordinates flattens it at each of its corners.  So a tubed surface whose straight surface has
flat charts away from the torus is a locally flat two-sided surface, and has a collar with the
first piece below and the outer side above.

## Main results

* `CyclicSurgery.exists_sided_twoSidedCut`: a collar may be turned so that given sides are above
  and below.
* `CyclicSurgery.TubedPosition.isProperlyEmbeddedSurface_tubed`: the tubed surface is a surface.
* `CyclicSurgery.TubedPosition.exists_twoSidedCut`: the collar of the tubed surface.
-/

open Set Metric Topology Real

noncomputable section

namespace CyclicSurgery

/-- A collar with two open sides to which all its middle points adhere may be turned component by
component so that one side is above and the other below. -/
theorem exists_sided_twoSidedCut {X : Type*} [TopologicalSpace X] (C : Canon.TwoSidedCut X)
    {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hcov : C.surfaceᶜ ⊆ A ∪ B) (hSA : C.surface ⊆ closure A) (hSB : C.surface ⊆ closure B) :
    ∃ D : Canon.TwoSidedCut X, D.surface = C.surface ∧
      (∀ s t, 0 < t → D.collar (s, t) ∈ A) ∧ ∀ s t, t < 0 → D.collar (s, t) ∈ B := by
  have hoff : ∀ (s : C.surface) (t : ℝ), t ≠ 0 → C.collar (s, t) ∈ A ∪ B := fun s t ht =>
    hcov fun h => ht (congrArg Prod.snd (C.isOpenEmbedding.injective (C.collar_zero ⟨_, h⟩))).symm
  have hhalf : ∀ (s : C.surface) (I : Set ℝ), IsPreconnected I → (0 : ℝ) ∉ I → ∀ t₀ ∈ I,
      (C.collar (s, t₀) ∈ A → ∀ t ∈ I, C.collar (s, t) ∈ A) ∧
      (C.collar (s, t₀) ∈ B → ∀ t ∈ I, C.collar (s, t) ∈ B) := by
    intro s I hI h0 t₀ ht₀
    have hsub : (fun t => C.collar (s, t)) '' I ⊆ A ∪ B := by
      rintro _ ⟨t, ht, rfl⟩
      exact hoff s t fun h => h0 (h ▸ ht)
    have hcon := hI.image _ (C.isOpenEmbedding.continuous.comp (by fun_prop :
      Continuous fun t : ℝ => (s, t))).continuousOn
    rcases hcon.subset_or_subset hA hB hAB hsub with h | h
    · exact ⟨fun _ t ht => h ⟨t, ht, rfl⟩,
        fun hb => absurd hb (disjoint_left.1 hAB (h ⟨t₀, ht₀, rfl⟩))⟩
    · exact ⟨fun ha => absurd ha (disjoint_right.1 hAB (h ⟨t₀, ht₀, rfl⟩)),
        fun _ t ht => h ⟨t, ht, rfl⟩⟩
  let U : Set C.surface := {s | C.collar (s, 1) ∈ A}
  have hlevel : ∀ a : ℝ, Continuous fun s : C.surface => C.collar (s, a) := fun a =>
    C.isOpenEmbedding.continuous.comp (by fun_prop)
  have hU : IsClopen U := by
    refine ⟨⟨?_⟩, hA.preimage (hlevel 1)⟩
    have e : Uᶜ = {s | C.collar (s, 1) ∈ B} := ext fun s =>
      ⟨fun h => (hoff s 1 one_ne_zero).resolve_left h, fun h => disjoint_right.1 hAB h⟩
    rw [e]
    exact hB.preimage (hlevel 1)
  -- the two halves of a fibre lie on different sides
  have hsame : ∀ (P Q : Set X), IsOpen P → Disjoint P Q → C.surface ⊆ closure Q →
      (∀ x ∈ Q, x ∉ C.surface) → ∀ s, (∀ (s' : C.surface) (I : Set ℝ), IsPreconnected I →
        (0 : ℝ) ∉ I → ∀ t₀ ∈ I, C.collar (s', t₀) ∈ P → ∀ t ∈ I, C.collar (s', t) ∈ P) →
      C.collar (s, 1) ∈ P → C.collar (s, -1) ∈ P → False := by
    intro P Q hP hPQ hQ hQS s hprop h1 h2
    let V : Set C.surface := {s' | C.collar (s', 1) ∈ P} ∩ {s' | C.collar (s', -1) ∈ P}
    have hV : IsOpen V := (hP.preimage (hlevel 1)).inter (hP.preimage (hlevel (-1)))
    obtain ⟨_, ⟨⟨s', t⟩, ⟨⟨ha, hb⟩, -⟩, rfl⟩, hq⟩ := mem_closure_iff.1 (hQ s.2) _
      (C.isOpenEmbedding.isOpenMap _ (hV.prod isOpen_univ))
      ⟨(s, 0), ⟨⟨h1, h2⟩, trivial⟩, C.collar_zero s⟩
    rcases lt_trichotomy t 0 with h | h | h
    · exact disjoint_left.1 hPQ
        (hprop s' (Iio 0) isPreconnected_Iio (by simp) (-1) (by simp) hb t h) hq
    · subst h
      exact hQS _ hq (C.collar_zero s' ▸ s'.2)
    · exact disjoint_left.1 hPQ
        (hprop s' (Ioi 0) isPreconnected_Ioi (by simp) 1 (by simp) ha t h) hq
  have hnot : ∀ (P Q : Set X), IsOpen Q → Disjoint P Q → C.surface ⊆ closure P →
      ∀ x ∈ Q, x ∉ C.surface := fun P Q hQ hPQ hP x hx hxS => by
    obtain ⟨y, hyQ, hyP⟩ := mem_closure_iff.1 (hP hxS) Q hQ hx
    exact disjoint_left.1 hPQ hyP hyQ
  classical
  let ε : C.surface → ℝ := fun s => if s ∈ U then 1 else -1
  have hε : ∀ s, ε s * ε s = 1 := fun s => by
    simp only [ε]
    split_ifs <;> norm_num
  have hεc : Continuous ε := continuous_const.if (fun s hs => by
    rw [show frontier {x | x ∈ U} = ∅ from hU.frontier_eq] at hs
    exact hs.elim) continuous_const
  let h : C.surface × ℝ ≃ₜ C.surface × ℝ :=
    { toFun := fun z => (z.1, ε z.1 * z.2)
      invFun := fun z => (z.1, ε z.1 * z.2)
      left_inv := fun z => Prod.ext rfl (by simp [← mul_assoc, hε])
      right_inv := fun z => Prod.ext rfl (by simp [← mul_assoc, hε])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨⟨C.surface, fun z => C.collar (h z), C.isCompact,
    C.isOpenEmbedding.comp h.isOpenEmbedding, fun s => by simp [h, C.collar_zero]⟩, rfl,
    fun s t ht => ?_, fun s t ht => ?_⟩ <;> show C.collar (s, ε s * t) ∈ _ <;>
    by_cases hs : s ∈ U
  · exact (hhalf s (Ioi 0) isPreconnected_Ioi (by simp) 1 (by simp)).1 hs _
      (by simp [ε, hs, ht])
  · have h1 : C.collar (s, 1) ∈ B := (hoff s 1 one_ne_zero).resolve_left hs
    have h2 : C.collar (s, -1) ∈ A := (hoff s (-1) (by norm_num)).resolve_right fun h2 =>
      hsame B A hB hAB.symm hSA (hnot B A hA hAB.symm hSB) s
        (fun s' I hI h0 t₀ ht₀ => (hhalf s' I hI h0 t₀ ht₀).2) h1 h2
    exact (hhalf s (Iio 0) isPreconnected_Iio (by simp) (-1) (by simp)).1 h2 _
      (by simp [ε, hs, ht])
  · have h2 : C.collar (s, -1) ∈ B := (hoff s (-1) (by norm_num)).resolve_left fun h2 =>
      hsame A B hA hAB hSB (hnot A B hB hAB hSA) s
        (fun s' I hI h0 t₀ ht₀ => (hhalf s' I hI h0 t₀ ht₀).1) hs h2
    exact (hhalf s (Iio 0) isPreconnected_Iio (by simp) (-1) (by simp)).2 h2 _
      (by simp [ε, hs, ht])
  · exact (hhalf s (Ioi 0) isPreconnected_Ioi (by simp) 1 (by simp)).2
      ((hoff s 1 one_ne_zero).resolve_left hs) _ (by simp [ε, hs, ht])

/-- The change of coordinates that flattens a corner at angle `b₀` of sign `σ`. -/
def cornerHomeo (m σ b₀ : ℝ) (hm : m ≠ 0) (hσ : σ ≠ 0) :
    ℝ × ℝ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 2) × ℝ where
  toFun p := (!₂[p.1, p.2.2 + σ * (m * (p.2.1 - b₀))], min p.2.2 (-(σ * (m * (p.2.1 - b₀)))))
  invFun q := (q.1 0, b₀ - (q.2 + max (-q.1 1) 0) / (σ * m), q.2 + max (q.1 1) 0)
  left_inv p := by
    obtain ⟨a, b, h⟩ := p
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq, true_and]
    rcases le_total h (-(σ * (m * (b - b₀)))) with h' | h'
    · rw [min_eq_left h', max_eq_left (by linarith), max_eq_right (by linarith)]
      refine ⟨?_, by ring⟩
      field_simp
      ring
    · rw [min_eq_right h', max_eq_right (by linarith), max_eq_left (by linarith)]
      refine ⟨?_, by ring⟩
      field_simp
      ring
  right_inv q := by
    obtain ⟨u, f⟩ := q
    have e : σ * (m * (b₀ - (f + max (-u 1) 0) / (σ * m) - b₀)) = -(f + max (-u 1) 0) := by
      field_simp
      ring
    simp only [e, neg_neg, Prod.mk.injEq]
    refine ⟨PiLp.ext fun i => ?_, ?_⟩
    · fin_cases i
      · simp
      · rcases le_total (u 1) 0 with h | h <;> simp [h]
    · rcases le_total (u 1) 0 with h | h <;> simp [h]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The coordinates about a point on an open annulus. -/
def faceHomeo : ℝ × ℝ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 2) × ℝ where
  toFun p := (!₂[p.1, p.2.1], p.2.2)
  invFun q := (q.1 0, q.1 1, q.2)
  left_inv p := by simp
  right_inv q := Prod.ext (PiLp.ext fun i => by fin_cases i <;> simp) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

namespace TubedPosition

variable {W : Type*} [TopologicalSpace W] (P : TubedPosition W)

theorem tubed_eq_inter : P.tubed = P.pieceOne ∩ P.outer := by
  rw [tubed, surface, outer, inter_union_distrib_left, union_comm]

theorem angleChart_mem_pieceOne (p : ℝ × ℝ × ℝ) :
    P.angleChart p ∈ P.pieceOne ↔ 0 ≤ p.2.2 ∧ sin (P.num * p.2.1) ≤ 0 := by
  rw [angleChart, P.chart_mem_pieceOne, im_exp_pow]

/-- At each of its points in the chart the tubed surface has a chart that is flat with the sides
on the two half spaces. -/
theorem exists_flat_chart {q : (Circle × Circle) × ℝ} (hq : P.chart q ∈ P.tubed) :
    ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), P.chart q ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0) := by
  obtain ⟨p, hp⟩ := P.exists_angleChart_eq q
  rw [← hp] at hq ⊢
  have hpb : p ∈ ball p π := mem_ball_self pi_pos
  have hemb := P.isOpenEmbedding_angleChart_ball p
  have : Nonempty (ball p π) := ⟨⟨p, hpb⟩⟩
  let e := hemb.toOpenPartialHomeomorph _
  let v := (isOpen_ball (x := p) (ε := π)).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _
  obtain ⟨V, G, hV, hpV, hsign⟩ : ∃ (V : Set (ℝ × ℝ × ℝ))
      (G : ℝ × ℝ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 2) × ℝ), IsOpen V ∧ p ∈ V ∧ ∀ x ∈ V,
        (0 ≤ x.2.2 ∧ sin (P.num * x.2.1) ≤ 0 ↔ 0 ≤ (G x).2) ∧
        (x.2.2 ≤ 0 ∨ 0 ≤ sin (P.num * x.2.1) ↔ (G x).2 ≤ 0) := by
    by_cases h0 : sin (P.num * p.2.1) = 0
    · set σ := cos (P.num * p.2.1)
      have hσ : σ ≠ 0 := by
        intro h
        nlinarith [sin_sq_add_cos_sq (P.num * p.2.1), h0, h]
      refine ⟨{x | |(P.num : ℝ) * (x.2.1 - p.2.1)| < π},
        cornerHomeo P.num σ p.2.1 (Nat.cast_ne_zero.2 P.num_pos.ne') hσ,
        isOpen_lt (by fun_prop) continuous_const, by simp [pi_pos], fun x hx => ?_⟩
      set z := (P.num : ℝ) * (x.2.1 - p.2.1) with hz
      have hs : sin (P.num * x.2.1) = σ * sin z := by
        rw [show (P.num : ℝ) * x.2.1 = P.num * p.2.1 + z by rw [hz]; ring, sin_add, h0,
          zero_mul, zero_add]
      obtain ⟨hlo, hhi⟩ := abs_lt.1 (show |z| < π from hx)
      have hsgn : (σ * sin z ≤ 0 ↔ σ * z ≤ 0) ∧ (0 ≤ σ * sin z ↔ 0 ≤ σ * z) := by
        rcases lt_trichotomy z 0 with h | h | h
        · have := sin_neg_of_neg_of_neg_pi_lt h hlo
          rcases hσ.lt_or_gt with hc | hc
          · simp [(mul_pos_of_neg_of_neg hc this).not_ge, (mul_pos_of_neg_of_neg hc h).not_ge,
              (mul_pos_of_neg_of_neg hc this).le, (mul_pos_of_neg_of_neg hc h).le]
          · simp [(mul_neg_of_pos_of_neg hc this).not_ge, (mul_neg_of_pos_of_neg hc h).not_ge,
              (mul_neg_of_pos_of_neg hc this).le, (mul_neg_of_pos_of_neg hc h).le]
        · simp [h]
        · have := sin_pos_of_pos_of_lt_pi h hhi
          rcases hσ.lt_or_gt with hc | hc
          · simp [(mul_neg_of_neg_of_pos hc this).not_ge, (mul_neg_of_neg_of_pos hc h).not_ge,
              (mul_neg_of_neg_of_pos hc this).le, (mul_neg_of_neg_of_pos hc h).le]
          · simp [(mul_pos hc this).not_ge, (mul_pos hc h).not_ge,
              (mul_pos hc this).le, (mul_pos hc h).le]
      show (_ ↔ 0 ≤ min x.2.2 (-(σ * z))) ∧ (_ ↔ min x.2.2 (-(σ * z)) ≤ 0)
      rw [hs, le_min_iff, min_le_iff, neg_nonneg, neg_nonpos]
      exact ⟨and_congr Iff.rfl hsgn.1, or_congr Iff.rfl hsgn.2⟩
    · have hneg : sin (P.num * p.2.1) < 0 := by
        rcases (P.angleChart_mem_tubed p).1 hq with h | h
        exacts [absurd h.2 h0, lt_of_le_of_ne h.2 h0]
      refine ⟨{x | sin (P.num * x.2.1) < 0}, faceHomeo,
        isOpen_lt (by fun_prop) continuous_const, hneg, fun x hx => ?_⟩
      show (_ ↔ 0 ≤ x.2.2) ∧ (_ ↔ x.2.2 ≤ 0)
      exact ⟨and_iff_left (le_of_lt hx), or_iff_left (show ¬_ from not_le.2 hx)⟩
  let Φ := (((e.symm.trans v).transHomeomorph G).restrOpen
    ((fun x : ball p π => P.angleChart x) '' {x | (x : ℝ × ℝ × ℝ) ∈ V})
    (hemb.isOpenMap _ (hV.preimage continuous_subtype_val)))
  have hsymm : ∀ x : ball p π, e.symm (P.angleChart x) = x := fun x =>
    hemb.toOpenPartialHomeomorph_left_inv _
  refine ⟨Φ, ⟨?_, ⟨⟨p, hpb⟩, hpV, rfl⟩⟩, ?_⟩
  · simp only [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.trans_source,
      mem_inter_iff, mem_preimage]
    exact ⟨by simp [e]; exact ⟨p.1, p.2.1, p.2.2, by simpa using hpb, rfl⟩, by simp [v]⟩
  · rintro y ⟨-, x, hx, rfl⟩
    have e1 : Φ (P.angleChart x) = G x := by
      show G (v (e.symm (P.angleChart x))) = _
      rw [hsymm]
      rfl
    rw [e1, P.angleChart_mem_pieceOne, P.angleChart_mem_outer]
    exact hsign _ hx

/-- Flat charts of the straight surface away from the chart give flat charts of the tubed
surface. -/
theorem exists_tubed_chart
    (hflat : ∀ x ∈ P.surface, x ∉ range P.chart →
      ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0))
    {x : W} (hx : x ∈ P.tubed) :
    ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0) := by
  by_cases hr : x ∈ range P.chart
  · obtain ⟨q, rfl⟩ := hr
    exact P.exists_flat_chart hx
  · rcases hx with hx | ⟨h1, hK⟩
    exacts [hflat x hx hr, absurd (P.solid_inter ⟨hK, .inl h1⟩) hr]

/-- A tubed surface with flat charts is a properly embedded surface. -/
theorem isProperlyEmbeddedSurface_tubed [T2Space W] [SecondCountableTopology W]
    (hflat : ∀ x ∈ P.surface, x ∉ range P.chart →
      ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0)) :
    Canon.IsProperlyEmbeddedSurface P.tubed :=
  Canon.isProperlyEmbeddedSurface_of_charts P.isClosed_tubed fun x hx => by
    obtain ⟨Φ, hxΦ, hΦ⟩ := P.exists_tubed_chart hflat hx
    refine ⟨Φ.trans ((Canon.euclideanToHalfSpace (n := 2)).prod (OpenPartialHomeomorph.refl ℝ)),
      by simp [hxΦ, Canon.euclideanToHalfSpace], fun y hy => ?_⟩
    have hy' : y ∈ Φ.source := by simpa using hy.1
    rw [tubed_eq_inter, mem_inter_iff, (hΦ y hy').1, (hΦ y hy').2, and_comm, ← le_antisymm_iff]
    rfl

/-- A tubed surface whose straight surface has flat charts with the sides on the two half spaces
away from the chart has a collar with the outer side above and the first piece below. -/
theorem exists_twoSidedCut [T2Space W] [CompactSpace W] [SecondCountableTopology W]
    (hW : Canon.manifoldInterior 3 W = univ)
    (hflat : ∀ x ∈ P.surface, x ∉ range P.chart →
      ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0)) :
    ∃ C : Canon.TwoSidedCut W, C.surface = P.tubed ∧
      (∀ s t, 0 ≤ t → C.collar (s, t) ∈ P.outer) ∧
      ∀ s t, t ≤ 0 → C.collar (s, t) ∈ P.pieceOne := by
  classical
  choose Φ hxΦ hΦ using fun x : P.tubed => P.exists_tubed_chart hflat x.2
  have hzero : ∀ x, ∀ y ∈ (Φ x).source, y ∈ P.tubed ↔ (Φ x y).2 = 0 := fun x y hy => by
    rw [tubed_eq_inter, mem_inter_iff, (hΦ x y hy).1, (hΦ x y hy).2, and_comm, le_antisymm_iff]
  have hcpt : IsCompact P.tubed := P.isClosed_tubed.isCompact
  have hbi : Canon.IsLocallyBicollared P.tubed :=
    (P.isProperlyEmbeddedSurface_tubed hflat).isLocallyBicollared
  -- the plane charts of the surface
  let plane : P.tubed → OpenPartialHomeomorph P.tubed (EuclideanSpace ℝ (Fin 2)) := fun x =>
    { toFun := fun y => (Φ x y).1
      invFun := fun z => if h : (z, (0 : ℝ)) ∈ (Φ x).target then
        ⟨(Φ x).symm (z, 0), (hzero x _ ((Φ x).map_target h)).2 (by rw [(Φ x).right_inv h])⟩ else x
      source := Subtype.val ⁻¹' (Φ x).source
      target := (fun z => (z, (0 : ℝ))) ⁻¹' (Φ x).target
      map_source' := fun y hy => by
        show ((Φ x y).1, (0 : ℝ)) ∈ (Φ x).target
        have e : ((Φ x y).1, (0 : ℝ)) = Φ x y := Prod.ext rfl ((hzero x _ hy).1 y.2).symm
        rw [e]
        exact (Φ x).map_source hy
      map_target' := fun z (hz : (z, (0 : ℝ)) ∈ (Φ x).target) => by
        simpa [dif_pos hz] using (Φ x).map_target hz
      left_inv' := fun y hy => by
        have e : ((Φ x y).1, (0 : ℝ)) = Φ x y := Prod.ext rfl ((hzero x _ hy).1 y.2).symm
        simp only [e, dif_pos ((Φ x).map_source hy)]
        exact Subtype.ext ((Φ x).left_inv hy)
      right_inv' := fun z (hz : (z, (0 : ℝ)) ∈ (Φ x).target) => by
        simp only [dif_pos hz]
        rw [(Φ x).right_inv hz]
      open_source := (Φ x).open_source.preimage continuous_subtype_val
      open_target := (Φ x).open_target.preimage (by fun_prop)
      continuousOn_toFun := continuous_fst.comp_continuousOn
        ((Φ x).continuousOn.comp continuous_subtype_val.continuousOn fun _ h => h)
      continuousOn_invFun := by
        rw [IsEmbedding.subtypeVal.isInducing.continuousOn_iff]
        refine ((Φ x).continuousOn_symm.comp (f := fun z => (z, (0 : ℝ)))
          (by fun_prop) fun _ h => h).congr fun z hz => ?_
        simp [dif_pos (show (z, (0 : ℝ)) ∈ (Φ x).target from hz)] }
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) P.tubed :=
    { atlas := range plane
      chartAt := plane
      mem_chart_source := hxΦ
      chart_mem_atlas := fun x => mem_range_self x }
  have hcov : P.outer ∪ P.pieceOne = univ := by
    rw [outer, union_right_comm, P.union_eq_univ]
  have hoff : ∀ {x}, x ∉ P.tubed → x ∈ P.pieceOneᶜ ∪ P.outerᶜ := fun {x} hx => by
    rw [tubed_eq_inter] at hx
    exact not_and_or.1 hx
  have hdisj : Disjoint P.pieceOneᶜ P.outerᶜ :=
    disjoint_left.2 fun x h1 h2 => (hcov ▸ mem_univ x : x ∈ P.outer ∪ P.pieceOne).elim h2 h1
  have hclos : ∀ x ∈ P.tubed, x ∈ closure P.pieceOneᶜ ∧ x ∈ closure P.outerᶜ := by
    intro x hx
    set e := Φ ⟨x, hx⟩
    have h0 : (e x).2 = 0 := (hzero _ _ (hxΦ ⟨x, hx⟩)).1 hx
    have key : ∀ (T : Set W) (c : ℝ), c ≠ 0 →
        (∀ y ∈ e.source, 0 < c * (e y).2 → y ∈ T) → x ∈ closure T := by
      intro T c hc hT
      let w : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun t => ((e x).1, t * c)
      have hw : ContinuousAt w 0 := (by fun_prop : Continuous w).continuousAt
      have hw0 : w 0 = e x := Prod.ext rfl (by simp [w, h0])
      have htend : Filter.Tendsto (fun t => e.symm (w t)) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
        have h1 : ContinuousAt (fun t => e.symm (w t)) 0 := ContinuousAt.comp
          (by rw [hw0]; exact e.continuousAt_symm (e.map_source (hxΦ ⟨x, hx⟩))) hw
        simpa [ContinuousAt, hw0, e.left_inv (hxΦ ⟨x, hx⟩)] using
          h1.tendsto.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto htend ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hw.preimage_mem_nhds
        (e.open_target.mem_nhds (hw0.symm ▸ e.map_source (hxΦ ⟨x, hx⟩)))), self_mem_nhdsWithin]
        with t ht (htpos : 0 < t)
      refine hT _ (e.map_target ht) ?_
      rw [e.right_inv ht]
      show 0 < c * (t * c)
      nlinarith [mul_pos htpos (mul_self_pos.2 hc)]
    refine ⟨key _ (-1) (by norm_num) fun y hy h => ?_, key _ 1 one_ne_zero fun y hy h => ?_⟩
    · exact fun h1 => by linarith [((hΦ _ y hy).1).1 h1]
    · exact fun h1 => by linarith [((hΦ _ y hy).2).1 h1]
  have hS : P.tubed ⊆ P.pieceOne ∩ P.outer := (P.tubed_eq_inter).subset
  obtain ⟨C₀, hC₀⟩ := (Canon.isTwoSided_of_sides hW hcpt hbi P.isClosed_pieceOne.isOpen_compl
    P.isClosed_outer.isOpen_compl hdisj (disjoint_left.2 fun x h1 h2 => h1 (hS h2).1)
    (disjoint_left.2 fun x h1 h2 => h1 (hS h2).2)
    (by
      convert isOpen_univ
      refine eq_univ_of_forall fun x => ?_
      by_cases hx : x ∈ P.tubed
      exacts [.inl (.inr hx), (hoff hx).imp Or.inl id])
    (fun x hx => (hclos x hx).1) fun x hx => (hclos x hx).2).exists_twoSidedCut hcpt
  obtain ⟨D, hD, hup, hdown⟩ := exists_sided_twoSidedCut C₀ P.isClosed_pieceOne.isOpen_compl
    P.isClosed_outer.isOpen_compl hdisj (fun x hx => hoff (hC₀ ▸ hx))
    (fun x hx => (hclos x (hC₀ ▸ hx)).1) fun x hx => (hclos x (hC₀ ▸ hx)).2
  refine ⟨D, hD.trans hC₀, fun s t ht => ?_, fun s t ht => ?_⟩
  · rcases ht.lt_or_eq with h | rfl
    · exact ((hcov ▸ mem_univ _ : D.collar (s, t) ∈ P.outer ∪ P.pieceOne)).resolve_right
        (hup s t h)
    · exact D.collar_zero s ▸ (hS (hC₀ ▸ hD ▸ s.2)).2
  · rcases ht.lt_or_eq with h | rfl
    · exact ((hcov ▸ mem_univ _ : D.collar (s, t) ∈ P.outer ∪ P.pieceOne)).resolve_left
        (hdown s t h)
    · exact D.collar_zero s ▸ (hS (hC₀ ▸ hD ▸ s.2)).1

end TubedPosition

end CyclicSurgery
