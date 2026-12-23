/-
The model of a thick slab of a Morse function on a two-dimensional bordism.
-/
import Canon.Lemmas.Bordism.FlowCollar
import Canon.Lemmas.Bordism.FlowLineGlobal
import Canon.Lemmas.Bordism.GradientField
import Canon.Lemmas.Bordism.ModelStep
import Canon.Lemmas.Bordism.MorseEmbedding
import Canon.Lemmas.Bordism.MorsePeel
import Canon.Lemmas.Bordism.MorseSumFeet
import Canon.Lemmas.Knot.Concordance.Height
import Canon.Lemmas.Manifold.HalfLineProd

/-!
# The model of a thick slab

Let `f` be a normalised Morse function with distinct critical values on a two-dimensional
bordism `W` and `0 < a' < b' < 1` regular values with at most one critical value between them.
The slab `f⁻¹ [a', b']` is contained in the image of a cylinder `[0, 1] × M₁`, or in the union of
the disjoint images of a cylinder and of an elementary piece (disc, cap, pair of pants, reversed
pair of pants), by maps which are local diffeomorphisms inside and send the ends to two levels
`t₀ ≤ a'` and `b' ≤ t₁`.

## Main results

* `BordismB.IsMorseOn.exists_upper_part`: the part of `W` above a level `t₀ ≤ a'` with no critical
  value in `[t₀, a']`, as a bordism with an adapted Morse function: the critical points below
  `a'` are peeled off one at a time (`BordismB.IsMorseOn.exists_upper_part_of_ncard_eq`).
* `BordismB.IsMorseOn.exists_flow_cylinder`: below the lowest critical level, the flow of a
  gradient-like field from the incoming end is a cylinder.
* `BordismB.IsMorseOn.exists_elementary_model`: below a level just above the lowest critical
  point, the bordism is a cylinder and an elementary piece.
* `BordismB.IsMorseOn.exists_slab_model`: the model of a thick slab.
-/

open Set Filter Topology Manifold
open scoped ContDiff

noncomputable section

namespace BordismB

variable {M N L : ClosedOrientedManifold 1}

/-- **Peeling the critical points below a regular level.**  Let `g` be an adapted Morse function
with distinct critical values on `V`, with values in `[t₀, b]` and `n` critical points, and `a'`
a regular value, `t₀ ≤ a' < b`.  Then there are a level `t₀'` between `t₀` and `a'` without
critical value of `g` in `[t₀', a']` and a bordism `V'` to the outgoing end of `V` with a
continuous injective map `ι` onto the part `t₀' ≤ g` of `V`, an orientation-preserving local
diffeomorphism off the incoming end of `V'`, such that `g ∘ ι` is an adapted Morse function on
`V'` with values in `[t₀', b]`: the critical points below `a'` are peeled off one at a time,
from the lowest. -/
theorem IsMorseOn.exists_upper_part_of_ncard_eq {b a' : ℝ} (n : ℕ) :
    ∀ {L : ClosedOrientedManifold 1} {V : BordismB L N} {g : V.carrier → ℝ} {t₀ : ℝ},
      IsMorseOn V g t₀ b → InjOn g (criticalSet V g) → t₀ ≤ a' → a' < b →
      (∀ x ∈ criticalSet V g, g x ≠ a') → (criticalSet V g).ncard = n →
      ∃ (L' : ClosedOrientedManifold 1) (V' : BordismB L' N) (ι : V'.carrier → V.carrier)
        (t₀' : ℝ), t₀ ≤ t₀' ∧ t₀' ≤ a' ∧ Continuous ι ∧ Function.Injective ι ∧
        range ι = {x | t₀' ≤ g x} ∧
        (∀ w, w ∉ V'.inCollar '' {z | z.1.1 0 = 0} →
          IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ ι w ∧
            V'.orientation.PreservesAt V.orientation ι w) ∧
        IsMorseOn V' (g ∘ ι) t₀' b ∧ ∀ x ∈ criticalSet V g, g x ∉ Icc t₀' a' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L V g t₀ hg hinj ht ha hreg hn
    by_cases hex : ∃ x ∈ criticalSet V g, g x < a'
    · -- peel off the lowest critical point
      obtain ⟨x₁, hx₁, hx₁a⟩ := hex
      obtain ⟨p, hp, hmin⟩ := Set.exists_min_image _ g hg.finite_criticalSet ⟨x₁, hx₁⟩
      have hpa : g p < a' := (hmin x₁ hx₁).trans_lt hx₁a
      -- a level between the lowest critical value and the other critical values and `a'`
      obtain ⟨t, hpt, hta, hle⟩ : ∃ t, g p < t ∧ t < a' ∧
          ∀ x ∈ criticalSet V g, g x ≤ t → x = p := by
        by_cases hne : (criticalSet V g \ {p}).Nonempty
        · obtain ⟨x₂, hx₂, hmin₂⟩ :=
            Set.exists_min_image _ g hg.finite_criticalSet.sdiff hne
          have hlt : g p < g x₂ :=
            lt_of_le_of_ne (hmin x₂ hx₂.1) fun h => hx₂.2 (hinj hx₂.1 hp h.symm)
          have h3 := lt_min hpa hlt
          refine ⟨(g p + min a' (g x₂)) / 2, by linarith, ?_, fun x hx hxt => ?_⟩
          · have := min_le_left a' (g x₂)
            linarith
          · by_contra hxp
            have h1 := hmin₂ x ⟨hx, hxp⟩
            have h2 := min_le_right a' (g x₂)
            linarith
        · refine ⟨(g p + a') / 2, by linarith, by linarith, fun x hx _ => ?_⟩
          by_contra hxp
          exact hne ⟨x, hx, hxp⟩
      obtain ⟨L₁, E, W', j₁, j₂, hglue, -, -, -, hr₂, hmorse, hcrit⟩ :=
        hg.exists_isGluing_of_level hp hpt (hta.trans ha) hle
      have hpr : p ∉ range j₂ := by
        rw [hr₂]
        exact not_le.2 hpt
      have hlt : (criticalSet W' (g ∘ j₂)).ncard < n := by
        rw [hcrit, ← hn]
        exact hg.ncard_preimage_criticalSet_lt hglue.injective_right hp hpr
      have hinj' : InjOn (g ∘ j₂) (criticalSet W' (g ∘ j₂)) := by
        intro x hx y hy hxy
        rw [hcrit] at hx hy
        exact hglue.injective_right (hinj hx hy hxy)
      have hreg' : ∀ x ∈ criticalSet W' (g ∘ j₂), (g ∘ j₂) x ≠ a' := by
        intro x hx
        rw [hcrit] at hx
        exact hreg _ hx
      obtain ⟨L', V', ι, t₀', htt, ht₀', hιc, hιi, hιr, hιloc, hιm, hιcrit⟩ :=
        ih _ hlt hmorse hinj' hta.le ha hreg' rfl
      refine ⟨L', V', j₂ ∘ ι, t₀', ((hg.mem_Icc p).1.trans hpt.le).trans htt, ht₀',
        hglue.continuous_right.comp hιc, hglue.injective_right.comp hιi, ?_, ?_, hιm, ?_⟩
      · rw [range_comp, hιr]
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact hy
        · intro hx
          have hx' : x ∈ range j₂ := by
            rw [hr₂]
            exact htt.trans hx
          obtain ⟨y, rfl⟩ := hx'
          exact ⟨y, hx, rfl⟩
      · intro w hw
        obtain ⟨h1, h2⟩ := hιloc w hw
        have hoff : ι w ∉ W'.inCollar '' {z | z.1.1 0 = 0} := by
          rintro ⟨z, hz, hzw⟩
          have hval : (g ∘ j₂) (ι w) = t := by
            rw [← hzw]
            exact hmorse.apply_inCollar_of_eq_zero hz
          have hgt : t₀' < (g ∘ j₂) (ι w) := by
            by_cases hwb : w ∈ (𝓡∂ 2).boundary V'.carrier
            · rw [V'.boundary_eq] at hwb
              rcases hwb with hwb | ⟨z', hz', rfl⟩
              · exact absurd hwb hw
              · have h3 : ((g ∘ j₂) ∘ ι) (V'.outCollar z') = b :=
                  hιm.apply_outCollar_of_eq_zero hz'
                have h4 : (g ∘ j₂) (ι (V'.outCollar z')) = b := h3
                rw [h4]
                exact ht₀'.trans_lt ha
            · exact (hιm.mem_Ioo w hwb).1
          linarith
        have h3 := hglue.isLocalDiffeomorphAt_right _ hoff
        exact ⟨IsLocalDiffeomorphAt.comp (𝓡∂ 2) V.carrier h1 h3,
          Manifold.Orientation.PreservesAt.comp (hglue.preservesAt_right _ hoff) h2
            (h3.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp))⟩
      · intro x hx hxI
        have hx' : x ∈ range j₂ := by
          rw [hr₂]
          exact htt.trans hxI.1
        obtain ⟨y, rfl⟩ := hx'
        have hy : y ∈ criticalSet W' (g ∘ j₂) := by
          rw [hcrit]
          exact hx
        exact hιcrit y hy hxI
    · -- no critical point below `a'`
      refine ⟨L, V, id, t₀, le_rfl, ht, continuous_id, Function.injective_id, ?_,
        fun w _ => ⟨?_, ?_⟩, hg, ?_⟩
      · rw [range_id]
        exact (eq_univ_of_forall fun x => (hg.mem_Icc x).1).symm
      · exact (Diffeomorph.refl (𝓡∂ 2) V.carrier ∞).isLocalDiffeomorph w
      · exact Manifold.Orientation.preservesAt_id _ w
      · intro x hx hxI
        exact hex ⟨x, hx, lt_of_le_of_ne hxI.2 (hreg x hx)⟩

/-- **The part above a level just below `a'`.**  Let `f` be a normalised Morse
function with distinct critical values on `W` and `a'` a regular value, `0 < a' < 1`.  Then there
are a level `t₀ ≤ a'` without critical value of `f` in `[t₀, a']` and a bordism `V` to the
outgoing end of `W` with a continuous injective map `ι` onto the part `t₀ ≤ f` of `W`, an
orientation-preserving local diffeomorphism off the incoming end of `V`, such that `f ∘ ι` is a
Morse function on `V` with values in `[t₀, 1]`, normalised along the collars. -/
theorem IsMorseOn.exists_upper_part {W : BordismB M N} {f : W.carrier → ℝ}
    (hf : IsMorseOn W f 0 1) (hinj : InjOn f (criticalSet W f)) {a' : ℝ} (h0 : 0 < a')
    (h1 : a' < 1) (hreg : ∀ x ∈ criticalSet W f, f x ≠ a') :
    ∃ (L : ClosedOrientedManifold 1) (V : BordismB L N) (ι : V.carrier → W.carrier) (t₀ : ℝ),
      t₀ ≤ a' ∧ Continuous ι ∧ Function.Injective ι ∧ range ι = {x | t₀ ≤ f x} ∧
      (∀ w, w ∉ V.inCollar '' {z | z.1.1 0 = 0} →
        IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ ι w ∧
          V.orientation.PreservesAt W.orientation ι w) ∧
      IsMorseOn V (f ∘ ι) t₀ 1 ∧ ∀ x ∈ criticalSet W f, f x ∉ Icc t₀ a' := by
  obtain ⟨L, V, ι, t₀, -, h⟩ :=
    IsMorseOn.exists_upper_part_of_ncard_eq _ hf hinj h0.le h1 hreg rfl
  exact ⟨L, V, ι, t₀, h⟩

/-- **The flow cylinder below the lowest critical level.**  Let `g` be an adapted
Morse function on `V` with values in `[t₀, b]` without critical value below `T ≤ b`, and let
`t₀ < t₁ < T`.  Then the part `g ≤ t₁` of `V` is the image of the cylinder `[0, 1] × L` over the
incoming end under a continuous injective map `K`, a local diffeomorphism off the two ends,
which maps the point `(s, y)` to the level `t₀ + (t₁ - t₀) s`. -/
theorem IsMorseOn.exists_flow_cylinder {V : BordismB L N} {g : V.carrier → ℝ} {t₀ b t₁ T : ℝ}
    (hg : IsMorseOn V g t₀ b) (ht : t₀ < t₁) (ht₁ : t₁ < T) (hTb : T ≤ b)
    (hcrit : ∀ x ∈ criticalSet V g, T ≤ g x) :
    ∃ K : Icc (0 : ℝ) 1 × L.carrier → V.carrier, Continuous K ∧ Function.Injective K ∧
      (∀ q : Icc (0 : ℝ) 1 × L.carrier, (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1 →
        IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ K q) ∧
      (∀ q : Icc (0 : ℝ) 1 × L.carrier, g (K q) = t₀ + (t₁ - t₀) * (q.1 : ℝ)) ∧
      range K = {x | g x ≤ t₁} := by
  obtain ⟨X, hX, -⟩ := hg.exists_isGradientLike
  obtain ⟨Ψ, hΨfl, hΨsm, hΨloc, -⟩ := hX.exists_flow_inCollar hg hTb hcrit
  have hc : 0 < t₁ - t₀ := by linarith
  -- the change of the first coordinate
  obtain ⟨j, hj⟩ : ∃ j : Icc (0 : ℝ) 1 × L.carrier → EuclideanHalfSpace 1 × L.carrier,
      j = fun q => (Manifold.halfLineMk ((t₁ - t₀) * q.1), q.2) := ⟨_, rfl⟩
  have hjcoord : ∀ q : Icc (0 : ℝ) 1 × L.carrier, (j q).1.1 0 = (t₁ - t₀) * q.1 := fun q => by
    rw [hj]
    exact Manifold.halfLineCoord_mk_of_nonneg (mul_nonneg hc.le q.1.2.1)
  have hjlt : ∀ q : Icc (0 : ℝ) 1 × L.carrier, (j q).1.1 0 < T - t₀ := fun q => by
    rw [hjcoord]
    have := mul_le_mul_of_nonneg_left q.1.2.2 hc.le
    linarith
  have hjc : Continuous j := by
    rw [hj]
    exact (Manifold.continuous_halfLineMk.comp
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd
  -- the values along the flow
  have hval : ∀ q : Icc (0 : ℝ) 1 × L.carrier, g (Ψ (j q)) = t₀ + (t₁ - t₀) * q.1 := fun q => by
    have h1 := (hΨfl (j q) (hjlt q)).apply_eq hX
    rw [hg.apply_inCollar_zero, hjcoord] at h1
    exact h1
  refine ⟨fun q => Ψ (j q), ?_, ?_, ?_, hval, ?_⟩
  · exact hΨsm.continuousOn.comp_continuous hjc hjlt
  · intro q q' hqq
    have hqq' : Ψ (j q) = Ψ (j q') := hqq
    have h1 : (t₁ - t₀) * (q.1 : ℝ) = (t₁ - t₀) * (q'.1 : ℝ) := by
      have := congrArg g hqq'
      rw [hval, hval] at this
      linarith
    have h2 : (q.1 : ℝ) = q'.1 := mul_left_cancel₀ hc.ne' h1
    have h3 := hΨfl (j q) (hjlt q)
    have h4 := hΨfl (j q') (hjlt q')
    rw [hjcoord] at h3 h4
    rw [← hqq', ← h1] at h4
    have h5 := V.injective_inCollar (h3.unique_left hg hX h4)
    have h6 : (j q).2 = (j q').2 := (Prod.mk.inj h5).2
    rw [hj] at h6
    exact Prod.ext (Subtype.ext h2) h6
  · intro q hq
    have h1 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ j q := by
      rw [hj]
      exact (Manifold.isRealCoord_Icc (a := 0) (b := 1)).isLocalDiffeomorphAt_prod (I := 𝓡 1)
        (N := L.carrier) Manifold.isRealCoord_halfLine (U := Ioo (0 : ℝ) 1)
        (V := Ioo (0 : ℝ) (t₁ - t₀)) isOpen_Ioo isOpen_Ioo (φ := fun s => (t₁ - t₀) * s)
        (ψ := fun s => s / (t₁ - t₀)) (contDiff_const.mul contDiff_id).contDiffOn
        (contDiff_id.div_const _).contDiffOn
        (fun t ht _ => ⟨⟨mul_pos hc ht.1, by nlinarith [ht.2]⟩, (mul_pos hc ht.1).le⟩)
        (fun s hs _ => ⟨⟨div_pos hs.1 hc, (div_lt_one hc).2 hs.2⟩,
          (div_pos hs.1 hc).le, ((div_lt_one hc).2 hs.2).le⟩)
        (fun t _ _ => by field_simp) (fun s _ _ => by field_simp) hq
    exact IsLocalDiffeomorphAt.comp (𝓡∂ 2) V.carrier h1 (hΨloc (j q) (hjlt q))
  · ext x
    constructor
    · rintro ⟨q, rfl⟩
      change g (Ψ (j q)) ≤ t₁
      rw [hval]
      have := mul_le_mul_of_nonneg_left q.1.2.2 hc.le
      linarith
    · intro hx
      have hx' : g x ≤ t₁ := hx
      have hx0 : t₀ ≤ g x := (hg.mem_Icc x).1
      have hxc : x ∉ criticalSet V g := fun h => absurd (hcrit x h) (not_le.2 (hx'.trans_lt ht₁))
      have hU : IsOpen {z : V.carrier | t₁ < g z} :=
        isOpen_lt continuous_const hg.contMDiff.continuous
      have hcU : criticalSet V g ⊆ {z | t₁ < g z} := fun z hz => by
        have := hcrit z hz
        show t₁ < g z
        linarith
      rcases hX.exists_flowsTo_of_isOpen hg hU hcU hxc with ⟨y, hy⟩ | ⟨τ, x₀, hx₀, hτ⟩
      · have hs0 : 0 ≤ (g x - t₀) / (t₁ - t₀) := div_nonneg (by linarith) hc.le
        have hs1 : (g x - t₀) / (t₁ - t₀) ≤ 1 := (div_le_one hc).2 (by linarith)
        refine ⟨(⟨(g x - t₀) / (t₁ - t₀), hs0, hs1⟩, y), ?_⟩
        have h3 := hΨfl (j (⟨(g x - t₀) / (t₁ - t₀), hs0, hs1⟩, y)) (hjlt _)
        rw [hjcoord] at h3
        have h4 : (t₁ - t₀) * ((g x - t₀) / (t₁ - t₀)) = g x - t₀ := by field_simp
        have h5 : (j (⟨(g x - t₀) / (t₁ - t₀), hs0, hs1⟩, y)).2 = y := by rw [hj]
        rw [show ((⟨(g x - t₀) / (t₁ - t₀), hs0, hs1⟩ : Icc (0 : ℝ) 1), y).1.1 =
          (g x - t₀) / (t₁ - t₀) from rfl, h4, h5] at h3
        exact h3.unique_right hg hX hy
      · have h1 := hτ.apply_eq hX
        have h2 : t₁ < g x₀ := hx₀
        have h3 : 0 ≤ τ := hτ.1
        linarith

/-- The elementary piece of a minimum, the disc, has no incoming circle. -/
theorem IsElementaryPiece.isEmpty_of_eq_one {ε₁ ε₂ : ℝ} {S L₀ : ClosedOrientedManifold 1}
    {P : BordismB S L₀} (h : IsElementaryPiece ε₁ ε₂ P) (h1 : ε₁ = 1) : IsEmpty S.carrier := by
  cases h
  · infer_instance
  · norm_num at h1
  · norm_num at h1
  · norm_num at h1

/-- The elementary piece of a maximum, the cap, has no outgoing circle. -/
theorem IsElementaryPiece.isEmpty_of_eq_neg_one {ε₁ ε₂ : ℝ} {S L₀ : ClosedOrientedManifold 1}
    {P : BordismB S L₀} (h : IsElementaryPiece ε₁ ε₂ P) (h2 : ε₂ = -1) : IsEmpty L₀.carrier := by
  cases h
  · norm_num at h2
  · infer_instance
  · norm_num at h2
  · norm_num at h2

/-- **The model below a level above the lowest critical point.**  Let `g` be an
adapted Morse function on `V` with values in `[t₀, b]` and `p` its only critical point at or
below the level `t < b`, with `g p < t`.  Then the part `g ≤ t` of `V` is the disjoint union of
the image of a cylinder `[0, 1] × M₁` under a continuous injective map `K`, a local
diffeomorphism off the two ends, which are mapped to the levels `t₀` and `t`, and of the image
of an elementary piece `P` under a continuous injective map `jP`, an orientation-preserving
local diffeomorphism off the boundary, which maps the incoming boundary of `P` to the level `t₀`
and the outgoing boundary to the level `t`; the interior points of the cylinder and of the piece
go strictly between the two levels; on a disc `g ∘ jP` is at least the critical value, on a cap
at most. -/
theorem IsMorseOn.exists_elementary_model {V : BordismB L N} {g : V.carrier → ℝ} {t₀ b t : ℝ}
    (hg : IsMorseOn V g t₀ b) {p : V.carrier} (hp : p ∈ criticalSet V g) (hpt : g p < t)
    (htb : t < b) (hle : ∀ x ∈ criticalSet V g, g x ≤ t → x = p) :
    ∃ (M₁ : ClosedOrientedManifold 1) (K : Icc (0 : ℝ) 1 × M₁.carrier → V.carrier)
      (S L₀ : ClosedOrientedManifold 1) (P : BordismB S L₀) (ε₁ ε₂ : ℝ)
      (jP : P.carrier → V.carrier), Continuous K ∧ Function.Injective K ∧
      (∀ q : Icc (0 : ℝ) 1 × M₁.carrier, (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1 →
        IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ K q ∧ g (K q) ∈ Ioo t₀ t) ∧
      (∀ y, g (K (0, y)) = t₀) ∧ (∀ y, g (K (1, y)) = t) ∧
      IsElementaryPiece ε₁ ε₂ P ∧ Continuous jP ∧ Function.Injective jP ∧
      (∀ w, w ∉ (𝓡∂ 2).boundary P.carrier →
        IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ jP w ∧
          P.orientation.PreservesAt V.orientation jP w ∧ g (jP w) ∈ Ioo t₀ t) ∧
      (∀ q : EuclideanHalfSpace 1 × S.carrier, q.1.1 0 = 0 → g (jP (P.inCollar q)) = t₀) ∧
      (∀ q : EuclideanHalfSpace 1 × L₀.carrier, q.1.1 0 = 0 → g (jP (P.outCollar q)) = t) ∧
      Disjoint (range K) (range jP) ∧ range K ∪ range jP = {x | g x ≤ t} ∧
      (ε₁ = 1 → ∀ w, g p ≤ g (jP w)) ∧ (ε₂ = -1 → ∀ w, g (jP w) ≤ g p) := by
  obtain ⟨X, hX, hcharts⟩ := hg.exists_isGradientLike
  obtain ⟨χ, r, ε₁, ε₂, hχ⟩ := hcharts p hp
  have hW : IsElementary V g X χ p t₀ b r ε₁ ε₂ t := ⟨hg, hX, hχ, hp, hpt, htb.le, hle⟩
  obtain ⟨L', E, F, XE, χE, pE, χ', r', η, ζ, hshape, hE, hW', hc, hη, hζ, haη, hηt, hH, hdef,
    hatt⟩ := hW.hasModel
  obtain ⟨j, hjc, hji, hjr, hjf, hjl, -, -⟩ :=
    hE.exists_embedding hW' htb hc hη hζ haη hηt hH hdef hatt
  obtain ⟨hP, φ, hφ, pP⟩ := hshape
  rename_i L₁ M₁ S L₀ P
  have hEM := hE.isMorseOn
  have hEX := hE.isGradientLike
  have hFle : ∀ z, F z ≤ t := fun z => (hEM.apply_mem_Icc z).2
  -- the collars of the model
  have hin : ∀ (s : EuclideanHalfSpace 1) (y : L₁.carrier),
      (((cylinder M₁).sum P).relabelIn φ hφ).inCollar (s, y) =
        sumCollar (cylinder M₁).inCollar P.inCollar (s, φ y) := fun s y => rfl
  have hout : ∀ (s : EuclideanHalfSpace 1) (y : (M₁.sum L₀).carrier),
      (((cylinder M₁).sum P).relabelIn φ hφ).outCollar (s, y) =
        sumCollar (cylinder M₁).outCollar P.outCollar (s, y) := fun s y => rfl
  -- points of the piece below the critical level come from its incoming end
  have hlow : ∀ w : P.carrier, F (Sum.inr w) < F (Sum.inr pP) → Nonempty S.carrier := by
    intro w hw
    have hwc : (Sum.inr w : (((cylinder M₁).sum P).relabelIn φ hφ).carrier) ∉
        criticalSet (((cylinder M₁).sum P).relabelIn φ hφ) F := fun hcrit => by
      rw [hE.eq_of_le _ hcrit (hFle _)] at hw
      exact lt_irrefl _ hw
    have hU : IsOpen {x : (((cylinder M₁).sum P).relabelIn φ hφ).carrier |
        F (Sum.inr w) < F x} := isOpen_lt continuous_const hEM.contMDiff.continuous
    rcases hEX.exists_flowsTo_of_isOpen hEM hU (fun x hx => by
        rw [hE.eq_of_le x hx (hFle x)]
        exact hw) hwc with ⟨y, hy⟩ | ⟨τ, x₀, hx₀, hfl⟩
    · have hmem := (FlowsTo.mem_range_inr_iff (A := cylinder M₁) (P := P) hy).2 ⟨w, rfl⟩
      rw [hin] at hmem
      rcases hφy : φ y with m | s
      · rw [hφy, sumCollar_apply_inl] at hmem
        obtain ⟨w', hw'⟩ := hmem
        exact absurd hw' Sum.inr_ne_inl
      · exact ⟨s⟩
    · have e := hfl.apply_eq hEX
      have hτ := hfl.nonneg
      have : F (Sum.inr w) < F x₀ := hx₀
      linarith
  -- points of the piece above the critical level reach its outgoing end
  have hhigh : ∀ w : P.carrier, F (Sum.inr pP) < F (Sum.inr w) → Nonempty L₀.carrier := by
    intro w hw
    have hwc : (Sum.inr w : (((cylinder M₁).sum P).relabelIn φ hφ).carrier) ∉
        criticalSet (((cylinder M₁).sum P).relabelIn φ hφ) F := fun hcrit => by
      rw [hE.eq_of_le _ hcrit (hFle _)] at hw
      exact lt_irrefl _ hw
    have hU : IsOpen {x : (((cylinder M₁).sum P).relabelIn φ hφ).carrier |
        F x < F (Sum.inr w)} := isOpen_lt hEM.contMDiff.continuous continuous_const
    rcases hEX.exists_flowsTo_of_isOpen' hEM hU (fun x hx => by
        rw [hE.eq_of_le x hx (hFle x)]
        exact hw) hwc with ⟨y, hy⟩ | ⟨τ, x₁, hx₁, hfl⟩
    · have hmem := (FlowsTo.mem_range_inr_iff (A := cylinder M₁) (P := P) hy).1 ⟨w, rfl⟩
      rw [hout] at hmem
      rcases y with m | s
      · rw [sumCollar_apply_inl] at hmem
        obtain ⟨w', hw'⟩ := hmem
        exact absurd hw' Sum.inr_ne_inl
      · exact ⟨s⟩
    · have e := hfl.apply_eq hEX
      have hτ := hfl.nonneg
      have : F x₁ < F (Sum.inr w) := hx₁
      linarith
  -- the two parts of the embedding
  refine ⟨M₁, fun q => j (Sum.inl ((cylinderDiffeomorph M₁).symm q)), S, L₀, P, ε₁, ε₂,
    fun w => j (Sum.inr w),
    hjc.comp (continuous_inl.comp (cylinderDiffeomorph M₁).symm.continuous),
    hji.comp (Sum.inl_injective.comp (cylinderDiffeomorph M₁).symm.injective), ?_, ?_, ?_,
    hP, hjc.comp continuous_inr, hji.comp Sum.inr_injective, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the product is a local diffeomorphism off its ends, strictly between the levels
    intro q hq
    have h1 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (cylinderDiffeomorph M₁).symm q :=
      (cylinderDiffeomorph M₁).symm.isLocalDiffeomorph q
    have h3 : (Sum.inl ((cylinderDiffeomorph M₁).symm q) :
        (((cylinder M₁).sum P).relabelIn φ hφ).carrier) ∉
        (((cylinder M₁).sum P).relabelIn φ hφ).outCollar '' {q | q.1.1 0 = 0} := by
      rintro ⟨⟨s, y⟩, hs, he⟩
      rw [hout] at he
      rcases y with y | y
      · rw [sumCollar_apply_inl] at he
        have he' : cylinderDiffeomorph M₁ ((cylinder M₁).outCollar (s, y)) = q := by
          rw [Sum.inl_injective he, Diffeomorph.apply_symm_apply]
        rw [cylinderDiffeomorph_outCollar] at he'
        have h1' : ((cylinderOutCollar M₁.carrier (s, y)).1 : ℝ) = 1 :=
          (cylinderOutCollar_fst_eq_one_iff _).2 hs
        rw [he'] at h1'
        linarith [hq.2]
      · rw [sumCollar_apply_inr] at he
        exact Sum.inr_ne_inl he
    have h4 : (Sum.inl ((cylinderDiffeomorph M₁).symm q) :
        (((cylinder M₁).sum P).relabelIn φ hφ).carrier) ∉
        (((cylinder M₁).sum P).relabelIn φ hφ).inCollar '' {q | q.1.1 0 = 0} := by
      rintro ⟨⟨s, y⟩, hs, he⟩
      rw [hin] at he
      rcases hφy : φ y with m | m
      · rw [hφy, sumCollar_apply_inl] at he
        have he' : cylinderDiffeomorph M₁ ((cylinder M₁).inCollar (s, m)) = q := by
          rw [Sum.inl_injective he, Diffeomorph.apply_symm_apply]
        rw [cylinderDiffeomorph_inCollar] at he'
        have h1' : ((cylinderInCollar M₁.carrier (s, m)).1 : ℝ) = 0 :=
          (cylinderInCollar_fst_eq_zero_iff _).2 hs
        rw [he'] at h1'
        linarith [hq.1]
      · rw [hφy, sumCollar_apply_inr] at he
        exact Sum.inr_ne_inl he
    refine ⟨(h1.comp _ _ (isLocalDiffeomorphAt_inl _)).comp _ _ (hjl _ h3).1, ?_⟩
    have h5 := hEM.mem_Ioo _ (by
      rw [BordismB.boundary_eq]
      exact fun h => h.elim h4 h3)
    exact (hjf _).symm ▸ h5
  · -- the lower end of the product
    intro y
    have h0 : (cylinderDiffeomorph M₁).symm (0, y) =
        (cylinder M₁).inCollar (halfLineMk 0, y) :=
      (cylinderDiffeomorph M₁).toEquiv.symm_apply_eq.2 (cylinderDiffeomorph_inCollar_zero y).symm
    have h1 : (Sum.inl ((cylinderDiffeomorph M₁).symm (0, y)) :
        (((cylinder M₁).sum P).relabelIn φ hφ).carrier) =
        (((cylinder M₁).sum P).relabelIn φ hφ).inCollar (halfLineMk 0, φ.symm (Sum.inl y)) :=
      (congrArg Sum.inl h0).trans
        (congrArg (fun x => sumCollar (cylinder M₁).inCollar P.inCollar (halfLineMk 0, x))
          (φ.apply_symm_apply (Sum.inl y)).symm)
    exact ((hjf _).trans (congrArg F h1)).trans (hEM.apply_inCollar_zero _)
  · -- the upper end of the product
    intro y
    have h0 : (cylinderDiffeomorph M₁).symm (1, y) =
        (cylinder M₁).outCollar (halfLineMk 0, y) :=
      (cylinderDiffeomorph M₁).toEquiv.symm_apply_eq.2 (cylinderDiffeomorph_outCollar_zero y).symm
    have h1 : (Sum.inl ((cylinderDiffeomorph M₁).symm (1, y)) :
        (((cylinder M₁).sum P).relabelIn φ hφ).carrier) =
        (((cylinder M₁).sum P).relabelIn φ hφ).outCollar (halfLineMk 0, Sum.inl y) :=
      congrArg Sum.inl h0
    exact ((hjf _).trans (congrArg F h1)).trans (hEM.apply_outCollar_zero _)
  · -- the piece is embedded by an oriented local diffeomorphism off its boundary
    intro w hw
    have h3 : (Sum.inr w : (((cylinder M₁).sum P).relabelIn φ hφ).carrier) ∉
        (((cylinder M₁).sum P).relabelIn φ hφ).outCollar '' {q | q.1.1 0 = 0} := by
      rintro ⟨⟨s, y⟩, hs, he⟩
      rw [hout] at he
      rcases y with y | y
      · rw [sumCollar_apply_inl] at he
        exact Sum.inl_ne_inr he
      · rw [sumCollar_apply_inr] at he
        apply hw
        rw [P.boundary_eq]
        exact Or.inr ⟨(s, y), hs, Sum.inr_injective he⟩
    have h4 : (Sum.inr w : (((cylinder M₁).sum P).relabelIn φ hφ).carrier) ∉
        (((cylinder M₁).sum P).relabelIn φ hφ).inCollar '' {q | q.1.1 0 = 0} := by
      rintro ⟨⟨s, y⟩, hs, he⟩
      rw [hin] at he
      rcases hφy : φ y with m | m
      · rw [hφy, sumCollar_apply_inl] at he
        exact Sum.inl_ne_inr he
      · rw [hφy, sumCollar_apply_inr] at he
        apply hw
        rw [P.boundary_eq]
        exact Or.inl ⟨(s, m), hs, Sum.inr_injective he⟩
    obtain ⟨h5, h6⟩ := hjl _ h3
    have h7 := hEM.mem_Ioo _ (by
      rw [BordismB.boundary_eq]
      exact fun h => h.elim h4 h3)
    exact ⟨isLocalDiffeomorphAt_comp_inr_iff.2 h5,
      (Orientation.preservesAt_comp_inr_iff _ _ _ j w).2 h6, (hjf _).symm ▸ h7⟩
  · -- the incoming boundary of the piece
    intro q hq
    have h1 : (Sum.inr (P.inCollar q) : (((cylinder M₁).sum P).relabelIn φ hφ).carrier) =
        (((cylinder M₁).sum P).relabelIn φ hφ).inCollar (q.1, φ.symm (Sum.inr q.2)) :=
      congrArg (fun x => sumCollar (cylinder M₁).inCollar P.inCollar (q.1, x))
        (φ.apply_symm_apply (Sum.inr q.2)).symm
    exact ((hjf _).trans (congrArg F h1)).trans
      (hEM.apply_inCollar_of_eq_zero (p := (q.1, φ.symm (Sum.inr q.2))) hq)
  · -- the outgoing boundary of the piece
    intro q hq
    exact (hjf _).trans
      (hEM.apply_outCollar_of_eq_zero (p := (q.1, (Sum.inr q.2 : (M₁.sum L₀).carrier))) hq)
  · -- the two images are disjoint
    rw [Set.disjoint_left]
    rintro x ⟨q, rfl⟩ ⟨w, hw⟩
    exact Sum.inr_ne_inl (hji hw)
  · -- together they cover the part below the level
    rw [← hjr]
    ext x
    constructor
    · rintro (⟨q, rfl⟩ | ⟨w, rfl⟩)
      · exact mem_range_self _
      · exact mem_range_self _
    · rintro ⟨z | w, rfl⟩
      · exact Or.inl ⟨cylinderDiffeomorph M₁ z, by
          show j (Sum.inl ((cylinderDiffeomorph M₁).symm (cylinderDiffeomorph M₁ z))) = _
          rw [Diffeomorph.symm_apply_apply]⟩
      · exact Or.inr ⟨w, rfl⟩
  · -- on a disc the function is at least the critical value
    intro h1 w
    by_contra hcon
    have hlt : F (Sum.inr w) < F (Sum.inr pP) :=
      lt_of_eq_of_lt (hjf _).symm (lt_of_lt_of_eq (not_le.1 hcon) hc.symm)
    obtain ⟨s⟩ := hlow w hlt
    exact (hP.isEmpty_of_eq_one h1).false s
  · -- on a cap the function is at most the critical value
    intro h2 w
    by_contra hcon
    have hlt : F (Sum.inr pP) < F (Sum.inr w) :=
      lt_of_lt_of_eq (lt_of_eq_of_lt hc (not_le.1 hcon)) (hjf _)
    obtain ⟨s⟩ := hhigh w hlt
    exact (hP.isEmpty_of_eq_neg_one h2).false s

/-- **The model of a thick slab.**  Let `f` be a normalised Morse function with
distinct critical values on `W` and `0 < a' < b' < 1` regular values such that at most one
critical point has its value in `[a', b']`.  Then there are levels `t₀ ≤ a'` and `b' ≤ t₁` and
a closed one-manifold `M₁` with a continuous injective map `K` of `[0, 1] × M₁` into `W`, a
local diffeomorphism off the two ends, which maps the end `0` to the level `t₀` and the end `1`
to the level `t₁`; and either the image of `K` contains the slab `f⁻¹ [a', b']`, or there is an
elementary piece `P` (disc, cap, pair of pants, reversed pair of pants) with a continuous
injective map `jP` of `P` into `W`, an orientation-preserving local diffeomorphism off the
boundary, mapping the incoming boundary to the level `t₀` and the outgoing boundary to the level
`t₁`, whose image is disjoint from the image of `K` and with it contains the slab; the image of
the disc lies above the level `a'` and the image of the cap below the level `b'`. -/
theorem IsMorseOn.exists_slab_model {W : BordismB M N} {f : W.carrier → ℝ}
    (hf : IsMorseOn W f 0 1) (hinj : InjOn f (criticalSet W f)) {a' b' : ℝ} (h0 : 0 < a')
    (hab : a' < b') (h1 : b' < 1)
    (hcrit : (criticalSet W f ∩ f ⁻¹' Icc a' b').Subsingleton)
    (hreg : ∀ x ∈ criticalSet W f, f x ≠ a' ∧ f x ≠ b') :
    ∃ (M₁ : ClosedOrientedManifold 1) (K : Icc (0 : ℝ) 1 × M₁.carrier → W.carrier)
      (t₀ t₁ : ℝ), t₀ ≤ a' ∧ b' ≤ t₁ ∧ Continuous K ∧ Function.Injective K ∧
      (∀ q : Icc (0 : ℝ) 1 × M₁.carrier, (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1 →
        IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ K q) ∧
      (∀ y, f (K (0, y)) = t₀) ∧ (∀ y, f (K (1, y)) = t₁) ∧
      (f ⁻¹' Icc a' b' ⊆ range K ∨
        ∃ (S L₀ : ClosedOrientedManifold 1) (P : BordismB S L₀) (ε₁ ε₂ : ℝ)
          (jP : P.carrier → W.carrier), IsElementaryPiece ε₁ ε₂ P ∧ Continuous jP ∧
          Function.Injective jP ∧
          (∀ w, w ∉ (𝓡∂ 2).boundary P.carrier →
            IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ jP w ∧
              P.orientation.PreservesAt W.orientation jP w) ∧
          (∀ q : EuclideanHalfSpace 1 × S.carrier, q.1.1 0 = 0 → f (jP (P.inCollar q)) = t₀) ∧
          (∀ q : EuclideanHalfSpace 1 × L₀.carrier, q.1.1 0 = 0 →
            f (jP (P.outCollar q)) = t₁) ∧
          Disjoint (range K) (range jP) ∧ f ⁻¹' Icc a' b' ⊆ range K ∪ range jP ∧
          (ε₁ = 1 → ∀ w, a' < f (jP w)) ∧ (ε₂ = -1 → ∀ w, f (jP w) < b')) := by
  obtain ⟨L, V, ι, t₀, ht₀, hιc, hιi, hιr, hιloc, hg, hnocrit⟩ :=
    hf.exists_upper_part hinj h0 (hab.trans h1) fun x hx => (hreg x hx).1
  have hdf : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, ℝ) f := hf.contMDiff.mdifferentiable (by simp)
  -- the points above the level `t₀` are off the incoming end of `V`
  have hoff : ∀ v : V.carrier, t₀ < f (ι v) → v ∉ V.inCollar '' {z | z.1.1 0 = 0} := by
    rintro v hv ⟨z, hz, rfl⟩
    exact hv.ne' (hg.apply_inCollar_of_eq_zero hz)
  -- the critical points of `f ∘ ι` are those of `f`
  have hcs : ∀ v, v ∈ criticalSet V (f ∘ ι) ↔ ι v ∈ criticalSet W f := by
    intro v
    by_cases hv : v ∈ V.inCollar '' {z | z.1.1 0 = 0}
    · obtain ⟨z, hz, rfl⟩ := hv
      have hval : f (ι (V.inCollar z)) = t₀ := hg.apply_inCollar_of_eq_zero hz
      constructor
      · intro hc
        refine absurd ?_ (hg.not_mem_boundary_of_mem_criticalSet hc)
        rw [V.boundary_eq]
        exact Or.inl ⟨z, hz, rfl⟩
      · intro hc
        exact absurd ⟨hval.ge, hval.le.trans ht₀⟩ (hnocrit _ hc)
    · exact Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hιloc v hv).1 (hdf _)
  by_cases hex : ∃ v ∈ criticalSet V (f ∘ ι), f (ι v) ≤ b'
  · -- the slab contains a critical point
    obtain ⟨p, hp, hpb⟩ := hex
    have hpW : ι p ∈ criticalSet W f := (hcs p).1 hp
    have hpb' : f (ι p) < b' := lt_of_le_of_ne hpb (hreg _ hpW).2
    have hpa : a' < f (ι p) := by
      by_contra hcon
      exact hnocrit _ hpW ⟨(hg.apply_mem_Icc p).1, not_lt.1 hcon⟩
    have hle : ∀ x ∈ criticalSet V (f ∘ ι), (f ∘ ι) x ≤ b' → x = p := by
      intro x hx hxb
      have hxW := (hcs x).1 hx
      have hxa : a' ≤ f (ι x) := by
        by_contra hcon
        exact hnocrit _ hxW ⟨(hg.apply_mem_Icc x).1, (not_le.1 hcon).le⟩
      exact hιi (hcrit ⟨hxW, hxa, hxb⟩ ⟨hpW, hpa.le, hpb⟩)
    obtain ⟨M₁, K, S, L₀, P, ε₁, ε₂, jP, hKc, hKi, hKloc, hK0, hK1, hP, hjc, hji, hjloc, hjin,
      hjout, hdisj, hcov, hmin, hmax⟩ := hg.exists_elementary_model hp hpb' h1 hle
    refine ⟨M₁, ι ∘ K, t₀, b', ht₀, le_rfl, hιc.comp hKc, hιi.comp hKi, ?_, hK0, hK1,
      Or.inr ⟨S, L₀, P, ε₁, ε₂, ι ∘ jP, hP, hιc.comp hjc, hιi.comp hji, ?_, hjin, hjout, ?_, ?_,
        ?_, ?_⟩⟩
    · intro q hq
      obtain ⟨h1', h2'⟩ := hKloc q hq
      exact IsLocalDiffeomorphAt.comp (𝓡∂ 2) W.carrier h1' (hιloc _ (hoff _ h2'.1)).1
    · intro w hw
      obtain ⟨h1', h2', h3'⟩ := hjloc w hw
      have hι := hιloc _ (hoff _ h3'.1)
      exact ⟨IsLocalDiffeomorphAt.comp (𝓡∂ 2) W.carrier h1' hι.1,
        Manifold.Orientation.PreservesAt.comp hι.2 h2'
        (hι.1.mdifferentiableAt (by simp)) (h1'.mdifferentiableAt (by simp))⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨q, rfl⟩ ⟨w, hw⟩
      exact Set.disjoint_left.1 hdisj ⟨q, rfl⟩ ⟨w, hιi hw⟩
    · intro x hx
      have hx1 : x ∈ range ι := by
        rw [hιr]
        exact ht₀.trans hx.1
      obtain ⟨v, rfl⟩ := hx1
      have hv : v ∈ range K ∪ range jP := by
        rw [hcov]
        exact hx.2
      rcases hv with ⟨q, rfl⟩ | ⟨w, rfl⟩
      · exact Or.inl ⟨q, rfl⟩
      · exact Or.inr ⟨w, rfl⟩
    · intro h w
      exact hpa.trans_le (hmin h w)
    · intro h w
      exact (hmax h w).trans_lt hpb'
  · -- the slab contains no critical point
    obtain ⟨T, hT, hT1, hTcrit⟩ : ∃ T : ℝ, b' < T ∧ T ≤ 1 ∧
        ∀ x ∈ criticalSet V (f ∘ ι), T ≤ (f ∘ ι) x := by
      by_cases hne : (criticalSet V (f ∘ ι)).Nonempty
      · obtain ⟨x₀, hx₀, hmin⟩ := Set.exists_min_image _ (f ∘ ι) hg.finite_criticalSet hne
        exact ⟨f (ι x₀), not_le.1 fun h => hex ⟨x₀, hx₀, h⟩, (hg.apply_mem_Icc x₀).2, hmin⟩
      · exact ⟨1, h1, le_rfl, fun x hx => absurd ⟨x, hx⟩ hne⟩
    obtain ⟨K, hKc, hKi, hKloc, hKval, hKr⟩ :=
      hg.exists_flow_cylinder (t₁ := (b' + T) / 2) (by linarith) (by linarith) hT1 hTcrit
    refine ⟨L, ι ∘ K, t₀, (b' + T) / 2, ht₀, by linarith, hιc.comp hKc, hιi.comp hKi, ?_, ?_, ?_,
      Or.inl ?_⟩
    · intro q hq
      refine IsLocalDiffeomorphAt.comp (𝓡∂ 2) W.carrier (hKloc q hq) (hιloc _ (hoff _ ?_)).1
      have h2 : (f ∘ ι) (K q) = t₀ + ((b' + T) / 2 - t₀) * (q.1 : ℝ) := hKval q
      have h3 : 0 < ((b' + T) / 2 - t₀) * (q.1 : ℝ) := mul_pos (by linarith) hq.1
      change t₀ < (f ∘ ι) (K q)
      linarith
    · intro y
      have h2 : (f ∘ ι) (K (0, y)) = t₀ + ((b' + T) / 2 - t₀) * ((0 : Icc (0 : ℝ) 1) : ℝ) :=
        hKval (0, y)
      rw [Set.Icc.coe_zero, mul_zero, add_zero] at h2
      exact h2
    · intro y
      have h2 : (f ∘ ι) (K (1, y)) = t₀ + ((b' + T) / 2 - t₀) * ((1 : Icc (0 : ℝ) 1) : ℝ) :=
        hKval (1, y)
      rw [Set.Icc.coe_one, mul_one] at h2
      change (f ∘ ι) (K (1, y)) = _
      linarith
    · intro x hx
      have hx1 : x ∈ range ι := by
        rw [hιr]
        exact ht₀.trans hx.1
      obtain ⟨v, rfl⟩ := hx1
      have hv : v ∈ range K := by
        rw [hKr]
        change f (ι v) ≤ (b' + T) / 2
        linarith [hx.2]
      obtain ⟨q, rfl⟩ := hv
      exact ⟨q, rfl⟩

end BordismB

