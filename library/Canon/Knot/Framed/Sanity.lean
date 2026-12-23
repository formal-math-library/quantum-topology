/-
Tests for `Canon.Knot.Framed`: framed links, their isotopy and equivalence, the blackboard framing,
and framed links given by annuli.
-/
import Canon.Knot.Framed
import Canon.Knot.Standard
import Canon.Diagram.Projection
import Canon.Diagram.Plane.Sanity
import Canon.Lemmas.Checks.Knot.FramedLinkBands
import Canon.Lemmas.Diagram.BlackboardWrithe
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Diagram.SelfCrossings
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Knot.ComplexCircles
import Canon.Lemmas.Knot.FramedTwistLinking
import Canon.Lemmas.Knot.BlackboardRepresentative
import Canon.Lemmas.Analysis.PlaneFamily
import Canon.Lemmas.Analysis.NormalBand
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.Lemmas.Knot.NonSmoothCurve

noncomputable section

namespace Knot

namespace FramedLink

namespace Sanity

open scoped Manifold ContDiff

section General

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-! ### The structure of a framed link -/

/-- A framed link is determined by its curves and its field. -/
theorem eq_of_toFun_eq_of_framing_eq {L L' : FramedLink F n}
    (h : ∀ i t, L.toFun i t = L'.toFun i t) (hf : ∀ i t, L.framing i t = L'.framing i t) :
    L = L' := by
  have h1 : L.toLink = L'.toLink := Link.ext h
  have h2 : L.framing = L'.framing := funext fun i => funext fun t => hf i t
  cases L
  cases L'
  dsimp only at h1 h2
  subst h1
  subst h2
  rfl

/-- The field of a framed link vanishes nowhere. -/
theorem framing_ne_zero (L : FramedLink F n) (i : Fin n) (t : ℝ) : L.framing i t ≠ 0 := by
  have h := L.not_tangent' i t 0
  simpa using h

/-- The velocity and the vector of the field are linearly independent at every point of a framed
link: they span a plane, the tangent plane of the band along the link. -/
theorem linearIndependent_deriv_framing (L : FramedLink F n) (i : Fin n) (t : ℝ) :
    LinearIndependent ℝ ![deriv (L.toFun i) t, L.framing i t] :=
  (LinearIndependent.pair_iff' (L.toLink.deriv_ne_zero i t)).2
    fun a h => L.not_tangent' i t a h.symm

/-- The field is a field on the link: two parameters with the same image carry the same vector. -/
theorem framing_eq_of_toFun_eq (L : FramedLink F n) (i j : Fin n) (s t : ℝ)
    (h : L.toFun i s = L.toFun j t) : L.framing i s = L.framing j t := by
  obtain ⟨rfl, k, hk⟩ := L.toLink.injective h
  have hs : s = t + k * (2 * Real.pi) := by linarith
  rw [hs]
  exact ((L.periodic_framing' i).int_mul k) t

/-- The curve obtained by pushing a component off itself along the field is a smooth curve. -/
theorem contDiff_pushOff (L : FramedLink F n) (ε : ℝ) (i : Fin n) :
    ContDiff ℝ ∞ fun t => L.toFun i t + ε • L.framing i t :=
  (L.toLink.contDiff i).add (contDiff_const.smul (L.contDiff_framing' i))

/-- The curve obtained by pushing a component off itself along the field is closed. -/
theorem periodic_pushOff (L : FramedLink F n) (ε : ℝ) (i : Fin n) :
    Function.Periodic (fun t => L.toFun i t + ε • L.framing i t) (2 * Real.pi) := by
  intro t
  simp only [L.toLink.periodic i t, L.periodic_framing' i t]

/-- The field of a framed link is bounded. -/
theorem exists_norm_framing_le (L : FramedLink F n) (i : Fin n) :
    ∃ C : ℝ, ∀ t, ‖L.framing i t‖ ≤ C := by
  have hc : Continuous fun t => ‖L.framing i t‖ := (L.contDiff_framing' i).continuous.norm
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).bddAbove_image
    hc.continuousOn
  refine ⟨C, fun t => ?_⟩
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico (by positivity : 0 < 2 * Real.pi) t 0
  have hper : L.framing i (t + k • (2 * Real.pi)) = L.framing i t := by
    rw [zsmul_eq_mul]
    exact ((L.periodic_framing' i).int_mul k) t
  rw [← hper]
  exact hC ⟨t + k • (2 * Real.pi), ⟨by simpa using hk.1, by linarith [hk.2]⟩, rfl⟩

/-! ### Framed isotopy -/

/-- Framed isotopy is reflexive. -/
theorem isotopic_refl (L : FramedLink F n) : L.IsotopicB L :=
  ⟨fun _ => L, fun i => (L.toLink.contDiff i).comp contDiff_snd,
    fun i => (L.contDiff_framing' i).comp contDiff_snd, rfl, rfl⟩

/-- Framed isotopy is symmetric: the family is run backwards. -/
theorem isotopic_symm {L L' : FramedLink F n} (h : L.IsotopicB L') : L'.IsotopicB L := by
  obtain ⟨G, h1, h2, h3, h4⟩ := h
  have hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((1 : ℝ) - p.1, p.2) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  refine ⟨fun u => G (1 - u), fun i => (h1 i).comp hφ, fun i => (h2 i).comp hφ, ?_, ?_⟩
  · simpa using h4
  · simpa using h3

/-- Framed isotopy is transitive: two families, slowed down near their ends, are run one after
the other. -/
theorem isotopic_trans {L L' L'' : FramedLink F n} (h : L.IsotopicB L') (h' : L'.IsotopicB L'') :
    L.IsotopicB L'' := by
  obtain ⟨G, hG1, hG2, hG0, hG1'⟩ := h
  obtain ⟨G', hG'1, hG'2, hG'0, hG'1'⟩ := h'
  have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition (3 * p.1), p.2) :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
  have hB : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition (3 * p.1 - 2), p.2) :=
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd
  have hagree : ∀ u : ℝ, 1 / 3 < u → u < 2 / 3 →
      G (Real.smoothTransition (3 * u)) = G' (Real.smoothTransition (3 * u - 2)) := by
    intro u hu hu'
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), hG1', hG'0]
  refine ⟨fun u => if u < 1 / 2 then G (Real.smoothTransition (3 * u))
    else G' (Real.smoothTransition (3 * u - 2)), ?_, ?_, ?_, ?_⟩
  · intro i
    have key := contDiff_ite_fst_lt ((hG1 i).comp hA) ((hG'1 i).comp hB) (a := 1 / 3)
      (b := 1 / 2) (c := 2 / 3) (by norm_num) (by norm_num)
      (fun p h1 h2 => by simp only [Function.comp, hagree p.1 h1 h2])
    have heq : (fun p : ℝ × ℝ => (if p.1 < 1 / 2 then G (Real.smoothTransition (3 * p.1))
        else G' (Real.smoothTransition (3 * p.1 - 2))).toFun i p.2) =
        fun p : ℝ × ℝ => if p.1 < 1 / 2 then
          ((fun q : ℝ × ℝ => (G q.1).toFun i q.2) ∘
            fun p : ℝ × ℝ => (Real.smoothTransition (3 * p.1), p.2)) p
        else ((fun q : ℝ × ℝ => (G' q.1).toFun i q.2) ∘
            fun p : ℝ × ℝ => (Real.smoothTransition (3 * p.1 - 2), p.2)) p := by
      funext p
      split_ifs <;> rfl
    rw [heq]
    exact key
  · intro i
    have key := contDiff_ite_fst_lt ((hG2 i).comp hA) ((hG'2 i).comp hB) (a := 1 / 3)
      (b := 1 / 2) (c := 2 / 3) (by norm_num) (by norm_num)
      (fun p h1 h2 => by simp only [Function.comp, hagree p.1 h1 h2])
    have heq : (fun p : ℝ × ℝ => (if p.1 < 1 / 2 then G (Real.smoothTransition (3 * p.1))
        else G' (Real.smoothTransition (3 * p.1 - 2))).framing i p.2) =
        fun p : ℝ × ℝ => if p.1 < 1 / 2 then
          ((fun q : ℝ × ℝ => (G q.1).framing i q.2) ∘
            fun p : ℝ × ℝ => (Real.smoothTransition (3 * p.1), p.2)) p
        else ((fun q : ℝ × ℝ => (G' q.1).framing i q.2) ∘
            fun p : ℝ × ℝ => (Real.smoothTransition (3 * p.1 - 2), p.2)) p := by
      funext p
      split_ifs <;> rfl
    rw [heq]
    exact key
  · simp [hG0]
  · have h1 : ¬ ((1 : ℝ) < 1 / 2) := by norm_num
    have h2 : Real.smoothTransition (3 * 1 - 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [h1, if_false, h2, hG'1']

/-- Forgetting the fields of a framed isotopy leaves an isotopy of links. -/
theorem isotopic_toLink {L L' : FramedLink F n} (h : L.IsotopicB L') :
    L.toLink.IsotopicB L'.toLink := by
  obtain ⟨G, h1, -, rfl, rfl⟩ := h
  exact ⟨fun u => (G u).toLink, fun i => Link.contMDiff_prod_iff_contDiff.2 (h1 i), rfl, rfl⟩

/-- Two fields on the same link give isotopic framed links as soon as no convex combination of
them is tangent to the link: the field is deformed along the segment. -/
theorem isotopic_of_segment (L L' : FramedLink F n) (hL : L.toLink = L'.toLink)
    (h : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t (c : ℝ),
      (1 - u) • L.framing i t + u • L'.framing i t ≠ c • deriv (L.toFun i) t) :
    L.IsotopicB L' := by
  have hφ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨fun u => ⟨L.toLink, fun i t => (1 - Real.smoothTransition u) • L.framing i t +
    Real.smoothTransition u • L'.framing i t, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (contDiff_const.smul (L.contDiff_framing' i)).add
      (contDiff_const.smul (L'.contDiff_framing' i))
  · intro i t
    simp only [L.periodic_framing' i t, L'.periodic_framing' i t]
  · intro i t c
    exact h _ (hφ u) i t c
  · intro i
    exact (L.toLink.contDiff i).comp contDiff_snd
  · intro i
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => L.framing i p.2 :=
      (L.contDiff_framing' i).comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => L'.framing i p.2 :=
      (L'.contDiff_framing' i).comp contDiff_snd
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub h3).smul h1).add (h3.smul h2)
  · exact eq_of_toFun_eq_of_framing_eq (fun _ _ => rfl)
      (fun i t => by simp [Real.smoothTransition.zero])
  · exact eq_of_toFun_eq_of_framing_eq (fun i t => by rw [hL])
      (fun i t => by simp [Real.smoothTransition.one])

/-- Rescaling the field by a positive function does not change the framed isotopy class: only
the direction of the field matters. -/
theorem isotopic_of_framing_eq_smul (L L' : FramedLink F n) (hL : L.toLink = L'.toLink)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i t, 0 < f i t)
    (h : ∀ i t, L'.framing i t = f i t • L.framing i t) : L.IsotopicB L' := by
  refine isotopic_of_segment L L' hL ?_
  intro u hu i t c hc
  rw [h i t, smul_smul, ← add_smul] at hc
  have hpos : 0 < 1 - u + u * f i t := by
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · rw [← h0]; norm_num
    · have := mul_pos h0 (hf i t)
      linarith [hu.2]
  apply L.not_tangent' i t ((1 - u + u * f i t)⁻¹ * c)
  rw [← smul_smul, ← hc, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

/-- Adding a tangent field to the field does not change the framed isotopy class: only the part
of the field transverse to the link matters. -/
theorem isotopic_of_framing_eq_add_tangent (L L' : FramedLink F n) (hL : L.toLink = L'.toLink)
    (g : Fin n → ℝ → ℝ)
    (h : ∀ i t, L'.framing i t = L.framing i t + g i t • deriv (L.toFun i) t) :
    L.IsotopicB L' := by
  refine isotopic_of_segment L L' hL ?_
  intro u _ i t c hc
  rw [h i t] at hc
  apply L.not_tangent' i t (c - u * g i t)
  have h2 : (1 - u) • L.framing i t + u • (L.framing i t + g i t • deriv (L.toFun i) t) =
      L.framing i t + (u * g i t) • deriv (L.toFun i) t := by
    rw [smul_add, smul_smul, ← add_assoc, ← add_smul]
    simp
  rw [h2] at hc
  rw [sub_smul, ← hc]
  simp

/-- **Only the members over the unit interval matter.**  A family of curves and fields, smooth
in the parameter of the family and the parameter of the circles together, whose members over
`[0, 1]` are framed links, is an isotopy from its member at `0` to its member at `1`: nothing is
lost by asking in the definition for a framed link at every real parameter. -/
theorem isotopic_of_forall_mem_Icc (Γ V : ℝ → Fin n → ℝ → F)
    (hΓ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 i p.2)
    (hV : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => V p.1 i p.2)
    (h : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∃ K : FramedLink F n,
      (∀ i t, K.toFun i t = Γ u i t) ∧ ∀ i t, K.framing i t = V u i t)
    {L L' : FramedLink F n} (hL : ∀ i t, L.toFun i t = Γ 0 i t)
    (hLV : ∀ i t, L.framing i t = V 0 i t) (hL' : ∀ i t, L'.toFun i t = Γ 1 i t)
    (hLV' : ∀ i t, L'.framing i t = V 1 i t) : L.IsotopicB L' := by
  have hσ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  choose K hK hKV using fun u : ℝ => h _ (hσ u)
  refine ⟨K, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · have e : (fun p : ℝ × ℝ => (K p.1).toFun i p.2) =
        fun p : ℝ × ℝ => Γ (Real.smoothTransition p.1) i p.2 := funext fun p => hK p.1 i p.2
    rw [e]
    exact (hΓ i).comp hsm
  · have e : (fun p : ℝ × ℝ => (K p.1).framing i p.2) =
        fun p : ℝ × ℝ => V (Real.smoothTransition p.1) i p.2 := funext fun p => hKV p.1 i p.2
    rw [e]
    exact (hV i).comp hsm
  · refine eq_of_toFun_eq_of_framing_eq (fun i t => ?_) fun i t => ?_
    · rw [hK, hL, Real.smoothTransition.zero]
    · rw [hKV, hLV, Real.smoothTransition.zero]
  · refine eq_of_toFun_eq_of_framing_eq (fun i t => ?_) fun i t => ?_
    · rw [hK, hL', Real.smoothTransition.one]
    · rw [hKV, hLV', Real.smoothTransition.one]

/-- The framed link `L` with its components reparametrised by the maps `φ i`, each of which lifts
an orientation-preserving diffeomorphism of the circle; the field is carried along. -/
def reparam (L : FramedLink F n) (φ : Fin n → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) : FramedLink F n :=
  ⟨L.toLink.reparam φ hφ hpos hper, fun i t => L.framing i (φ i t),
    fun i => (L.contDiff_framing' i).comp (hφ i),
    fun i t => by
      show L.framing i (φ i (t + 2 * Real.pi)) = L.framing i (φ i t)
      rw [hper, L.periodic_framing' i],
    fun i t c h => by
      have hd : HasDerivAt (fun s => L.toFun i (φ i s))
          (deriv (φ i) t • deriv (L.toFun i) (φ i t)) t :=
        (((L.toLink.contDiff i).differentiable (by simp) _).hasDerivAt).scomp t
          (((hφ i).differentiable (by simp) _).hasDerivAt)
      have he : deriv ((L.toLink.reparam φ hφ hpos hper).toFun i) t =
          deriv (φ i) t • deriv (L.toFun i) (φ i t) := hd.deriv
      rw [he, smul_smul] at h
      exact L.not_tangent' i (φ i t) _ h⟩

/-- **The parametrisation is harmless.**  A framed link is isotopic to each of its
reparametrisations: the framed isotopy class depends only on the oriented curves with their
field, not on the way the circles are parametrised. -/
theorem isotopic_reparam (L : FramedLink F n) (φ : Fin n → ℝ → ℝ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) :
    L.IsotopicB (reparam L φ hφ hpos hper) := by
  have hψ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 + p.1 * (φ i p.2 - p.2) := fun i =>
    contDiff_snd.add (contDiff_fst.mul (((hφ i).comp contDiff_snd).sub contDiff_snd))
  have hψu : ∀ (u : ℝ) i, ContDiff ℝ ∞ fun t : ℝ => t + u * (φ i t - t) := fun u i =>
    contDiff_id.add (contDiff_const.mul ((hφ i).sub contDiff_id))
  have hderiv : ∀ (u : ℝ) i t, deriv (fun t : ℝ => t + u * (φ i t - t)) t =
      1 + u * (deriv (φ i) t - 1) := fun u i t => by
    have h1 : HasDerivAt (φ i) (deriv (φ i) t) t :=
      ((hφ i).differentiable (by simp) _).hasDerivAt
    exact ((hasDerivAt_id t).add ((h1.sub (hasDerivAt_id t)).const_mul u)).deriv
  refine isotopic_of_forall_mem_Icc
    (fun u i t => L.toFun i (t + u * (φ i t - t)))
    (fun u i t => L.framing i (t + u * (φ i t - t)))
    (fun i => (L.toLink.contDiff i).comp (hψ i)) (fun i => (L.contDiff_framing' i).comp (hψ i))
    (fun u hu => ?_) (fun i t => by simp) (fun i t => by simp) (fun i t => ?_) (fun i t => ?_)
  · refine ⟨reparam L (fun i t => t + u * (φ i t - t)) (hψu u) (fun i t => ?_) fun i t => ?_,
      fun _ _ => rfl, fun _ _ => rfl⟩
    · rw [hderiv]
      have h0 := hpos i t
      nlinarith [hu.1, hu.2, mul_nonneg hu.1 h0.le]
    · rw [hper]
      ring
  · show L.toFun i (φ i t) = L.toFun i (t + 1 * (φ i t - t))
    congr 1
    ring
  · show L.framing i (φ i t) = L.framing i (t + 1 * (φ i t - t))
    congr 1
    ring

/-- In particular a shift of the parameters of the circles, which moves the starting points of
the components along the link, gives an isotopic framed link. -/
theorem isotopic_shift (L : FramedLink F n) (a : Fin n → ℝ) :
    ∃ K : FramedLink F n, (∀ i t, K.toFun i t = L.toFun i (t + a i)) ∧
      (∀ i t, K.framing i t = L.framing i (t + a i)) ∧ L.IsotopicB K := by
  have hd : ∀ i t, deriv (fun t : ℝ => t + a i) t = 1 := fun i t =>
    ((hasDerivAt_id t).add_const (a i)).deriv
  exact ⟨reparam L (fun i t => t + a i) (fun i => contDiff_id.add contDiff_const)
    (fun i t => by rw [hd]; exact one_pos) (fun i t => by ring), fun _ _ => rfl, fun _ _ => rfl,
    isotopic_reparam L _ _ _ _⟩

/-! ### Equivalence of framed oriented links -/

/-- The framed link `L` with its components relabelled by a permutation `σ`: the `j`-th component
is the `σ j`-th component of `L`, with its field. -/
def relabel (L : FramedLink F n) (σ : Equiv.Perm (Fin n)) : FramedLink F n :=
  ⟨L.toLink.reindex σ, fun j => L.framing (σ j), fun j => L.contDiff_framing' (σ j),
    fun j => L.periodic_framing' (σ j), fun j => L.not_tangent' (σ j)⟩

/-- Two framed links are equivalent exactly when a relabelling of the first is isotopic to the
second. -/
theorem equivalent_iff_relabel {L L' : FramedLink F n} :
    L.Equivalent L' ↔ ∃ σ : Equiv.Perm (Fin n), (relabel L σ).IsotopicB L' := by
  constructor
  · rintro ⟨σ, K, h1, h2, h3⟩
    have hK : K = relabel L σ := eq_of_toFun_eq_of_framing_eq h1 h2
    exact ⟨σ, hK ▸ h3⟩
  · rintro ⟨σ, h⟩
    exact ⟨σ, relabel L σ, fun _ _ => rfl, fun _ _ => rfl, h⟩

/-- Isotopic framed links stay isotopic after the same relabelling. -/
theorem isotopic_relabel {L L' : FramedLink F n} (h : L.IsotopicB L') (σ : Equiv.Perm (Fin n)) :
    (relabel L σ).IsotopicB (relabel L' σ) := by
  obtain ⟨G, h1, h2, rfl, rfl⟩ := h
  exact ⟨fun u => relabel (G u) σ, fun j => h1 (σ j), fun j => h2 (σ j), rfl, rfl⟩

/-- Isotopic framed links are equivalent. -/
theorem equivalent_of_isotopic {L L' : FramedLink F n} (h : L.IsotopicB L') : L.Equivalent L' :=
  equivalent_iff_relabel.2 ⟨1, h⟩

/-- A framed link is equivalent to each of its relabellings. -/
theorem equivalent_relabel (L : FramedLink F n) (σ : Equiv.Perm (Fin n)) :
    L.Equivalent (relabel L σ) :=
  equivalent_iff_relabel.2 ⟨σ, isotopic_refl _⟩

/-- Framed equivalence is symmetric. -/
theorem equivalent_symm {L L' : FramedLink F n} (h : L.Equivalent L') : L'.Equivalent L := by
  obtain ⟨σ, hσ⟩ := equivalent_iff_relabel.1 h
  refine equivalent_iff_relabel.2 ⟨σ⁻¹, ?_⟩
  have h1 := isotopic_symm (isotopic_relabel hσ σ⁻¹)
  have h2 : relabel (relabel L σ) σ⁻¹ = L :=
    eq_of_toFun_eq_of_framing_eq (fun i t => by simp [relabel, Link.reindex, Link.sublink])
      (fun i t => by simp [relabel])
  rwa [h2] at h1

/-- Framed equivalence is transitive. -/
theorem equivalent_trans {L L' L'' : FramedLink F n} (h : L.Equivalent L')
    (h' : L'.Equivalent L'') : L.Equivalent L'' := by
  obtain ⟨σ, hσ⟩ := equivalent_iff_relabel.1 h
  obtain ⟨τ, hτ⟩ := equivalent_iff_relabel.1 h'
  refine equivalent_iff_relabel.2 ⟨σ * τ, ?_⟩
  have h1 := isotopic_relabel hσ τ
  have h2 : relabel (relabel L σ) τ = relabel L (σ * τ) :=
    eq_of_toFun_eq_of_framing_eq (fun i t => by simp [relabel, Link.reindex, Link.sublink])
      (fun i t => by simp [relabel])
  rw [h2] at h1
  exact isotopic_trans h1 hτ

/-- Forgetting the fields of equivalent framed links leaves equivalent oriented links. -/
theorem equivalent_toLink {L L' : FramedLink F n} (h : L.Equivalent L') :
    L.toLink.Equivalent L'.toLink := by
  obtain ⟨σ, hσ⟩ := equivalent_iff_relabel.1 h
  exact ⟨σ, isotopic_toLink hσ⟩

/-- For framed knots there is nothing to relabel: equivalence is framed isotopy. -/
theorem equivalent_iff_isotopic_of_knot {K K' : FramedLink F 1} :
    K.Equivalent K' ↔ K.IsotopicB K' := by
  refine ⟨fun h => ?_, equivalent_of_isotopic⟩
  obtain ⟨σ, hσ⟩ := equivalent_iff_relabel.1 h
  have hσ1 : σ = 1 := Subsingleton.elim _ _
  have h2 : relabel K σ = K := by
    rw [hσ1]
    exact eq_of_toFun_eq_of_framing_eq (fun i t => rfl) (fun i t => rfl)
  rwa [h2] at hσ

end General

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-! ### Normal fields in a Euclidean space -/

/-- The component of the field normal to the link vanishes nowhere: a nowhere-tangent field
projects to a nowhere-vanishing section of the normal bundle. -/
theorem normal_component_ne_zero (L : FramedLink E n) (i : Fin n) (t : ℝ) :
    L.framing i t - (inner ℝ (L.framing i t) (deriv (L.toFun i) t) /
      inner ℝ (deriv (L.toFun i) t) (deriv (L.toFun i) t)) • deriv (L.toFun i) t ≠ 0 :=
  fun h => L.not_tangent' i t _ (sub_eq_zero.1 h)

/-- A smooth closed nowhere-vanishing field of vectors perpendicular to a link is the field of a
framed link: framed links with a perpendicular field, as in the second source, are framed
links. -/
theorem exists_of_perp (L : Link 𝓘(ℝ, E) E n) (v : Fin n → ℝ → E)
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (hper : ∀ i, Function.Periodic (v i) (2 * Real.pi))
    (h0 : ∀ i t, v i t ≠ 0) (hperp : ∀ i t, inner ℝ (v i t) (deriv (L i) t) = 0) :
    ∃ K : FramedLink E n, K.toLink = L ∧ K.framing = v := by
  refine ⟨⟨L, v, hv, hper, ?_⟩, rfl, rfl⟩
  intro i t c hc
  have h1 : inner ℝ (v i t) (v i t) = 0 := by
    nth_rewrite 2 [hc]
    rw [inner_smul_right, hperp i t, mul_zero]
  exact h0 i t (inner_self_eq_zero.1 h1)

/-- Every framed link is isotopic, through a deformation of its field alone, to a framed link
whose field is perpendicular to the link: the field may be replaced by its normal component. -/
theorem exists_isotopic_perp (L : FramedLink E n) :
    ∃ K : FramedLink E n, K.toLink = L.toLink ∧
      (∀ i t, inner ℝ (K.framing i t) (deriv (K.toFun i) t) = 0) ∧ L.IsotopicB K := by
  have hT : ∀ i, ContDiff ℝ ∞ (deriv (L.toFun i)) := fun i =>
    (contDiff_infty_iff_deriv.1 (L.toLink.contDiff i)).2
  have hTT : ∀ i t, inner ℝ (deriv (L.toFun i) t) (deriv (L.toFun i) t) ≠ 0 := fun i t h =>
    L.toLink.deriv_ne_zero i t (inner_self_eq_zero.1 h)
  have hTper : ∀ i, Function.Periodic (deriv (L.toFun i)) (2 * Real.pi) := fun i =>
    NormalBand.periodic_deriv (L.toLink.periodic i)
  set g : Fin n → ℝ → ℝ := fun i t => -(inner ℝ (L.framing i t) (deriv (L.toFun i) t) /
    inner ℝ (deriv (L.toFun i) t) (deriv (L.toFun i) t)) with hg
  have hgs : ∀ i, ContDiff ℝ ∞ (g i) := fun i =>
    (((L.contDiff_framing' i).inner ℝ (hT i)).div ((hT i).inner ℝ (hT i)) (hTT i)).neg
  refine ⟨⟨L.toLink, fun i t => L.framing i t + g i t • deriv (L.toFun i) t, ?_, ?_, ?_⟩, rfl,
    ?_, ?_⟩
  · intro i
    exact (L.contDiff_framing' i).add ((hgs i).smul (hT i))
  · intro i t
    simp only [hg, L.periodic_framing' i t, hTper i t]
  · intro i t c hc
    apply L.not_tangent' i t (c - g i t)
    rw [sub_smul, ← hc]
    simp
  · intro i t
    show inner ℝ (L.framing i t + g i t • deriv (L.toFun i) t) (deriv (L.toFun i) t) = 0
    rw [inner_add_left, inner_smul_left]
    simp only [hg, RCLike.conj_to_real]
    rw [neg_mul, div_mul_cancel₀ _ (hTT i t), add_neg_cancel]
  · exact isotopic_of_framing_eq_add_tangent L _ rfl g fun i t => rfl

end Inner

section Space

/-! ### Framed knots and links in `ℝ³` -/

/-- The vertical vector `(0, 0, 1)` is nowhere a multiple of the velocity of the plane circle. -/
theorem vertical_ne_smul_deriv_unknotCurve (t c : ℝ) :
    (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ≠ c • deriv unknotCurve t := by
  rw [(hasDerivAt_unknotCurve t).deriv]
  intro h
  have h2 : (1 : ℝ) = c * 0 := congrFun (congrArg WithLp.ofLp h) 2
  simp at h2

/-- The position vector of the plane circle is nowhere a multiple of its velocity. -/
theorem radial_ne_smul_deriv_unknotCurve (t c : ℝ) :
    unknotCurve t ≠ c • deriv unknotCurve t := by
  rw [(hasDerivAt_unknotCurve t).deriv]
  intro h
  have h0 : Real.cos t = c * -Real.sin t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.sin t = c * Real.cos t := congrFun (congrArg WithLp.ofLp h) 1
  have key : Real.sin t ^ 2 + Real.cos t ^ 2 = 0 := by
    have e1 : Real.cos t ^ 2 = Real.cos t * (c * -Real.sin t) := by rw [← h0]; ring
    have e2 : Real.sin t ^ 2 = Real.sin t * (c * Real.cos t) := by rw [← h1]; ring
    rw [e1, e2]
    ring
  rw [Real.sin_sq_add_cos_sq] at key
  exact one_ne_zero key

/-- The unknot with the vertical field `(0, 0, 1)`: the plane circle with the blackboard framing
of its projection to its own plane. -/
def unknotVertical : FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨unknot, fun _ _ => !₂[0, 0, 1], fun _ => contDiff_const, fun _ _ => rfl,
    fun _ t c => vertical_ne_smul_deriv_unknotCurve t c⟩

/-- The unknot with the radial field `(cos t, sin t, 0)`, which lies in the plane of the circle
and points away from its centre. -/
def unknotRadial : FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨unknot, fun _ t => unknotCurve t, fun _ => contDiff_unknotCurve, fun _ => periodic_unknotCurve,
    fun _ t c => radial_ne_smul_deriv_unknotCurve t c⟩

/-- The field `cos (k t) (cos t, sin t, 0) + sin (k t) (0, 0, 1)`, which turns `k` times around
the plane circle. -/
def twistField (k : ℤ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (k * t) * Real.cos t, Real.cos (k * t) * Real.sin t, Real.sin (k * t)]

/-- The twisting field is nowhere a multiple of the velocity of the plane circle. -/
theorem twistField_ne_smul_deriv_unknotCurve (k : ℤ) (t c : ℝ) :
    twistField k t ≠ c • deriv unknotCurve t := by
  rw [(hasDerivAt_unknotCurve t).deriv]
  intro h
  have h0 : Real.cos (k * t) * Real.cos t = c * -Real.sin t :=
    congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.cos (k * t) * Real.sin t = c * Real.cos t :=
    congrFun (congrArg WithLp.ofLp h) 1
  have h2 : Real.sin (k * t) = c * 0 := congrFun (congrArg WithLp.ofLp h) 2
  have hc : Real.cos (k * t) = 0 := by
    have e : Real.cos (k * t) = Real.cos (k * t) * Real.cos t * Real.cos t +
        Real.cos (k * t) * Real.sin t * Real.sin t := by
      have := Real.sin_sq_add_cos_sq t
      linear_combination -Real.cos (k * t) * this
    rw [e, h0, h1]
    ring
  have hs : Real.sin (k * t) = 0 := by simpa using h2
  have := Real.sin_sq_add_cos_sq (k * t)
  rw [hc, hs] at this
  norm_num at this

/-- The unknot with the field that turns `k` times around it. -/
def unknotTwisted (k : ℤ) : FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨unknot, fun _ => twistField k,
    fun _ => by
      unfold twistField
      rw [contDiff_euclidean]
      have ck : ContDiff ℝ ∞ fun t : ℝ => Real.cos (k * t) :=
        Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
      have sk : ContDiff ℝ ∞ fun t : ℝ => Real.sin (k * t) :=
        Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
      intro i
      fin_cases i
      · exact ck.mul Real.contDiff_cos
      · exact ck.mul Real.contDiff_sin
      · exact sk,
    fun _ t => by
      have hk : (k : ℝ) * (t + 2 * Real.pi) = k * t + k * (2 * Real.pi) := by ring
      simp only [twistField, hk, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
        Real.cos_add_two_pi, Real.sin_add_two_pi],
    fun _ t c => twistField_ne_smul_deriv_unknotCurve k t c⟩

/-- Without twist, the twisting field is the radial field. -/
theorem unknotTwisted_zero : unknotTwisted 0 = unknotRadial := by
  refine eq_of_toFun_eq_of_framing_eq (fun _ _ => rfl) fun i t => ?_
  show twistField 0 t = unknotCurve t
  simp [twistField, unknotCurve]

/-- The vertical field and the radial field on the plane circle give isotopic framed knots: the
field parallel to the plane of the diagram and the field along the direction of projection are
two forms of the blackboard framing. -/
theorem unknotVertical_isotopic_unknotRadial : unknotVertical.IsotopicB unknotRadial := by
  refine isotopic_of_segment _ _ rfl ?_
  intro u _ i t c h
  have hd : deriv (unknotVertical.toFun i) t =
      (!₂[-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3)) :=
    (hasDerivAt_unknotCurve t).deriv
  rw [hd] at h
  have h0 : (1 - u) * 0 + u * Real.cos t = c * -Real.sin t :=
    congrFun (congrArg WithLp.ofLp h) 0
  have h1 : (1 - u) * 0 + u * Real.sin t = c * Real.cos t :=
    congrFun (congrArg WithLp.ofLp h) 1
  have h2 : (1 - u) * 1 + u * 0 = c * 0 := congrFun (congrArg WithLp.ofLp h) 2
  have hu : u = 1 := by linarith
  subst hu
  have key : Real.sin t ^ 2 + Real.cos t ^ 2 = 0 := by
    have e1 : Real.cos t ^ 2 = Real.cos t * (c * -Real.sin t) := by rw [← h0]; ring
    have e2 : Real.sin t ^ 2 = Real.sin t * (c * Real.cos t) := by rw [← h1]; ring
    rw [e1, e2]
    ring
  rw [Real.sin_sq_add_cos_sq] at key
  exact one_ne_zero key

/-! ### The blackboard framing -/

/-- The vector of the field of a blackboard framed link is `(0, 0, 1)` at every point. -/
theorem framing_eq_of_isBlackboard {n : ℕ} {K : FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (h : K.IsBlackboard) (i : Fin n) (t : ℝ) : K.framing i t = !₂[0, 0, 1] := by
  rw [h i t]
  ext j
  fin_cases j <;> simp

/-- A constant field `(0, 0, 1)` is the blackboard framing. -/
theorem isBlackboard_of_framing_eq {n : ℕ} {K : FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (h : ∀ i t, K.framing i t = !₂[0, 0, 1]) : K.IsBlackboard := by
  intro i t
  rw [h i t]
  ext j
  fin_cases j <;> simp

/-- A link in `ℝ³` carries the blackboard framing exactly when no tangent line of the link is
parallel to the third coordinate axis, that is, when its diagram is an immersed curve. -/
theorem exists_isBlackboard_iff {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    (∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) n, K.toLink = L ∧ K.IsBlackboard) ↔
      ∀ i t (c : ℝ), (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ≠ c • deriv (L i) t := by
  constructor
  · rintro ⟨K, rfl, hK⟩ i t c
    rw [← framing_eq_of_isBlackboard hK i t]
    exact K.not_tangent' i t c
  · intro h
    exact ⟨⟨L, fun _ _ => !₂[0, 0, 1], fun _ => contDiff_const, fun _ _ => rfl, h⟩, rfl,
      isBlackboard_of_framing_eq fun _ _ => rfl⟩

/-- The blackboard framing is unique: a link in `ℝ³` determines at most one blackboard framed
link. -/
theorem isBlackboard_unique {n : ℕ} {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (h : K.IsBlackboard) (h' : K'.IsBlackboard) (hL : K.toLink = K'.toLink) : K = K' :=
  eq_of_toFun_eq_of_framing_eq (fun i t => by rw [hL]) fun i t => by rw [h i t, h' i t]

/-- The push-off of a blackboard framed link along its field is the translate of the link along
the third coordinate axis: the parallel copy lies straight above the link. -/
theorem pushOff_of_isBlackboard {n : ℕ} {K : FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (h : K.IsBlackboard) (ε : ℝ) (i : Fin n) (t : ℝ) :
    K.toFun i t + ε • K.framing i t = K.toFun i t + !₂[0, 0, ε] := by
  rw [framing_eq_of_isBlackboard h i t]
  congr 1
  ext j
  fin_cases j <;> simp

/-- The unknot with the vertical field carries the blackboard framing. -/
theorem isBlackboard_unknotVertical : unknotVertical.IsBlackboard :=
  isBlackboard_of_framing_eq fun _ _ => rfl

/-- The radial field on the plane circle is not the blackboard framing: it is not constant. -/
theorem not_isBlackboard_unknotRadial : ¬ unknotRadial.IsBlackboard := by
  intro h
  have h1 : unknotCurve 0 = unknotCurve Real.pi := (h 0 0).trans (h 0 Real.pi).symm
  have h2 : Real.cos 0 = Real.cos Real.pi := congrFun (congrArg WithLp.ofLp h1) 0
  rw [Real.cos_zero, Real.cos_pi] at h2
  norm_num at h2

/-- The constant field `(1, 0, 0)` is no framing of the plane circle: it is tangent to the circle
at the parameter `π / 2`, although it vanishes nowhere. -/
theorem not_exists_framing_unknot_const :
    ¬ ∃ L : FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
      L.toLink = unknot ∧ ∀ t, L.framing 0 t = !₂[1, 0, 0] := by
  rintro ⟨L, hL, hv⟩
  apply L.not_tangent' 0 (Real.pi / 2) (-1)
  have hd : deriv (L.toFun 0) (Real.pi / 2) =
      (!₂[-Real.sin (Real.pi / 2), Real.cos (Real.pi / 2), 0] : EuclideanSpace ℝ (Fin 3)) := by
    have : L.toFun 0 = unknotCurve := by
      show L.toLink.toFun 0 = unknotCurve
      rw [hL]
      rfl
    rw [this]
    exact (hasDerivAt_unknotCurve _).deriv
  rw [hv, hd, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ext i
  fin_cases i <;> simp

/-- The field `cos (t / 2) (cos t, sin t, 0) + sin (t / 2) (0, 0, 1)`, which makes half a turn
around the plane circle, is no framing: it does not close up. -/
theorem not_exists_framing_unknot_half_twist :
    ¬ ∃ L : FramedLink (EuclideanSpace ℝ (Fin 3)) 1, L.toLink = unknot ∧ ∀ t, L.framing 0 t =
      !₂[Real.cos (t / 2) * Real.cos t, Real.cos (t / 2) * Real.sin t, Real.sin (t / 2)] := by
  rintro ⟨L, -, hv⟩
  have h := L.periodic_framing' 0 0
  rw [hv, hv] at h
  have h0 : Real.cos ((0 + 2 * Real.pi) / 2) * Real.cos (0 + 2 * Real.pi) =
      Real.cos (0 / 2) * Real.cos 0 := congrFun (congrArg WithLp.ofLp h) 0
  have e : (0 + 2 * Real.pi) / 2 = Real.pi := by ring
  rw [e, zero_add, Real.cos_two_pi, zero_div, Real.cos_zero, Real.cos_pi] at h0
  norm_num at h0

/-- A field on the plane circle that is nowhere tangent and is only once continuously
differentiable is no framing: smooth means infinitely differentiable. -/
theorem not_exists_framing_unknot_rough :
    ¬ ∃ L : FramedLink (EuclideanSpace ℝ (Fin 3)) 1, L.toLink = unknot ∧
      ∀ t, L.framing 0 t = !₂[Real.sin t * |Real.sin t|, 0, 1] := by
  rintro ⟨L, -, hv⟩
  refine not_contDiff_two_roughHeight ?_
  have h : ContDiff ℝ 2 fun t => L.framing 0 t 0 :=
    contDiff_euclidean.1 ((L.contDiff_framing' 0).of_le (WithTop.coe_le_coe.2 le_top)) 0
  have e : (fun t => L.framing 0 t 0) = roughHeight := funext fun t => by rw [hv]; rfl
  rwa [e] at h

/-- The vertical vector is nowhere a multiple of the velocity of the trefoil curve on a torus of
core radius `u > 1`: the horizontal part of the velocity vanishes nowhere. -/
theorem vertical_ne_smul_deriv_trefoilFamily {u : ℝ} (hu : 1 < u) (t c : ℝ) :
    (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ≠ c • deriv (trefoilFamily u) t := by
  rw [(hasDerivAt_trefoilFamily u t).deriv]
  intro h
  have h0 : (0 : ℝ) = c * (-(3 * Real.sin (3 * t)) * Real.cos (2 * t)
      + (u + Real.cos (3 * t)) * (-(2 * Real.sin (2 * t)))) :=
    congrFun (congrArg WithLp.ofLp h) 0
  have h1 : (0 : ℝ) = c * (-(3 * Real.sin (3 * t)) * Real.sin (2 * t)
      + (u + Real.cos (3 * t)) * (2 * Real.cos (2 * t))) :=
    congrFun (congrArg WithLp.ofLp h) 1
  have h2 : (1 : ℝ) = c * (3 * Real.cos (3 * t)) := congrFun (congrArg WithLp.ofLp h) 2
  have hc : c ≠ 0 := by
    rintro rfl
    simp at h2
  have h0' := (mul_eq_zero.1 h0.symm).resolve_left hc
  have h1' := (mul_eq_zero.1 h1.symm).resolve_left hc
  have hcs2 := Real.sin_sq_add_cos_sq (2 * t)
  have key : (-(3 * Real.sin (3 * t)) * Real.cos (2 * t)
        + (u + Real.cos (3 * t)) * (-(2 * Real.sin (2 * t)))) ^ 2
      + (-(3 * Real.sin (3 * t)) * Real.sin (2 * t)
        + (u + Real.cos (3 * t)) * (2 * Real.cos (2 * t))) ^ 2
      = (9 * Real.sin (3 * t) ^ 2 + 4 * (u + Real.cos (3 * t)) ^ 2)
        * (Real.sin (2 * t) ^ 2 + Real.cos (2 * t) ^ 2) := by ring
  rw [h0', h1', hcs2] at key
  have hpos : 0 < u + Real.cos (3 * t) := by linarith [Real.neg_one_le_cos (3 * t)]
  nlinarith [sq_nonneg (Real.sin (3 * t)), sq_pos_of_pos hpos]

/-- The trefoil on the torus of core radius `2 + s`, where `s` runs from `0` to `1` as the
parameter `u` runs from `0` to `1`, with the vertical field: a family of framed trefoil knots with
the blackboard framing of their projection along the axis of the torus. -/
def trefoilFramed (u : ℝ) : FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨Link.ofContDiff (fun _ => trefoilFamily (2 + Real.smoothTransition u))
      (fun _ => contDiff_trefoilFamily _) (fun _ => periodic_trefoilFamily _)
      (fun _ => deriv_trefoilFamily_ne_zero (by linarith [Real.smoothTransition.nonneg u]))
      (fun i j _ _ h => ⟨Subsingleton.elim i j,
        trefoilFamily_injective (by linarith [Real.smoothTransition.nonneg u]) h⟩),
    fun _ _ => !₂[0, 0, 1], fun _ => contDiff_const, fun _ _ => rfl,
    fun _ t c => vertical_ne_smul_deriv_trefoilFamily
      (by linarith [Real.smoothTransition.nonneg u]) t c⟩

/-- The left trefoil carries the blackboard framing: the first member of the family of framed
trefoils. -/
theorem trefoilFramed_zero :
    (trefoilFramed 0).toLink = leftTrefoil ∧ (trefoilFramed 0).IsBlackboard := by
  refine ⟨Link.ext fun i t => ?_, isBlackboard_of_framing_eq fun _ _ => rfl⟩
  show trefoilFamily (2 + Real.smoothTransition 0) t = trefoilCurve t
  rw [Real.smoothTransition.zero, add_zero, trefoilFamily_two]

/-- The last member of the family of framed trefoils lies on the torus of core radius `3`. -/
theorem trefoilFramed_one (t : ℝ) : (trefoilFramed 1).toFun 0 t = trefoilFamily 3 t := by
  show trefoilFamily (2 + Real.smoothTransition 1) t = trefoilFamily 3 t
  rw [Real.smoothTransition.one]
  norm_num

/-- The blackboard framed trefoils on the tori of core radius `2` and `3` are isotopic as framed
knots: the torus is widened, and the vertical field is carried along. -/
theorem trefoilFramed_isotopic : (trefoilFramed 0).IsotopicB (trefoilFramed 1) := by
  refine ⟨trefoilFramed, fun _ => ?_, fun _ => contDiff_const, rfl, rfl⟩
  exact contDiff_trefoilFamily_uncurry.comp
    ((contDiff_const.add (Real.smoothTransition.contDiff.comp contDiff_fst)).prodMk contDiff_snd)

/-- No framed knot over the circle `t ↦ (cos t, 0, sin t)` of the plane `y = 0` carries the
blackboard framing: the circle has vertical tangent lines. -/
theorem not_exists_isBlackboard_xzCircle :
    ¬ ∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
      K.toFun 0 = xzCircle 0 ∧ K.IsBlackboard := by
  rintro ⟨K, hK, hb⟩
  apply K.not_tangent' 0 0 1
  rw [framing_eq_of_isBlackboard hb 0 0, hK, (hasDerivAt_xzCircle 0 0).deriv, Real.sin_zero,
    Real.cos_zero]
  ext i
  fin_cases i <;> simp

/-- The blackboard framing in its other usual form, a field that is parallel to the plane of the
diagram and perpendicular to the link, gives the same framed link up to isotopy: such a field is
isotopic to the constant vertical field. -/
theorem isotopic_of_isBlackboard_of_horizontal_perp {n : ℕ}
    (K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (h : K.IsBlackboard)
    (hL : K.toLink = K'.toLink)
    (h' : ∀ i t, K'.framing i t 2 = 0 ∧ inner ℝ (K'.framing i t) (deriv (K'.toFun i) t) = 0) :
    K.IsotopicB K' := by
  refine isotopic_of_segment K K' hL ?_
  intro u _ i t c hc
  have hT : deriv (K.toFun i) t = deriv (K'.toFun i) t := by
    show deriv (K.toLink.toFun i) t = deriv (K'.toLink.toFun i) t
    rw [hL]
  rw [framing_eq_of_isBlackboard h i t] at hc
  have hz : inner ℝ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) (K'.framing i t) = 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, (h' i t).1]
  have h1 := congrArg (fun w => inner ℝ w (K'.framing i t)) hc
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, hz, mul_zero, zero_add] at h1
  rw [hT, real_inner_comm (K'.framing i t) (deriv (K'.toFun i) t), (h' i t).2, mul_zero] at h1
  have hv : inner ℝ (K'.framing i t) (K'.framing i t) ≠ 0 := fun h0 =>
    framing_ne_zero K' i t (inner_self_eq_zero.1 h0)
  have hu : u = 0 := (mul_eq_zero.1 h1).resolve_right hv
  subst hu
  apply K.not_tangent' i t c
  rw [framing_eq_of_isBlackboard h i t]
  simpa using hc

/-- The constant field `(0, 1, 1)` is nowhere a multiple of the velocity of a horizontal unit
circle. -/
theorem diagonal_ne_smul_deriv_xyCircle (a t c : ℝ) :
    (!₂[0, 1, 1] : EuclideanSpace ℝ (Fin 3)) ≠ c • deriv (xyCircle a) t := by
  rw [(hasDerivAt_xyCircle a t).deriv]
  intro h
  have h2 : (1 : ℝ) = c * 0 := congrFun (congrArg WithLp.ofLp h) 2
  simp at h2

/-- The constant field `(0, 1, 1)` is nowhere a multiple of the velocity of a vertical unit
circle. -/
theorem diagonal_ne_smul_deriv_xzCircle (a t c : ℝ) :
    (!₂[0, 1, 1] : EuclideanSpace ℝ (Fin 3)) ≠ c • deriv (xzCircle a) t := by
  rw [(hasDerivAt_xzCircle a t).deriv]
  intro h
  have h1 : (1 : ℝ) = c * 0 := congrFun (congrArg WithLp.ofLp h) 1
  simp at h1

/-- The Hopf link with the constant field `(0, 1, 1)` on both components. -/
def hopfFramed : FramedLink (EuclideanSpace ℝ (Fin 3)) 2 :=
  ⟨hopfLink, fun _ _ => !₂[0, 1, 1], fun _ => contDiff_const, fun _ _ => rfl, by
    intro i t c
    fin_cases i
    · show (!₂[0, 1, 1] : EuclideanSpace ℝ (Fin 3)) ≠ c • deriv (hopfCurve 0) t
      rw [hopfCurve_zero, unknotCurve_eq_xyCircle]
      exact diagonal_ne_smul_deriv_xyCircle 0 t c
    · show (!₂[0, 1, 1] : EuclideanSpace ℝ (Fin 3)) ≠ c • deriv (hopfCurve 1) t
      rw [hopfCurve_one]
      exact diagonal_ne_smul_deriv_xzCircle 1 t c⟩

/-- The trivial link with two components with the constant field `(0, 1, 1)` on both
components. -/
def unlinkFramed : FramedLink (EuclideanSpace ℝ (Fin 3)) 2 :=
  ⟨unlink 2, fun _ _ => !₂[0, 1, 1], fun _ => contDiff_const, fun _ _ => rfl,
    fun i t c => diagonal_ne_smul_deriv_xyCircle (3 * ((i : ℕ) : ℝ)) t c⟩

/-- The framed Hopf link and the framed trivial link with two components are not equivalent,
although their fields are the same: the Gauss linking integral of the two components is negative
for the first and zero for the second. -/
theorem not_equivalent_hopfFramed_unlinkFramed : ¬ hopfFramed.Equivalent unlinkFramed := by
  intro h
  obtain ⟨σ, G, hG, h0, h1⟩ := equivalent_toLink h
  have hσ : σ 0 ≠ σ 1 := fun h => by simpa using σ.injective h
  have key := linkingIntegral_eq_of_contMDiff_family (F := fun u => (G u).toFun) hG
    (fun u i => (G u).periodic i) (fun u i j s t h => ((G u).injective h).1)
    (i := 0) (j := 1) (by decide) 0 1
  have e0 : ∀ i, (G 0).toFun i = hopfCurve (σ i) := fun i => by rw [h0]; rfl
  have e1 : ∀ i, (G 1).toFun i = unlinkCurve i := fun i => by rw [h1]; rfl
  rw [e0, e0, e1, e1, linkingIntegral_unlinkCurve] at key
  exact (linkingIntegral_hopfCurve_neg hσ).ne key

/-! ### The twist of the field is seen by the linking integral -/

/-- **The linking integral with the push-off is an invariant of framed isotopy.**  If two framed
links in `ℝ³` are isotopic, then for all small `ε > 0` the Gauss linking integral of a component
with its push-off by `ε` along the field is the same for both. -/
theorem exists_pos_linkingIntegral_pushOff_eq {n : ℕ}
    {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : K.IsotopicB K') :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i : Fin n,
      linkingIntegral (K.toFun i) (fun t => K.toFun i t + ε • K.framing i t) =
        linkingIntegral (K'.toFun i) (fun t => K'.toFun i t + ε • K'.framing i t) := by
  obtain ⟨G, hG1, hG2, rfl, rfl⟩ := h
  have hc : ∀ i, ContDiff ℝ 1 fun p : ℝ × ℝ => (G p.1).toFun i p.2 := fun i =>
    (hG1 i).of_le (by exact_mod_cast le_top)
  have hv : ∀ i, ContDiff ℝ 1 fun p : ℝ × ℝ => (G p.1).framing i p.2 := fun i =>
    (hG2 i).of_le (by exact_mod_cast le_top)
  obtain ⟨ε₀, hε₀, hband⟩ := NormalBand.exists_pos_band_family
    (c := fun u i => (G u).toFun i) (v := fun u i => (G u).framing i) Real.two_pi_pos hc hv
    (fun u i => (G u).toLink.periodic i) (fun u i => (G u).periodic_framing' i)
    (fun u _ i j s t h => (G u).toLink.injective h)
    (fun u _ i t => linearIndependent_deriv_framing (G u) i t)
  refine ⟨ε₀, hε₀, fun ε hε hεle i => ?_⟩
  have hσ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have h1 : ContDiff ℝ 2 fun p : ℝ × ℝ => (G (Real.smoothTransition p.1)).toFun i p.2 :=
    ((hG1 i).comp hsm).of_le ENat.LEInfty.out
  have h2 : ContDiff ℝ 2 fun p : ℝ × ℝ => (G (Real.smoothTransition p.1)).toFun i p.2 +
      ε • (G (Real.smoothTransition p.1)).framing i p.2 :=
    (((hG1 i).comp hsm).add (((hG2 i).comp hsm).const_smul ε)).of_le ENat.LEInfty.out
  have key := linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u s => (G (Real.smoothTransition u)).toFun i s)
    (g₂ := fun u t => (G (Real.smoothTransition u)).toFun i t +
      ε • (G (Real.smoothTransition u)).framing i t) h1 h2
    (fun u => (G _).toLink.periodic i)
    (fun u t => by
      show (G _).toFun i (t + 2 * Real.pi) + ε • (G _).framing i (t + 2 * Real.pi) = _
      rw [(G _).toLink.periodic i t, (G _).periodic_framing' i t])
    (fun u s t heq => by
      have h0 := (hband _ (hσ u)).1 i i s t 0 ε (by simpa using hε₀.le)
        (by rw [abs_of_pos hε]; exact hεle) (by simpa using heq)
      exact hε.ne' h0.2.1.symm) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one] at key
  exact key

/-- The plane circle and its push-off along the radial field are coplanar, so their Gauss linking
integral is `0`: the radial field is the framing `0` of the unknot. -/
theorem linkingIntegral_pushOff_unknotRadial (ε : ℝ) :
    linkingIntegral (unknotRadial.toFun 0)
      (fun t => unknotRadial.toFun 0 t + ε • unknotRadial.framing 0 t) = 0 :=
  GaussLinking.gaussLinking_eq_zero_of_coplanar (k := 0)
    (fun s => by
      show (coords3 (unknotCurve s)).2.2 = 0
      simp [coords3_apply, unknotCurve])
    (fun t => by
      show (coords3 (unknotCurve t + ε • unknotCurve t)).2.2 = 0
      simp [coords3_apply, unknotCurve])

/-- The plane circle and its push-off along the field that turns once around it are linked: for
`0 < ε ≤ 1` their Gauss linking integral is negative. -/
theorem linkingIntegral_pushOff_unknotTwisted_one {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    linkingIntegral ((unknotTwisted 1).toFun 0)
      (fun t => (unknotTwisted 1).toFun 0 t + ε • (unknotTwisted 1).framing 0 t) < 0 := by
  have e : (fun t => (unknotTwisted 1).toFun 0 t + ε • (unknotTwisted 1).framing 0 t) =
      twistedCurve ε := by
    funext t
    show unknotCurve t + ε • twistField 1 t = twistedCurve ε t
    ext k
    fin_cases k
    · simp [unknotCurve, twistField, twistedCurve]
      ring
    · simp [unknotCurve, twistField, twistedCurve]
      ring
    · simp [unknotCurve, twistField, twistedCurve]
  rw [e]
  exact linkingIntegral_unknotCurve_twistedCurve_neg h0 h1

/-- **The framing matters.**  The plane circle with the field that turns once around it is not
isotopic, as a framed knot, to the plane circle with the radial field, although the two have the
same underlying knot. -/
theorem not_isotopic_unknotRadial_unknotTwisted_one :
    ¬ unknotRadial.IsotopicB (unknotTwisted 1) := by
  intro h
  obtain ⟨ε₀, hε₀, hε⟩ := exists_pos_linkingIntegral_pushOff_eq h
  have key := hε (min ε₀ 1) (lt_min hε₀ one_pos) (min_le_left _ _) 0
  rw [linkingIntegral_pushOff_unknotRadial] at key
  exact (linkingIntegral_pushOff_unknotTwisted_one (lt_min hε₀ one_pos) (min_le_right _ _)).ne
    key.symm

/-- Nor is it isotopic to the plane circle with the blackboard framing. -/
theorem not_isotopic_unknotVertical_unknotTwisted_one :
    ¬ unknotVertical.IsotopicB (unknotTwisted 1) := fun h =>
  not_isotopic_unknotRadial_unknotTwisted_one
    (isotopic_trans (isotopic_symm unknotVertical_isotopic_unknotRadial) h)

/-! ### The self-linking number of the blackboard framing is the writhe -/

/-- **The self-linking number of the blackboard framing is the writhe of the diagram.**  Let the
plane diagram `D` be the vertical projection of the knot of a blackboard framed knot `K`.  Then
for all small `ε > 0` the Gauss linking integral of the knot and of its push-off by `ε` along the
field is `4π` times the writhe of `D`. -/
theorem linkingIntegral_pushOff_of_isBlackboard {D : Diagram.PlaneDiagram 1}
    {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hD : D.IsProjectionOf K.toLink)
    (hK : K.IsBlackboard) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      linkingIntegral (K.toFun 0) (fun t => K.toFun 0 t + ε • K.framing 0 t) =
        4 * Real.pi * (D.writhe : ℝ) := by
  obtain ⟨u₀, hu₀, h⟩ := hD.exists_pos_linkingIntegral_add_vertical
  refine ⟨u₀, hu₀, fun ε hε hε' => ?_⟩
  have e : (fun t => K.toFun 0 t + ε • K.framing 0 t) =
      fun t => K.toLink 0 t + ε • Diagram.vertical := by
    funext t
    rw [hK 0 t]
    rfl
  rw [e]
  exact h ε hε hε'

/-- The blackboard framing of the left trefoil, seen from above, has self-linking number `-3`,
the writhe of its diagram with three negative crossings: for all small `ε > 0` the Gauss linking
integral of the knot and of its push-off by `ε` along the field is `-12π`. -/
theorem linkingIntegral_pushOff_leftTrefoil_of_isBlackboard
    {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hL : K.toLink = leftTrefoil)
    (hK : K.IsBlackboard) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      linkingIntegral (K.toFun 0) (fun t => K.toFun 0 t + ε • K.framing 0 t) =
        4 * Real.pi * (-3) := by
  have hD : Diagram.Example.trefoilPlane.IsProjectionOf K.toLink := by
    rw [hL]
    exact Diagram.Example.trefoilPlane_isProjectionOf
  obtain ⟨ε₀, hε₀, h⟩ := linkingIntegral_pushOff_of_isBlackboard hD hK
  refine ⟨ε₀, hε₀, fun ε hε hε' => ?_⟩
  rw [h ε hε hε', Diagram.PlaneDiagram.Sanity.writhe_trefoilPlane.1]
  norm_num

/-- The blackboard framing of the curl `t ↦ (cos t, sin 2t, sin t)`, a diagram of the unknot with
one positive crossing, has self-linking number `1`. -/
theorem linkingIntegral_pushOff_curl_of_isBlackboard
    {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hL : K.toLink = curl) (hK : K.IsBlackboard) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      linkingIntegral (K.toFun 0) (fun t => K.toFun 0 t + ε • K.framing 0 t) = 4 * Real.pi := by
  have hD : curlDiagram.IsProjectionOf K.toLink := by
    rw [hL]
    exact Diagram.PlaneDiagram.isProjectionOf_ofLink curl _ _ _
  obtain ⟨ε₀, hε₀, h⟩ := linkingIntegral_pushOff_of_isBlackboard hD hK
  refine ⟨ε₀, hε₀, fun ε hε hε' => ?_⟩
  rw [h ε hε hε', writhe_curlDiagram]
  norm_num

/-- **A kink changes the blackboard framing.**  The curl is isotopic to the plane circle as a
knot, but with their blackboard framings the two are not isotopic as framed knots: the curl has
self-linking number `1` and the plane circle has self-linking number `0`. -/
theorem not_isotopic_curl_unknot_of_isBlackboard
    {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hL : K.toLink = curl)
    (hL' : K'.toLink = unknot) (hK : K.IsBlackboard) (hK' : K'.IsBlackboard) :
    K.toLink.IsotopicB K'.toLink ∧ ¬ K.IsotopicB K' := by
  refine ⟨by rw [hL, hL']; exact curl_isotopic_unknot, fun hiso => ?_⟩
  have hD' : Diagram.Example.roundPlane.IsProjectionOf K'.toLink := by
    rw [hL']
    exact Diagram.Example.roundPlane_isProjectionOf_unknot
  obtain ⟨ε₁, hε₁, h1⟩ := linkingIntegral_pushOff_curl_of_isBlackboard hL hK
  obtain ⟨ε₂, hε₂, h2⟩ := linkingIntegral_pushOff_of_isBlackboard hD' hK'
  obtain ⟨ε₃, hε₃, h3⟩ := exists_pos_linkingIntegral_pushOff_eq hiso
  have hw : Diagram.Example.roundPlane.writhe = 0 := by
    rw [Diagram.PlaneDiagram.writhe, Diagram.Example.roundPlane_crossings, finsum_mem_empty]
  set ε := min (ε₁ / 2) (min (ε₂ / 2) ε₃) with hε
  have hε0 : 0 < ε := lt_min (half_pos hε₁) (lt_min (half_pos hε₂) hε₃)
  have e1 := h1 ε hε0 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₁))
  have e2 := h2 ε hε0
    (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hε₂))
  have e3 := h3 ε hε0 ((min_le_right _ _).trans (min_le_right _ _)) 0
  rw [e1, e2, hw] at e3
  simp [Real.pi_ne_zero] at e3

/-! ### Other fields that give the blackboard framing -/

/-- A blackboard framed link carries a field of the other usual form, parallel to the plane of
the diagram and perpendicular to the link: where the velocity of the link is `(x', y', z')`, the
field `(-y', x', 0)` is the field of a framed link on the same link, and that framed link is
isotopic to the blackboard framed one. -/
theorem exists_horizontal_perp_of_isBlackboard {n : ℕ}
    (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (h : K.IsBlackboard) :
    ∃ K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n, K'.toLink = K.toLink ∧
      (∀ i t, K'.framing i t 2 = 0 ∧ inner ℝ (K'.framing i t) (deriv (K'.toFun i) t) = 0) ∧
      K.IsotopicB K' := by
  have hT : ∀ i, ContDiff ℝ ∞ (deriv (K.toFun i)) := fun i =>
    (contDiff_infty_iff_deriv.1 (K.toLink.contDiff i)).2
  have hTper : ∀ i, Function.Periodic (deriv (K.toFun i)) (2 * Real.pi) := fun i =>
    NormalBand.periodic_deriv (K.toLink.periodic i)
  have hperp : ∀ i t, inner ℝ (!₂[-(deriv (K.toFun i) t 1), deriv (K.toFun i) t 0, 0] :
      EuclideanSpace ℝ (Fin 3)) (deriv (K.toFun i) t) = 0 := by
    intro i t
    simp only [PiLp.inner_apply, Fin.sum_univ_three]
    simp
    ring
  have hsmooth : ∀ i, ContDiff ℝ ∞ fun t =>
      (!₂[-(deriv (K.toFun i) t 1), deriv (K.toFun i) t 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
    intro i
    rw [contDiff_euclidean]
    intro j
    fin_cases j
    · exact (contDiff_euclidean.1 (hT i) 1).neg
    · exact contDiff_euclidean.1 (hT i) 0
    · exact contDiff_const
  have htan : ∀ i t (c : ℝ), (!₂[-(deriv (K.toFun i) t 1), deriv (K.toFun i) t 0, 0] :
      EuclideanSpace ℝ (Fin 3)) ≠ c • deriv (K.toFun i) t := by
    intro i t c hc
    have hTT : inner ℝ (deriv (K.toFun i) t) (deriv (K.toFun i) t) ≠ 0 := fun h0 =>
      K.toLink.deriv_ne_zero i t (inner_self_eq_zero.1 h0)
    have h1 := congrArg (fun w => inner ℝ w (deriv (K.toFun i) t)) hc
    simp only [inner_smul_left, RCLike.conj_to_real] at h1
    rw [hperp i t] at h1
    have hc0 : c = 0 := (mul_eq_zero.1 h1.symm).resolve_right hTT
    rw [hc0, zero_smul] at hc
    have h0 : deriv (K.toFun i) t 0 = 0 := by
      have := congrFun (congrArg WithLp.ofLp hc) 1
      simpa using this
    have h1' : deriv (K.toFun i) t 1 = 0 := by
      have := congrFun (congrArg WithLp.ofLp hc) 0
      simpa using this
    have h2 : deriv (K.toFun i) t 2 ≠ 0 := by
      intro h2
      apply K.toLink.deriv_ne_zero i t
      ext j
      fin_cases j
      · exact h0
      · exact h1'
      · exact h2
    apply K.not_tangent' i t (deriv (K.toFun i) t 2)⁻¹
    rw [framing_eq_of_isBlackboard h i t]
    ext j
    fin_cases j
    · simp [h0]
    · simp [h1']
    · simp [h2]
  have hK' : ∀ i t, (!₂[-(deriv (K.toFun i) t 1), deriv (K.toFun i) t 0, 0] :
      EuclideanSpace ℝ (Fin 3)) 2 = 0 ∧
      inner ℝ (!₂[-(deriv (K.toFun i) t 1), deriv (K.toFun i) t 0, 0] :
        EuclideanSpace ℝ (Fin 3)) (deriv (K.toFun i) t) = 0 := fun i t =>
    ⟨by simp, hperp i t⟩
  exact ⟨⟨K.toLink, fun i t => !₂[-(deriv (K.toFun i) t 1), deriv (K.toFun i) t 0, 0], hsmooth,
    fun i t => by simp only [hTper i t], htan⟩, rfl, hK',
    isotopic_of_isBlackboard_of_horizontal_perp K _ h rfl hK'⟩

/-- The constant vertical field pointing the other way gives the same framed link up to isotopy:
a link with the field `(0, 0, -1)` is isotopic to the same link with the blackboard framing. -/
theorem isotopic_of_isBlackboard_of_framing_eq_neg {n : ℕ}
    (K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (h : K.IsBlackboard)
    (hL : K.toLink = K'.toLink) (h' : ∀ i t, K'.framing i t = !₂[0, 0, -1]) :
    K.IsotopicB K' := by
  obtain ⟨K'', hL'', hK'', hiso⟩ := exists_horizontal_perp_of_isBlackboard K h
  refine isotopic_trans hiso (isotopic_of_segment K'' K' (hL''.trans hL) ?_)
  intro u _ i t c hc
  have hz : inner ℝ (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) (K''.framing i t) = 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, (hK'' i t).1]
  have h1 := congrArg (fun w => inner ℝ w (K''.framing i t)) hc
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, h' i t, hz, mul_zero,
    add_zero] at h1
  rw [real_inner_comm (K''.framing i t) (deriv (K''.toFun i) t), (hK'' i t).2, mul_zero] at h1
  have hv : inner ℝ (K''.framing i t) (K''.framing i t) ≠ 0 := fun h0 =>
    framing_ne_zero K'' i t (inner_self_eq_zero.1 h0)
  have hu : u = 1 := by
    have := (mul_eq_zero.1 h1).resolve_right hv
    linarith
  subst hu
  have hT : deriv (K''.toFun i) t = deriv (K.toFun i) t := by
    show deriv (K''.toLink.toFun i) t = deriv (K.toLink.toFun i) t
    rw [hL'']
  apply K.not_tangent' i t (-c)
  rw [framing_eq_of_isBlackboard h i t, neg_smul, ← hT, ← hc, h' i t]
  ext j
  fin_cases j <;> simp

/-! ### The framings of a link are counted by the self-linking numbers -/

/-- **Framed isotopy is isotopy of the links with equal self-linking numbers.**  Two framed links
in `ℝ³` are isotopic as framed links exactly when their links are isotopic and, for all small
`ε > 0`, the Gauss linking integrals of the components with their push-offs by `ε` along the
fields agree: up to deformation, a field on a knot is determined by one number. -/
theorem isotopic_iff_isotopic_toLink_and_linkingIntegral_pushOff_eq {n : ℕ}
    {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n} :
    K.IsotopicB K' ↔ K.toLink.IsotopicB K'.toLink ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i : Fin n,
        linkingIntegral (K.toFun i) (fun t => K.toFun i t + ε • K.framing i t) =
          linkingIntegral (K'.toFun i) (fun t => K'.toFun i t + ε • K'.framing i t) :=
  isotopic_iff_toLink_and_linkingIntegral_eq

/-- **The self-linking numbers can be arbitrary.**  For every framed link in `ℝ³` and all integers
`k i` there is another field on the same link for which, for all small `ε > 0`, the Gauss linking
integral of the component `i` with its push-off by `ε` is larger by `4π k i`: the self-linking
number of the component `i` is larger by `k i`. -/
theorem exists_framing_linkingIntegral_pushOff_eq_add {n : ℕ}
    (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (k : Fin n → ℤ) :
    ∃ K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n, K'.toLink = K.toLink ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i : Fin n,
        linkingIntegral (K'.toFun i) (fun t => K'.toFun i t + ε • K'.framing i t) =
          linkingIntegral (K.toFun i) (fun t => K.toFun i t + ε • K.framing i t) +
            4 * Real.pi * k i :=
  ⟨K.twist k, K.twist_toLink k, K.exists_pos_forall_linkingIntegral_pushoff_twist k⟩

/-- **The `m`-framed unknot.**  For every integer `m` the plane circle carries a field with
self-linking number `m`: for all small `ε > 0` the Gauss linking integral of the circle with its
push-off by `ε` along the field is `4π m`. -/
theorem exists_framing_unknot_linkingIntegral_pushOff_eq (m : ℤ) :
    ∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1, K.toLink = unknotRadial.toLink ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        linkingIntegral (K.toFun 0) (fun t => K.toFun 0 t + ε • K.framing 0 t) =
          4 * Real.pi * m := by
  obtain ⟨K, hK, ε₀, hε₀, h⟩ :=
    exists_framing_linkingIntegral_pushOff_eq_add unknotRadial fun _ => m
  refine ⟨K, hK, ε₀, hε₀, fun ε hε hε' => ?_⟩
  rw [h ε hε hε' 0, linkingIntegral_pushOff_unknotRadial, zero_add]

/-- **A diagram gives one framed link.**  Two blackboard framed links whose links have the same
plane diagram as their vertical projection are isotopic as framed links. -/
theorem isotopic_of_isProjectionOf_of_isBlackboard {n : ℕ} {D : Diagram.PlaneDiagram n}
    {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf K.toLink)
    (hD' : D.IsProjectionOf K'.toLink) (hK : K.IsBlackboard) (hK' : K'.IsBlackboard) :
    K.IsotopicB K' := by
  obtain ⟨H, hHL, hH, hKH⟩ := exists_horizontal_perp_of_isBlackboard K hK
  obtain ⟨H', hHL', hH', hKH'⟩ := exists_horizontal_perp_of_isBlackboard K' hK'
  have h1 : D.IsProjectionOf H.toLink := by rw [hHL]; exact hD
  have h2 : D.IsProjectionOf H'.toLink := by rw [hHL']; exact hD'
  exact isotopic_trans hKH
    (isotopic_trans (h1.framed_isotopic h2 hH hH') (isotopic_symm hKH'))

/-- **Blackboard framed knots are the knot and the writhe.**  Let the plane diagrams `D`, `D'` be
the vertical projections of the knots of two blackboard framed knots.  The two are isotopic as
framed knots exactly when their knots are isotopic and the diagrams have the same writhe. -/
theorem isotopic_iff_of_isProjectionOf_of_isBlackboard {D D' : Diagram.PlaneDiagram 1}
    {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hD : D.IsProjectionOf K.toLink)
    (hD' : D'.IsProjectionOf K'.toLink) (hK : K.IsBlackboard) (hK' : K'.IsBlackboard) :
    K.IsotopicB K' ↔ K.toLink.IsotopicB K'.toLink ∧ D.writhe = D'.writhe := by
  obtain ⟨ε₁, hε₁, h1⟩ := linkingIntegral_pushOff_of_isBlackboard hD hK
  obtain ⟨ε₂, hε₂, h2⟩ := linkingIntegral_pushOff_of_isBlackboard hD' hK'
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    refine ⟨isotopic_toLink h, ?_⟩
    obtain ⟨ε₃, hε₃, h3⟩ := exists_pos_linkingIntegral_pushOff_eq h
    set ε := min (ε₁ / 2) (min (ε₂ / 2) ε₃) with hε
    have hε0 : 0 < ε := lt_min (half_pos hε₁) (lt_min (half_pos hε₂) hε₃)
    have e1 := h1 ε hε0 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₁))
    have e2 := h2 ε hε0
      (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hε₂))
    have e3 := h3 ε hε0 ((min_le_right _ _).trans (min_le_right _ _)) 0
    rw [e1, e2] at e3
    exact_mod_cast mul_left_cancel₀ hpi e3
  · rintro ⟨h, hw⟩
    refine isotopic_iff_isotopic_toLink_and_linkingIntegral_pushOff_eq.2
      ⟨h, min (ε₁ / 2) (ε₂ / 2), lt_min (half_pos hε₁) (half_pos hε₂), fun ε hε hε' i => ?_⟩
    rw [Subsingleton.elim i 0,
      h1 ε hε (lt_of_le_of_lt (hε'.trans (min_le_left _ _)) (half_lt_self hε₁)),
      h2 ε hε (lt_of_le_of_lt (hε'.trans (min_le_right _ _)) (half_lt_self hε₂)), hw]

/-! ### Every framed link has a blackboard framed representative -/

/-- The curl `t ↦ (cos t, sin 2t, sin t)` carries the blackboard framing: none of its tangent
lines is parallel to the third coordinate axis. -/
theorem exists_isBlackboard_curl :
    ∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1, K.toLink = curl ∧ K.IsBlackboard := by
  refine (exists_isBlackboard_iff curl).2 fun i t c h => ?_
  have hd : deriv (curl i) t = !₂[-Real.sin t, 2 * Real.cos (2 * t), Real.cos t] :=
    (hasDerivAt_curlCurve t).deriv
  rw [hd] at h
  have h0 : (0 : ℝ) = c * -Real.sin t := by simpa using congrFun (congrArg WithLp.ofLp h) 0
  have h1 : (0 : ℝ) = c * (2 * Real.cos (2 * t)) := by
    simpa using congrFun (congrArg WithLp.ofLp h) 1
  have h2 : (1 : ℝ) = c * Real.cos t := by simpa using congrFun (congrArg WithLp.ofLp h) 2
  have hc : c ≠ 0 := by
    rintro rfl
    simp at h2
  have hs : Real.sin t = 0 := by
    rcases mul_eq_zero.1 h0.symm with h' | h'
    · exact absurd h' hc
    · exact neg_eq_zero.1 h'
  have hcos2 : Real.cos (2 * t) = 0 := by
    rcases mul_eq_zero.1 h1.symm with h' | h'
    · exact absurd h' hc
    · linarith
  rw [Real.cos_two_mul'] at hcos2
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- **A framed knot that no diagram without crossings draws.**  The plane circle with the field
that turns once around it is not isotopic, as a framed knot, to a blackboard framed knot on the
plane circle: its self-linking number is not the writhe `0` of the round diagram. -/
theorem not_exists_isBlackboard_isotopic_unknotTwisted_one :
    ¬ ∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
      K.toLink = unknot ∧ K.IsBlackboard ∧ K.IsotopicB (unknotTwisted 1) := by
  rintro ⟨K, hL, hK, hiso⟩
  have hKV : K = unknotVertical := isBlackboard_unique hK isBlackboard_unknotVertical hL
  rw [hKV] at hiso
  exact not_isotopic_unknotVertical_unknotTwisted_one hiso

/-- **Every framed knot is drawn by a plane diagram with the blackboard framing.**  Every framed
knot in `ℝ³` is isotopic, as a framed knot, to a blackboard framed knot whose knot is projected
onto a plane diagram: a diagram of the knot is given kinks until its writhe is the self-linking
number of the field. -/
theorem exists_isProjectionOf_isBlackboard_isotopic
    (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (D : Diagram.PlaneDiagram 1) (K' : FramedLink (EuclideanSpace ℝ (Fin 3)) 1),
      D.IsProjectionOf K'.toLink ∧ K'.IsBlackboard ∧ K.IsotopicB K' :=
  K.exists_isProjectionOf_isBlackboard_isotopic

/-- Every framed link in `ℝ³`, with any number of components, is isotopic, as a framed link, to
a blackboard framed link. -/
theorem exists_isBlackboard_isotopic {n : ℕ} (L : FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) n, K.IsBlackboard ∧ L.IsotopicB K :=
  L.exists_isBlackboard_isotopic

end Space

section Plane

/-! ### Framed circles in the plane -/

/-- The plane circle with the field pointing out of the disc that it bounds. -/
def circleOut : FramedLink ℂ 1 :=
  ⟨complexCircle, fun _ t => 1 * Complex.exp (t * Complex.I),
    fun _ => contDiff_const.mul contDiff_exp_mul_I,
    fun _ t => congrArg (fun z : ℂ => 1 * z) (periodic_exp_mul_I t),
    fun _ t c => radial_ne_smul_deriv_complexCircleCurve (by simp) 0 t c⟩

/-- The plane circle with the field pointing into the disc that it bounds. -/
def circleIn : FramedLink ℂ 1 :=
  ⟨complexCircle, fun _ t => -1 * Complex.exp (t * Complex.I),
    fun _ => contDiff_const.mul contDiff_exp_mul_I,
    fun _ t => congrArg (fun z : ℂ => -1 * z) (periodic_exp_mul_I t),
    fun _ t c => radial_ne_smul_deriv_complexCircleCurve (by simp) 0 t c⟩

/-- Two circles in the plane, the first with the field pointing outwards and the second with the
field pointing inwards. -/
def circlesOutIn : FramedLink ℂ 2 :=
  ⟨complexCircles, fun i t => (if i = 0 then 1 else -1) * Complex.exp (t * Complex.I),
    fun _ => contDiff_const.mul contDiff_exp_mul_I,
    fun i t => congrArg (fun z : ℂ => (if i = 0 then 1 else -1) * z) (periodic_exp_mul_I t),
    fun i t c => radial_ne_smul_deriv_complexCircleCurve (by split_ifs <;> simp) _ t c⟩

/-- In the plane, the side of the curve on which the field lies is an invariant of framed
isotopy: the sign of the imaginary part of `conj (velocity) * field` is the same at all points of
a component, before and after the isotopy. -/
theorem isotopic_side_pos_iff {n : ℕ} {L L' : FramedLink ℂ n} (h : L.IsotopicB L') (i : Fin n)
    (s t : ℝ) :
    0 < ((starRingEnd ℂ) (deriv (L.toFun i) s) * L.framing i s).im ↔
      0 < ((starRingEnd ℂ) (deriv (L'.toFun i) t) * L'.framing i t).im := by
  obtain ⟨G, h1, h2, rfl, rfl⟩ := h
  exact side_pos_iff (Γ := fun u => (G u).toFun i) (V := fun u => (G u).framing i)
    ((h1 i).of_le (by simp)) (h2 i).continuous (fun u t => (G u).toLink.deriv_ne_zero i t)
    (fun u t c => (G u).not_tangent' i t c) 0 s 1 t

/-- The circle with the outward field and the circle with the inward field are not isotopic as
framed knots, although the knots are equal: the field cannot pass to the other side. -/
theorem not_isotopic_circleOut_circleIn : ¬ circleOut.IsotopicB circleIn := by
  intro h
  have key := isotopic_side_pos_iff h 0 0 0
  have e1 : deriv (circleOut.toFun 0) 0 = Complex.I := deriv_complexCircleCurve_zero 0
  have e2 : deriv (circleIn.toFun 0) 0 = Complex.I := deriv_complexCircleCurve_zero 0
  have f1 : circleOut.framing 0 0 = 1 := by simp [circleOut]
  have f2 : circleIn.framing 0 0 = -1 := by simp [circleIn]
  rw [e1, e2, f1, f2] at key
  norm_num at key

/-- Exchanging the labels of the two framed circles gives an equivalent framed link. -/
theorem equivalent_circlesOutIn_relabel :
    circlesOutIn.Equivalent (relabel circlesOutIn (Equiv.swap 0 1)) :=
  equivalent_relabel circlesOutIn (Equiv.swap 0 1)

/-- Exchanging the labels of the two framed circles does not give an isotopic framed link: a
framed isotopy keeps the labels, and the first circle carries the outward field before and the
inward field after the exchange. -/
theorem not_isotopic_circlesOutIn_relabel :
    ¬ circlesOutIn.IsotopicB (relabel circlesOutIn (Equiv.swap 0 1)) := by
  intro h
  have key := isotopic_side_pos_iff h 0 0 0
  have e1 : deriv (circlesOutIn.toFun 0) 0 = Complex.I := deriv_complexCircleCurve_zero _
  have e2 : deriv ((relabel circlesOutIn (Equiv.swap 0 1)).toFun 0) 0 = Complex.I :=
    deriv_complexCircleCurve_zero _
  have f1 : circlesOutIn.framing 0 0 = 1 := by simp [circlesOutIn]
  have f2 : (relabel circlesOutIn (Equiv.swap 0 1)).framing 0 0 = -1 := by
    simp [relabel, circlesOutIn]
  rw [e1, e2, f1, f2] at key
  norm_num at key

end Plane

/-! ### Framed links given by annuli -/

/-- **Framed links as annuli.**  A framed link is also given as a union of annuli, without numbers
and directions (`Skein.FramedLink`).  For every small `w > 0` the points at distance at most `w`
from two framed links `L` and `L'` of `ℝ³`, measured along their fields, form such unions `B` and
`B'`, and these are isotopic exactly when `L`, after a renumbering and a reversal of some
components, is isotopic to `L'`. -/
theorem exists_bands_isotopicB_iff {n : ℕ} (L L' : FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℝ, 0 < w → w ≤ δ →
      ∃ B B' : Skein.FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
        (B : Set (EuclideanSpace ℝ (Fin 3))) =
          {x | ∃ (i : Fin n) (t a : ℝ), |a| ≤ w ∧ L.toFun i t + a • L.framing i t = x} ∧
        (B' : Set (EuclideanSpace ℝ (Fin 3))) =
          {x | ∃ (i : Fin n) (t a : ℝ), |a| ≤ w ∧ L'.toFun i t + a • L'.framing i t = x} ∧
        (B.IsotopicB B' ↔ ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool)
          (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n),
          (∀ i t, K.toFun i t = L.toFun (σ i) (Link.flip (ε i) t)) ∧
            (∀ i t, K.framing i t = L.framing (σ i) (Link.flip (ε i) t)) ∧ K.IsotopicB L') := by
  obtain ⟨δ, hδ, h⟩ := Checks.FramedLinkBands.exists_bands L L'
  refine ⟨δ, hδ, fun w hw hwδ => ?_⟩
  obtain ⟨B, B', hB, hB', e⟩ := h w hw hwδ
  exact ⟨B, B', hB, hB', e.trans Checks.FramedLinkBands.skeinClass_eq_iff⟩

end Sanity

end FramedLink

end Knot

end
