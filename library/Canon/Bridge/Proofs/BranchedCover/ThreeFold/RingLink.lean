/-
Links over ringed diagrams and their deformations.
-/
import Canon.Bridge.Proofs.BranchedCover.ThreeFold.RingSegments
import Canon.Other.Proofs.Lemmas.Knot.FramedUnoriented
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.MoveFramed
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Height
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Links over ringed diagrams

Separating heights, a small radius and encircling rings give a link over a ringed diagram.  Two
such choices in which every crossing has the same upper branch give isotopic framed links.
Reversing and shifting the parameters of the components keeps the manifold.

## Main results

* `BranchedCover.exists_framedLink_of_family`, `BranchedCover.exists_framedLink_reparam`
* `BranchedCover.RingedDiagram.exists_link`, `BranchedCover.RingedDiagram.exists_transfer`
-/

open Function Set
open scoped ContDiff

noncomputable section

namespace BranchedCover

open Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Isotopic unoriented framed links are Fenn–Rourke equivalent. -/
theorem isFennRourkeEquivalent_of_isotopic {F G : SpatialFramedLink}
    (h : F.IsIsotopicUnoriented G) : G.IsFennRourkeEquivalent F :=
  Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl h))

/-- A framed link that starts a smooth family of links is equivalent to one with the curves at
the end of the family. -/
theorem exists_framedLink_of_family {ι : Type*} (G : SpatialFramedLink)
    (e : ι ≃ Fin G.numComponents) {H : ι → ℝ → ℝ → E}
    (hH : ∀ i, ContDiff ℝ ∞ (uncurry (H i))) (h0 : ∀ i, G.curve (e i) = H i 0)
    (hfam : ∀ u ∈ Icc (0 : ℝ) 1, ∃ (L : Canon.Link) (e' : ι ≃ Fin L.numComponents),
      ∀ i, L.curve (e' i) = H i u) :
    ∃ G' : SpatialFramedLink, G'.IsFennRourkeEquivalent G ∧
      ∃ e' : ι ≃ Fin G'.numComponents, ∀ i, G'.curve (e' i) = H i 1 := by
  obtain ⟨ψ, hψ⟩ := Canon.Link.exists_ambientIsotopy_of_family
    (H := fun j => H (e.symm j)) (fun j => hH _) (a := 0) (b := 1) fun u hu => by
      obtain ⟨L, e', he⟩ := hfam u (by rwa [uIcc_of_le zero_le_one] at hu)
      exact ⟨L, e.symm.trans e', fun j => he _⟩
  refine ⟨G.move ψ, isFennRourkeEquivalent_of_isotopic
    (G.isIsotopic_move ψ).isIsotopicUnoriented, e, fun i => funext fun t => ?_⟩
  show ψ.toFun 1 (G.curve (e i) t) = _
  have := hψ (e i) t
  simp only [Equiv.symm_apply_apply] at this
  rw [h0, this]

/-- A framed link is equivalent to one with some components run backwards and with shifted
parameters. -/
theorem exists_framedLink_reparam {ι : Type*} (G : SpatialFramedLink)
    (e : ι ≃ Fin G.numComponents) (r : ι → Bool) (a : ι → ℝ) :
    ∃ G' : SpatialFramedLink, G'.IsFennRourkeEquivalent G ∧
      ∃ e' : ι ≃ Fin G'.numComponents, ∀ i t,
        G'.curve (e' i) t = G.curve (e i) (if r i then -(t + a i) else t + a i) := by
  obtain ⟨R, hiso, eR, hR⟩ : ∃ R : SpatialFramedLink, G.IsIsotopicUnoriented R ∧
      ∃ eR : ι ≃ Fin R.numComponents,
        ∀ i t, R.curve (eR i) t = G.curve (e i) (if r i then -t else t) := by
    refine ⟨G.reverseComponents fun j => r (e.symm j),
      G.isIsotopicUnoriented_reverseComponents _, e, fun i t => ?_⟩
    show (if r (e.symm (e i)) then G.curve (e i) (-t) else G.curve (e i) t) = _
    rw [Equiv.symm_apply_apply]
    cases r i <;> rfl
  obtain ⟨G', hG', e', he'⟩ := exists_framedLink_of_family R eR
    (H := fun i u t => R.curve (eR i) (t + u * a i))
    (fun i => (R.smooth _).comp (contDiff_snd.add (contDiff_fst.mul contDiff_const)))
    (fun i => funext fun t => by simp only [zero_mul, add_zero])
    fun u _ => ⟨⟨R.numComponents, fun j t => R.curve j (t + u * a (eR.symm j)),
      fun j => (R.smooth j).comp (contDiff_id.add contDiff_const),
      fun j t => by simp only [add_right_comm t 1]; exact R.periodic j _,
      fun j t => by
        rw [deriv_comp_add_const]
        exact R.deriv_ne_zero j _,
      fun j l s t h => by
        obtain ⟨rfl, k, hk⟩ := R.eq_imp _ _ _ _ h
        exact ⟨rfl, k, by linarith⟩⟩, eR,
      fun i => funext fun t => by simp only [Equiv.symm_apply_apply]⟩
  refine ⟨G', Relation.EqvGen.trans _ _ _ hG' (isFennRourkeEquivalent_of_isotopic hiso), e',
    fun i t => ?_⟩
  rw [he', ← hR]
  simp only [one_mul]

namespace RingedDiagram

variable (D : RingedDiagram)

/-- Smooth periodic heights that separate the branches at every crossing. -/
structure IsSeparating (f : Fin D.link.numComponents → ℝ → ℝ) : Prop where
  smooth : ∀ k, ContDiff ℝ ∞ (f k)
  periodic : ∀ k, Periodic (f k) 1
  separates : D.link.SeparatesDoublePoints f

variable {D}

/-- Admissible heights separate the branches. -/
theorem IsAdmissible.isSeparating {f : Fin D.link.numComponents → ℝ → ℝ} (h : D.IsAdmissible f) :
    D.IsSeparating f := by
  refine ⟨h.smooth, h.periodic, fun p q hp hq hs he => ?_⟩
  rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
  · exact absurd he (h.lt_of_isBelow p q hp hq hs (Or.inl hlt)).ne
  · rcases lt_trichotomy (D.turn q) (D.turn p) with hlt | heq' | hgt
    · exact absurd he (h.lt_of_isBelow p q hp hq hs (Or.inr ⟨heq, hlt⟩)).ne
    · obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 heq'
      rw [heq] at hk
      exact D.link.eq_of_sameParam_of_mem hp hq ⟨heq, k, by linarith⟩
    · exact absurd he (h.lt_of_isBelow q p hq hp hs.symm (Or.inr ⟨heq.symm, hgt⟩)).ne'
  · exact absurd he (h.lt_of_isBelow q p hq hp hs.symm (Or.inl hgt)).ne'

variable {f : Fin D.link.numComponents → ℝ → ℝ} {ε : ℝ} {mid half : Fin D.numRings → ℝ}

/-- Heights of one point of the circle agree. -/
theorem IsSeparating.eq_of_sameParam (h : D.IsSeparating f)
    {p q : Fin D.link.numComponents × ℝ} (hpq : SameParam p q) : f q.1 q.2 = f p.1 p.2 := by
  obtain ⟨h₁, k, hk⟩ := hpq
  rw [← h₁, hk]
  simpa using (h.periodic p.1).int_mul k p.2

/-- The direction of a ring is not zero. -/
theorem dir_ne_zero (j : Fin D.numRings) : D.dir j ≠ 0 := fun h =>
  D.planeCross_dir j false (by simp [h, Canon.Link.planeCross])

/-- A ring is smooth in its parameters. -/
theorem contDiff_ring {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {g₁ g₂ g₃ g₄ : X → ℝ}
    (h₁ : ContDiff ℝ ∞ g₁) (h₂ : ContDiff ℝ ∞ g₂) (h₃ : ContDiff ℝ ∞ g₃) (h₄ : ContDiff ℝ ∞ g₄)
    (j : Fin D.numRings) :
    ContDiff ℝ ∞ fun x => D.ring (g₁ x) (fun _ => g₂ x) (fun _ => g₃ x) j (g₄ x) := by
  have hc : ContDiff ℝ ∞ fun x => Real.cos (2 * Real.pi * g₄ x) :=
    Real.contDiff_cos.comp (contDiff_const.mul h₄)
  have hs : ContDiff ℝ ∞ fun x => Real.sin (2 * Real.pi * g₄ x) :=
    Real.contDiff_sin.comp (contDiff_const.mul h₄)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [ring, segmentPoint]
  · exact contDiff_const.add ((h₁.mul hc).mul contDiff_const)
  · exact contDiff_const.add ((h₁.mul hc).mul contDiff_const)
  · exact h₂.add (h₃.mul hs)

/-- A ring has period one. -/
theorem periodic_ring (j : Fin D.numRings) : Periodic (D.ring ε mid half j) 1 := fun t => by
  simp [ring, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- A ring is immersed. -/
theorem deriv_ring_ne_zero (hε : ε ≠ 0) (j : Fin D.numRings) (hh : half j ≠ 0) (t : ℝ) :
    deriv (D.ring ε mid half j) t ≠ 0 := by
  intro h0
  have hd : DifferentiableAt ℝ (D.ring ε mid half j) t :=
    ((contDiff_ring (D := D) (g₁ := fun _ : ℝ => ε) (g₂ := fun _ => mid j) (g₃ := fun _ => half j)
      contDiff_const contDiff_const contDiff_const contDiff_id j).differentiable (by simp) t)
  have hc := fun i : Fin 3 =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt)
  have hl : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have e2 := (hc 2).unique (by
    simpa [ring, Function.comp_def] using (hl.sin.const_mul (half j)).const_add (mid j))
  rw [h0, map_zero] at e2
  simp [hh] at e2
  have key : ∀ x : ℝ, (∀ u : ℝ, HasDerivAt (fun u => x * u) x u) := fun x u => by
    simpa using (hasDerivAt_id u).const_mul x
  have hxy : ∀ (i : Fin 3) (q₀ d : ℝ), (∀ u, D.ring ε mid half j u i =
      q₀ + ε * Real.cos (2 * Real.pi * u) * d) → d = 0 := fun i q₀ d hi => by
    have e := (hc i).unique ((((hl.cos.const_mul ε).mul_const d).const_add q₀).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => by simpa using hi u))
    rw [h0, map_zero] at e
    have hs : Real.sin (2 * Real.pi * t) ≠ 0 := fun hs => by
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      simp [hs, e2] at this
    simpa [hε, hs] using e
  exact D.dir_ne_zero j (Prod.ext (hxy 0 _ _ fun u => by simp [ring, segmentPoint]; rfl)
    (hxy 1 _ _ fun u => by simp [ring, segmentPoint]; rfl))

/-- Separating heights, a small radius and encircling rings give a link. -/
theorem exists_link (hf : D.IsSeparating f) (hε : D.IsSmall ε)
    (henc : D.IsEncircling f mid half) :
    ∃ (L : Canon.Link) (e : Fin D.link.numComponents ⊕ Fin D.numRings ≃ Fin L.numComponents),
      ∀ i, L.curve (e i) = Sum.elim (D.lift f) (D.ring ε mid half) i := by
  set K := D.link.withHeight D.isGeneric f hf.smooth hf.periodic hf.separates
  have hhalf : ∀ j, half j ≠ 0 := fun j =>
    ((abs_nonneg _).trans_lt (henc j false)).ne'
  have hcross : ∀ j s k t, D.ring ε mid half j s ≠ D.lift f k t := fun j s k t e => by
    have e0 := congrArg (fun x : E => x 0) e
    have e1 := congrArg (fun x : E => x 1) e
    have e2 := congrArg (fun x : E => x 2) e
    simp [ring, lift] at e0 e1 e2
    set v := ε * Real.cos (2 * Real.pi * s) with hv
    have hs : D.link.shadow k t = D.segmentPoint j v := Prod.ext e0.symm e1.symm
    have hv0 : v = 0 := hε.shadow_eq j v (by
      rw [hv, abs_mul, abs_of_pos hε.pos]
      exact mul_le_of_le_one_right hε.pos.le (Real.abs_cos_le_one _)) k t hs
    have hcos : Real.cos (2 * Real.pi * s) = 0 := (mul_eq_zero.1 hv0).resolve_left hε.pos.ne'
    rw [hv0] at hs
    simp only [segmentPoint, zero_smul, add_zero] at hs
    have hf' : ∃ b, f k t = f (D.visit j b).1 (D.visit j b).2 := by
      rcases D.isGeneric.sameParam_or (p := D.visit j false) (q := (k, t)) (r := D.visit j true)
        hs.symm (D.shadow_visit j) with h | h | h
      · exact ⟨false, hf.eq_of_sameParam h⟩
      · exact absurd h (D.not_sameParam_visit j)
      · exact ⟨true, (hf.eq_of_sameParam h).symm⟩
    obtain ⟨b, hb⟩ := hf'
    have hsin : Real.sin (2 * Real.pi * s) ^ 2 = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * s)]
    have := henc j b
    rw [← hb, ← e2, add_sub_cancel_left, abs_mul,
      show |Real.sin (2 * Real.pi * s)| = 1 from (pow_left_inj₀ (abs_nonneg _) zero_le_one
        two_ne_zero).1 (by rw [sq_abs, hsin, one_pow])] at this
    exact (mul_one |half j| ▸ this).not_ge (le_abs_self _)
  have hrr : ∀ i j s t, D.ring ε mid half i s = D.ring ε mid half j t →
      i = j ∧ ∃ k : ℤ, t = s + k := fun i j s t e => by
    have e0 := congrArg (fun x : E => x 0) e
    have e1 := congrArg (fun x : E => x 1) e
    have e2 := congrArg (fun x : E => x 2) e
    simp [ring] at e0 e1 e2
    have hb : ∀ u : ℝ, |ε * Real.cos (2 * Real.pi * u)| ≤ ε := fun u => by
      rw [abs_mul, abs_of_pos hε.pos]
      exact mul_le_of_le_one_right hε.pos.le (Real.abs_cos_le_one _)
    obtain rfl := hε.segmentPoint_eq i j _ _ (hb s) (hb t) (Prod.ext e0 e1)
    have hcos : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * t) := by
      by_contra hne
      refine D.dir_ne_zero i (Prod.ext ?_ ?_)
      · simp [segmentPoint] at e0
        rcases e0 with (h | h) | h
        exacts [absurd h hne, absurd h hε.pos.ne', h]
      · simp [segmentPoint] at e1
        rcases e1 with (h | h) | h
        exacts [absurd h hne, absurd h hε.pos.ne', h]
    have hsin : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * t) :=
      mul_left_cancel₀ (hhalf i) (by linarith)
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
      (Real.Angle.cos_sin_inj hcos hsin :
        ((2 * Real.pi * s : ℝ) : Real.Angle) = ((2 * Real.pi * t : ℝ) : Real.Angle))
    refine ⟨rfl, -k, mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) ?_⟩
    push_cast
    linear_combination -hk
  let e : Fin D.link.numComponents ⊕ Fin D.numRings ≃
      Fin (D.link.numComponents + D.numRings) := finSumFinEquiv
  refine ⟨⟨D.link.numComponents + D.numRings,
    fun i => Sum.elim (D.lift f) (D.ring ε mid half) (e.symm i), fun i => ?_, fun i => ?_,
    fun i t => ?_, fun i i' s t h => ?_⟩, e, fun i => by simp⟩
  · rcases e.symm i with k | j
    · exact K.smooth k
    · exact contDiff_ring (D := D) (g₁ := fun _ : ℝ => ε) (g₂ := fun _ => mid j)
        (g₃ := fun _ => half j) contDiff_const contDiff_const contDiff_const contDiff_id j
  · rcases e.symm i with k | j
    · exact K.periodic k
    · exact D.periodic_ring j
  · rcases e.symm i with k | j
    · exact K.deriv_ne_zero k t
    · exact deriv_ring_ne_zero hε.pos.ne' j (hhalf j) t
  · obtain ⟨x, rfl⟩ := e.surjective i
    obtain ⟨y, rfl⟩ := e.surjective i'
    simp only [Equiv.symm_apply_apply] at h
    rcases x with k | j <;> rcases y with k' | j' <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · obtain ⟨h₁, h₂⟩ := K.eq_imp k k' s t h
      exact ⟨by rw [show k = k' from h₁], h₂⟩
    · exact absurd h.symm (hcross _ _ _ _)
    · exact absurd h (hcross _ _ _ _)
    · obtain ⟨rfl, h₂⟩ := hrr _ _ _ _ h
      exact ⟨rfl, h₂⟩

/-- Heights with the same upper branches, any small radius and any encircling rings are reached
by an equivalence of framed links. -/
theorem exists_transfer {G : SpatialFramedLink} (hG : D.IsRealisedBy G f ε mid half)
    (hf : D.IsSeparating f) (hε : D.IsSmall ε) (henc : D.IsEncircling f mid half)
    {f' : Fin D.link.numComponents → ℝ → ℝ} (hs : ∀ k, ContDiff ℝ ∞ (f' k))
    (hp : ∀ k, Periodic (f' k) 1)
    (hord : ∀ p q : Fin D.link.numComponents × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
      D.link.shadow p.1 p.2 = D.link.shadow q.1 q.2 → f p.1 p.2 < f q.1 q.2 →
        f' p.1 p.2 < f' q.1 q.2)
    {ε' : ℝ} (hε' : D.IsSmall ε') {mid' half' : Fin D.numRings → ℝ}
    (henc' : D.IsEncircling f' mid' half') :
    ∃ G' : SpatialFramedLink, G'.IsFennRourkeEquivalent G ∧
      D.IsRealisedBy G' f' ε' mid' half' := by
  obtain ⟨e, hl, hr⟩ := hG
  let F : ℝ → Fin D.link.numComponents → ℝ → ℝ := fun u k t => (1 - u) * f k t + u * f' k t
  let H : Fin D.link.numComponents ⊕ Fin D.numRings → ℝ → ℝ → E := fun i u t =>
    Sum.elim (D.lift (F u)) (D.ring ((1 - u) * ε + u * ε') (fun j => (1 - u) * mid j + u * mid' j)
      fun j => (1 - u) * half j + u * half' j) i t
  have hlin : ∀ a b : ℝ, ContDiff ℝ ∞ fun x : ℝ × ℝ => (1 - x.1) * a + x.1 * b := fun a b =>
    ((contDiff_const.sub contDiff_fst).mul contDiff_const).add (contDiff_fst.mul contDiff_const)
  have hH : ∀ i, ContDiff ℝ ∞ (uncurry (H i)) := by
    rintro (k | j)
    · have hx := fun i => (contDiff_euclidean.1 (D.link.smooth k) i).comp
        (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ))
      refine contDiff_euclidean.2 fun i => ?_
      fin_cases i <;> simp [uncurry, H, lift, F]
      · exact hx 0
      · exact hx 1
      · exact ((contDiff_const.sub contDiff_fst).mul ((hf.smooth k).comp contDiff_snd)).add
          (contDiff_fst.mul ((hs k).comp contDiff_snd))
    · exact contDiff_ring (D := D) (hlin ε ε') (hlin (mid j) (mid' j)) (hlin (half j) (half' j))
        contDiff_snd j
  obtain ⟨G', hG', e', he'⟩ := exists_framedLink_of_family G e hH
    (fun i => by rcases i with k | j <;> funext t <;> simp [H, F, hl, hr]) fun u hu => by
      have h1 : (0 : ℝ) ≤ 1 - u := by linarith [hu.2]
      have hsep : D.IsSeparating (F u) := by
        refine ⟨fun k => (contDiff_const.mul (hf.smooth k)).add (contDiff_const.mul (hs k)),
          fun k t => by simp [F, hf.periodic k t, hp k t], fun p q hp' hq' hpq he => ?_⟩
        by_contra hne
        rcases (lt_or_gt_of_ne fun e => hne (hf.separates p q hp' hq' hpq e)) with h | h
        · have := hord p q hp' hq' hpq h
          simp only [F] at he
          rcases hu.1.eq_or_lt with rfl | h0
          · simp at he; linarith
          · nlinarith [mul_le_mul_of_nonneg_left h.le h1]
        · have := hord q p hq' hp' hpq.symm h
          simp only [F] at he
          rcases hu.1.eq_or_lt with rfl | h0
          · simp at he; linarith
          · nlinarith [mul_le_mul_of_nonneg_left h.le h1]
      have hεu : D.IsSmall ((1 - u) * ε + u * ε') := by
        have hpos : 0 < (1 - u) * ε + u * ε' :=
          (convex_Ioi (0 : ℝ)) hε.pos hε'.pos h1 hu.1 (sub_add_cancel 1 u)
        rcases le_total ε ε' with h | h
        · exact hε'.mono hpos (by nlinarith)
        · exact hε.mono hpos (by nlinarith [hu.1])
      have hencu : D.IsEncircling (F u) (fun j => (1 - u) * mid j + u * mid' j)
          (fun j => (1 - u) * half j + u * half' j) := fun j b => by
        have a := abs_lt.1 (henc j b)
        have a' := abs_lt.1 (henc' j b)
        simp only [F, abs_lt]
        rcases hu.1.eq_or_lt with rfl | h0
        · constructor <;> linarith [a.1, a.2]
        · constructor <;> nlinarith [mul_le_mul_of_nonneg_left a.1.le h1,
            mul_le_mul_of_nonneg_left a.2.le h1, mul_lt_mul_of_pos_left a'.1 h0,
            mul_lt_mul_of_pos_left a'.2 h0]
      obtain ⟨L, eL, heL⟩ := exists_link hsep hεu hencu
      exact ⟨L, eL, fun i => (heL i).trans rfl⟩
  refine ⟨G', hG', e', fun k => ?_, fun j => ?_⟩
  · rw [he']; funext t; simp [H, F]
  · rw [he']; funext t; simp [H]

end RingedDiagram

end BranchedCover
