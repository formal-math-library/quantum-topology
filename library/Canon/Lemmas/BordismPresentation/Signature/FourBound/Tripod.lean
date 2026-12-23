/-
The differences of three fillings add up.
-/
import Canon.Lemmas.Bordism.BicollarRegion
import Canon.Lemmas.Bordism.BordismGroup
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Double
import Canon.Lemmas.BordismPresentation.Signature.FourBound.TripodBody
import Canon.Lemmas.Manifold.ElimCollar
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold
import Canon.Manifold.Orientation.ModelChange

/-!
# The differences of three fillings

The body of the tripod on three fillings of `Y`, straightened to a bordism, shows that the double
of the first and the third is cobordant to the disjoint union of the two other doubles.

## Main results

* `BordismPresentation.Signature.Filling.delta_add`: `A.delta B + B.delta C = A.delta C`.
* `BordismPresentation.Signature.Filling.delta_self`: `A.delta A = 0`.
-/

open scoped Manifold ContDiff Topology
open Set Function Topology

noncomputable section

namespace BordismPresentation.Signature

open BordismB

variable {Y : ClosedOrientedManifold 3} [Nonempty Y.carrier] {A B C : Filling Y}

namespace Tripod

/-- The place `s - 1` of a bicollar in a strip. -/
def inward (s : ℝ) : ℝ := s - 1

/-- The place `1 - s` of a bicollar in a strip. -/
def outward (s : ℝ) : ℝ := 1 - s

theorem abs_inward_le_iff {s : ℝ} (hs : |s| < 1) : |inward s| ≤ 1 ↔ 0 ≤ s := by
  rw [abs_lt] at hs
  rw [inward, abs_le]
  exact ⟨fun h => by linarith, fun h => ⟨by linarith, by linarith⟩⟩

theorem abs_outward_le_iff {s : ℝ} (hs : |s| < 1) : |outward s| ≤ 1 ↔ 0 ≤ s := by
  rw [abs_lt] at hs
  rw [outward, abs_le]
  exact ⟨fun h => by linarith, fun h => ⟨by linarith, by linarith⟩⟩

variable {F F' G G' : Filling Y} {ι : F.carrier → Arms A B C} {ι' : F'.carrier → Arms A B C}
  {κ : G.carrier → Arms A B C} {κ' : G'.carrier → Arms A B C}
  {j j' k k' γ η : ℝ × ℝ → ℝ × ℝ} {c c' d d' : ℝ → ℝ} {δ : ℝ}

theorem isBranch_inward (hF : IsArm A B C F ι j) (hδ : δ ≤ 1)
    (far : ∀ s t, |s| < δ → t ≤ -4 → γ (s, t) = j (s - 1, t))
    (smooth : ∀ s t, |s| < δ → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ γ (s, t)) :
    IsBranch ι j γ inward δ where
  arm := hF
  abs_place_lt s hs := by
    rw [abs_lt] at hs
    rw [inward, abs_lt]
    constructor <;> linarith
  isLocalDiffeomorph_place s :=
    (Diffeomorph.mk ⟨inward, fun t => t + 1, fun t => by simp [inward],
      fun t => by simp [inward]⟩ (contDiff_id.sub contDiff_const).contMDiff
      (contDiff_id.add contDiff_const).contMDiff :
        ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ).isLocalDiffeomorph s
  injective_place s t h := by simpa [inward] using h
  far := far
  smooth := smooth

theorem isBranch_outward (hF : IsArm A B C F ι j) (hδ : δ ≤ 1)
    (far : ∀ s t, |s| < δ → t ≤ -4 → γ (s, t) = j (1 - s, t))
    (smooth : ∀ s t, |s| < δ → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ γ (s, t)) :
    IsBranch ι j γ outward δ where
  arm := hF
  abs_place_lt s hs := by
    rw [abs_lt] at hs
    rw [outward, abs_lt]
    constructor <;> linarith
  isLocalDiffeomorph_place s :=
    (Diffeomorph.mk ⟨outward, outward, fun t => by simp [outward],
      fun t => by simp [outward]⟩ (contDiff_const.sub contDiff_id).contMDiff
      (contDiff_const.sub contDiff_id).contMDiff :
        ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ).isLocalDiffeomorph s
  injective_place s t h := by simpa [outward] using h
  far := far
  smooth := smooth

theorem IsBranch.preservesAt_inward (h : IsBranch ι j γ inward δ) {p : ℝ × F.carrier}
    (hp : |p.1| < δ) :
    (Manifold.lineOrientation.prod F.orientation).PreservesAt (orientation A B C)
      (branch ι γ inward) p :=
  h.preservesAt (fun s => Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos
    ((hasDerivAt_id s).sub_const 1) one_pos _) (fun _ => preservesAt_stripIn A B C) hp

theorem IsBranch.preservesAt_outward (h : IsBranch ι j γ outward δ) {p : ℝ × F.carrier}
    (hp : |p.1| < δ) :
    (Manifold.lineOrientation.prod F.orientation).PreservesAt (-orientation A B C)
      (branch ι γ outward) p :=
  h.preservesAt (o := -Manifold.lineOrientation)
    (fun s => Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg
      ((hasDerivAt_id s).const_sub 1) (by norm_num) _)
    (fun q hq => by
      rw [Manifold.Orientation.neg_prod, Manifold.Orientation.preservesAt_neg_left_iff,
        Manifold.Orientation.neg_neg]
      exact preservesAt_stripIn A B C hq) hp

theorem isLocalDiffeomorphAt_mirror {s t : ℝ}
    (h : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ γ (s, -t)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (γ ∘ mirror) (s, t) :=
  IsLocalDiffeomorphAt.comp (g := γ) _ _
    (isLocalDiffeomorphAt_of_inverse (j := mirror) (k := mirror)
      (contDiff_fst.prodMk contDiff_snd.neg) (contDiff_fst.prodMk contDiff_snd.neg)
      (fun q => by simp [mirror]) (fun q => by simp [mirror]) (s, t)) h

/-- A bicollar is in the body on the inner side. -/
theorem side_mem_body_iff (h : IsBranch ι j γ c δ) (h' : IsBranch ι' j' (γ ∘ mirror) c' δ)
    (hγ : ∀ q : ℝ × ℝ, |q.1| < δ → (γ q ∈ region ↔ 0 ≤ q.1))
    (hc : ∀ s, |s| < δ → (|c s| ≤ 1 ↔ 0 ≤ s) ∧ (|c' s| ≤ 1 ↔ 0 ≤ s))
    (p : ℝ × (F.double F').carrier) (hp : |p.1| < δ) :
    side ι ι' γ c c' p ∈ body A B C ↔ 0 ≤ p.1 := by
  rcases exists_side_eq (ι := ι) (ι' := ι') (γ := γ) (c := c) (c' := c') p with
    ⟨x, -, he⟩ | ⟨y, -, -, he⟩ <;> rw [he]
  · exact h.mem_body_iff (p := (p.1, x)) hp (fun t => hγ (p.1, t) hp) (hc p.1 hp).1
  · exact h'.mem_body_iff (p := (p.1, y)) hp (fun t => hγ (p.1, -t) hp) (hc p.1 hp).2

/-- Two branches with apart plane maps and apart places in a common arm are apart. -/
theorem branch_ne (h : IsBranch ι j γ c δ) (h' : IsBranch κ k η d δ)
    (hγ : ∀ q q' : ℝ × ℝ, |q.1| < δ → |q'.1| < δ → γ q ≠ η q')
    (hc : ∀ x y, ι x = κ y → ∀ s s', |s| < δ → |s'| < δ → c s ≠ d s')
    {p : ℝ × F.carrier} {p' : ℝ × G.carrier} (hp : |p.1| < δ) (hp' : |p'.1| < δ) :
    branch ι γ c p ≠ branch κ η d p' := by
  intro he
  rcases eq_of_branch_eq h h' hp hp' he with ⟨t, t', -, -, -, hg⟩ | ⟨-, -, hcc, hx⟩
  · exact hγ (p.1, t) (p'.1, t') hp hp' hg
  · exact hc _ _ hx _ _ hp hp' hcc

/-- Two bicollars with apart plane maps and apart places in common arms are apart. -/
theorem side_ne (h : IsBranch ι j γ c δ) (h' : IsBranch ι' j' (γ ∘ mirror) c' δ)
    (g : IsBranch κ k η d δ) (g' : IsBranch κ' k' (η ∘ mirror) d' δ)
    (hγ : ∀ q q' : ℝ × ℝ, |q.1| < δ → |q'.1| < δ → γ q ≠ η q')
    (h₁ : ∀ x y, ι x = κ y → ∀ s s', |s| < δ → |s'| < δ → c s ≠ d s')
    (h₂ : ∀ x y, ι x = κ' y → ∀ s s', |s| < δ → |s'| < δ → c s ≠ d' s')
    (h₃ : ∀ x y, ι' x = κ y → ∀ s s', |s| < δ → |s'| < δ → c' s ≠ d s')
    (h₄ : ∀ x y, ι' x = κ' y → ∀ s s', |s| < δ → |s'| < δ → c' s ≠ d' s')
    {p : ℝ × (F.double F').carrier} {p' : ℝ × (G.double G').carrier} (hp : |p.1| < δ)
    (hp' : |p'.1| < δ) : side ι ι' γ c c' p ≠ side κ κ' η d d' p' := by
  have hm : ∀ q : ℝ × ℝ, |q.1| < δ → |(mirror q).1| < δ := fun _ hq => hq
  rcases exists_side_eq (ι := ι) (ι' := ι') (γ := γ) (c := c) (c' := c') p with
      ⟨x, -, he⟩ | ⟨y, -, -, he⟩ <;>
    rcases exists_side_eq (ι := κ) (ι' := κ') (γ := η) (c := d) (c' := d') p' with
      ⟨x', -, he'⟩ | ⟨y', -, -, he'⟩ <;>
    rw [he, he']
  · exact branch_ne h g hγ h₁ hp hp'
  · exact branch_ne h g' (fun q q' hq hq' => hγ q (mirror q') hq (hm q' hq')) h₂ hp hp'
  · exact branch_ne h' g (fun q q' hq hq' => hγ (mirror q) q' (hm q hq) hq') h₃ hp hp'
  · exact branch_ne h' g'
      (fun q q' hq hq' => hγ (mirror q) (mirror q') (hm q hq) (hm q' hq')) h₄ hp hp'

/-- The level of a bicollar holds the points over its curve. -/
theorem planeIn_mem_level {t : ℝ} {q : ℝ × (ℝ × Y.carrier)} (hq : γ (0, t) = (q.1, q.2.1)) :
    planeIn A B C q ∈ side ι ι' γ c c' '' {p | p.1 = 0} := by
  refine ⟨(0, (F.doubleGluing F').inl (F.endMap (t, q.2.2))), rfl, ?_⟩
  rw [side_inl, branch_endMap]
  simp only [lift]
  rw [hq]

/-- The level of a bicollar holds its place in the first strip, off the end. -/
theorem stripIn_mem_level_left (h : IsBranch ι j γ c δ) (hδ : 0 < δ) {x : F.carrier}
    (hx : x ∉ range F.endMap) :
    stripIn A B C (c 0, ι x) ∈ side ι ι' γ c c' '' {p | p.1 = 0} := by
  refine ⟨(0, (F.doubleGluing F').inl x), rfl, ?_⟩
  rw [side_inl]
  exact h.branch_far (by simpa using hδ) fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩

/-- The level of a bicollar holds its place in the second strip, off the end. -/
theorem stripIn_mem_level_right (h : IsBranch ι' j' (γ ∘ mirror) c' δ) (hδ : 0 < δ)
    {y : F'.carrier} (hy : y ∉ range F'.endMap) :
    stripIn A B C (c' 0, ι' y) ∈ side ι ι' γ c c' '' {p | p.1 = 0} := by
  refine ⟨(0, (F.doubleGluing F').inr y), rfl, ?_⟩
  rw [side_inr]
  exact h.branch_far (by simpa using hδ) fun ⟨q, _, hq⟩ => hy ⟨q, hq⟩

variable (A B C)

/-- The double of the first and the third filling is cobordant to the two other doubles. -/
theorem nonempty_bordism :
    Nonempty (BordismB (A.double C) ((A.double B).sum (B.double C))) := by
  obtain ⟨δ, hδ, hδ4, hd, hir, hil, hne, hmem⟩ := exists_width
  have hδ1 : δ ≤ 1 := by linarith
  have hd₀ : ∀ s t : ℝ, |s| < δ → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ bottom (s, t) :=
    fun s t _ => isLocalDiffeomorphAt_bottom (s, t)
  have hdl : ∀ s t : ℝ, |s| < δ → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ left (s, t) :=
    fun s t hs => (hd (s, t) hs).2
  have hdr : ∀ s t : ℝ, |s| < δ → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ right (s, t) :=
    fun s t hs => (hd (s, t) hs).1
  -- the six branches
  have b₀ : IsBranch Sum.inl toLeft bottom inward δ :=
    isBranch_inward (isArm_left A B C) hδ1 (fun s t _ ht => by
      simp [bottom_of_le (show t ≤ -(1 / 2 : ℝ) by linarith), toLeft]) hd₀
  have b₀' : IsBranch (Sum.inr ∘ Sum.inr) toRight (bottom ∘ mirror) outward δ :=
    isBranch_outward (isArm_right A B C) hδ1 (fun s t _ ht => by
      simp [mirror, bottom_of_ge (show (1 / 2 : ℝ) ≤ -t by linarith), toRight]
      ring) fun s t hs => isLocalDiffeomorphAt_mirror (hd₀ s (-t) hs)
  have b₁ : IsBranch Sum.inl toLeft left outward δ :=
    isBranch_outward (isArm_left A B C) hδ1 (fun s t _ ht => by
      simp [left_of_lt (show t < 1 / 2 by linarith), toLeft]) hdl
  have b₁' : IsBranch (Sum.inr ∘ Sum.inl) toTop (left ∘ mirror) inward δ :=
    isBranch_inward (isArm_top A B C) hδ1 (fun s t _ ht => by
      simp [mirror, left_of_gt (show (3 / 2 : ℝ) < -t by linarith), toTop])
      fun s t hs => isLocalDiffeomorphAt_mirror (hdl s (-t) hs)
  have b₂ : IsBranch (Sum.inr ∘ Sum.inl) toTop right outward δ :=
    isBranch_outward (isArm_top A B C) hδ1 (fun s t _ ht => by
      simp [right_of_lt (show t < -(3 / 2 : ℝ) by linarith), toTop]) hdr
  have b₂' : IsBranch (Sum.inr ∘ Sum.inr) toRight (right ∘ mirror) inward δ :=
    isBranch_inward (isArm_right A B C) hδ1 (fun s t _ ht => by
      simp [mirror, right_of_gt (show -(1 / 2 : ℝ) < -t by linarith), toRight]
      ring) fun s t hs => isLocalDiffeomorphAt_mirror (hdr s (-t) hs)
  let β₀ := side (F := A) (F' := C) (Sum.inl : A.carrier → Arms A B C) (Sum.inr ∘ Sum.inr)
    bottom inward outward
  let β₁ := side (F := A) (F' := B) (Sum.inl : A.carrier → Arms A B C) (Sum.inr ∘ Sum.inl)
    left outward inward
  let β₂ := side (F := B) (F' := C) (Sum.inr ∘ Sum.inl : B.carrier → Arms A B C)
    (Sum.inr ∘ Sum.inr) right outward inward
  let β : ℝ × ((A.double B).sum (B.double C)).carrier → Space A B C := Manifold.elimCollar β₁ β₂
  have hβ₀ : ∀ p : ℝ × (A.double C).carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞ β₀ p := fun p hp =>
    isLocalDiffeomorphAt_side b₀ b₀' hp
  have hβ : ∀ p : ℝ × ((A.double B).sum (B.double C)).carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞ β p := by
    rintro ⟨s, x | y⟩ hp
    · exact Manifold.isLocalDiffeomorphAt_elimCollar_inl (M := (A.double B).carrier)
        (M' := (B.double C).carrier) (f := β₁) (g := β₂)
        (isLocalDiffeomorphAt_side b₁ b₁' (p := (s, x)) hp)
    · exact Manifold.isLocalDiffeomorphAt_elimCollar_inr (M := (A.double B).carrier)
        (M' := (B.double C).carrier) (f := β₁) (g := β₂)
        (isLocalDiffeomorphAt_side b₂ b₂' (p := (s, y)) hp)
  -- the orientations
  have ho₀ : ∀ p : ℝ × (A.double C).carrier, |p.1| < δ →
      (Manifold.lineOrientation.prod (A.double C).orientation).PreservesAt
        (orientation A B C) β₀ p := fun p hp =>
    preservesAt_side b₀ b₀' (fun _ => b₀.preservesAt_inward)
      (fun _ => b₀'.preservesAt_outward) hp
  have ho : ∀ p : ℝ × ((A.double B).sum (B.double C)).carrier, |p.1| < δ →
      (Manifold.lineOrientation.prod ((A.double B).sum (B.double C)).orientation).PreservesAt
        (-orientation A B C) β p := by
    have h1 : ∀ {p : ℝ × (A.double B).carrier}, |p.1| < δ →
        (Manifold.lineOrientation.prod (A.double B).orientation).PreservesAt
          (-orientation A B C) β₁ p := fun hp =>
      preservesAt_side b₁ b₁' (fun _ => b₁.preservesAt_outward)
        (fun q hq => by rw [Manifold.Orientation.neg_neg]; exact b₁'.preservesAt_inward hq) hp
    have h2 : ∀ {p : ℝ × (B.double C).carrier}, |p.1| < δ →
        (Manifold.lineOrientation.prod (B.double C).orientation).PreservesAt
          (-orientation A B C) β₂ p := fun hp =>
      preservesAt_side b₂ b₂' (fun _ => b₂.preservesAt_outward)
        (fun q hq => by rw [Manifold.Orientation.neg_neg]; exact b₂'.preservesAt_inward hq) hp
    rintro ⟨s, x | y⟩ hp
    · exact (Manifold.Orientation.preservesAt_prod_sum_inl_iff _ _ _ _ β s x).2
        (h1 (p := (s, x)) hp)
    · exact (Manifold.Orientation.preservesAt_prod_sum_inr_iff _ _ _ _ β s y).2
        (h2 (p := (s, y)) hp)
  -- the three bicollars are apart
  have hnum : ∀ {s s' : ℝ}, |s| < δ → |s'| < δ → inward s ≠ outward s' := fun {s s'} h h' e => by
    rw [abs_lt] at h h'
    simp only [inward, outward] at e
    linarith
  have d₀₁ : ∀ p p', |p.1| < δ → |p'.1| < δ → β₀ p ≠ β₁ p' := fun p p' hp hp' =>
    side_ne b₀ b₀' b₁ b₁' (fun q q' h h' => (hne q q' h h').2.1)
      (fun _ _ _ _ _ h h' => hnum h h') (fun _ _ e => by simp at e) (fun _ _ e => by simp at e)
      (fun _ _ e => by simp at e) hp hp'
  have d₀₂ : ∀ p p', |p.1| < δ → |p'.1| < δ → β₀ p ≠ β₂ p' := fun p p' hp hp' =>
    side_ne b₀ b₀' b₂ b₂' (fun q q' h h' => (hne q q' h h').1)
      (fun _ _ e => by simp at e) (fun _ _ e => by simp at e) (fun _ _ e => by simp at e)
      (fun _ _ _ _ _ h h' => (hnum h' h).symm) hp hp'
  have d₁₂ : ∀ p p', |p.1| < δ → |p'.1| < δ → β₁ p ≠ β₂ p' := fun p p' hp hp' =>
    side_ne b₁ b₁' b₂ b₂' (fun q q' h h' => (hne q q' h h').2.2)
      (fun _ _ e => by simp at e) (fun _ _ e => by simp at e)
      (fun _ _ _ _ _ h h' => hnum h h') (fun _ _ e => by simp at e) hp hp'
  have hinj₀ : InjOn β₀ {p | |p.1| < δ} :=
    injOn_side b₀ b₀' (injective_bottom.injOn) fun _ _ => by simp
  have hinj : InjOn β {p | |p.1| < δ} := by
    rintro ⟨s, x | y⟩ hp ⟨s', x' | y'⟩ hq he
    · cases injOn_side b₁ b₁' hil (fun _ _ => by simp) (x₁ := (s, x)) hp (x₂ := (s', x')) hq he
      rfl
    · exact absurd he (d₁₂ (s, x) (s', y') hp hq)
    · exact absurd he.symm (d₁₂ (s', x') (s, y) hq hp)
    · cases injOn_side b₂ b₂' hir (fun _ _ => by simp) (x₁ := (s, y)) hp (x₂ := (s', y')) hq he
      rfl
  have hin : ∀ {s : ℝ}, |s| < δ → |s| < 1 := fun h => lt_of_lt_of_le h hδ1
  have hm₀ : ∀ p : ℝ × (A.double C).carrier, |p.1| < δ →
      (β₀ p ∈ body A B C ↔ 0 ≤ p.1) :=
    side_mem_body_iff b₀ b₀' (fun q hq => (hmem q hq).1)
      fun s hs => ⟨abs_inward_le_iff (hin hs), abs_outward_le_iff (hin hs)⟩
  have hm : ∀ p : ℝ × ((A.double B).sum (B.double C)).carrier, |p.1| < δ →
      (β p ∈ body A B C ↔ 0 ≤ p.1) := by
    rintro ⟨s, x | y⟩ hp
    · exact side_mem_body_iff b₁ b₁' (fun q hq => (hmem q hq).2.2)
        (fun s hs => ⟨abs_outward_le_iff (hin hs), abs_inward_le_iff (hin hs)⟩) (s, x) hp
    · exact side_mem_body_iff b₂ b₂' (fun q hq => (hmem q hq).2.1)
        (fun s hs => ⟨abs_outward_le_iff (hin hs), abs_inward_le_iff (hin hs)⟩) (s, y) hp
  -- the frontier
  have hfr : frontier (body A B C) ⊆ β₀ '' {p | p.1 = 0} ∪ β '' {p | p.1 = 0} := by
    have hl : β₁ '' {p | p.1 = 0} ⊆ β '' {p | p.1 = 0} := by
      rintro _ ⟨⟨s, x⟩, hs, rfl⟩
      exact ⟨(s, Sum.inl x), hs, rfl⟩
    have hr : β₂ '' {p | p.1 = 0} ⊆ β '' {p | p.1 = 0} := by
      rintro _ ⟨⟨s, x⟩, hs, rfl⟩
      exact ⟨(s, Sum.inr x), hs, rfl⟩
    intro x hx
    rcases exists_of_mem_frontier_body A B C hx with
      ⟨q, hq, rfl⟩ | ⟨⟨s, e⟩, hp, he, hs, rfl⟩
    · rcases frontier_region_subset hq with
        (⟨⟨u, t⟩, hu, hg⟩ | ⟨⟨u, t⟩, hu, hg⟩) | ⟨⟨u, t⟩, hu, hg⟩ <;>
        obtain rfl : u = 0 := hu
      · exact .inl (planeIn_mem_level hg)
      · exact .inr (hr (planeIn_mem_level hg))
      · exact .inr (hl (planeIn_mem_level hg))
    · have h0 : inward 0 = -1 ∧ outward 0 = 1 := by norm_num [inward, outward]
      rcases (abs_eq zero_le_one).1 hs with (rfl : s = 1) | (rfl : s = -1) <;>
        rcases e with a | b | c
      · exact .inr (hl (h0.2 ▸ stripIn_mem_level_left b₁ hδ he))
      · exact .inr (hr (h0.2 ▸ stripIn_mem_level_left b₂ hδ he))
      · exact .inl (h0.2 ▸ stripIn_mem_level_right b₀' hδ he)
      · exact .inl (h0.1 ▸ stripIn_mem_level_left b₀ hδ he)
      · exact .inr (hl (h0.1 ▸ stripIn_mem_level_right b₁' hδ he))
      · exact .inr (hr (h0.1 ▸ stripIn_mem_level_right b₂' hδ he))
  -- over the half space
  have : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 4)) 1 (Space A B C) := IsManifold.of_le (n := ∞) (by simp)
  let e := Manifold.RealProdOverHalfSpace.diffeomorph 4 (Space A B C) ∞
  have : T2Space (Manifold.RealProdOverHalfSpace 4 (Space A B C)) :=
    inferInstanceAs (T2Space (Space A B C))
  obtain ⟨W, -⟩ := BordismB.exists_of_bicollars
    (Manifold.RealProdOverHalfSpace.orientation 4 (orientation A B C)) (A.double C)
    ((A.double B).sum (B.double C)) (e ∘ β₀) (e ∘ β) (e '' body A B C) hδ
    ((isCompact_body A B C).image e.continuous) (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (fun p hp => IsLocalDiffeomorphAt.comp _ _ (hβ₀ p hp) (e.isLocalDiffeomorph _))
    (fun p hp => IsLocalDiffeomorphAt.comp _ _ (hβ p hp) (e.isLocalDiffeomorph _))
    (fun p hp q hq h => hinj₀ hp hq (e.injective h)) (fun p hp q hq h => hinj hp hq (e.injective h))
    (disjoint_left.2 fun x ⟨p, hp, hpx⟩ ⟨q, hq, hqx⟩ => by
      have h := e.injective (hpx.trans hqx.symm)
      rcases q with ⟨t, y | y⟩
      · exact d₀₁ p (t, y) hp hq h
      · exact d₀₂ p (t, y) hp hq h)
    (fun p hp => by
      have hd := (hβ₀ (Manifold.halfLineCoord p.1, p.2)
        (by rw [abs_of_nonneg (Manifold.halfLineCoord_nonneg p.1)]; exact hp)).mdifferentiableAt
          (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      exact Manifold.Orientation.PreservesAt.halfCollar
        ((Manifold.ModelChange.preservesAt_equiv_comp_iff _ _ hd).2 (ho₀ _
          (by rw [abs_of_nonneg (Manifold.halfLineCoord_nonneg p.1)]; exact hp)))
        ((e.mdifferentiable (by simp) _).comp _ hd))
    (fun p hp => by
      have hd := (hβ (Manifold.halfLineCoord p.1, p.2)
        (by rw [abs_of_nonneg (Manifold.halfLineCoord_nonneg p.1)]; exact hp)).mdifferentiableAt
          (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      refine Manifold.Orientation.PreservesAt.halfCollar ?_
        ((e.mdifferentiable (by simp) _).comp _ hd)
      rw [Manifold.RealProdOverHalfSpace.orientation, ← Manifold.ModelChange.orientation_neg]
      exact (Manifold.ModelChange.preservesAt_equiv_comp_iff _ _ hd).2 (ho _
          (by rw [abs_of_nonneg (Manifold.halfLineCoord_nonneg p.1)]; exact hp)))
    (fun p hp => e.injective.mem_set_image.trans (hm₀ p hp))
    (fun p hp => e.injective.mem_set_image.trans (hm p hp))
    (by
      rw [show frontier (e '' body A B C) = e '' frontier (body A B C) from
        (e.toHomeomorph.image_frontier _).symm]
      intro x ⟨y, hy, hyx⟩
      subst hyx
      rcases hfr hy with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      exacts [.inl ⟨p, hp, rfl⟩, .inr ⟨p, hp, rfl⟩])
  exact ⟨W⟩

end Tripod

namespace Filling

/-- The differences of three fillings add up. -/
theorem delta_add (A B C : Filling Y) : A.delta B + B.delta C = A.delta C := by
  rw [delta, delta, delta, ← BordismGroup.mk_sum]
  exact (BordismGroup.mk_eq_mk (Tripod.nonempty_bordism A B C)).symm

/-- A filling differs from itself by zero. -/
theorem delta_self (A : Filling Y) : A.delta A = 0 :=
  left_eq_add.1 (A.delta_add A A).symm

end Filling

end BordismPresentation.Signature
