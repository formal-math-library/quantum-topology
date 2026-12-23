/-
The relative sign of two glued borders.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Gluing

/-!
# The relative sign of glued borders

For two framings of each of two static operators the relative sign of the two glued borders of the
glued operator is, for late times, the product of the two relative signs and the sign of moving
the places added to the first block past the second one: far from each other the blocks do not see
each other, so the minor of one block tends to the comparison matrix of its piece.

## Main results

* `FloerAnalysis.Orientation.exists_sign_det_appendMinor`: the minor of one block.
* `FloerAnalysis.Orientation.exists_relSign_gluedBorder_field`: the relative sign of glued borders.
* `FloerAnalysis.Orientation.exists_relSign_gluedBorder`: the same for normal forms.
-/

open Set Filter SingularInstanton
open scoped ENNReal Topology

noncomputable section

namespace FloerAnalysis.Orientation

open HeegaardFloer (stripShift StripBorder stripForms stripTargets stripSections)

/-- The places of an included block. -/
theorem blockInclusion_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ} {μ : ℕ}
    {pos : ∀ i, Fin (m i) → Fin μ} (h : Function.Bijective fun x : Σ i, Fin (m i) => pos x.1 x.2)
    (i : ι) (p : Fin (m i) → ℝ) (k : ι) (j : Fin (m k)) :
    blockInclusion h i p (pos k j) = (Pi.single i p : (i : ι) → Fin (m i) → ℝ) k j :=
  congrFun (congrFun (blockCoordinates_blockInclusion h i p) k) j

/-- An included first block is followed by zeros. -/
theorem blockInclusion_inl {m : Unit ⊕ Unit → ℕ} {μ μ' : ℕ}
    {pos : ∀ i, Fin (m i) → Fin (μ + μ')}
    (h : Function.Bijective fun x : Σ i, Fin (m i) => pos x.1 x.2) (hμ : m (.inl ()) = μ)
    (hpos : ∀ j, (pos (.inl ()) j : ℕ) = j) (p : Fin (m (.inl ())) → ℝ) :
    blockInclusion h (.inl ()) p = Fin.append (fun j => p (Fin.cast hμ.symm j)) 0 := by
  funext k
  induction k using Fin.addCases with
  | left k =>
    rw [Fin.append_left, show Fin.castAdd μ' k = pos (.inl ()) (Fin.cast hμ.symm k) from
      Fin.ext (by rw [hpos]; rfl), blockInclusion_apply, Pi.single_eq_same]
  | right k =>
    rw [Fin.append_right, Pi.zero_apply]
    obtain ⟨⟨⟨⟩ | _, j⟩, hj⟩ := h.2 (Fin.natAdd μ k)
    · have hv : (pos (.inl ()) j : ℕ) = μ + k := congrArg Fin.val hj
      rw [hpos] at hv
      have : (j : ℕ) < m (.inl ()) := j.isLt
      omega
    · rw [← hj]
      show blockInclusion h (.inl ()) p (pos (.inr _) j) = 0
      rw [blockInclusion_apply, Pi.single_eq_of_ne Sum.inr_ne_inl]
      rfl

/-- A bound on the inverse bounds the distance of two vectors by that of their images. -/
theorem norm_sub_le_of_inverse_bound {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] (A : V ≃L[ℝ] V') {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y, ‖A.symm y‖ ≤ C * ‖y‖) {x v : V} {Z : V'} {s t : ℝ} (hs : ‖A v - Z‖ ≤ s)
    (ht : ‖Z - A x‖ ≤ t) : ‖x - v‖ ≤ C * (s + t) := by
  have h1 := h (A (x - v))
  rw [A.symm_apply_apply, map_sub, norm_sub_rev (A x)] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le_norm_sub_add_norm_sub _ Z _).trans (add_le_add hs ht)) hC)

/-- The rows of a comparison as bounded functionals. -/
theorem exists_rows {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {μ ν : ℕ}
    (ℓ ℓ' : Fin ν → V →L[ℝ] ℝ) (M : Matrix (Fin ν) (Fin μ) ℝ) :
    ∃ Φ : Fin μ ⊕ Fin ν → V × (Fin μ → ℝ) →L[ℝ] ℝ, (∀ j v, Φ (Sum.inl j) v = v.2 j) ∧
      ∀ i v, Φ (Sum.inr i) v = ℓ i v.1 - ℓ' i v.1 + (M.mulVec v.2) i :=
  ⟨Sum.elim (fun j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _))
    fun i => (ℓ i - ℓ' i).comp (ContinuousLinearMap.fst ℝ _ _) +
      ((ContinuousLinearMap.proj i).comp (LinearMap.toContinuousLinearMap M.mulVecLin)).comp
        (ContinuousLinearMap.snd ℝ _ _),
    fun j v => by simp, fun i v => by simp⟩

/-- The embedded solution of a bordered equation solves the bordered extension. -/
theorem Realisation.bordered_solve {U T W E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} (R : Realisation U0 T0 Q0 W E)
    {D : U → T} {L : W →L[ℝ] E} (hR : R.Realises D L) {b : Border U T}
    (hb : b.IsFraming D U0 T0 Q0) {ℓ : Fin b.n → W →L[ℝ] ℝ}
    (hℓ : ∀ i, ∀ u : U0, b.Q u i = ℓ i (R.emb u)) {f : T} (hf : f ∈ T0) (y : Fin b.n → ℝ) :
    ∃ h : (Border.solve D (U0 : Set U) b.ψ b.Q b.M (f, y)).1 ∈ U0,
      bordered L (fun j => R.tgt ⟨b.ψ j, hb.1 j⟩) ℓ b.M
          (R.emb ⟨_, h⟩, (Border.solve D (U0 : Set U) b.ψ b.Q b.M (f, y)).2) =
        (R.tgt ⟨f, hf⟩, y) := by
  obtain ⟨hu, he⟩ := Border.solve_spec (hb.2.2.2.2 f hf y).exists
  obtain ⟨_, e⟩ := R.bordered_emb hR b hb.1 hℓ ⟨_, hu⟩
    (Border.solve D (U0 : Set U) b.ψ b.Q b.M (f, y)).2
  exact ⟨hu, e.trans (Prod.ext (congrArg R.tgt (Subtype.ext (congrArg Prod.fst he :)))
    (congrArg Prod.snd he :))⟩

/-- An entry of the minor, read from the solution of its column. -/
theorem appendMinor_apply {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
    (D : U → T) (U0 : Set U) {μ ν : ℕ} (ψ ψ' : Fin μ → T) (Q Q' : U → Fin ν → ℝ)
    (M M' : Matrix (Fin ν) (Fin μ) ℝ) (c : Border U T) (l k : Fin μ ⊕ Fin ν)
    {x : U × (Fin (μ + c.m) → ℝ)}
    (hx : x = Border.solve D U0 (Border.append ⟨μ, ν, ψ', Q', M'⟩ c).ψ
      (Border.append ⟨μ, ν, ψ', Q', M'⟩ c).Q (Border.append ⟨μ, ν, ψ', Q', M'⟩ c).M
      (Sum.elim (fun j => ψ j - ψ' j) (fun _ => 0) k,
        Fin.append (Sum.elim (fun _ => 0) (fun i => Pi.single i (1 : ℝ)) k)
          (0 : Fin c.n → ℝ))) :
    appendMinor D U0 ψ ψ' Q Q' M M' c l k = (1 : Matrix (Fin μ ⊕ Fin ν) (Fin μ ⊕ Fin ν) ℝ) l k +
      Sum.elim (fun j => x.2 (Fin.castAdd c.m j))
        (Q x.1 - Q' x.1 + (M - M').mulVec fun j => x.2 (Fin.castAdd c.m j)) l := by
  subst hx
  obtain ⟨m, n, φ, P, N⟩ := c
  rcases k with j | i
  · have e : (Fin.append (0 : Fin ν → ℝ) (0 : Fin n → ℝ)) = 0 := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
    simp only [Sum.elim_inl]
    rw [e]
    rfl
  · rfl

variable {d : ℕ}

/-- A section moved off, cut off near its place and moved back is the section near zero. -/
theorem rep_moved_cutSection {p : ℝ≥0∞} [Fact (1 ≤ p)] {χ : ℝ → ℝ} (hχ : GLUA.IsCutoff χ)
    {U ρ : ℝ} (h : ∀ t, |t - -U| ≤ ρ → χ t = 1) (v : TR.StripSections d p) {q : ℝ × ℝ}
    (hq : q ∈ HeegaardFloer.strip) (hρ : |q.2| ≤ ρ) :
    CR.rep (moveSection U (cutSection hχ (moveSection (-U) v))) q = CR.rep v q := by
  have hq' : (q.1, q.2 - U) ∈ HeegaardFloer.strip := ⟨hq.1, mem_univ _⟩
  rw [rep_moveSection _ _ hq, rep_cutSection _ _ hq', rep_moveSection _ _ hq',
    h (q.2 - U) (by rwa [sub_neg_eq_add, sub_add_cancel]), one_smul]
  simp only [sub_neg_eq_add, sub_add_cancel]

/-- Reading back a moved cut section and the first places does not lengthen. -/
theorem norm_read_sub_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (U : ℝ) {μ m : ℕ}
    (v w : TR.StripSections d p × (Fin (μ + m) → ℝ)) :
    ‖(moveSection U v.1, fun j => v.2 (Fin.castAdd m j)) -
      (moveSection U w.1, fun j => w.2 (Fin.castAdd m j))‖ ≤ ‖v - w‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le_max ?_ ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
    norm_le_pi_norm (v - w).2 (Fin.castAdd m j))
  show ‖moveSection U v.1 - moveSection U w.1‖ ≤ ‖v.1 - w.1‖
  rw [← map_sub, LinearIsometryEquiv.norm_map]

/-- Borders carried along, brought to a larger level. -/
theorem pad_transport {U T : Type*} [AddCommGroup T] (f : Border U T) (e : T → T) (e' : U → U)
    (he : e 0 = 0) (μ ν : ℕ) :
    (f.transport e e').padψ μ = (fun j => e (f.padψ μ j)) ∧
      (f.transport e e').padQ ν = (fun u => f.padQ ν (e' u)) ∧
      (f.transport e e').padM μ ν = f.padM μ ν := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  refine ⟨funext fun j => ?_, rfl, rfl⟩
  show (if h : (j : ℕ) < m then e (ψ ⟨j, h⟩) else 0) =
    e (if h : (j : ℕ) < m then ψ ⟨j, h⟩ else 0)
  split_ifs
  · rfl
  · exact he.symm

set_option maxHeartbeats 800000 in
-- the classes of sections of class `W^{1,p}` are slow to unfold
/-- **The minor of one block.**  When an operator is spliced finely and widely enough from two
pieces, the minor of two borders of the first, moved and followed by a moved border of the second,
has the sign of their comparison matrix over the first piece. -/
theorem exists_sign_det_appendMinor {A₁ B₁ A₂ B₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hF₁ : IsFredholmField 4 two_lt_four four_ne_top A₁ B₁)
    (hF₂ : IsFredholmField 4 two_lt_four four_ne_top A₂ B₂) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ₁ : ∀ q ∈ HeegaardFloer.strip, ‖A₁ q‖ ≤ Λ) (hΛ₂ : ∀ q ∈ HeegaardFloer.strip, ‖A₂ q‖ ≤ Λ)
    {μ ν : ℕ} {ψ ψ' : Fin μ → ℝ × ℝ → Fin d → ℂ}
    {Q Q' : (ℝ × ℝ → Fin d → ℂ) → Fin ν → ℝ} {M M' : Matrix (Fin ν) (Fin μ) ℝ}
    (hf : Border.IsFraming (⟨μ, ν, ψ, Q, M⟩ : StripBorder d) (fieldOperator A₁ B₁) (stripSections d)
      (stripTargets d) (stripForms d))
    (hg : Border.IsFraming (⟨μ, ν, ψ', Q', M'⟩ : StripBorder d) (fieldOperator A₁ B₁) (stripSections d)
      (stripTargets d) (stripForms d))
    {c : StripBorder d}
    (hc : c.IsFraming (fieldOperator A₂ B₂) (stripSections d) (stripTargets d) (stripForms d)) :
    ∃ η > 0, ∃ w : ℝ, ∀ (U : ℝ) FA FB, IsFredholmField 4 two_lt_four four_ne_top FA FB →
      (∀ q ∈ HeegaardFloer.strip, ‖FA q‖ ≤ Λ) →
      ∀ χ φ, IsSplicing (fun q => (FA q, FB q))
        (Sum.elim (fun _ : Unit => fun q => (A₁ q, B₁ q)) fun _ : Unit => fun q => (A₂ q, B₂ q))
        (Sum.elim (fun _ => -U) fun _ => U) χ φ η w →
      SignType.sign (appendMinor (fieldOperator FA FB)
          (sectionSubmodule d : Set (ℝ × ℝ → Fin d → ℂ))
          (fun j => stripShift (-U) (ψ j)) (fun j => stripShift (-U) (ψ' j))
          (fun u => Q (stripShift U u)) (fun u => Q' (stripShift U u)) M M'
          (c.transport (stripShift U) (stripShift (-U)))).det =
        SignType.sign (Border.compMatrix (fieldOperator A₁ B₁)
          (sectionSubmodule d : Set (ℝ × ℝ → Fin d → ℂ)) ψ ψ' Q Q' M M').det := by
  obtain ⟨m', n', φc, P, N⟩ := c
  set g : StripBorder d := ⟨μ, ν, ψ', Q', M'⟩ with hgdef
  set c : StripBorder d := ⟨m', n', φc, P, N⟩ with hcdef
  set R := stripRealisation (d := d) (p := 4) two_lt_four four_ne_top
  have hR₀ := hF₁.realises
  have hD := hR₀.isLinearMap
  -- the determinant keeps its sign near the comparison matrix
  set A₀ := Border.compMatrix (fieldOperator A₁ B₁)
    (sectionSubmodule d : Set (ℝ × ℝ → Fin d → ℂ)) ψ ψ' Q Q' M M' with hA₀
  have hU : ∀ {ψ₁ : Fin μ → ℝ × ℝ → Fin d → ℂ} {Q₁ : (ℝ × ℝ → Fin d → ℂ) → Fin ν → ℝ}
      {M₁ : Matrix (Fin ν) (Fin μ) ℝ},
      Border.IsFraming (⟨μ, ν, ψ₁, Q₁, M₁⟩ : StripBorder d) (fieldOperator A₁ B₁) (stripSections d)
        (stripTargets d) (stripForms d) →
      Border.IsUniquelySolvable (fieldOperator A₁ B₁) (sectionSubmodule d) (targetSubmodule d)
        ψ₁ Q₁ M₁ := fun h =>
    ⟨h.1, ⟨fun u v => h.2.2.1 u u.2 v v.2, fun c u => h.2.2.2.1 c u u.2⟩, h.2.2.2.2⟩
  have hne : A₀.det ≠ 0 := (hU hf).det_compMatrix_ne_zero hD (hU hg)
  have hdet : Continuous fun A : Fin μ ⊕ Fin ν → Fin μ ⊕ Fin ν → ℝ => (Matrix.of A).det :=
    Continuous.matrix_det continuous_id
  obtain ⟨δ, hδ, hδA⟩ : ∃ δ > 0, ∀ A : Matrix (Fin μ ⊕ Fin ν) (Fin μ ⊕ Fin ν) ℝ,
      (∀ l k, |A l k - A₀ l k| < δ) → SignType.sign A.det = SignType.sign A₀.det := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hdet (fun l k => A₀ l k) |A₀.det|
      (abs_pos.2 hne)
    refine ⟨δ, hδ, fun A hA => ?_⟩
    have h' := h (fun l k => A l k) ((dist_pi_lt_iff hδ).2 fun l => (dist_pi_lt_iff hδ).2
      fun k => (Real.dist_eq _ _).trans_lt (hA l k))
    replace h' : |A.det - A₀.det| < |A₀.det| := (Real.dist_eq _ _).symm.trans_lt h'
    rcases lt_or_gt_of_ne hne with h0 | h0
    · rw [abs_of_neg h0, abs_lt] at h'
      rw [sign_neg h0, sign_neg (by linarith [h'.2])]
    · rw [abs_of_pos h0, abs_lt] at h'
      rw [sign_pos h0, sign_pos (by linarith [h'.1])]
  -- the bounded forms
  obtain ⟨ρf, ℓf, hℓf, hwf⟩ := exists_borderForms_window (p := 4) two_lt_four four_ne_top
    (Q := Q) hf.2.1
  have hfr : ∀ i : Unit ⊕ Unit,
      (Sum.elim (fun _ : Unit => g) (fun _ : Unit => c) i).IsFraming
        (fieldOperator (Sum.elim (fun _ : Unit => A₁) (fun _ : Unit => A₂) i)
          (Sum.elim (fun _ : Unit => B₁) (fun _ : Unit => B₂) i))
        (stripSections d) (stripTargets d) (stripForms d) := by
    rintro (_ | _)
    exacts [hg, hc]
  choose ρ ℓ hℓ hwin using fun i : Unit ⊕ Unit => exists_borderForms_window (p := 4) two_lt_four
    four_ne_top (Q := (Sum.elim (fun _ : Unit => g) (fun _ : Unit => c) i).Q) (hfr i).2.1
  set ρ₀ := |ρf| + ∑ i, |ρ i| with hρ₀
  have hρi : ∀ i, ρ i ≤ ρ₀ := fun i => ((le_abs_self _).trans (Finset.single_le_sum
    (f := fun i => |ρ i|) (fun k _ => abs_nonneg _) (Finset.mem_univ i))).trans
      (le_add_of_nonneg_left (abs_nonneg _))
  have hρf : ρf ≤ ρ₀ := (le_abs_self _).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _))
  obtain ⟨C, hC0, hC⟩ := exists_inverse_of_isSplicing (p := 4) two_lt_four four_ne_top
    (K := (univ : Set Unit)) isCompact_univ
    (A := fun i _ => Sum.elim (fun _ : Unit => A₁) (fun _ : Unit => A₂) i)
    (B := fun i _ => Sum.elim (fun _ : Unit => B₁) (fun _ : Unit => B₂) i)
    (fun i _ _ => by rcases i with _ | _; exacts [hF₁, hF₂])
    (fun _ => isSupContinuous_const _) (fun _ => isSupContinuous_const _) hΛ0
    (fun i _ _ => by rcases i with _ | _; exacts [hΛ₁, hΛ₂])
    (Sum.elim (fun _ : Unit => g) fun _ : Unit => c) (fun i _ _ => hfr i)
    (fun i j => (hfr i).1 j) hℓ (ρ := ρ₀)
    (fun i j v w h => hwin i j v w fun q hq hqρ => h q hq (hqρ.trans (hρi i)))
  set ℓg : Fin ν → TR.StripSections d 4 →L[ℝ] ℝ := ℓ (Sum.inl ()) with hℓgdef
  -- the rows as functionals
  obtain ⟨Φ, hΦl, hΦr⟩ := exists_rows ℓf ℓg (M - M')
  set B := ∑ l, ‖Φ l‖
  -- the data and the solutions of the piece
  set data : Fin μ ⊕ Fin ν → (ℝ × ℝ → Fin d → ℂ) × (Fin ν → ℝ) := Sum.elim
    (fun j => (ψ j - ψ' j, 0)) fun i => (0, Pi.single i 1) with hdata
  have hdata1 : ∀ k, (data k).1 ∈ targetSubmodule d := by
    rintro (j | i)
    exacts [(targetSubmodule d).sub_mem (hf.1 j) (hg.1 j), (targetSubmodule d).zero_mem]
  have hz : ∀ k, ∃ (u : sectionSubmodule d) (q : Fin μ → ℝ),
      Border.solve (fieldOperator A₁ B₁) (sectionSubmodule d : Set (ℝ × ℝ → Fin d → ℂ)) ψ' Q' M'
          (data k) = ((u : ℝ × ℝ → Fin d → ℂ), q) ∧
        bordered (fieldMap (p := 4) A₁ B₁) (fun j => targetEmb four_ne_top ⟨ψ' j, hg.1 j⟩) ℓg M'
          (sectionEmb four_ne_top u, q) =
            (targetEmb four_ne_top ⟨_, hdata1 k⟩, (data k).2) := fun k => by
    obtain ⟨hu, e⟩ := R.bordered_solve hR₀ hg (fun i => hℓ (Sum.inl ()) i) (hdata1 k) (data k).2
    exact ⟨⟨_, hu⟩, _, rfl, e⟩
  choose u₀ q₀ hsol₀ hB₀ using hz
  set N₀ := ∑ k, ‖(sectionEmb (p := 4) four_ne_top (u₀ k), q₀ k)‖
  set ε := δ / (2 * (B + 1) * (C + 1) * (N₀ + 1))
  set δ' := δ / (2 * (B + 1) * (C + 1))
  have hB : 0 ≤ B := Finset.sum_nonneg fun l _ => ContinuousLinearMap.opNorm_nonneg _
  have hN₀ : 0 ≤ N₀ := Finset.sum_nonneg fun l _ => norm_nonneg _
  have hε : 0 < ε := by simp only [ε]; positivity
  have hδ' : 0 < δ' := by simp only [δ']; positivity
  choose r hr using fun k : Fin μ ⊕ Fin ν => exists_norm_cutTarget_moveTarget_le (p := 4)
    four_ne_top (targetEmb four_ne_top ⟨_, hdata1 k⟩) hδ'
  obtain ⟨η, hη, w, hw⟩ := hC ε hε
  refine ⟨η, hη, max w (max ρ₀ (∑ k, |r k|)), fun U FA FB hFF hFΛ χ φ hsp =>
    hδA _ fun l k => ?_⟩
  have hsp' : IsSplicing (fun q => (FA q, FB q)) (fun (i : Unit ⊕ Unit) q =>
      (Sum.elim (fun _ : Unit => A₁) (fun _ : Unit => A₂) i q,
        Sum.elim (fun _ : Unit => B₁) (fun _ : Unit => B₂) i q))
      (Sum.elim (fun _ => -U) fun _ => U) χ φ η w :=
    { hsp with
      near := fun i t ht => hsp.near i t (ht.trans (le_max_left _ _))
      agree := fun i q hq h => (hsp.agree i q hq h).trans (by rcases i with _ | _ <;> rfl) }
  obtain ⟨pos, posn, hG, hpos, hposn⟩ :=
    (isSplicedBorder_self g).exists_gluedBorder (isSplicedBorder_self c) U
  have hcen : (Sum.elim (fun _ : Unit => (0 : ℝ) - U) fun _ : Unit => 0 + U) =
      Sum.elim (fun _ => -U) fun _ => U := by simp
  rw [hcen] at hG
  obtain ⟨hframe, hinv⟩ := hw () trivial FA FB hFF hFΛ _ χ φ hsp' _ pos posn hG
  obtain ⟨ℓG, hℓG, hembG⟩ := hG.exists_forms four_ne_top hℓ
  obtain ⟨A, hA, hAsymm, hAest⟩ := hinv ℓG hℓG
  have hψG := hG.ψ_mem fun i j => (hfr i).1 j
  -- the solution of the glued equation
  have hWmem : stripShift (-U) (data k).1 ∈ targetSubmodule d :=
    stripShift_mem_stripTargets (-U) (hdata1 k)
  obtain ⟨hxu, e⟩ := R.bordered_solve hFF.realises
    (b := gluedBorder g c U) hframe hembG hWmem (Fin.append (data k).2 (0 : Fin n' → ℝ))
  obtain ⟨x, hxdef⟩ : ∃ x, x = Border.solve (fieldOperator FA FB)
      (sectionSubmodule d : Set (ℝ × ℝ → Fin d → ℂ)) (gluedBorder g c U).ψ (gluedBorder g c U).Q
      (gluedBorder g c U).M (stripShift (-U) (data k).1, Fin.append (data k).2 (0 : Fin n' → ℝ)) :=
    ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : TR.StripSections d 4 × (Fin (gluedBorder g c U).m → ℝ),
      X = (sectionEmb (p := 4) four_ne_top ⟨x.1, hxdef ▸ hxu⟩, x.2) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : StripLp d 4 × (Fin (gluedBorder g c U).n → ℝ),
      Z = (cutTarget (hsp'.isCutoff (Sum.inl ())) (moveTarget (-U)
        (targetEmb four_ne_top ⟨_, hdata1 k⟩)), Fin.append (data k).2 (0 : Fin n' → ℝ)) :=
    ⟨_, rfl⟩
  -- the patched solution
  obtain ⟨z, hz⟩ : ∃ z : TR.StripSections d 4 × (Fin μ → ℝ),
      z = (sectionEmb (p := 4) four_ne_top (u₀ k), q₀ k) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : TR.StripSections d 4 × (Fin (gluedBorder g c U).m → ℝ),
      Y = (cutSection (hsp'.isCutoff (Sum.inl ())) (moveSection (-U) z.1),
        blockInclusion hG.bijective_m (Sum.inl ()) z.2) := ⟨_, rfl⟩
  have hest : ‖A Y - Z‖ ≤ ε * ‖z‖ := by
    have e1 : bordered (fieldMap (p := 4) A₁ B₁) (fun j => targetEmb four_ne_top ⟨ψ' j, hg.1 j⟩)
        ℓg M' z = (targetEmb four_ne_top ⟨_, hdata1 k⟩, (data k).2) := hz ▸ hB₀ k
    have e2 : blockInclusion hG.bijective_n (Sum.inl ()) (data k).2 =
        Fin.append (data k).2 (0 : Fin n' → ℝ) :=
      blockInclusion_inl hG.bijective_n rfl (fun j => hposn () j) _
    rw [hY, hZ]
    refine le_of_eq_of_le ?_ (hAest (Sum.inl ()) z)
    exact congrArg norm (congrArg (fun t => A _ - t) (Prod.ext
      (congrArg (cutTarget (hsp'.isCutoff (Sum.inl ())))
        (congrArg (moveTarget (-U)) (congrArg Prod.fst e1).symm))
      (e2.symm.trans (congrArg (blockInclusion hG.bijective_n (Sum.inl ()))
        (congrArg Prod.snd e1).symm))))
  have htail : ‖Z - A X‖ ≤ δ' := by
    have hAX : A X = (moveTarget (-U) (targetEmb four_ne_top ⟨_, hdata1 k⟩),
        Fin.append (data k).2 (0 : Fin n' → ℝ)) := by
      subst hxdef hX
      refine (hA _).trans (e.trans (Prod.ext ?_ rfl))
      exact targetEmb_stripShift four_ne_top (-U) ⟨_, hdata1 k⟩ hWmem
    rw [hAX, hZ]
    refine (le_of_eq (Prod.norm_def _)).trans ?_
    refine max_le ((hr k (-U) _).2 fun t ht => (hsp.near (Sum.inl ()) t (ht.trans
      ((le_abs_self _).trans ((Finset.single_le_sum (f := fun k => |r k|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ k)).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))).1)
      ((norm_le_zero_iff.2 (sub_self _)).trans hδ'.le)
  have hXY : ‖X - Y‖ ≤ C * (ε * ‖z‖ + δ') :=
    norm_sub_le_of_inverse_bound A hC0 hAsymm hest htail
  -- reading the row
  obtain ⟨read, hread⟩ : ∃ read : TR.StripSections d 4 × (Fin (μ + m') → ℝ) →
      TR.StripSections d 4 × (Fin μ → ℝ),
      read = fun v => (moveSection U v.1, fun j => v.2 (Fin.castAdd m' j)) := ⟨_, rfl⟩
  have hwinY : ∀ q ∈ HeegaardFloer.strip, |q.2| ≤ ρ₀ → CR.rep (moveSection U Y.1) q =
      CR.rep z.1 q := fun q hq hqρ => by
    rw [hY]
    exact rep_moved_cutSection _ (fun t ht => (hsp.near (Sum.inl ()) t (ht.trans
      ((le_max_left _ _).trans (le_max_right _ _)))).1) z.1 hq hqρ
  have hY' : Φ l (read Y) = Φ l z := by
    have hq : (fun j => Y.2 (Fin.castAdd m' j)) = z.2 := funext fun j => by
      rw [hY]
      exact (congrFun (blockInclusion_inl hG.bijective_m rfl (fun j => hpos () j) z.2) _).trans
        (Fin.append_left _ _ j)
    subst hread
    rcases l with j | i
    · exact ((hΦl j _).trans (congrFun hq j)).trans (hΦl j z).symm
    · refine ((hΦr i _).trans ?_).trans (hΦr i z).symm
      exact congrArg₂ (· + ·) (congrArg₂ (· - ·)
        (hwf i _ z.1 fun q hq' hqρ => hwinY q hq' (hqρ.trans hρf))
        (hwin (Sum.inl ()) i _ z.1 fun q hq' hqρ => hwinY q hq' (hqρ.trans (hρi _))))
        (congrFun (congrArg (fun v => (M - M').mulVec v) hq) i)
  have hentry : appendMinor (fieldOperator FA FB) (sectionSubmodule d : Set (ℝ × ℝ → Fin d → ℂ))
      (fun j => stripShift (-U) (ψ j)) (fun j => stripShift (-U) (ψ' j))
      (fun u => Q (stripShift U u)) (fun u => Q' (stripShift U u)) M M'
      (c.transport (stripShift U) (stripShift (-U))) l k =
      (1 : Matrix (Fin μ ⊕ Fin ν) (Fin μ ⊕ Fin ν) ℝ) l k + Φ l (read X) := by
    refine (appendMinor_apply _ _ _ _ _ _ _ _ _ l k (x := x) ?_).trans
      (congrArg (fun t => (1 : Matrix (Fin μ ⊕ Fin ν) (Fin μ ⊕ Fin ν) ℝ) l k + t) ?_)
    · rw [hxdef]
      rcases k with j | i <;> rfl
    subst hX hread
    rcases l with j | i
    · refine Eq.trans ?_ (hΦl j _).symm
      rfl
    · refine Eq.trans ?_ (hΦr i _).symm
      have hs := stripShift_mem_stripSections U (f := x.1) (hxdef ▸ hxu)
      have hm := sectionEmb_stripShift (p := 4) four_ne_top U ⟨x.1, hxdef ▸ hxu⟩ hs
      exact congrArg₂ (· + ·) (congrArg₂ (· - ·)
        ((hℓf i ⟨_, hs⟩).trans (congrArg (ℓf i) hm))
        ((hℓ (Sum.inl ()) i ⟨_, hs⟩).trans (congrArg (ℓg i) hm))) rfl
  have hcomp : A₀ l k = (1 : Matrix (Fin μ ⊕ Fin ν) (Fin μ ⊕ Fin ν) ℝ) l k + Φ l z := by
    refine congrArg (fun t => (1 : Matrix (Fin μ ⊕ Fin ν) (Fin μ ⊕ Fin ν) ℝ) l k + t) ?_
    show Sum.elim (Border.solve _ _ ψ' Q' M' (data k)).2
      (Q (Border.solve _ _ ψ' Q' M' (data k)).1 - Q' (Border.solve _ _ ψ' Q' M' (data k)).1 +
        (M - M').mulVec (Border.solve _ _ ψ' Q' M' (data k)).2) l = _
    rw [hsol₀ k]
    subst hz
    rcases l with j | i
    · refine Eq.trans ?_ (hΦl j _).symm
      rfl
    · refine Eq.trans ?_ (hΦr i _).symm
      exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (hℓf i (u₀ k)) (hℓ (Sum.inl ()) i (u₀ k))) rfl
  rw [hentry, hcomp, add_sub_add_left_eq_sub]
  refine lt_of_eq_of_lt (congrArg (fun t => |Φ l (read X) - t|) hY'.symm) ?_
  refine lt_of_eq_of_lt ((congrArg abs (map_sub (Φ l) (read X) (read Y)).symm).trans
    (Real.norm_eq_abs _).symm) ?_
  have hz0 : ‖z‖ ≤ N₀ := hz ▸ Finset.single_le_sum (f := fun k =>
    ‖(sectionEmb (p := 4) four_ne_top (u₀ k), q₀ k)‖) (fun i _ => norm_nonneg _) (Finset.mem_univ k)
  have hΦ : ‖Φ l‖ ≤ B :=
    Finset.single_le_sum (f := fun l => ‖Φ l‖) (fun i _ => ContinuousLinearMap.opNorm_nonneg _)
      (Finset.mem_univ l)
  refine lt_of_le_of_lt (((Φ l).le_opNorm _).trans (mul_le_mul hΦ
    (le_trans (by subst hread; exact norm_read_sub_le U X Y) hXY) (norm_nonneg _) hB)) ?_
  have h1 : ε * ‖z‖ ≤ δ' := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg hz0 zero_le_one) hε.le).trans_eq ?_
    have hne : N₀ + 1 ≠ 0 := (add_pos_of_nonneg_of_pos hN₀ one_pos).ne'
    simp only [ε, δ']
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hne]
  have ht : 0 < δ' + δ' := add_pos hδ' hδ'
  calc B * (C * (ε * ‖z‖ + δ')) ≤ B * (C * (δ' + δ')) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) hC0) hB
    _ < (B + 1) * ((C + 1) * (δ' + δ')) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right zero_le_one) ht.le) hB).trans_lt
          (mul_lt_mul_of_pos_right (lt_add_one B)
            (mul_pos (add_pos_of_nonneg_of_pos hC0 one_pos) ht))
    _ = δ := by
      have hne : 2 * (B + 1) * (C + 1) ≠ 0 := by positivity
      simp only [δ']
      rw [← two_mul, ← mul_assoc, ← mul_div_assoc, ← mul_div_assoc, div_eq_iff hne]
      ring

section Main

variable {R : ℝ} {f g f' g' : StripBorder d}

/-- A padded framing is a framing. -/
theorem isFraming_pad {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hf : f.IsFraming (fieldOperator A B) (stripSections d) (stripTargets d) (stripForms d))
    {μ ν r : ℕ} (hμ : μ = f.m + r) (hν : ν = f.n + r) :
    Border.IsFraming (⟨μ, ν, f.padψ μ, f.padQ ν, f.padM μ ν⟩ : StripBorder d) (fieldOperator A B)
      (stripSections d) (stripTargets d) (stripForms d) :=
  stabilise_eq_pad' f hμ hν ▸
    isFraming_stabilise (D := fieldOperator A B) (U0 := sectionSubmodule d)
      (T0 := targetSubmodule d) zero_mem_stripForms hf r

/-- **The relative sign of glued borders, for varying leading coefficients.** -/
theorem exists_relSign_gluedBorder_field
    {A B A' B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hF : IsFredholmField 4 two_lt_four four_ne_top A B)
    (hF' : IsFredholmField 4 two_lt_four four_ne_top A' B')
    (hmA : IsMatched R A A') (hmB : IsMatched R B B')
    (hglue : ∀ T, |R| < T → IsFredholmField 4 two_lt_four four_ne_top (glueField A A' T)
      (glueField B B' T))
    (hf : f.IsFraming (fieldOperator A B) (stripSections d) (stripTargets d) (stripForms d))
    (hg : g.IsFraming (fieldOperator A B) (stripSections d) (stripTargets d) (stripForms d))
    (hf' : f'.IsFraming (fieldOperator A' B') (stripSections d) (stripTargets d) (stripForms d))
    (hg' : g'.IsFraming (fieldOperator A' B') (stripSections d) (stripTargets d) (stripForms d)) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀,
      relSign (fieldOperator (glueField A A' T) (glueField B B' T)) (stripSections d)
          (stripTargets d) (stripForms d) (gluedBorder f f' T) (gluedBorder g g' T) =
        (-1) ^ ((f.m + g.m) * (f'.m + f'.n)) *
          relSign (fieldOperator A B) (stripSections d) (stripTargets d) (stripForms d) f g *
          relSign (fieldOperator A' B') (stripSections d) (stripTargets d) (stripForms d) f' g' := by
  have hD := hF.realises.isLinearMap
  have hD' := hF'.realises.isLinearMap
  have hi : f.n + g.m = g.n + f.m := Border.IsFraming.index_eq (U0 := sectionSubmodule d)
    (T0 := targetSubmodule d) hD hf hg
  have hi' : f'.n + g'.m = g'.n + f'.m := Border.IsFraming.index_eq (U0 := sectionSubmodule d)
    (T0 := targetSubmodule d) hD' hf' hg'
  obtain ⟨C, hC⟩ := hF.exists_bound
  obtain ⟨C', hC'⟩ := hF'.exists_bound
  set Λ := max (max C C') 0
  have hΛ : ∀ q ∈ HeegaardFloer.strip, ‖A q‖ ≤ Λ := fun q hq =>
    (hC q hq).1.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hΛ' : ∀ q ∈ HeegaardFloer.strip, ‖A' q‖ ≤ Λ := fun q hq =>
    (hC' q hq).1.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hfr : ∀ {u v : StripBorder d},
      u.IsFraming (fieldOperator A B) (stripSections d) (stripTargets d) (stripForms d) →
      v.IsFraming (fieldOperator A' B') (stripSections d) (stripTargets d) (stripForms d) →
      ∃ T₀ : ℝ, ∀ T ≥ T₀, (gluedBorder u v T).IsFraming
        (fieldOperator (glueField A A' T) (glueField B B' T)) (stripSections d) (stripTargets d)
        (stripForms d) := fun hu hv =>
    (exists_isFraming_gluedBorder_field (K := (univ : Set Unit)) isCompact_univ
      (A := fun _ => A) (B := fun _ => B) (A' := fun _ => A') (B' := fun _ => B')
      (fun _ _ => hF) (fun _ _ => hF') (isSupContinuous_const _) (isSupContinuous_const _)
      (isSupContinuous_const _) (isSupContinuous_const _) (fun _ _ => ⟨hmA, hmB⟩)
      (fun T hT _ _ => hglue T hT) (fun _ _ => hu) fun _ _ => hv).imp
      fun T₀ h T hT => h T hT () trivial
  obtain ⟨T₁, h₁⟩ := hfr hf hf'
  obtain ⟨T₂, h₂⟩ := hfr hg hf'
  obtain ⟨T₃, h₃⟩ := hfr hg hg'
  obtain ⟨η₁, hη₁, w₁, hw₁⟩ := exists_sign_det_appendMinor hF hF' (le_max_right _ _) hΛ hΛ'
    (isFraming_pad hf (r := g.m) rfl rfl) (isFraming_pad hg (r := f.m) (add_comm _ _) hi) hf'
  obtain ⟨η₂, hη₂, w₂, hw₂⟩ := exists_sign_det_appendMinor hF' hF (le_max_right _ _) hΛ' hΛ
    (isFraming_pad hf' (r := g'.m) rfl rfl) (isFraming_pad hg' (r := f'.m) (add_comm _ _) hi') hg
  obtain ⟨T₄, h₄⟩ := eventually_atTop.1 (((eventually_exists_isSplicing R hη₁ w₁).and
    (eventually_exists_isSplicing R hη₂ w₂)).and (eventually_gt_atTop |R|))
  refine ⟨max (max T₁ T₂) (max T₃ T₄), fun T hT => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hT
  obtain ⟨⟨hT₁, hT₂⟩, hT₃, hT₄⟩ := hT
  obtain ⟨⟨hs₁, hs₂⟩, hRT⟩ := h₄ T hT₄
  have hG := hglue T hRT
  have hDF := hG.realises.isLinearMap
  have hGΛ : ∀ q ∈ HeegaardFloer.strip, ‖glueField A A' T q‖ ≤ Λ := fun q hq => by
    unfold glueField
    split_ifs
    exacts [hΛ (q.1, q.2 + T) ⟨hq.1, mem_univ _⟩, hΛ' (q.1, q.2 - T) ⟨hq.1, mem_univ _⟩]
  have hm : IsMatched R (fun q => (A q, B q)) fun q => (A' q, B' q) :=
    fun s hs t t' ht ht' => Prod.ext (hmA s hs t t' ht ht') (hmB s hs t t' ht ht')
  obtain ⟨χ, φ, hsp⟩ := hs₁ (fun q => (A q, B q)) (fun q => (A' q, B' q)) hm
  obtain ⟨χ', φ', hsp'⟩ := hs₂ (fun q => (A q, B q)) (fun q => (A' q, B' q)) hm
  rw [glueField_prodMk] at hsp hsp'
  let e₁ : Unit ⊕ Unit ≃ Bool := Equiv.boolEquivPUnitSumPUnit.symm
  let e₂ : Unit ⊕ Unit ≃ Bool := Equiv.boolEquivPUnitSumPUnit.symm.trans Equiv.boolNot
  have hsp₁ : IsSplicing (fun q => (glueField A A' T q, glueField B B' T q))
      (Sum.elim (fun _ : Unit => fun q => (A q, B q)) fun _ : Unit => fun q => (A' q, B' q))
      (Sum.elim (fun _ => -T) fun _ => T) (fun i => χ (e₁ i)) (fun i => φ (e₁ i)) η₁ w₁ := by
    convert hsp.reindex e₁ using 1 <;> funext i <;> rcases i with _ | _ <;> rfl
  have hsp₂ : IsSplicing (fun q => (glueField A A' T q, glueField B B' T q))
      (Sum.elim (fun _ : Unit => fun q => (A' q, B' q)) fun _ : Unit => fun q => (A q, B q))
      (Sum.elim (fun _ => -(-T)) fun _ => -T) (fun i => χ' (e₂ i)) (fun i => φ' (e₂ i))
      η₂ w₂ := by
    rw [neg_neg]
    convert hsp'.reindex e₂ using 1 <;> funext i <;> rcases i with _ | _ <;> rfl
  have z : stripShift (-T) (0 : ℝ × ℝ → Fin d → ℂ) = 0 := rfl
  have z' : stripShift T (0 : ℝ × ℝ → Fin d → ℂ) = 0 := rfl
  have first : relSign (fieldOperator (glueField A A' T) (glueField B B' T))
      (sectionSubmodule d : Set (ℝ × ℝ → Fin d → ℂ)) (targetSubmodule d) (stripForms d)
      (gluedBorder f f' T) (gluedBorder g f' T) =
      (-1) ^ ((f.m + g.m) * (f'.m + f'.n)) *
        relSign (fieldOperator A B) (stripSections d) (stripTargets d) (stripForms d) f g := by
    refine (relSign_append_eq_minor (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
      (f := f.transport (stripShift (-T)) (stripShift T))
      (g := g.transport (stripShift (-T)) (stripShift T))
      (c := f'.transport (stripShift T) (stripShift (-T))) hDF zero_mem_stripForms (h₁ T hT₁)
      (h₂ T hT₂)
      (μ := f.m + g.m) (ν := f.n + g.m) (a := g.m) (b := f.m) rfl rfl (add_comm _ _) hi).trans ?_
    obtain ⟨p₁, q₁, k₁⟩ :=
      pad_transport f (stripShift (-T)) (stripShift T) z (f.m + g.m) (f.n + g.m)
    obtain ⟨p₂, q₂, k₂⟩ :=
      pad_transport g (stripShift (-T)) (stripShift T) z (f.m + g.m) (f.n + g.m)
    rw [p₁, q₁, k₁, p₂, q₂, k₂, hw₁ T _ _ hG hGΛ _ _ hsp₁,
      ← relSign_eq (U0 := sectionSubmodule d) (T0 := targetSubmodule d) (Q0 := stripForms d) hD hf
        hg (a := g.m) (b := f.m) rfl rfl (add_comm _ _) hi, add_comm g.m f.m]
    rfl
  have second : relSign (fieldOperator (glueField A A' T) (glueField B B' T))
      (sectionSubmodule d : Set (ℝ × ℝ → Fin d → ℂ)) (targetSubmodule d) (stripForms d)
      (gluedBorder g f' T) (gluedBorder g g' T) =
        relSign (fieldOperator A' B') (stripSections d) (stripTargets d) (stripForms d) f' g' := by
    refine (relSign_append_left_eq_minor (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
      (f := f'.transport (stripShift T) (stripShift (-T)))
      (g := g'.transport (stripShift T) (stripShift (-T)))
      (c := g.transport (stripShift (-T)) (stripShift T)) hDF zero_mem_stripForms (h₂ T hT₂)
      (h₃ T hT₃)
      (μ := f'.m + g'.m) (ν := f'.n + g'.m) (a := g'.m) (b := f'.m) rfl rfl (add_comm _ _)
      hi').trans ?_
    obtain ⟨p₁, q₁, k₁⟩ := pad_transport f' (stripShift T) (stripShift (-T)) z'
      (f'.m + g'.m) (f'.n + g'.m)
    obtain ⟨p₂, q₂, k₂⟩ := pad_transport g' (stripShift T) (stripShift (-T)) z'
      (f'.m + g'.m) (f'.n + g'.m)
    have key := hw₂ (-T) _ _ hG hGΛ _ _ hsp₂
    rw [neg_neg] at key
    rw [p₁, q₁, k₁, p₂, q₂, k₂, key,
      ← relSign_eq (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
        (Q0 := stripForms d) hD' hf' hg' (a := g'.m) (b := f'.m) rfl rfl (add_comm _ _) hi']
    rfl
  show relSign (fieldOperator (glueField A A' T) (glueField B B' T))
      (sectionSubmodule d : Set (ℝ × ℝ → Fin d → ℂ)) (targetSubmodule d) (stripForms d)
      (gluedBorder f f' T) (gluedBorder g g' T) = _
  rw [← relSign_trans hDF (h₁ T hT₁) (h₂ T hT₂) (h₃ T hT₃), first, second]

variable {a b c : Fin d → ℝ} {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **The relative sign of glued borders.** -/
theorem exists_relSign_gluedBorder (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (hS : IsPotential a b S) (hR : IsStatic a b R S) (hS' : IsPotential b c S')
    (hR' : IsStatic b c R S') (hf : IsModelFraming f S) (hg : IsModelFraming g S)
    (hf' : IsModelFraming f' S') (hg' : IsModelFraming g' S') :
    ∃ T₀ : ℝ, ∀ T ≥ T₀,
      modelRelSign (glueField S S' T) (gluedBorder f f' T) (gluedBorder g g' T) =
        (-1) ^ ((f.m + g.m) * (f'.m + f'.n)) * modelRelSign S f g * modelRelSign S' f' g' := by
  obtain ⟨T₀, h⟩ := exists_relSign_gluedBorder_field (R := R)
    (hS.isFredholmField two_lt_four four_ne_top ha hb)
    (hS'.isFredholmField two_lt_four four_ne_top hb hc) (fun _ _ _ _ _ _ => rfl)
    (hR.isMatched hR')
    (fun T hT => by
      rw [glueField_const]
      exact (hS.glue hR hS' hR' hT).isFredholmField two_lt_four four_ne_top ha hc)
    hf hg hf' hg'
  refine ⟨T₀, fun T hT => ?_⟩
  have := h T hT
  rwa [glueField_const] at this

end Main

end FloerAnalysis.Orientation
