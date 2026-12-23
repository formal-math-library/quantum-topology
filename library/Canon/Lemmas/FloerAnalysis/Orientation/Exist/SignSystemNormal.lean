/-
Sign systems in which insertions of zeros keep the orientation.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.CompactFraming
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Main
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SignSystem

/-!
# Normalised sign systems

In a sign system the sign of the insertions of one zero is the same for all ends, since a static
insertion can be glued on either side to a static potential that it does not see.  Multiplying
the system by that sign to the power of the difference of the whole turns of the two ends makes
every insertion keep the orientation.

## Main results

* `FloerAnalysis.Orientation.exists_isSignSystem_insertion`: a normalised sign system exists.
-/

open scoped Topology ContDiff
open Set Filter HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

section Borders

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : U → T}

/-- Exchanging the last two of three borders has the sign of exchanging their places. -/
theorem relSign_append_swap (hD : IsLinearMap ℝ fun u : U0 => D u) {A B C : Border U T}
    (h : ((A.append C).append B).IsFraming D U0 T0 Q0) :
    ((A.append B).append C).IsFraming D U0 T0 Q0 ∧
      relSign D (U0 : Set U) T0 Q0 ((A.append B).append C) ((A.append C).append B) =
        (-1) ^ (B.m * C.m + B.n * C.n) := by
  obtain ⟨m, n, ψ, Q, M⟩ := A
  obtain ⟨a, a', φ, P, N⟩ := B
  obtain ⟨c, c', χ, O, K⟩ := C
  have hμ : m + a + c = m + c + a := by omega
  have hν : n + a' + c' = n + c' + a' := by omega
  set f : Border U T :=
    Border.append (Border.append ⟨m, n, ψ, Q, M⟩ ⟨a, a', φ, P, N⟩) ⟨c, c', χ, O, K⟩
  set g : Border U T :=
    Border.append (Border.append ⟨m, n, ψ, Q, M⟩ ⟨c, c', χ, O, K⟩) ⟨a, a', φ, P, N⟩
  have h1 : ∀ j, f.ψ j = g.ψ (blockRotation m c a (Fin.cast hμ j)) := fun j => by
    show Fin.append (Fin.append ψ φ) χ j =
      Fin.append (Fin.append ψ χ) φ (blockRotation m c a (Fin.cast hμ j))
    change Fin (m + a + c) at j
    induction j using Fin.addCases with
    | left k =>
      induction k using Fin.addCases with
      | left i => simp [blockRotation_left]
      | right i => simp [blockRotation_middle]
    | right i => simp [blockRotation_right]
  have h2 : ∀ u i, f.Q u i = g.Q u (blockRotation n c' a' (Fin.cast hν i)) := fun u i => by
    show Fin.append (Fin.append (Q u) (P u)) (O u) i =
      Fin.append (Fin.append (Q u) (O u)) (P u) (blockRotation n c' a' (Fin.cast hν i))
    change Fin (n + a' + c') at i
    induction i using Fin.addCases with
    | left k =>
      induction k using Fin.addCases with
      | left i => simp [blockRotation_left]
      | right i => simp [blockRotation_middle]
    | right i => simp [blockRotation_right]
  have h3 : ∀ i j, f.M i j =
      g.M (blockRotation n c' a' (Fin.cast hν i)) (blockRotation m c a (Fin.cast hμ j)) := by
    intro i j
    change Fin (n + a' + c') at i
    change Fin (m + a + c) at j
    show Fin.addCases (motive := fun _ => ℝ) (fun i₁ : Fin (n + a') => Fin.addCases (motive := fun _ => ℝ)
        (fun j₁ : Fin (m + a) => Fin.addCases (motive := fun _ => ℝ)
          (fun i' => Fin.addCases (motive := fun _ => ℝ) (M i') (0 : Fin a → ℝ) j₁)
          (fun i' => Fin.addCases (motive := fun _ => ℝ) (0 : Fin m → ℝ) (N i') j₁) i₁)
        (0 : Fin c → ℝ) j)
        (fun i₂ => Fin.addCases (motive := fun _ => ℝ) (0 : Fin (m + a) → ℝ) (K i₂) j) i =
      Fin.addCases (motive := fun _ => ℝ) (fun i₁ : Fin (n + c') => Fin.addCases (motive := fun _ => ℝ)
        (fun j₁ : Fin (m + c) => Fin.addCases (motive := fun _ => ℝ)
          (fun i' => Fin.addCases (motive := fun _ => ℝ) (M i') (0 : Fin c → ℝ) j₁)
          (fun i' => Fin.addCases (motive := fun _ => ℝ) (0 : Fin m → ℝ) (K i') j₁) i₁)
        (0 : Fin a → ℝ) (blockRotation m c a (Fin.cast hμ j)))
        (fun i₂ => Fin.addCases (motive := fun _ => ℝ) (0 : Fin (m + c) → ℝ) (N i₂)
          (blockRotation m c a (Fin.cast hμ j))) (blockRotation n c' a' (Fin.cast hν i))
    induction i using Fin.addCases with
    | left k =>
      induction k using Fin.addCases with
      | left i =>
        induction j using Fin.addCases with
        | left l =>
          induction l using Fin.addCases with
          | left j => simp [blockRotation_left]
          | right j => simp [blockRotation_left, blockRotation_middle]
        | right j => simp [blockRotation_left, blockRotation_right]
      | right i =>
        induction j using Fin.addCases with
        | left l =>
          induction l using Fin.addCases with
          | left j => simp [blockRotation_left, blockRotation_middle]
          | right j => simp [blockRotation_middle]
        | right j => simp [blockRotation_middle, blockRotation_right]
    | right i =>
      induction j using Fin.addCases with
      | left l =>
        induction l using Fin.addCases with
        | left j => simp [blockRotation_left, blockRotation_right]
        | right j => simp [blockRotation_middle, blockRotation_right]
      | right j => simp [blockRotation_right]
  refine ⟨isFraming_reindex (f := f) (g := g) ((finCongr hμ).trans (blockRotation m c a))
    ((finCongr hν).trans (blockRotation n c' a')) h1 h2 h3 h,
    (relSign_reindex (f := f) (g := g) hD hμ hν _ _ h1 h2 h3 h).trans ?_⟩
  show (Equiv.Perm.sign (blockRotation n c' a') : ℤ) * Equiv.Perm.sign (blockRotation m c a) =
    (-1) ^ (a * c + a' * c')
  rw [sign_blockRotation, sign_blockRotation, ← pow_add, add_comm]

end Borders

variable {a b c : Fin d → ℝ}

/-- The border of the coordinates on cokernels. -/
abbrev cokernelBorder {n : ℕ} (p : Fin n → ℝ × ℝ) (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ) :
    StripBorder d :=
  Border.ofComplex id 0 n Fin.elim0 (fun ξ k => v k (ξ (p k))) 0

/-- Coordinates on cokernels moved in time. -/
theorem transport_cokernelBorder {n : ℕ} (p : Fin n → ℝ × ℝ)
    (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ) (c : ℝ) :
    (cokernelBorder p v).transport (stripShift c) (stripShift (-c)) =
      cokernelBorder (fun k => ((p k).1, (p k).2 + c)) v := by
  have e : ∀ j : Fin (0 * 2), False := fun j => absurd j.isLt (by simp)
  refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Prod.ext
    (funext fun j => (e j).elim) (Prod.ext (funext fun u => funext fun i => ?_) rfl)))))
  show (if (i.modNat : ℕ) = 0 then (v i.divNat (stripShift (-c) u (p i.divNat))).re
    else (v i.divNat (stripShift (-c) u (p i.divNat))).im) = _
  simp only [stripShift, sub_neg_eq_add]
  rfl

/-- The vectors of a border carried by a field, with given equations: the first part of the
border of a sum. -/
def fieldBorder (f : StripBorder d) (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (Q : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ) : StripBorder d :=
  ⟨f.m, f.n, fun j q => M q (f.ψ j q), Q, f.M⟩

/-- A glued border carried by a field that is, on each piece, a field moved along with it. -/
theorem exists_fieldBorder_gluedBorder (f g : StripBorder d) (T : ℝ)
    {M Mf Mg : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hf : ∀ j q, M q (stripShift (-T) (f.ψ j) q) = stripShift (-T) (fun x => Mf x (f.ψ j x)) q)
    (hg : ∀ j q, M q (stripShift T (g.ψ j) q) = stripShift T (fun x => Mg x (g.ψ j x)) q)
    {Qf : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ} {Qg : (ℝ × ℝ → Fin d → ℂ) → Fin g.n → ℝ}
    (hQf : ∀ ξ ∈ stripSections d,
      Qf (stripShift T fun q => M q (ξ q)) = f.Q (stripShift T ξ))
    (hQg : ∀ ξ ∈ stripSections d,
      Qg (stripShift (-T) fun q => M q (ξ q)) = g.Q (stripShift (-T) ξ)) :
    ∃ Q' : (ℝ × ℝ → Fin d → ℂ) → Fin (gluedBorder f g T).n → ℝ,
      (∀ ξ ∈ stripSections d, Q' (fun q => M q (ξ q)) = (gluedBorder f g T).Q ξ) ∧
        fieldBorder (gluedBorder f g T) M Q' =
          gluedBorder (fieldBorder f Mf Qf) (fieldBorder g Mg Qg) T := by
  obtain ⟨m, k, φ, P, N⟩ := f
  obtain ⟨m', k', ψ, O, N'⟩ := g
  refine ⟨fun u => Fin.append (Qf (stripShift T u)) (Qg (stripShift (-T) u)),
    fun ξ hξ => congrArg₂ Fin.append (hQf ξ hξ) (hQg ξ hξ), ?_⟩
  have e : (fun (j : Fin (m + m')) q => M q (Fin.append (fun j => stripShift (-T) (φ j))
      (fun j => stripShift T (ψ j)) j q)) = Fin.append (fun j => stripShift (-T) fun x => Mf x (φ j x))
      (fun j => stripShift T fun x => Mg x (ψ j x)) := by
    funext j q
    induction j using Fin.addCases with
    | left j => simp only [Fin.append_left]; exact hf j q
    | right j => simp only [Fin.append_right]; exact hg j q
  exact congrArg
    (fun χ : Fin (m + m') → ℝ × ℝ → Fin d → ℂ => (⟨m + m', k + k', χ,
      fun u => Fin.append (Qf (stripShift T u)) (Qg (stripShift (-T) u)),
      (gluedBorder (⟨m, k, φ, P, N⟩ : StripBorder d) ⟨m', k', ψ, O, N'⟩ T).M⟩ : StripBorder d)) e

/-- The levels of a sum of borders. -/
theorem append_level (f g : StripBorder d) :
    (f.append g).m = f.m + g.m ∧ (f.append g).n = f.n + g.n := by
  obtain ⟨_, _, _, _, _⟩ := f
  obtain ⟨_, _, _, _, _⟩ := g
  exact ⟨rfl, rfl⟩

/-- The levels of a transported border. -/
theorem transport_level (e e' : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ) (f : StripBorder d) :
    (f.transport e e').m = f.m ∧ (f.transport e e').n = f.n := by
  obtain ⟨_, _, _, _, _⟩ := f
  exact ⟨rfl, rfl⟩

/-- A field moved in time has the moved derivative. -/
theorem fderivWithin_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × ℝ → F) (c : ℝ) (q : ℝ × ℝ) :
    fderivWithin ℝ (fun p : ℝ × ℝ => f (p.1, p.2 - c)) strip q =
      fderivWithin ℝ f strip (q.1, q.2 - c) := by
  have he : (fun p : ℝ × ℝ => f (p.1, p.2 - c)) = fun p => f (((0 : ℝ), -c) + p) := by
    funext p
    simp [sub_eq_add_neg, Prod.add_def, add_comm]
  rw [he, fderivWithin_comp_add_left, vadd_strip]
  congr 1
  simp [sub_eq_add_neg, Prod.add_def, add_comm]

/-- An insertion moved in time, between potentials that it intertwines. -/
theorem IsInsertion.move {n : ℕ} {S S' M P P' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {p : Fin n → ℝ × ℝ} {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ} (h : IsInsertion a b S S' M p v)
    {a' b' : Fin d → ℝ} (hP : IsPotential a' b' P)
    (hP' : IsPotential a' (shiftEnd n b') P') (c : ℝ)
    (hI : ∀ q ∈ strip, dbarField M (q.1, q.2 - c) + P' q * M (q.1, q.2 - c) =
      M (q.1, q.2 - c) * P q) :
    IsInsertion a' b' P P' (fun q => M (q.1, q.2 - c))
      (fun k => ((p k).1, (p k).2 + c)) v := by
  have hs : ∀ {q : ℝ × ℝ}, q ∈ strip → (q.1, q.2 - c) ∈ strip := fun hq => ⟨hq.1, mem_univ _⟩
  have hM : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => M (q.1, q.2 - c)) strip :=
    h.contDiffOn.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
      fun q hq => hs hq
  have hI' : Intertwines P P' fun q => M (q.1, q.2 - c) :=
    ⟨hM, fun q hq => h.intertwines.commute _ (hs hq), fun q hq => by
      simpa only [dbarField, fderivWithin_translate] using hI q hq⟩
  exact
    { potential := hP
      potential' := hP'
      contDiffOn := hM
      map_smul_I := fun q hq => h.map_smul_I _ (hs hq)
      edges := fun t => h.edges _
      left := convergesAtEnd_translate h.left c
      right := convergesAtEnd_translate h.right c
      injective := fun i j e => by
        simp only [Prod.mk.injEq, add_left_inj] at e
        exact h.injective (Prod.ext e.1 e.2)
      interior := fun k => ⟨(h.interior k).1, mem_univ _⟩
      bijective := fun q hq hn => h.bijective _ (hs hq) fun ⟨k, hk⟩ => hn ⟨k, by simp [hk]⟩
      surjective := h.surjective
      eq_zero_iff := fun k w => by simpa using h.eq_zero_iff k w
      simpleZero := fun k => by simpa [fderivWithin_translate] using h.simpleZero k
      apply_smul_I := h.apply_smul_I
      operator_comp := fun ξ hξ => hI'.operator_comp (hξ.1.2.1.differentiableOn (by simp)) }

/-- The derivative of an intertwining field, from its equation. -/
theorem Intertwines.dbarField_eq_sub {S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : Intertwines S S' M) {q : ℝ × ℝ} (hq : q ∈ strip) :
    dbarField M q = M q * S q - S' q * M q :=
  eq_sub_of_add_eq (h.eq q hq)

/-- The sign `η` serves all insertions of one zero with the ends `a` and `b`. -/
def IsUnitInsertionSign (a b : Fin d → ℝ)
    (sgn sgn' : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ) (η : ℤ) : Prop :=
  ∀ (S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : Fin 1 → ℝ × ℝ)
    (v : Fin 1 → (Fin d → ℂ) →L[ℝ] ℂ), IsInsertion a b S S' M p v →
    ∀ (f : StripBorder d) (Q : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ),
      (∀ ξ ∈ stripSections d, Q (fun q => M q (ξ q)) = f.Q ξ) → IsModelFraming f S →
      IsModelFraming (StripRep.sphereSumBorder f M Q p v) S' →
        sgn' S' (StripRep.sphereSumBorder f M Q p v) = η * sgn S f

section Constant

variable [NeZero d]
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) →
    StripBorder d → ℤ} (hsgn : IsSignSystem sgn) (ha : IsGeneric a) (hb : IsGeneric b)
  (hc : IsGeneric c)

include hsgn ha hb hc

/-- The sign of insertions does not depend on the first end. -/
theorem eq_of_left {η η' : ℤ}
    (hη : IsUnitInsertionSign a b (sgn a b) (sgn a (shiftEnd 1 b)) η)
    (hη' : IsUnitInsertionSign c b (sgn c b) (sgn c (shiftEnd 1 b)) η') : η' = η := by
  obtain ⟨R₀, S, S', M, p, v, f, Q, h, hSR, hS'R, hML, -, hQ, hf, hfs⟩ :=
    exists_static_insertion ha hb
  obtain ⟨Sg, hSg, hSgR⟩ := exists_static_potential c a
  obtain ⟨g, Rg, hg', hgψ, hgW⟩ :=
    exists_framing_windowed ((stripModel d).realises c a Sg hc ha hSg)
      ((stripModel d).isFredholm c a Sg hc ha hSg)
  choose x ℓ _ hxR hgQ' using hgW
  have hgQ : ∀ u i, g.Q u i = ℓ i (u (x i)) := fun u i => congrFun (hgQ' i) u
  have hxC : ∀ i, |(x i).2| ≤ Rg := fun i => (hxR i).le
  have hg : IsModelFraming g Sg := hg'
  set R := max (|R₀|) 1
  have hR₀ : R₀ ≤ R := (le_abs_self R₀).trans (le_max_left _ _)
  have hR1 : 1 ≤ R := le_max_right _ _
  have hRabs : |R| = R := abs_of_pos (zero_lt_one.trans_le (le_max_right _ _))
  have hbs : IsGeneric (shiftEnd ((1 : ℕ) : ℤ) b) := hb.shiftEnd _
  have hS'1 : IsPotential a (shiftEnd 1 b) S' := by simpa using h.potential'
  obtain ⟨T₁, hT₁⟩ := hsgn.glue c a b hc ha hb R Sg S g f hSg (hSgR.mono (le_max_right _ _))
    h.potential (hSR.mono hR₀) hg hf
  obtain ⟨T₂, hT₂⟩ := hsgn.glue c a (shiftEnd 1 b) hc ha (hb.shiftEnd 1) R Sg S' g _ hSg
    (hSgR.mono (le_max_right _ _)) hS'1 (hS'R.mono hR₀) hg hfs
  set T := max (max T₁ T₂) (R + |Rg| + |Rg| + 1)
  have hTb : R + |Rg| + |Rg| + 1 ≤ T := le_max_right _ _
  have hTR : |R| < T := by rw [hRabs]; linarith [abs_nonneg Rg, abs_nonneg Rg]
  obtain ⟨hG, eG⟩ := hT₁ T ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨hG', eG'⟩ := hT₂ T ((le_max_right _ _).trans (le_max_left _ _))
  -- the moved insertion
  have hP : IsPotential c b (glueField Sg S T) :=
    hSg.glue (hSgR.mono (le_max_right _ _)) h.potential (hSR.mono hR₀) hTR
  have hP' : IsPotential c (shiftEnd 1 b) (glueField Sg S' T) :=
    hSg.glue (hSgR.mono (le_max_right _ _)) hS'1 (hS'R.mono hR₀) hTR
  have hearly : ∀ s t : ℝ, t ≤ 0 → M (s, t - T) = 1 := fun s t ht =>
    hML s _ (by linarith [hR₀, abs_nonneg Rg, abs_nonneg Rg])
  have hI : ∀ q ∈ strip, dbarField M (q.1, q.2 - T) + glueField Sg S' T q * M (q.1, q.2 - T) =
      M (q.1, q.2 - T) * glueField Sg S T q := by
    intro q hq
    have hq' : (q.1, q.2 - T) ∈ strip := ⟨hq.1, mem_univ _⟩
    simp only [glueField]
    split_ifs with ht
    · have hle : q.2 - T ≤ -R₀ := by linarith [abs_nonneg Rg, abs_nonneg Rg]
      rw [h.intertwines.dbarField_eq_sub hq', hearly _ _ ht, (hSR _ _).1 hle, (hS'R _ _).1 hle]
      noncomm_ring
    · exact h.intertwines.eq _ hq'
  have hH := h.move hP (by simpa using hP') T hI
  -- the two borders
  set M' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q => M (q.1, q.2 - T)
  set p' : Fin 1 → ℝ × ℝ := fun i => ((p i).1, (p i).2 + T)
  have hψ : ∀ j q, M' q (stripShift (-T) (g.ψ j) q) =
      stripShift (-T) (fun x => (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (g.ψ j x)) q := by
    intro j q
    show M' q (stripShift (-T) (g.ψ j) q) = stripShift (-T) (g.ψ j) q
    by_cases hlt : |q.2 + T| < Rg
    · have : q.2 ≤ 0 := by linarith [(abs_lt.1 hlt).2, le_abs_self Rg, abs_nonneg Rg]
      show M (q.1, q.2 - T) _ = _
      rw [hearly _ _ this]
      rfl
    · rw [show stripShift (-T) (g.ψ j) q = 0 by
        simpa [stripShift, sub_neg_eq_add] using hgψ j (q.1, q.2 + T) (not_lt.1 hlt), map_zero]
  obtain ⟨Q', hlift, esum⟩ := exists_fieldBorder_gluedBorder g f T (M := M') (Mf := fun _ => 1)
    (Mg := M) (Qf := g.Q) (Qg := Q) hψ (fun j q => by simp [M', stripShift])
    (fun ξ hξ => funext fun i => by
      rw [hgQ, hgQ]
      refine congrArg (ℓ i) ?_
      show M ((x i).1, (x i).2 - T - T) (ξ ((x i).1, (x i).2 - T)) = _
      rw [hearly _ _ (by linarith [hxC i, le_abs_self (x i).2, le_abs_self Rg, abs_nonneg Rg])]
      rfl)
    (fun ξ hξ => by
      rw [← hQ _ (stripShift_mem_stripSections (-T) hξ)]
      exact congrArg Q (funext fun q => by simp [M', stripShift]))
  have eg : fieldBorder g (fun _ => 1) g.Q = g := by
    obtain ⟨_, _, _, _, _⟩ := g
    rfl
  rw [eg] at esum
  set A : StripBorder d := g.transport (stripShift (-T)) (stripShift T)
  set B : StripBorder d := (fieldBorder f M Q).transport (stripShift T) (stripShift (-T))
  have eglue : gluedBorder g (StripRep.sphereSumBorder f M Q p v) T =
      A.append (B.append (cokernelBorder p' v)) := by
    show A.append (((fieldBorder f M Q).append (cokernelBorder p v)).transport (stripShift T)
      (stripShift (-T))) = _
    rw [transport_append, transport_cokernelBorder]
  have esum' : StripRep.sphereSumBorder (gluedBorder g f T) M' Q' p' v =
      (A.append B).append (cokernelBorder p' v) :=
    congrArg (fun z : StripBorder d => z.append (cokernelBorder p' v)) esum
  -- the signs
  have hD := ((stripModel d).realises c (shiftEnd 1 b) _ hc (hb.shiftEnd 1) hP').isLinearMap
  rw [eglue] at hG' eG'
  obtain ⟨hfr, hrel⟩ := relSign_append_assoc (Q0 := stripForms d) (T0 := targetSubmodule d) hD hG'
  have h1 := hη' _ _ _ _ _ hH _ Q' hlift hG (by rw [esum']; exact hfr)
  have h2 := (hsgn.isModelSign c _ hc (hb.shiftEnd 1)).mul_relSign _ _ _ hP' hfr hG'
  have h3 := hη _ _ _ _ _ h _ Q hQ hf hfs
  rw [esum'] at h1
  rw [h1, show modelRelSign (glueField Sg S' T) _ _ = 1 from hrel, mul_one, eG', h3, eG] at h2
  have hl := append_level (fieldBorder f M Q) (cokernelBorder p v)
  rw [show (StripRep.sphereSumBorder f M Q p v).m = f.m + 0 * 2 from hl.1,
    show (StripRep.sphereSumBorder f M Q p v).n = f.n + 1 * 2 from hl.2,
    show g.m * (f.m + 0 * 2 + (f.n + 1 * 2)) = g.m * (f.m + f.n) + 2 * g.m by ring, pow_add,
    pow_mul (-1 : ℤ) 2 g.m, neg_one_sq, one_pow, mul_one] at h2
  rcases (hsgn.isModelSign c a hc ha).eq_one_or _ _ hSg hg with e | e <;>
    rcases (hsgn.isModelSign a b ha hb).eq_one_or _ _ h.potential hf with e' | e' <;>
    rcases neg_one_pow_eq_or ℤ (g.m * (f.m + f.n)) with e'' | e'' <;>
    rw [e, e', e''] at h2 <;> linarith

/-- The sign of insertions does not depend on the second end. -/
theorem eq_of_right {η η' : ℤ}
    (hη : IsUnitInsertionSign a b (sgn a b) (sgn a (shiftEnd 1 b)) η)
    (hη' : IsUnitInsertionSign a c (sgn a c) (sgn a (shiftEnd 1 c)) η') : η' = η := by
  obtain ⟨R₀, S, S', M, p, v, f, Q, h, hSR, hS'R, -, hMR, hQ, hf, hfs⟩ :=
    exists_static_insertion ha hb
  obtain ⟨Sg, hSg, hSgR⟩ := exists_static_potential b c
  obtain ⟨g, Rg, hg', hgψ, hgW⟩ :=
    exists_framing_windowed ((stripModel d).realises b c Sg hb hc hSg)
      ((stripModel d).isFredholm b c Sg hb hc hSg)
  choose x ℓ _ hxR hgQ' using hgW
  have hgQ : ∀ u i, g.Q u i = ℓ i (u (x i)) := fun u i => congrFun (hgQ' i) u
  have hxC : ∀ i, |(x i).2| ≤ Rg := fun i => (hxR i).le
  have hg : IsModelFraming g Sg := hg'
  set R := max (|R₀|) 1
  have hR₀ : R₀ ≤ R := (le_abs_self R₀).trans (le_max_left _ _)
  have hR1 : 1 ≤ R := le_max_right _ _
  have hRabs : |R| = R := abs_of_pos (zero_lt_one.trans_le (le_max_right _ _))
  have hb1 : IsGeneric (shiftEnd 1 b) := hb.shiftEnd 1
  have hc1 : IsGeneric (shiftEnd 1 c) := hc.shiftEnd 1
  have hS'1 : IsPotential a (shiftEnd 1 b) S' := by simpa using h.potential'
  obtain ⟨T₁, hT₁⟩ := hsgn.glue a b c ha hb hc R S Sg f g h.potential (hSR.mono hR₀) hSg
    (hSgR.mono (le_max_right _ _)) hf hg
  obtain ⟨T₂, hT₂⟩ := hsgn.glue a (shiftEnd 1 b) (shiftEnd 1 c) ha hb1 hc1 R S'
    (turnPotential 1 Sg) _ (g.transport (turnSection 1) (turnSection (-1))) hS'1 (hS'R.mono hR₀)
    (hSg.turn 1) ((hSgR.mono (le_max_right _ _)).turn 1) hfs (hg.turn hb hc hSg 1)
  set T := max (max T₁ T₂) (R + |Rg| + |Rg| + 1)
  have hTb : R + |Rg| + |Rg| + 1 ≤ T := le_max_right _ _
  have hTR : |R| < T := by rw [hRabs]; linarith [abs_nonneg Rg, abs_nonneg Rg]
  obtain ⟨hG, eG⟩ := hT₁ T ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨hG', eG'⟩ := hT₂ T ((le_max_right _ _).trans (le_max_left _ _))
  -- the moved insertion
  have hP : IsPotential a c (glueField S Sg T) :=
    h.potential.glue (hSR.mono hR₀) hSg (hSgR.mono (le_max_right _ _)) hTR
  have hP' : IsPotential a (shiftEnd 1 c) (glueField S' (turnPotential 1 Sg) T) :=
    hS'1.glue (hS'R.mono hR₀) (hSg.turn 1) ((hSgR.mono (le_max_right _ _)).turn 1) hTR
  set ρ : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    TR.endRotation (shiftEnd (-1) (0 : Fin d → ℝ))
  have hlate : ∀ s t : ℝ, 0 ≤ t → M (s, t - -T) = ρ s := fun s t ht =>
    hMR s _ (by linarith [abs_nonneg Rg, abs_nonneg Rg])
  have hI : ∀ q ∈ strip, dbarField M (q.1, q.2 - -T) +
      glueField S' (turnPotential 1 Sg) T q * M (q.1, q.2 - -T) =
      M (q.1, q.2 - -T) * glueField S Sg T q := by
    intro q hq
    have hq' : (q.1, q.2 - -T) ∈ strip := ⟨hq.1, mem_univ _⟩
    simp only [glueField]
    split_ifs with ht
    · simpa [sub_neg_eq_add] using h.intertwines.eq _ hq'
    · have hge : R₀ ≤ q.2 - -T := by linarith [abs_nonneg Rg, abs_nonneg Rg]
      rw [h.intertwines.dbarField_eq_sub hq', hlate _ _ (le_of_lt (not_le.1 ht)),
        (hSR _ _).2 hge, (hS'R _ _).2 hge]
      refine ContinuousLinearMap.ext fun w => ?_
      simp only [turnPotential, add_apply, sub_apply, ρ]
      change TR.endRotation _ q.1 (diagI b w) - diagI _ (TR.endRotation _ q.1 w) +
        (TR.endRotation _ q.1 (Sg _ (TR.endRotation _ q.1 (TR.endRotation _ q.1 w))) +
          diagI _ (TR.endRotation _ q.1 w)) = TR.endRotation _ q.1 (Sg _ w)
      have hinv := turn_inv (d := d) (-1) q.1 w
      rw [neg_neg] at hinv
      rw [hinv, diagI_endRotation,
        show diagI (shiftEnd 1 b) = diagI b + diagI (shiftEnd 1 (0 : Fin d → ℝ)) from by
          rw [← sub_eq_iff_eq_add', diagI_sub, shiftEnd_eq_add, add_sub_cancel_left]]
      simp only [add_apply]
      abel
  have hH := h.move hP (by simpa using hP') (-T) hI
  -- the borders
  set M' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q => M (q.1, q.2 - -T)
  set p' : Fin 1 → ℝ × ℝ := fun i => ((p i).1, (p i).2 + -T)
  have hψ : ∀ j q, M' q (stripShift T (g.ψ j) q) =
      stripShift T (fun x => ρ x.1 (g.ψ j x)) q := by
    intro j q
    show M (q.1, q.2 - -T) (g.ψ j (q.1, q.2 - T)) = ρ q.1 (g.ψ j (q.1, q.2 - T))
    by_cases hlt : |q.2 - T| < Rg
    · rw [hlate]
      linarith [(abs_lt.1 hlt).1, le_abs_self Rg, abs_nonneg Rg]
    · rw [hgψ j (q.1, q.2 - T) (not_lt.1 hlt), map_zero, map_zero]
  obtain ⟨Q', hlift, esum⟩ := exists_fieldBorder_gluedBorder f g T (M := M') (Mf := M)
    (Mg := fun x => ρ x.1) (Qf := Q) (Qg := fun u => g.Q (turnSection (-1) u))
    (fun j q => by simp [M', stripShift]) hψ
    (fun ξ hξ => by
      rw [← hQ _ (stripShift_mem_stripSections T hξ)]
      exact congrArg Q (funext fun q => by simp [M', stripShift]))
    (fun ξ hξ => funext fun i => by
      rw [hgQ, hgQ]
      refine congrArg (ℓ i) ?_
      show TR.endRotation (shiftEnd (- -1) (0 : Fin d → ℝ)) (x i).1
        (M ((x i).1, (x i).2 - -T - -T) (ξ ((x i).1, (x i).2 - -T))) = _
      rw [hlate _ _ (by linarith [hxC i, neg_abs_le (x i).2, le_abs_self Rg, abs_nonneg Rg])]
      exact (turn_inv (-1) _ _).trans rfl)
  have eg : fieldBorder g (fun x => ρ x.1) (fun u => g.Q (turnSection (-1) u)) =
      g.transport (turnSection 1) (turnSection (-1)) := by
    obtain ⟨_, _, _, _, _⟩ := g
    rfl
  rw [eg] at esum
  set A : StripBorder d := (fieldBorder f M Q).transport (stripShift (-T)) (stripShift T)
  set B : StripBorder d :=
    (g.transport (turnSection 1) (turnSection (-1))).transport (stripShift T) (stripShift (-T))
  have eglue : gluedBorder (StripRep.sphereSumBorder f M Q p v)
      (g.transport (turnSection 1) (turnSection (-1))) T =
      (A.append (cokernelBorder p' v)).append B := by
    show (((fieldBorder f M Q).append (cokernelBorder p v)).transport (stripShift (-T))
      (stripShift T)).append B = _
    have hc' := transport_cokernelBorder p v (-T)
    rw [neg_neg] at hc'
    rw [transport_append, hc']
  have esum' : StripRep.sphereSumBorder (gluedBorder f g T) M' Q' p' v =
      (A.append B).append (cokernelBorder p' v) :=
    congrArg (fun z : StripBorder d => z.append (cokernelBorder p' v)) esum
  -- the signs
  have hD := ((stripModel d).realises a (shiftEnd 1 c) _ ha hc1 hP').isLinearMap
  rw [eglue] at hG' eG'
  obtain ⟨hfr, hrel⟩ := relSign_append_swap (Q0 := stripForms d) (T0 := targetSubmodule d) hD hG'
  have h1 := hη' _ _ _ _ _ hH _ Q' hlift hG (by rw [esum']; exact hfr)
  have h2 := (hsgn.isModelSign a _ ha hc1).mul_relSign _ _ _ hP' hfr hG'
  have h3 := hη _ _ _ _ _ h _ Q hQ hf hfs
  rw [esum'] at h1
  rw [h1, show modelRelSign (glueField S' (turnPotential 1 Sg) T) _ _ = _ from hrel, eG', h3,
    hsgn.turn b c hb hc Sg _ 1 hSg hg, eG] at h2
  have hl := append_level (fieldBorder f M Q) (cokernelBorder p v)
  have hB : B.m = g.m ∧ B.n = g.n := by
    simp only [B, (transport_level _ _ _).1, (transport_level _ _ _).2, and_self]
  rw [show (StripRep.sphereSumBorder f M Q p v).m = f.m + 0 * 2 from hl.1,
    (transport_level _ _ g).1, (transport_level _ _ g).2, hB.1, hB.2,
    show (cokernelBorder p' v).m = 0 from rfl, show (cokernelBorder p' v).n = 1 * 2 from rfl,
    zero_mul, add_zero, mul_zero, zero_add, show g.n * (1 * 2) = 2 * g.n by ring,
    pow_mul (-1 : ℤ) 2 g.n, neg_one_sq, one_pow, mul_one] at h2
  rcases (hsgn.isModelSign b c hb hc).eq_one_or _ _ hSg hg with e | e <;>
    rcases (hsgn.isModelSign a b ha hb).eq_one_or _ _ h.potential hf with e' | e' <;>
    rcases neg_one_pow_eq_or ℤ (f.m * (g.m + g.n)) with e'' | e'' <;>
    rw [e, e', e''] at h2 <;> linarith

end Constant

/-- A sign system times a character of the ends that gluing does not see is a sign system. -/
theorem IsSignSystem.twist
    {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) →
      StripBorder d → ℤ} (h : IsSignSystem sgn) {τ : (Fin d → ℝ) → ℤ}
    (hτ : ∀ a, τ a = 1 ∨ τ a = -1)
    (hk : ∀ a b (k : ℤ), τ (shiftEnd k a) * τ (shiftEnd k b) = τ a * τ b) :
    IsSignSystem fun a b S f => τ a * τ b * sgn a b S f where
  isModelSign a b ha hb := (h.isModelSign a b ha hb).const_mul
    (by rcases hτ a with e | e <;> rcases hτ b with e' | e' <;> simp [e, e'])
  translate a b ha hb S f t hS hf := by rw [h.translate a b ha hb S f t hS hf]
  turn a b ha hb S f k hS hf := by rw [h.turn a b ha hb S f k hS hf, hk]
  glue a b c ha hb hc R S S' f f' hS hR hS' hR' hf hf' := by
    obtain ⟨T₀, hT⟩ := h.glue a b c ha hb hc R S S' f f' hS hR hS' hR' hf hf'
    refine ⟨T₀, fun T hT' => ⟨(hT T hT').1, ?_⟩⟩
    rw [(hT T hT').2]
    linear_combination (-(τ a * τ c * (-1 : ℤ) ^ (f.m * (f'.m + f'.n)) * sgn a b S f *
      sgn b c S' f')) * mul_self_of_eq_one_or (hτ b)

/-- **A normalised sign system.**  Insertions of zeros keep its orientations. -/
theorem exists_isSignSystem_insertion (d : ℕ) :
    ∃ sgn, IsSignSystem (d := d) sgn ∧ ∀ a b, IsGeneric a → IsGeneric b →
      ∀ (n : ℕ) (S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : Fin n → ℝ × ℝ)
        (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ), IsInsertion a b S S' M p v →
        IsInsertionSign (sgn a b) (sgn a (shiftEnd n b)) S S' M p v 1 := by
  obtain ⟨sgn, hsgn⟩ := exists_isSignSystem d
  rcases d.eq_zero_or_pos with rfl | hd
  · refine ⟨sgn, hsgn, fun a b ha hb n S S' M p v h => ?_⟩
    obtain rfl : n = 0 := h.eq_zero_or.resolve_right fun hd => hd rfl
    rw [show shiftEnd ((0 : ℕ) : ℤ) b = b by simp [shiftEnd_zero]]
    exact h.isInsertionSign_one ha hb (hsgn.isModelSign a b ha hb)
  have := NeZero.mk hd.ne'
  choose! e he hspec using fun (a : Fin d → ℝ) (ha : IsGeneric a) (b : Fin d → ℝ)
    (hb : IsGeneric b) => exists_sign_insertion ha hb (hsgn.isModelSign a b ha hb)
      (hsgn.isModelSign a _ ha (hb.shiftEnd 1))
  set o : Fin d → ℝ := fun _ => Real.pi / 2
  have ho : IsGeneric o := isGeneric_halfPi
  set η := e o o
  have hη : η = 1 ∨ η = -1 := he o ho o ho
  have hconst : ∀ a b, IsGeneric a → IsGeneric b → e a b = η := fun a b ha hb =>
    (eq_of_left hsgn ho hb ha (hspec o ho b hb) (hspec a ha b hb)).trans
      (eq_of_right hsgn ho ho hb (hspec o ho o ho) (hspec o ho b hb))
  set N : (Fin d → ℝ) → ℤ := fun a => ⌊a ⟨0, hd⟩ / (2 * Real.pi)⌋
  have hN : ∀ a k, N (shiftEnd k a) = N a + k := fun a k => by
    simp only [N, shiftEnd, if_true]
    rw [add_div, show 2 * Real.pi * (k : ℝ) / (2 * Real.pi) = k by field_simp,
      Int.floor_add_intCast]
  set τ : (Fin d → ℝ) → ℤ := fun a => if Even (N a) then 1 else η with hτdef
  have hτ : ∀ a, τ a = 1 ∨ τ a = -1 := fun a => by
    simp only [τ]
    split_ifs
    exacts [Or.inl rfl, hη]
  have hsq := mul_self_of_eq_one_or hη
  have hk : ∀ a b (k : ℤ), τ (shiftEnd k a) * τ (shiftEnd k b) = τ a * τ b := fun a b k => by
    by_cases h₁ : Even (N a) <;> by_cases h₂ : Even (N b) <;> by_cases h₃ : Even k <;>
      simp [τ, hN, Int.even_add, h₁, h₂, h₃, hsq]
  have h1 : ∀ a, τ (shiftEnd 1 a) = η * τ a := fun a => by
    by_cases h₁ : Even (N a) <;> simp [τ, hN, h₁, hsq]
  refine ⟨fun a b S f => τ a * τ b * sgn a b S f, hsgn.twist hτ hk,
    fun a b ha hb n S S' M p v h f Q hf hQ => ?_⟩
  have hS := hsgn.twist hτ hk
  have key := sign_insertion_eq_pow ha hb
    (sgn := fun k S f => τ a * τ (shiftEnd k b) * sgn a (shiftEnd k b) S f) (η := 1)
    (fun k => hS.isModelSign a _ ha (hb.shiftEnd k))
    (fun k T T' M p v hI g R hR hg hg' => ?_) h hQ.eq hf (h.isFraming_of_isLift ha hb hf hQ)
  · simpa [shiftEnd_zero] using key
  · have hbk := hb.shiftEnd k
    have hs := hspec a ha _ hbk T T' M p v hI g R hR hg hg'
    rw [hconst a _ ha hbk, shiftEnd_add, add_comm 1 k] at hs
    rw [hs, show shiftEnd (k + 1) b = shiftEnd 1 (shiftEnd k b) by rw [shiftEnd_add, add_comm],
      h1]
    linear_combination τ a * τ (shiftEnd k b) * sgn a (shiftEnd k b) T g * hsq

end FloerAnalysis.Orientation
