import Canon.FoamCategories.Webster.Proofs.RedKLR.Crossing
import Canon.Lemmas.FloerLinks.Webster.RedKLR.ClassRelations

/-!
# The relations of the bare crossings by positions

The two actions on `B̃_w`, read for the algebras whose generators are numbered by positions, and
the relations of the bare crossings for them: dots and crossings away from a bare crossing pass it
and a black strand slides over it.

## Main definitions

* `FloerLinks.Webster.RedKLR.posTop`, `FloerLinks.Webster.RedKLR.posBot`: the two actions.
* `FloerLinks.Webster.RedKLR.posClass`: the bare crossing in a triple.

## Main results

* `FloerLinks.Webster.RedKLR.posTop_tau_posClass`: crossings away from a bare crossing pass it.
* `FloerLinks.Webster.RedKLR.posClass_slide`: the three slides over a bare crossing.
-/

noncomputable section

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.Stendhal (Triple redCount)
open KLR KLR.StendhalTriple
open KLR.StendhalAlgebra (idem tauAt xAt tauPos xPos)
open KLRAlgebra (lo hi)
open FoamCat.Webster (crossingPerm)
open scoped Classical

variable {I : Type u} {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsParameterPolynomials C Q) {l : ℕ}
  (lam : Fin l → I → ℕ) (i : Fin (l - 1)) {ν : Multiset I} {μ : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν)

/-- The action at the top, for the generators numbered by positions. -/
def posTop : Canon.StendhalAlgebra hQ.toOther lam μ →ₐ[k]
    Module.End k (LocalWQuotient Q lam (crossingPerm i) ν) :=
  (LocalWQuotient.topAction Q lam (crossingPerm i) ν).comp (StendhalAlgebra.ofOther hQ lam hν)

/-- The action at the bottom, for the generators numbered by positions. -/
def posBot : Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ →ₐ[k]
    (Module.End k (LocalWQuotient Q lam (crossingPerm i) ν))ᵐᵒᵖ :=
  (LocalWQuotient.bottomAction Q lam (crossingPerm i) ν).comp
    (StendhalAlgebra.ofOther hQ (lam ∘ ⇑(crossingPerm i)⁻¹) hν)

variable (Q) in
/-- The bare crossing in a triple. -/
def posClass (z : Triple μ l) : LocalWQuotient Q lam (crossingPerm i) ν :=
  crossingClass Q i ((tripleEquiv (lam := lam) hν).symm z)

variable {lam i} (a : ℕ) (z : Triple μ l)

/-- The two actions commute. -/
theorem posTop_posBot (b : Canon.StendhalAlgebra hQ.toOther lam μ)
    (b' : Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ)
    (y : LocalWQuotient Q lam (crossingPerm i) ν) :
    posTop hQ lam i hν b ((posBot hQ lam i hν b').unop y) =
      (posBot hQ lam i hν b').unop (posTop hQ lam i hν b y) :=
  (classData Q lam i ν).comm _ _ _

/-- Reading a triple for other labels commutes with exchanging two letters. -/
theorem relabel_swapPos (lam' : Fin l → I → ℕ) (s : StendhalTriple lam ν) (p : ℕ) :
    (s.swapPos p).relabel lam' = (s.relabel lam').swapPos p :=
  word_injective ((word_swapPos s p).trans (word_swapPos (s.relabel lam') p).symm)

/-- The triple of a word for the permuted labels. -/
theorem tripleEquiv_symm_relabel (lam' : Fin l → I → ℕ) :
    (tripleEquiv (lam := lam') hν).symm z =
      ((tripleEquiv (lam := lam) hν).symm z).relabel lam' :=
  word_injective <|
    (word_tripleEquiv_symm hν z).trans (word_tripleEquiv_symm (lam := lam) hν z).symm

/-- A bare crossing has its triple at the top. -/
theorem posTop_e_posClass (w : Triple μ l) :
    posTop hQ lam i hν (Canon.StendhalAlgebra.e _ lam w) (posClass Q lam i hν z) =
      if w = z then posClass Q lam i hν z else 0 := by
  rw [posTop, AlgHom.comp_apply, StendhalAlgebra.ofOther_e, posClass]
  generalize ht : (tripleEquiv (lam := lam) hν).symm z = s
  have hs : LocalWQuotient.topAction Q lam (crossingPerm i) ν (idem Q lam s)
      (crossingClass Q i s) = crossingClass Q i s := topAction_gen_rawClass Q _ _ _ rfl
  conv_lhs => rw [← hs]
  rw [← Module.End.mul_apply, ← map_mul, StendhalAlgebra.idem_mul_idem_ite]
  subst ht
  simp only [EmbeddingLike.apply_eq_iff_eq]
  split_ifs with e
  · rw [e, hs]
  · rw [map_zero, LinearMap.zero_apply]

/-- A bare crossing has its triple at the bottom. -/
theorem posBot_e_posClass (w : Triple μ l) :
    (posBot hQ lam i hν (Canon.StendhalAlgebra.e _ _ w)).unop (posClass Q lam i hν z) =
      if w = z then posClass Q lam i hν z else 0 := by
  rw [posBot, AlgHom.comp_apply, StendhalAlgebra.ofOther_e, posClass]
  have hs : (LocalWQuotient.bottomAction Q lam (crossingPerm i) ν
      (idem Q _ ((tripleEquiv (lam := lam ∘ ⇑(crossingPerm i)⁻¹) hν).symm z))).unop
        (crossingClass Q i ((tripleEquiv (lam := lam) hν).symm z)) =
      crossingClass Q i ((tripleEquiv (lam := lam) hν).symm z) := by
    rw [tripleEquiv_symm_relabel hν]
    exact bottomAction_gen_rawClass Q _ _ _ rfl
  conv_lhs => rw [← hs]
  rw [← Module.End.mul_apply, ← MulOpposite.unop_mul, ← map_mul,
    StendhalAlgebra.idem_mul_idem_ite]
  by_cases e : z = w
  · subst e
    rw [if_pos rfl, if_pos rfl, hs]
  · rw [if_neg fun e' => e ((Equiv.injective _) e'), if_neg (Ne.symm e), map_zero,
      MulOpposite.unop_zero, LinearMap.zero_apply]

/-- The dots at the top of a bare crossing. -/
theorem posTop_x_eq :
    posTop hQ lam i hν (Canon.StendhalAlgebra.x _ lam μ a) (posClass Q lam i hν z) =
      LocalWQuotient.topAction Q lam (crossingPerm i) ν
        (xAt Q ((tripleEquiv (lam := lam) hν).symm z) a) (posClass Q lam i hν z) := by
  conv_lhs => rw [← (posTop_e_posClass hQ hν z z).trans (if_pos rfl)]
  rw [posTop, AlgHom.comp_apply, AlgHom.comp_apply, ← Module.End.mul_apply, ← map_mul,
    StendhalAlgebra.ofOther_x, StendhalAlgebra.ofOther_e, StendhalAlgebra.xPos_mul_idem]

/-- A crossing at the top of a bare crossing. -/
theorem posTop_tau_eq :
    posTop hQ lam i hν (Canon.StendhalAlgebra.tau _ lam μ a) (posClass Q lam i hν z) =
      LocalWQuotient.topAction Q lam (crossingPerm i) ν
        (tauAt Q ((tripleEquiv (lam := lam) hν).symm z) a) (posClass Q lam i hν z) := by
  conv_lhs => rw [← (posTop_e_posClass hQ hν z z).trans (if_pos rfl)]
  rw [posTop, AlgHom.comp_apply, AlgHom.comp_apply, ← Module.End.mul_apply, ← map_mul,
    StendhalAlgebra.ofOther_tau, StendhalAlgebra.ofOther_e, StendhalAlgebra.tauPos_mul_idem]

/-- The dots at the bottom of a bare crossing. -/
theorem posBot_x_eq :
    (posBot hQ lam i hν (Canon.StendhalAlgebra.x _ _ μ a)).unop (posClass Q lam i hν z) =
      (LocalWQuotient.bottomAction Q lam (crossingPerm i) ν
        (xAt Q (((tripleEquiv (lam := lam) hν).symm z).relabel _) a)).unop
        (posClass Q lam i hν z) := by
  conv_lhs => rw [← (posBot_e_posClass hQ hν z z).trans (if_pos rfl)]
  rw [posBot, AlgHom.comp_apply, AlgHom.comp_apply, ← Module.End.mul_apply,
    ← MulOpposite.unop_mul, ← map_mul, StendhalAlgebra.ofOther_x, StendhalAlgebra.ofOther_e,
    ← StendhalAlgebra.xPos_mul_idem_comm, StendhalAlgebra.xPos_mul_idem,
    tripleEquiv_symm_relabel hν]

/-- A crossing at the bottom of the bare crossing of the exchanged triple. -/
theorem posBot_tau_eq :
    (posBot hQ lam i hν (Canon.StendhalAlgebra.tau _ _ μ a)).unop
        (posClass Q lam i hν (z.swap a)) =
      (LocalWQuotient.bottomAction Q lam (crossingPerm i) ν
        (tauAt Q (((tripleEquiv (lam := lam) hν).symm z).relabel _) a)).unop
        (posClass Q lam i hν (z.swap a)) := by
  conv_lhs => rw [← (posBot_e_posClass hQ hν (z.swap a) (z.swap a)).trans (if_pos rfl)]
  rw [posBot, AlgHom.comp_apply, AlgHom.comp_apply, ← Module.End.mul_apply,
    ← MulOpposite.unop_mul, ← map_mul, StendhalAlgebra.ofOther_tau, StendhalAlgebra.ofOther_e,
    tripleEquiv_symm_swap, StendhalAlgebra.idem_swapPos_mul_tauPos,
    tripleEquiv_symm_relabel hν]

/-- Dots pass a bare crossing. -/
theorem posBot_x_posClass :
    (posBot hQ lam i hν (Canon.StendhalAlgebra.x _ _ μ a)).unop (posClass Q lam i hν z) =
      posTop hQ lam i hν (Canon.StendhalAlgebra.x _ lam μ a) (posClass Q lam i hν z) := by
  rw [posBot_x_eq, posTop_x_eq, posClass]
  generalize (tripleEquiv (lam := lam) hν).symm z = s
  by_cases h : IsJoined i s
  · by_cases hb : ∃ c, blackPos s.kappa c = a
    · obtain ⟨c, hc⟩ := hb
      rw [StendhalAlgebra.xAt_blackPos Q s hc,
        StendhalAlgebra.xAt_blackPos Q (s.relabel (lam ∘ ⇑(crossingPerm i)⁻¹)) hc]
      exact (classData Q lam i ν).dot_elt c s h
    · rw [StendhalAlgebra.xAt_eq_zero Q s fun c hc => hb ⟨c, hc⟩,
        StendhalAlgebra.xAt_eq_zero Q (s.relabel (lam ∘ ⇑(crossingPerm i)⁻¹))
          fun c hc => hb ⟨c, hc⟩,
        map_zero, map_zero, MulOpposite.unop_zero]
  · rw [crossingClass_of_not Q h, map_zero, map_zero]

/-- The strands of a bare crossing are the two red strands `i` and `i + 1`. -/
theorem isJoined_iff_exists_split :
    IsJoined i ((tripleEquiv (lam := lam) hν).symm z) ↔
      ∃ l₁ l₂, z.1 = l₁ ++ none :: none :: l₂ ∧ redCount l₁ = i := by
  constructor
  · intro h
    obtain ⟨l₁, l₂, h1, -, h3⟩ := exists_split_pair
      (getElem?_redPos ((tripleEquiv (lam := lam) hν).symm z) (lo i))
      (redPos_hi_of_isJoined h ▸ getElem?_redPos _ (hi i))
    rw [word_tripleEquiv_symm] at h1
    exact ⟨l₁, l₂, h1, (congrArg redCount h3).trans (redCount_take_redPos _ _)⟩
  · rintro ⟨l₁, l₂, h1, h2⟩
    have hlo := redPos_eq_of_redCount ((tripleEquiv (lam := lam) hν).symm z) (p := l₁.length)
      (m := lo i) (getElem?_of_split_zero hν h1) (by simp [h1, h2])
    have hhi := redPos_eq_of_redCount ((tripleEquiv (lam := lam) hν).symm z) (p := l₁.length + 1)
      (m := hi i) (getElem?_of_split hν h1 1) (by
        rw [word_tripleEquiv_symm, h1, List.take_append, List.take_of_length_le (by omega)]
        simp [Canon.Stendhal.redCount_append, redCount, h2])
    simp only [redPos] at hlo hhi
    have : ((hi i : Fin l) : ℕ) = (lo i : ℕ) + 1 := rfl
    exact Fin.ext (by omega)

/-- Crossings away from a bare crossing pass it. -/
theorem posTop_tau_posClass {l₁ l₂ : List (Option I)} (hz : z.1 = l₁ ++ none :: none :: l₂)
    (hi' : redCount l₁ = i) (ha : a + 1 < l₁.length ∨ l₁.length + 1 < a) :
    posTop hQ lam i hν (Canon.StendhalAlgebra.tau _ lam μ a) (posClass Q lam i hν z) =
      (posBot hQ lam i hν (Canon.StendhalAlgebra.tau _ _ μ a)).unop
        (posClass Q lam i hν (z.swap a)) := by
  rw [posTop_tau_eq, posBot_tau_eq, posClass, posClass, tripleEquiv_symm_swap]
  have h := (isJoined_iff_exists_split (lam := lam) hν z).2 ⟨l₁, l₂, hz, hi'⟩
  have hq := redPos_eq_of_redCount ((tripleEquiv (lam := lam) hν).symm z) (p := l₁.length)
    (m := lo i) (getElem?_of_split_zero hν hz) (by simp [hz, hi'])
  have hq' := redPos_hi_of_isJoined h
  generalize (tripleEquiv (lam := lam) hν).symm z = s at h hq hq'
  refine StendhalAlgebra.tauAt_induction Q s a (P := fun y =>
    LocalWQuotient.topAction Q lam (crossingPerm i) ν y (crossingClass Q i s) =
      (LocalWQuotient.bottomAction Q lam (crossingPerm i) ν
        (tauAt Q (s.relabel _) a)).unop (crossingClass Q i (s.swapPos a)))
    (fun c hc hp => ?_) (fun m t hs hp => ?_) (fun m r hs hp => ?_) fun h0 => ?_
  · rw [StendhalAlgebra.tauAt_cross Q
        (show (s.relabel (lam ∘ ⇑(crossingPerm i)⁻¹)).Adjacent c from hc) hp,
      ← hp, hc.swapPos_eq]
    exact ((classData Q lam i ν).cross_elt c s hc h).symm
  · rw [StendhalAlgebra.tauAt_up Q
        (show (s.relabel (lam ∘ ⇑(crossingPerm i)⁻¹)).Step m (t.relabel _) from hs) hp,
      ← hp, hs.swapPos_eq]
    refine ((classData Q lam i ν).up_elt m s t hs ?_ ?_ h).symm <;> rintro rfl <;> omega
  · have h1 : m ≠ lo i := by rintro rfl; have := hs.redPos_target; omega
    have h2 : m ≠ hi i := by rintro rfl; have := hs.redPos_target; omega
    rw [StendhalAlgebra.tauAt_down Q
        (show (r.relabel (lam ∘ ⇑(crossingPerm i)⁻¹)).Step m (s.relabel _) from hs) hp,
      ← hp, hs.swapPos_eq']
    exact ((classData Q lam i ν).down_elt m r s hs h1 h2
      ((isJoined_iff_of_step hs h1 h2).2 h)).symm
  · rw [map_zero, LinearMap.zero_apply]
    rcases h0 with h0 | ⟨h0, h0'⟩
    · rw [StendhalAlgebra.tauAt_eq_zero_of_le Q _ h0, map_zero, MulOpposite.unop_zero,
        LinearMap.zero_apply]
    · rw [StendhalAlgebra.tauAt_eq_zero_of_red Q
          (s.relabel (lam ∘ ⇑(crossingPerm i)⁻¹)) h0 h0',
        map_zero,
        MulOpposite.unop_zero, LinearMap.zero_apply]

/-- A black strand slides over a bare crossing in the three ways. -/
theorem posClass_slide {l₁ l₂ : List (Option I)} {j : I}
    (hz : z.1 = l₁ ++ none :: none :: some j :: l₂) (hi' : redCount l₁ = i)
    (ha : a = l₁.length) :
    posTop hQ lam i hν
        (Canon.StendhalAlgebra.tau _ lam μ a * Canon.StendhalAlgebra.tau _ lam μ (a + 1))
        (posClass Q lam i hν z) =
      (posBot hQ lam i hν
        (Canon.StendhalAlgebra.tau _ _ μ a * Canon.StendhalAlgebra.tau _ _ μ (a + 1))).unop
        (posClass Q lam i hν ((z.swap (a + 1)).swap a)) ∧
    posTop hQ lam i hν
        (Canon.StendhalAlgebra.tau _ lam μ (a + 1) * Canon.StendhalAlgebra.tau _ lam μ a)
        (posClass Q lam i hν ((z.swap (a + 1)).swap a)) =
      (posBot hQ lam i hν
        (Canon.StendhalAlgebra.tau _ _ μ (a + 1) * Canon.StendhalAlgebra.tau _ _ μ a)).unop
        (posClass Q lam i hν z) ∧
    posTop hQ lam i hν (Canon.StendhalAlgebra.tau _ lam μ a)
        ((posBot hQ lam i hν (Canon.StendhalAlgebra.tau _ _ μ a)).unop
          (posClass Q lam i hν ((z.swap (a + 1)).swap a))) =
      posTop hQ lam i hν (Canon.StendhalAlgebra.tau _ lam μ (a + 1))
        ((posBot hQ lam i hν (Canon.StendhalAlgebra.tau _ _ μ (a + 1))).unop
          (posClass Q lam i hν z)) := by
  rw [map_mul (posTop hQ lam i hν), map_mul (posTop hQ lam i hν), map_mul (posBot hQ lam i hν),
    map_mul (posBot hQ lam i hν)]
  simp only [Module.End.mul_apply, MulOpposite.unop_mul]
  rw [posTop, posBot]
  simp only [AlgHom.comp_apply, StendhalAlgebra.ofOther_tau, posClass, tripleEquiv_symm_swap]
  subst ha
  have hj := (isJoined_iff_exists_split (lam := lam) hν z).2 ⟨l₁, some j :: l₂, hz, hi'⟩
  have hq := redPos_eq_of_redCount ((tripleEquiv (lam := lam) hν).symm z) (p := l₁.length)
    (m := lo i) (getElem?_of_split_zero hν hz) (by simp [hz, hi'])
  have hc := getElem?_of_split (lam := lam) hν hz 2
  have hq' := redPos_hi_of_isJoined hj
  generalize (tripleEquiv (lam := lam) hν).symm z = s at hj hq hq' hc
  obtain ⟨c, hc, -⟩ := exists_of_getElem?_eq_some hc
  obtain ⟨u, h₁, -⟩ := exists_step_of_pos s (m := hi i) (a := c) (by omega)
  have hne : lo i ≠ hi i := fun e => by simp [Fin.ext_iff] at e
  have e1 := h₁.redPos_of_ne hne
  obtain ⟨t, h₂, -⟩ := exists_step_of_pos u (m := lo i) (a := h₁.strand)
    (by rw [h₁.blackPos_strand_target, e1, hq'])
  obtain ⟨f1, f2, f3, f4⟩ := slide_positions h₁ h₂ hj
  have g1 : s.swapPos (l₁.length + 1) = u := by rw [← hq, ← f2]; exact h₁.swapPos_eq
  have g2 : u.swapPos l₁.length = t := by rw [← hq, ← f1]; exact h₂.swapPos_eq
  rw [g1, g2]
  set L := lam ∘ ⇑(crossingPerm i)⁻¹
  have h₁' : (s.relabel L).Step (hi i) (u.relabel L) := h₁
  have h₂' : (u.relabel L).Step (lo i) (t.relabel L) := h₂
  have hs : ∀ (r : StendhalTriple lam ν) (b : ℕ),
      LocalWQuotient.topAction Q lam (crossingPerm i) ν (tauPos Q lam ν b) (crossingClass Q i r) =
        LocalWQuotient.topAction Q lam (crossingPerm i) ν (tauAt Q r b) (crossingClass Q i r) :=
    fun r b => by
    have e : LocalWQuotient.topAction Q lam (crossingPerm i) ν (idem Q lam r)
        (crossingClass Q i r) =
        crossingClass Q i r := topAction_gen_rawClass Q _ _ _ rfl
    conv_lhs => rw [← e]
    rw [← Module.End.mul_apply, ← map_mul, StendhalAlgebra.tauPos_mul_idem]
  have hb : ∀ (r : StendhalTriple lam ν) (b : ℕ),
      (LocalWQuotient.bottomAction Q lam (crossingPerm i) ν (tauPos Q L ν b)).unop
          (crossingClass Q i (r.swapPos b)) =
        (LocalWQuotient.bottomAction Q lam (crossingPerm i) ν (tauAt Q (r.relabel L) b)).unop
          (crossingClass Q i (r.swapPos b)) := fun r b => by
    have e : (LocalWQuotient.bottomAction Q lam (crossingPerm i) ν
        (idem Q _ ((r.swapPos b).relabel L))).unop (crossingClass Q i (r.swapPos b)) =
        crossingClass Q i (r.swapPos b) := bottomAction_gen_rawClass Q _ _ _ rfl
    conv_lhs => rw [← e]
    rw [← Module.End.mul_apply, ← MulOpposite.unop_mul, ← map_mul, relabel_swapPos,
      StendhalAlgebra.idem_swapPos_mul_tauPos]
  have up1 : tauAt Q s (l₁.length + 1) = StendhalAlgebra.up Q lam h₁ :=
    StendhalAlgebra.tauAt_up Q h₁ (by omega)
  have up2 : tauAt Q u l₁.length = StendhalAlgebra.up Q lam h₂ :=
    StendhalAlgebra.tauAt_up Q h₂ (by omega)
  have down1 : tauAt Q u (l₁.length + 1) = StendhalAlgebra.down Q lam h₁ :=
    StendhalAlgebra.tauAt_down Q h₁ (by omega)
  have down2 : tauAt Q t l₁.length = StendhalAlgebra.down Q lam h₂ :=
    StendhalAlgebra.tauAt_down Q h₂ (by omega)
  have up1' : tauAt Q (s.relabel L) (l₁.length + 1) = StendhalAlgebra.up Q L h₁' :=
    StendhalAlgebra.tauAt_up Q h₁' (by show redPos s.kappa (hi i) = _; omega)
  have up2' : tauAt Q (u.relabel L) l₁.length = StendhalAlgebra.up Q L h₂' :=
    StendhalAlgebra.tauAt_up Q h₂' (by show redPos u.kappa (lo i) = _; omega)
  have down1' : tauAt Q (u.relabel L) (l₁.length + 1) = StendhalAlgebra.down Q L h₁' :=
    StendhalAlgebra.tauAt_down Q h₁' (by show redPos s.kappa (hi i) = _; omega)
  have down2' : tauAt Q (t.relabel L) l₁.length = StendhalAlgebra.down Q L h₂' :=
    StendhalAlgebra.tauAt_down Q h₂' (by show redPos u.kappa (lo i) = _; omega)
  have g3 : t.swapPos l₁.length = u := by rw [← g2, swapPos_swapPos]
  have g4 : u.swapPos (l₁.length + 1) = s := by rw [← g1, swapPos_swapPos]
  refine ⟨?_, ?_, ?_⟩
  · rw [hs, ← Module.End.mul_apply (LocalWQuotient.topAction Q lam (crossingPerm i) ν _),
      ← map_mul, StendhalAlgebra.tauPos_mul_tauAt, g1, up1, up2]
    have e := hb u l₁.length
    rw [g2] at e
    rw [e, ← Module.End.mul_apply, ← MulOpposite.unop_mul, ← map_mul,
      ← StendhalAlgebra.tauAt_mul_idem Q (u.relabel L), mul_assoc,
      show u.relabel L = (s.relabel L).swapPos (l₁.length + 1) by rw [← g1, relabel_swapPos],
      StendhalAlgebra.idem_swapPos_mul_tauPos, ← relabel_swapPos, g1, up1', up2']
    exact (classData Q lam i ν).slide_left s u t h₁ h₂ hj
  · rw [hs, ← Module.End.mul_apply (LocalWQuotient.topAction Q lam (crossingPerm i) ν _),
      ← map_mul, StendhalAlgebra.tauPos_mul_tauAt, g3, down2, down1]
    have e := hb u (l₁.length + 1)
    rw [g4] at e
    rw [e, ← Module.End.mul_apply, ← MulOpposite.unop_mul, ← map_mul,
      ← StendhalAlgebra.tauAt_mul_idem Q (u.relabel L), mul_assoc,
      show u.relabel L = (t.relabel L).swapPos l₁.length by rw [← g3, relabel_swapPos],
      StendhalAlgebra.idem_swapPos_mul_tauPos, ← relabel_swapPos, g3, down1', down2']
    exact (classData Q lam i ν).slide_right s u t h₁ h₂ hj
  · have e := hb u l₁.length
    have e' := hb u (l₁.length + 1)
    rw [g2] at e
    rw [g4] at e'
    have cm : ∀ x y n, LocalWQuotient.topAction Q lam (crossingPerm i) ν x
        ((LocalWQuotient.bottomAction Q lam (crossingPerm i) ν y).unop n) =
        (LocalWQuotient.bottomAction Q lam (crossingPerm i) ν y).unop
          (LocalWQuotient.topAction Q lam (crossingPerm i) ν x n) := (classData Q lam i ν).comm
    rw [e, e', cm, cm, hs, hs, down2, up1, ← cm, ← cm, up2', down1']
    exact (classData Q lam i ν).slide_mid s u t h₁ h₂ hj



end FloerLinks.Webster.RedKLR

end
