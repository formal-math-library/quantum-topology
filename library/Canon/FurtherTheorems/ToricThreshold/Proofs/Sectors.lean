import Canon.Lemmas.Checks.ToricCode.Proofs.MemoryDecoder
import Canon.Lemmas.FurtherTheorems.ToricThreshold.RandomEdges
import Canon.FurtherTheorems.ToricThreshold
import Canon.ToricCode.NoisyMemory.Proofs.MemoryDecoder

/-!
# The two kinds of errors of a history

The phase flips of a history and the star operators that are read wrongly form a chain of the
history graph; so do the bit flips and the wrongly read plaquette operators, in the dual lattice.
Two histories leave the same record exactly when these two chains have the same boundaries, and
their errors differ by a logical error only if one of the two differences does not project to a
boundary of faces.
-/

open Finset EdgeTrail TorusChain ToricCode CombinatorialMapB

namespace FurtherTheorems.ToricThreshold

variable {L T : ℕ}

/-- A history as two chains of the history graph: the phase flips with the wrongly read star
operators, and the bit flips with the wrongly read plaquette operators in the dual lattice. -/
def sectors (L T : ℕ) :
    NoiseHistory L T ≃ (History L T → ZMod 2) × (History L T → ZMod 2) where
  toFun ω := (historyChain (fun k => nestEquiv L (ω.1 k).2) fun k v => ω.2 k (.inl v),
    historyChain (fun k => nestEquiv L (ω.1 k).1 ∘ TorusChain.dual) fun k v => ω.2 k (.inr (-v)))
  invFun a := (fun k => ((nestEquiv L).symm fun e => a.2 (.inl (TorusChain.dual e, k)),
      (nestEquiv L).symm fun e => a.1 (.inl (e, k))),
    fun k => Sum.elim (fun v => a.1 (.inr (v, k))) fun v => a.2 (.inr (-v, k)))
  left_inv ω := by
    refine Prod.ext (funext fun k => Prod.ext ?_ ?_) (funext fun k => funext fun x => ?_)
    · simp [historyChain, dual_dual, ← Function.comp_def, nestEquiv]
    · simp [historyChain, nestEquiv]
    · cases x <;> simp [historyChain]
  right_inv a := by
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_) <;> cases y <;>
      simp [historyChain, dual_dual, nestEquiv]

variable [NeZero L]

/-- The boundary of the first chain is the change of the record at the star operators. -/
theorem detect_inl (ω : NoiseHistory L T) :
    detect (fun k v => (syndromeHistory L ω).1 k (.inl v))
        (fun v => (syndromeHistory L ω).2 (.inl v)) =
      EdgeTrail.boundary (histSrc src) (histTgt tgt) (sectors L T ω).1 := by
  simp [syndromeHistory, syndrome_inl, Prod.snd_sum, nestEquiv_sum, sectors, ← detect_eq_boundary]

/-- The boundary of the second chain is the change of the record at the plaquette operators. -/
theorem detect_inr (ω : NoiseHistory L T) :
    detect (fun k v => (syndromeHistory L ω).1 k (.inr (-v)))
        (fun v => (syndromeHistory L ω).2 (.inr (-v))) =
      EdgeTrail.boundary (histSrc src) (histTgt tgt) (sectors L T ω).2 := by
  simp [syndromeHistory, syndrome_inr, Prod.fst_sum, nestEquiv_sum_comp_dual, sectors,
    ← detect_eq_boundary]

/-- Two histories leave the same record exactly when their chains have the same boundaries. -/
theorem syndromeHistory_eq_iff (ω η : NoiseHistory L T) :
    syndromeHistory L ω = syndromeHistory L η ↔
      EdgeTrail.boundary (histSrc src) (histTgt tgt) (sectors L T ω).1 =
          EdgeTrail.boundary (histSrc src) (histTgt tgt) (sectors L T η).1 ∧
        EdgeTrail.boundary (histSrc src) (histTgt tgt) (sectors L T ω).2 =
          EdgeTrail.boundary (histSrc src) (histTgt tgt) (sectors L T η).2 := by
  constructor
  · intro h
    rw [← detect_inl, ← detect_inl, ← detect_inr, ← detect_inr, h]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    rw [← detect_inl, ← detect_inl] at h1
    rw [← detect_inr, ← detect_inr] at h2
    have key : ∀ {r r' : Fin T → Site L → ZMod 2} {a a' : Site L → ZMod 2},
        detect r a = detect r' a' → r = r' ∧ a = a' := fun {r r' a a'} h => by
      have hv : ∀ v u, Fin.snoc (α := fun _ => ZMod 2) (fun k => r k v) (a v) u =
          Fin.snoc (α := fun _ => ZMod 2) (fun k => r' k v) (a' v) u := fun v =>
        Checks.MemoryDecoder.eq_of_snoc_add_cons_eq fun u => congrFun h (v, u)
      exact ⟨funext fun k => funext fun v => by simpa using hv v k.castSucc,
        funext fun v => by simpa using hv v (Fin.last T)⟩
    obtain ⟨h1, h1'⟩ := key h1
    obtain ⟨h2, h2'⟩ := key h2
    refine Prod.ext (funext fun k => funext fun c => ?_) (funext fun c => ?_) <;>
      rcases c with v | v
    · exact congrFun (congrFun h1 k) v
    · simpa using congrFun (congrFun h2 k) (-v)
    · exact congrFun h1' v
    · simpa using congrFun h2' (-v)

/-- If the errors of two histories with the same record differ by a logical error, then one of the
two differences of their chains does not project to a boundary of faces. -/
theorem exists_not_faceBoundary {ω η : NoiseHistory L T}
    (h : IsLogicalError L (∑ t, ω.1 t + ∑ t, η.1 t)) :
    (¬ ∃ x, faceBoundary x = proj ((sectors L T ω).1 + (sectors L T η).1)) ∨
      ¬ ∃ x, faceBoundary x = proj ((sectors L T ω).2 + (sectors L T η).2) := by
  by_contra hn
  push Not at hn
  obtain ⟨⟨x, hx⟩, y, hy⟩ := hn
  have hadd : ∀ a b : History L T → ZMod 2, proj (a + b) = proj a + proj b := fun a b =>
    funext fun e => sum_add_distrib
  refine ((isLogicalError_iff _).mp h).2 ⟨(mem_dual_boundaries_iff _).mpr ⟨y, ?_⟩,
    (mem_boundaries_iff _).mpr ⟨x, ?_⟩⟩
  · rw [hy, hadd]
    funext e
    simp [sectors, proj_historyChain, nestEquiv_apply, Prod.fst_sum, Finset.sum_apply]
  · rw [hx, hadd]
    funext e
    simp [sectors, proj_historyChain, nestEquiv_apply, Prod.snd_sum, Finset.sum_apply]

/-- The rates of the edges of the history graph: `p` for the qubit errors and `q` for the wrong
measurements. -/
def linkRate (p q : ℝ) : History L T → ℝ := Sum.elim (fun _ => p) fun _ => q

/-- The probability of a history is the product of the weights of its two chains. -/
theorem historyProbability_eq (px pz q : ℝ) (ω : NoiseHistory L T) :
    historyProbability L px pz q ω =
      errorWeight (linkRate pz q) (support (sectors L T ω).1) *
        errorWeight (linkRate px q) (support (sectors L T ω).2) := by
  have h₀ : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (z : ι → ZMod 2),
      errorWeight p (support z) = ∏ e, if z e = 0 then 1 - p e else p e := fun p z =>
    prod_congr rfl fun e _ => by
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (z e) with h | h <;> simp [support, h]
  have h₁ : ∀ (p : ℝ) (c : Fin T → Edge L → ZMod 2) (m : Fin T → Site L → ZMod 2),
      errorWeight (linkRate p q) (support (historyChain c m)) =
        (∏ k, bernoulliWeight p (c k)) * ∏ k, bernoulliWeight q (m k) := fun p c m => by
    rw [h₀, Fintype.prod_sum_type]
    exact congrArg₂ (· * ·) (Fintype.prod_prod_type_right _) (Fintype.prod_prod_type_right _)
  have h₂ : ∀ (p : ℝ) (z : EdgeChain L), bernoulliWeight p (nestEquiv L z) = bernoulliWeight p z :=
    fun p z => bernoulliWeight_comp p (Equiv.prodAssoc (ZMod L) (ZMod L) (Fin 2)) z
  have h₃ : ∀ (p : ℝ) (z : Edge L → ZMod 2),
      bernoulliWeight p (z ∘ TorusChain.dual) = bernoulliWeight p z := fun p z =>
    bernoulliWeight_comp p (Function.Involutive.toPerm TorusChain.dual dual_dual) z
  have h₄ : ∀ f : Check L → ZMod 2, bernoulliWeight q f =
      bernoulliWeight q (fun v => f (.inl v)) * bernoulliWeight q fun v => f (.inr (-v)) :=
    fun f => by
    rw [show (fun v => f (.inr (-v))) = (fun v => f (.inr v)) ∘ ⇑(Equiv.neg (Site L)) from rfl,
      bernoulliWeight_comp, bernoulliWeight, Fintype.prod_sum_type]
    rfl
  rw [historyProbability, sectors]
  simp only [Equiv.coe_fn_mk, h₁, h₂, h₃, h₄, prod_mul_distrib]
  ring

end FurtherTheorems.ToricThreshold
