import Canon.Complexity.Basic
import Canon.Lemmas.Complexity.SeqComp
import Canon.Lemmas.Complexity.TM2Size
import Canon.Lemmas.TM2.Const

/-!
# Word functions computed by stack machines in polynomial time

`Complexity.PolyFunOn D f` says that one stack machine computes the word function `f` on every
word of `D` within a number of steps that is polynomial in the length of the word;
`Complexity.PolyFun f` is the case of all words. This file holds the first closure properties:
restriction of the domain, constants, the mirror image and composition. Machines for
letter-by-letter translations and for the concatenation of two values are built in
`Canon.Lemmas.TM2.Transducer` and `Canon.Lemmas.TM2.PairMachine`.
-/

namespace Complexity

open Turing

variable {Γ₀ Γ₁ Γ₂ : Type}

/-- One stack machine computes `f` on every word `w` of `D` within `p (|w|)` steps, for one
polynomial `p`. -/
def PolyFunOn (D : Set (List Γ₀)) (f : List Γ₀ → List Γ₁) : Prop :=
  ∃ (M : TM2ComputableAux Γ₀ Γ₁) (p : Polynomial ℕ),
    ∀ w ∈ D, OutputsWithin M w (f w) (p.eval w.length)

/-- One stack machine computes `f` on every word within polynomial time. -/
def PolyFun (f : List Γ₀ → List Γ₁) : Prop :=
  PolyFunOn Set.univ f

/-- A halting run within `t` steps is a halting run within any larger number of steps. -/
theorem OutputsWithin.of_le {M : TM2ComputableAux Γ₀ Γ₁} {w : List Γ₀} {v : List Γ₁} {t t' : ℕ}
    (h : OutputsWithin M w v t) (htt' : t ≤ t') : OutputsWithin M w v t' :=
  FinTM2.nonempty_outputsInTime_mono h htt'

/-- The output of a machine on a word is unique, whatever the time bounds. -/
theorem OutputsWithin.unique {M : TM2ComputableAux Γ₀ Γ₁} {w : List Γ₀} {v v' : List Γ₁}
    {t t' : ℕ} (h : OutputsWithin M w v t) (h' : OutputsWithin M w v' t') : v = v' := by
  obtain ⟨r⟩ := h
  obtain ⟨r'⟩ := h'
  exact List.map_injective_iff.2 M.outputAlphabet.symm.injective
    (FinTM2.outputsInTime_output_unique r r')

/-- A machine and a polynomial that work on all words. -/
theorem polyFun_iff {f : List Γ₀ → List Γ₁} :
    PolyFun f ↔ ∃ (M : TM2ComputableAux Γ₀ Γ₁) (p : Polynomial ℕ),
      ∀ w, OutputsWithin M w (f w) (p.eval w.length) :=
  ⟨fun ⟨M, p, h⟩ => ⟨M, p, fun w => h w trivial⟩, fun ⟨M, p, h⟩ => ⟨M, p, fun w _ => h w⟩⟩

/-- A machine that, on the code `enc a` of each member `a` of a family, writes the word `val a`
within a polynomial number of steps computes one function on the set of all codes. -/
theorem exists_polyFunOn_range {α : Type} {enc : α → List Γ₀} {val : α → List Γ₁}
    (h : ∃ (M : TM2ComputableAux Γ₀ Γ₁) (p : Polynomial ℕ),
      ∀ a, OutputsWithin M (enc a) (val a) (p.eval (enc a).length)) :
    ∃ f : List Γ₀ → List Γ₁, (∀ a, f (enc a) = val a) ∧ PolyFunOn (Set.range enc) f := by
  classical
  obtain ⟨M, p, hM⟩ := h
  have hf : ∀ a, (if h : ∃ a', enc a' = enc a then val h.choose else []) = val a := by
    intro a
    have h : ∃ a', enc a' = enc a := ⟨a, rfl⟩
    rw [dif_pos h]
    have h₁ := hM h.choose
    rw [h.choose_spec] at h₁
    exact h₁.unique (hM a)
  refine ⟨fun w => if h : ∃ a, enc a = w then val h.choose else [], hf, M, p, ?_⟩
  rintro _ ⟨a, rfl⟩
  have := hM a
  rwa [← hf a] at this

/-- A function computed on `D` is computed on every part of `D`. -/
theorem PolyFunOn.mono {D E : Set (List Γ₀)} {f : List Γ₀ → List Γ₁} (h : PolyFunOn E f)
    (hDE : D ⊆ E) : PolyFunOn D f :=
  let ⟨M, p, hM⟩ := h
  ⟨M, p, fun w hw => hM w (hDE hw)⟩

/-- A function computed on all words is computed on every set of words. -/
theorem PolyFun.polyFunOn {f : List Γ₀ → List Γ₁} (h : PolyFun f) (D : Set (List Γ₀)) :
    PolyFunOn D f :=
  PolyFunOn.mono h (Set.subset_univ D)

/-- Only the values on `D` matter. -/
theorem PolyFunOn.congr {D : Set (List Γ₀)} {f g : List Γ₀ → List Γ₁} (h : PolyFunOn D f)
    (hfg : ∀ w ∈ D, f w = g w) : PolyFunOn D g :=
  let ⟨M, p, hM⟩ := h
  ⟨M, p, fun w hw => hfg w hw ▸ hM w hw⟩

/-- Two functions with the same values are computed by the same machines. -/
theorem PolyFun.congr {f g : List Γ₀ → List Γ₁} (h : PolyFun f) (hfg : ∀ w, f w = g w) :
    PolyFun g :=
  PolyFunOn.congr h fun w _ => hfg w

/-- The values of a function computed in polynomial time have polynomial length. -/
theorem PolyFunOn.length_le {D : Set (List Γ₀)} {f : List Γ₀ → List Γ₁} (h : PolyFunOn D f) :
    ∃ q : Polynomial ℕ, ∀ w ∈ D, (f w).length ≤ q.eval w.length := by
  obtain ⟨M, p, hM⟩ := h
  refine ⟨Polynomial.X + Polynomial.C (TM2.opsBound M.tm) * p, fun w hw => ?_⟩
  obtain ⟨r⟩ := hM w hw
  have := TM2.length_output_le M.tm r
  simpa using this

/-- The composite of two functions computed in polynomial time, the first sending `D` into the
set on which the second is computed. -/
theorem PolyFunOn.comp {D : Set (List Γ₀)} {E : Set (List Γ₁)} {f : List Γ₀ → List Γ₁}
    {g : List Γ₁ → List Γ₂} (hg : PolyFunOn E g) (hf : PolyFunOn D f)
    (hDE : ∀ w ∈ D, f w ∈ E) : PolyFunOn D fun w => g (f w) := by
  obtain ⟨q, hq⟩ := hf.length_le
  obtain ⟨M₁, p₁, h₁⟩ := hf
  obtain ⟨M₂, p₂, h₂⟩ := hg
  refine ⟨M₁.seq M₂, p₁ + 2 * q + 2 + p₂.comp q, fun w hw => ?_⟩
  have hlen := hq w hw
  have r := TM2ComputableAux.seq_outputsInTime M₁ M₂ (h₁ w hw) (h₂ (f w) (hDE w hw))
  refine OutputsWithin.of_le r ?_
  have h3 : p₂.eval (f w).length ≤ (p₂.comp q).eval w.length :=
    Polynomial.eval_le_eval_comp_nat p₂ q hlen
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
  omega

/-- The composite of two functions computed in polynomial time. -/
theorem PolyFun.comp {f : List Γ₀ → List Γ₁} {g : List Γ₁ → List Γ₂} (hg : PolyFun g)
    (hf : PolyFun f) : PolyFun fun w => g (f w) :=
  PolyFunOn.comp hg hf fun _ _ => trivial

/-- A function computed on all words, after a function computed on `D`. -/
theorem PolyFun.comp_polyFunOn {D : Set (List Γ₀)} {f : List Γ₀ → List Γ₁}
    {g : List Γ₁ → List Γ₂} (hg : PolyFun g) (hf : PolyFunOn D f) :
    PolyFunOn D fun w => g (f w) :=
  PolyFunOn.comp hg hf fun _ _ => trivial

/-- Constant functions are computed in linear time. -/
theorem polyFun_const [Fintype Γ₀] (v : List Γ₁) : PolyFun fun _ : List Γ₀ => v :=
  polyFun_iff.2 ⟨FinTM2.constAux Γ₀ v, Polynomial.X + 1, fun w => by
    have h := FinTM2.constAux_outputsInTime v w
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact h⟩

/-- The mirror image of a word is computed in linear time. -/
theorem polyFun_reverse [Fintype Γ₀] [Inhabited Γ₀] :
    PolyFun (List.reverse : List Γ₀ → List Γ₀) :=
  polyFun_iff.2 ⟨FinTM2.reverseAux (default : Γ₀), Polynomial.X + 1, fun w => by
    have h := FinTM2.reverseAux_outputsInTime (default : Γ₀) w
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact h⟩

end Complexity
