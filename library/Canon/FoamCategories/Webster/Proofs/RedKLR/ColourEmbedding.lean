import Canon.FoamCategories.Webster.Proofs.RedKLR.Order

/-!
# Red strands with some of the colours of a longer row

An injective map `f` of red labels along which two rows of weights agree puts the KLR algebra of
the extended datum of the first row into that of the second, with the red colours renamed by `f`.

## Main definitions

* `FloerLinks.Webster.RedKLR.strandColour`: the change of colours.
* `FloerLinks.Webster.RedKLR.embedIso`: the isomorphism onto the algebra of the renamed content.

## Main statements

* `FloerLinks.Webster.RedKLR.colours_eq_map`: the colours of a line with shifted labels.
-/

noncomputable section

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon Canon.Stendhal
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u}

variable (I) in
/-- The colours with the red labels renamed by `f`. -/
def strandColour (f : ℕ ↪ ℕ) : I ⊕ ℕ ↪ I ⊕ ℕ :=
  ⟨Sum.map id f, Function.injective_id.sumMap f.injective⟩

/-- A black colour stays. -/
@[simp] theorem strandColour_inl (f : ℕ ↪ ℕ) (i : I) :
    strandColour I f (Sum.inl i) = Sum.inl i := rfl

/-- A red colour is renamed. -/
@[simp] theorem strandColour_inr (f : ℕ ↪ ℕ) (m : ℕ) :
    strandColour I f (Sum.inr m) = Sum.inr (f m) := rfl

/-- The colours of a line numbered from `m` are those numbered from `a`, renamed. -/
theorem colours_eq_map (f : ℕ ↪ ℕ) : ∀ (L : List (Option I)) (a m : ℕ),
    (∀ c < redCount L, f (a + c) = m + c) → colours m L = (colours a L).map (strandColour I f)
  | [], _, _, _ => rfl
  | none :: L, a, m, h => by
    rw [colours, colours, List.map_cons, strandColour_inr,
      show f a = m by simpa using h 0 (by simp [redCount]),
      colours_eq_map f L (a + 1) (m + 1) fun c hc => by
        have := h (c + 1) (by simp only [redCount]; omega)
        rw [Nat.add_assoc, Nat.add_comm 1, this]
        omega]
  | some i :: L, a, m, h => by
    rw [colours, colours, List.map_cons, strandColour_inl,
      colours_eq_map f L a m fun c hc => h c (by simpa [redCount] using hc)]

variable {k : Type v} [Field k] {D : Canon.CartanDatum I} (P : Canon.KLRParameters D k)
  {n m : ℕ} {lam : Fin n → I → ℕ} {Lam : Fin m → I → ℕ} (f : ℕ ↪ ℕ) (μ : I →₀ ℕ)

/-- The content with the red labels renamed. -/
abbrev embedContent (n : ℕ) : I ⊕ ℕ →₀ ℕ :=
  (redContent μ n).mapDomain (strandColour I f)

/-- Rows that agree along `f` have the same polynomials on the renamed colours. -/
theorem extParams_Q_comap (hf : ∀ c, redValue lam c = redValue Lam (f c)) (a b : I ⊕ ℕ) :
    (extParams P lam).Q a b = ((extParams P Lam).comap (strandColour I f)).Q a b := by
  rcases a with i | c <;> rcases b with i' | c' <;>
    simp [extParams, redParameters, Canon.KLRParameters.comap, hf, f.injective.eq_iff]

/-- The colour sequence of a triple with the red labels renamed. -/
def embedSeq (z : Triple μ n) : Canon.KLR.Seq (embedContent f μ n) :=
  Canon.KLR.seqEquiv (strandColour I f) rfl z.toSeq

/-- The colours of the sequence. -/
theorem embedSeq_val (z : Triple μ n) :
    (embedSeq f μ z).1 = (colours 0 z.1).map (strandColour I f) := rfl

variable {f} (hf : ∀ c, redValue lam c = redValue Lam (f c))

/-- The algebra of a row inside that of a longer one. -/
def embedIso : RedAlgebra P lam μ ≃ₐ[k]
    Canon.KLR.KLRAlgebra (extParams P Lam) (embedContent f μ n) :=
  (valueEquiv (extParams_Q_comap P f hf) _).trans
    (Canon.KLR.relabel (extParams P Lam) (strandColour I f) rfl)

/-- The isomorphism on an idempotent. -/
theorem embedIso_e (s : Canon.KLR.Seq (redContent μ n)) :
    embedIso P μ hf (Canon.KLR.e _ s) =
      Canon.KLR.e (extParams P Lam) (Canon.KLR.seqEquiv (strandColour I f) rfl s) := by
  rw [embedIso, AlgEquiv.trans_apply, Canon.KLR.e, valueEquiv_mk, Canon.KLR.relabel_mk]
  rfl

/-- The isomorphism on a dot. -/
theorem embedIso_x (a : ℕ) :
    embedIso P μ hf (Canon.KLR.x _ _ a) = Canon.KLR.x (extParams P Lam) _ a := by
  rw [embedIso, AlgEquiv.trans_apply, Canon.KLR.x, valueEquiv_mk, Canon.KLR.relabel_mk]
  rfl

/-- The isomorphism on a crossing. -/
theorem embedIso_tau (a : ℕ) :
    embedIso P μ hf (Canon.KLR.tau _ _ a) = Canon.KLR.tau (extParams P Lam) _ a := by
  rw [embedIso, AlgEquiv.trans_apply, Canon.KLR.tau, valueEquiv_mk, Canon.KLR.relabel_mk]
  rfl

end FloerLinks.Webster.RedKLR

end
