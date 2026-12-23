import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.EntryExpansion
import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.FunctionGroup

/-!
# Regular functions on a minimal Kac–Moody group

The values of a regular function at products and inverses of elements of Schubert pieces are given
by regular functions.
-/

noncomputable section

open ComplementaryLemmas.FunctionTensor Finsupp TensorProduct

namespace ComplementaryLemmas.KacMoodyGroup

open IntegrableLattice IntegralKacMoody

variable {I X : Type*} [Finite I] [DecidableEq I] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {D : KacMoodyRootDatum I X}

section Piece

/-- The Schubert pieces contain the Borel subgroup. -/
lemma borel_mul_mem {w : List I} {b g : D.MinimalKacMoodyGroup ℚ}
    (hb : b ∈ MinimalKacMoody.borel D ℚ) (hg : g ∈ schubertPiece D w) :
    b * g ∈ schubertPiece D w := by
  cases w with
  | nil => exact mul_mem hb hg
  | cons i w =>
    obtain ⟨p, hp, h, hh, rfl⟩ := hg
    exact ⟨b * p, mul_mem (Subgroup.mem_sup_left hb) hp, h, hh, (mul_assoc _ _ _).symm⟩

/-- Products of elements of Schubert pieces. -/
lemma mul_mem_schubertPiece {w w' : List I} {g h : D.MinimalKacMoodyGroup ℚ}
    (hg : g ∈ schubertPiece D w) (hh : h ∈ schubertPiece D w') :
    g * h ∈ schubertPiece D (w ++ w') := by
  induction w generalizing g with
  | nil => exact borel_mul_mem hg hh
  | cons i w ih =>
    obtain ⟨p, hp, g, hg, rfl⟩ := hg
    exact ⟨p, hp, g * h, ih hg, mul_assoc _ _ _⟩

/-- The Schubert pieces contain the identity. -/
lemma one_mem_schubertPiece (w : List I) : 1 ∈ schubertPiece D w := by
  induction w with
  | nil => exact one_mem _
  | cons i w ih => exact ⟨1, one_mem _, 1, ih, (one_mul 1).symm⟩

/-- Inverses of elements of Schubert pieces. -/
lemma inv_mem_schubertPiece {w : List I} {g : D.MinimalKacMoodyGroup ℚ}
    (hg : g ∈ schubertPiece D w) : g⁻¹ ∈ schubertPiece D w.reverse := by
  induction w generalizing g with
  | nil => exact inv_mem hg
  | cons i w ih =>
    obtain ⟨p, hp, g, hg, rfl⟩ := hg
    rw [mul_inv_rev, List.reverse_cons]
    exact mul_mem_schubertPiece (ih hg) ⟨p⁻¹, inv_mem hp, 1, one_mem _, (mul_one _).symm⟩

/-- The Schubert pieces exhaust the group. -/
lemma exists_mem_schubertPiece (g : D.MinimalKacMoodyGroup ℚ) : ∃ w, g ∈ schubertPiece D w := by
  induction g using MinimalKacMoody.induction_on with
  | torus t => exact ⟨[], Subgroup.mem_sup_left ⟨t, rfl⟩⟩
  | rootHom s i a =>
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact ⟨[], action_mem_borel.1 (positiveGroup_le_borel
        (action_rootHom (D := D) 1 i a ▸ rootElt_mem_positiveGroup i a))⟩
    · exact ⟨[i], _, Subgroup.mem_sup_right ⟨a, rfl⟩, 1, one_mem _, (mul_one _).symm⟩
  | mul g h hg hh =>
    obtain ⟨w, hw⟩ := hg
    obtain ⟨w', hw'⟩ := hh
    exact ⟨w ++ w', mul_mem_schubertPiece hw hw'⟩

end Piece

/-- The matrix entry of an integrable lattice, as a regular function. -/
def entry (M : IntegrableLattice D) (b b' : M.basis) : regularFunctions D :=
  ⟨fun g ↦ MinimalKacMoody.rep ℚ M g (single b 1) b', Subring.subset_closure ⟨M, b, b', rfl⟩⟩

omit [DecidableEq I] in
/-- A subring that contains all matrix entries contains all regular functions. -/
lemma mem_of_regularFunctions {K : Subring (D.MinimalKacMoodyGroup ℚ → ℚ)}
    (h : ∀ (M : IntegrableLattice D) (b b' : M.basis), (entry M b b').1 ∈ K)
    (f : regularFunctions D) : f.1 ∈ K := by
  refine (Subring.closure_le (t := K)).2 ?_ f.2
  rintro _ ⟨M, b, b', rfl⟩
  exact h M b b'

omit [DecidableEq I] in
/-- The regular functions are integral at the identity. -/
lemma exists_apply_one (f : regularFunctions D) : ∃ n : ℤ, f.1 1 = n := by
  have h := mem_of_regularFunctions (K := (Int.castRingHom ℚ).range.comap (Pi.evalRingHom _ 1))
    (fun M b b' ↦ ?_) f
  · obtain ⟨n, hn⟩ := h
    exact ⟨n, hn.symm⟩
  · classical
    change MinimalKacMoody.rep ℚ M 1 (single b 1) b' ∈ (Int.castRingHom ℚ).range
    rw [map_one, Module.End.one_apply, single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]

/-- The values of a regular function at products of elements of two Schubert pieces. -/
theorem exists_apply_mul (f : regularFunctions D) (w w' : List I) :
    ∃ t : regularFunctions D ⊗[ℤ] regularFunctions D, ∀ g ∈ schubertPiece D w,
      ∀ h ∈ schubertPiece D w', evalPair (regularFunctions D) (regularFunctions D) g h t =
        f.1 (g * h) := by
  let θ : regularFunctions D ⊗[ℤ] regularFunctions D →+*
      (schubertPiece D w × schubertPiece D w' → ℚ) :=
    RingHom.pi fun p ↦ evalPair (regularFunctions D) (regularFunctions D) p.1 p.2
  let m : (D.MinimalKacMoodyGroup ℚ → ℚ) →+* (schubertPiece D w × schubertPiece D w' → ℚ) :=
    RingHom.pi fun p ↦ Pi.evalRingHom _ (p.1.1 * p.2.1)
  have h := mem_of_regularFunctions (K := θ.range.comap m) (fun M b b' ↦ ?_) f
  · obtain ⟨t, ht⟩ := h
    exact ⟨t, fun g hg h hh ↦ congrFun ht (⟨g, hg⟩, ⟨h, hh⟩)⟩
  · obtain ⟨N, hN, c₀, S, a, ha⟩ := exists_isTame M b b' (w ++ w')
    have h1 (c : N.basis) : m (entry N c₀ c).1 ∈ θ.range := by
      have hfin := hN.finite_between w w' c₀ c
      refine ⟨∑ e ∈ hfin.toFinset, entry N e c ⊗ₜ entry N c₀ e, funext fun p ↦ ?_⟩
      change evalPair _ _ _ _ (∑ e ∈ hfin.toFinset, entry N e c ⊗ₜ entry N c₀ e) =
        MinimalKacMoody.rep ℚ N (p.1.1 * p.2.1) (single c₀ 1) c
      rw [map_sum, rep_mul_apply]
      refine Finset.sum_congr_of_eq_on_inter (fun e _ he ↦ ?_) (fun e he he' ↦ ?_) fun e _ _ ↦
        (evalPair_tmul _ _ _ _).trans (mul_comm _ _)
      · exact (evalPair_tmul _ _ _ _).trans
          ((congrArg (_ * ·) (notMem_support_iff.1 he)).trans (mul_zero _))
      · by_contra h
        exact he' (hfin.mem_toFinset.2
          ⟨⟨_, p.2.2, left_ne_zero_of_mul h⟩, _, p.1.2, right_ne_zero_of_mul h⟩)
    have h2 : m (entry M b b').1 = ∑ c ∈ S, a c • m (entry N c₀ c).1 := funext fun p ↦ by
      rw [Finset.sum_apply]
      refine (ha _ (mul_mem_schubertPiece p.1.2 p.2.2)).trans (Finset.sum_congr rfl fun c _ ↦ ?_)
      exact (zsmul_eq_mul _ _).symm
    exact (congrArg (· ∈ θ.range) h2).mpr (sum_mem fun c _ ↦ zsmul_mem (h1 c) _)

/-- The values of a regular function at inverses of elements of a Schubert piece. -/
theorem exists_apply_inv (f : regularFunctions D) (w : List I) :
    ∃ f' : regularFunctions D, ∀ g ∈ schubertPiece D w, f'.1 g = f.1 g⁻¹ := by
  let θ : regularFunctions D →+* (schubertPiece D w → ℚ) :=
    RingHom.pi fun p ↦ (Pi.evalRingHom _ p.1).comp (regularFunctions D).subtype
  let m : (D.MinimalKacMoodyGroup ℚ → ℚ) →+* (schubertPiece D w → ℚ) :=
    RingHom.pi fun p ↦ Pi.evalRingHom _ p.1⁻¹
  have h := mem_of_regularFunctions (K := θ.range.comap m) (fun M b b' ↦ ?_) f
  · obtain ⟨f', hf'⟩ := h
    exact ⟨f', fun g hg ↦ congrFun hf' ⟨g, hg⟩⟩
  · obtain ⟨N, hN, c₀, S, a, ha⟩ := exists_isTame M b b' w.reverse
    have h1 (c : N.basis) : m (entry N c₀ c).1 ∈ θ.range := by
      obtain ⟨N', e, e', he⟩ := hN.exists_inv c₀ c
      exact ⟨entry N' e e', funext fun p ↦ (he p.1).symm⟩
    have h2 : m (entry M b b').1 = ∑ c ∈ S, a c • m (entry N c₀ c).1 := funext fun p ↦ by
      rw [Finset.sum_apply]
      refine (ha _ (inv_mem_schubertPiece p.2)).trans (Finset.sum_congr rfl fun c _ ↦ ?_)
      exact (zsmul_eq_mul _ _).symm
    exact (congrArg (· ∈ θ.range) h2).mpr (sum_mem fun c _ ↦ zsmul_mem (h1 c) _)

end ComplementaryLemmas.KacMoodyGroup
