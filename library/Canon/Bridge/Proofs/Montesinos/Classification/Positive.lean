/-
The invariants of rows of positive excess from their groups and shadow sums.
-/
import Canon.Bridge.Proofs.Montesinos.Classification.Projection
import Canon.Bridge.Proofs.Montesinos.Classification.Residue
import Canon.Bridge.Proofs.Montesinos.Classification.Turned
import Canon.Lemmas.Montesinos.FractList

/-!
# Rows of positive excess

Two rows with all denominators at least two, one of positive excess, whose closed rows are
Reidemeister equivalent have equal excess and Euler number, and their classes modulo one agree up
to a dihedral symmetry.

## Main results

* `Montesinos.invariants_eq_of_excess_pos`
-/

noncomputable section

open Diagram (RowGroup closedRow montesinosOfRat)
open Diagram.RowGroup (top twist parity oddInvolutions)
open FibredBoundary (turningSum)
open PolygonPlane (cycleCoxeter)

namespace Montesinos

/-- A row is not empty and has no zero when its denominators are at least two. -/
theorem ne_zero_of_two_le_den {r : List ℚ} (hr : ∀ x ∈ r, 2 ≤ x.den) : ∀ x ∈ r, x ≠ 0 :=
  fun x hx h => by have := hr x hx; simp [h] at this

/-- Reidemeister equivalent rows have groups isomorphic compatibly with all shadow sums. -/
theorem exists_isRowEquiv {e e' : ℤ} {r r' : List ℚ} (hr : r ≠ []) (hr' : r' ≠ [])
    (hden : ∀ x ∈ r, 2 ≤ x.den) (hden' : ∀ x ∈ r', 2 ≤ x.den)
    (h : (montesinosOfRat e r).toUnoriented.ReidemeisterEquiv
      (montesinosOfRat e' r').toUnoriented) :
    ∃ (l l' : List (List ℤ)) (hc : 0 < (rowValues e r).length)
      (hc' : 0 < (rowValues e' r').length)
      (C₀ : (closedRow l).toUnoriented.Colouring (oddInvolutions (rowValues e r)))
      (C₁ : (closedRow l').toUnoriented.Colouring (oddInvolutions (rowValues e' r')))
      (f : RowGroup (rowValues e' r') ≃* RowGroup (rowValues e r)),
      IsRowEquiv (hc := hc) (hc' := hc') C₀ C₁ f := by
  obtain ⟨l, hl, hv, hc, hfirst, hfin⟩ :=
    Diagram.exists_row_montesinosOfRat e hr (ne_zero_of_two_le_den hden)
  obtain ⟨l', hl', hv', hc', hfirst', hfin'⟩ :=
    Diagram.exists_row_montesinosOfRat e' hr' (ne_zero_of_two_le_den hden')
  obtain ⟨C₀, h₀⟩ := Diagram.exists_universalRowColouring hv hc hfirst hfin
  obtain ⟨C₁, h₁⟩ := Diagram.exists_universalRowColouring hv' hc' hfirst' hfin'
  rw [hl, hl'] at h
  obtain ⟨f, hf, hvalue⟩ := Diagram.exists_rowGroup_equiv h₁ h₀ h.symm
  exact ⟨l, l', hc, hc', C₀, C₁, f, h₀, h₁, hv.length_eq, hv'.length_eq, hf,
    fun _ ρ hρ hρf => hvalue _ ρ hρ hρf⟩

variable {e e' : ℤ} {r r' : List ℚ} [NeZero r.length] [NeZero r'.length] {hr : 3 ≤ r.length}
  {hr' : 3 ≤ r'.length} {hden : ∀ i, 2 ≤ denominator r i} {hden' : ∀ i, 2 ≤ denominator r' i}
  {π : RowGroup (rowValues e r) →* (cycleCoxeter hr (denominator r) hden).Group}
  {π' : RowGroup (rowValues e' r') →* (cycleCoxeter hr' (denominator r') hden').Group}

/-- A lift of a conjugated side lies in the conjugate of its top times the twist. -/
theorem IsRowProjection.exists_eq_conj (hπ : IsRowProjection π) (hπ' : IsRowProjection π')
    {f : RowGroup (rowValues e' r') ≃* RowGroup (rowValues e r)}
    {g : (cycleCoxeter hr' (denominator r') hden').Group ≃*
      (cycleCoxeter hr (denominator r) hden).Group} (hg : ∀ x, g (π' x) = π (f x))
    {X : RowGroup (rowValues e r)} {i : Fin (rowValues e' r').length}
    {j : Fin (rowValues e r).length}
    (he : g ((cycleCoxeter hr' (denominator r') hden').simple ((i : ℕ) : ZMod r'.length)) =
      π X * (cycleCoxeter hr (denominator r) hden).simple ((j : ℕ) : ZMod r.length) * (π X)⁻¹) :
    ∃ m : ℤ, f (top i) = X * top j * X⁻¹ * twist _ ^ m := by
  have hk : (X * top j * X⁻¹)⁻¹ * f (top i) ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, ← hg, hπ'.top_eq, he, map_inv, map_mul, map_mul, map_inv,
      hπ.top_eq, inv_mul_cancel]
  obtain ⟨m, hm⟩ := hπ.ker_le hk
  exact ⟨m, by rw [show twist (rowValues e r) ^ m = _ from hm, mul_inv_cancel_left]⟩

/-- **Positive excess.** -/
theorem invariants_eq_of_excess_pos {e e' : ℤ} {r r' : List ℚ} (hr : 3 ≤ r.length)
    (hr' : 3 ≤ r'.length) (hden : ∀ x ∈ r, 2 ≤ x.den) (hden' : ∀ x ∈ r', 2 ≤ x.den)
    (hA : 0 < hyperbolicExcess r)
    (h : (montesinosOfRat e r).toUnoriented.ReidemeisterEquiv
      (montesinosOfRat e' r').toUnoriented) :
    r.length = r'.length ∧ (e : ℚ) + r.sum = (e' : ℚ) + r'.sum ∧
      ((r.map Int.fract).IsRotated (r'.map Int.fract) ∨
        (r.map Int.fract).reverse.IsRotated (r'.map Int.fract)) := by
  have hne : r ≠ [] := fun e₁ => by simp [e₁] at hr
  have hne' : r' ≠ [] := fun e₁ => by simp [e₁] at hr'
  have : NeZero r.length := ⟨by omega⟩
  have : NeZero r'.length := ⟨by omega⟩
  have hd := two_le_denominator hden
  have hd' := two_le_denominator hden'
  obtain ⟨π, hπ⟩ := exists_rowProjection e (hr := hr) (hden := hd)
  obtain ⟨π', hπ'⟩ := exists_rowProjection e' (hr := hr') (hden := hd')
  obtain ⟨l, l', hc, hc', C₀, C₁, f, hf⟩ := exists_isRowEquiv hne hne' hden hden' h
  obtain ⟨hle, hE, hinj, κ, n, hn, hq, L, L', P, P', q, q', a, hcommon, hch, hqv, hch', hq', hL,
    hL',
    ha, htw, hT, hT'⟩ := exists_transported_standard hπ hπ' hA hf
  obtain ⟨_, _, _, _, _, _, f', hf'⟩ := exists_isRowEquiv hne' hne hden' hden h.symm
  have hAA : hyperbolicExcess r' = hyperbolicExcess r :=
    le_antisymm (exists_transported_standard hπ' hπ (hA.trans_le hle) hf').1 hle
  obtain ⟨g, hg⟩ := exists_quotient_equiv hπ hπ' f ha htw
  have habs : |turningSum (rowValues e' r').length L' P' q' FibredBoundary.infinity| =
      hyperbolicExcess r := by
    rw [hT']
    rcases ha with e₁ | e₁ <;> simp [e₁, abs_of_pos hA]
  obtain ⟨hlen, w, s, hs⟩ := exists_conjugacy hπ hπ' hA hAA hn hq hcommon f hf.parity_eq g hg hch'
    hq' hL' habs
  obtain ⟨X, rfl⟩ := hπ.surjective w
  refine ⟨hlen.symm, by exact_mod_cast hE.symm, ?_⟩
  rw [length_rowValues] at hch hch' hT hT'
  have hv : ∀ {e : ℤ} {r : List ℚ} [NeZero r.length] {q : ℕ → ℕ},
      (∀ j : Fin (rowValues e r).length, (q j : ℤ) = (rowValues e r)[j].2) →
        ∀ i : ZMod r.length, q i.val = denominator r i := fun {e r} _ {q} hq i => by
    have e₁ := hq ⟨i.val, i.val_lt.trans (by simp)⟩
    rw [Fin.getElem_fin, getElem_rowValues i.val_lt] at e₁
    change (q i.val : ℤ) = ((r[i.val]'i.val_lt).den : ℤ) at e₁
    rw [denominator, List.getD_eq_getElem _ _ i.val_lt]
    exact_mod_cast e₁
  have ht : IsTurnedChain f g π π' hn ⟨_, hq⟩ L L' P P' q q' :=
    ⟨hπ, hπ', hg, hch, hch', hL, hL', hv hqv, hv hq'⟩
  have hs1 : paritySign (rowValues e r) X = 1 ∨ paritySign (rowValues e r) X = -1 := by
    unfold paritySign
    split <;> simp
  -- the tops of the second row, below, seen at a cut and at the next one
  let cut : ZMod r.length → Fin (rowValues e r).length := fun u => ⟨u.val, u.val_lt.trans (by simp)⟩
  let cut' : ZMod r.length → Fin (rowValues e' r').length := fun i =>
    ⟨i.val, (i.val_lt.trans_eq hlen.symm).trans (by simp)⟩
  have hcut : ∀ u : ZMod r.length, ((cut u : ℕ) : ZMod r.length) = u ∧
      ((Diagram.rowSucc _ (cut u) : ℕ) : ZMod r.length) = u + 1 := fun u => by
    refine ⟨ZMod.natCast_zmod_val u, ?_⟩
    simp only [Diagram.rowSucc, cut, length_rowValues]
    rw [Nat.mod_eq_of_lt (by have := u.val_lt; omega)]
    simp
  have hcut' : ∀ i : ZMod r.length,
      ((Diagram.rowSucc _ (cut' i) : ℕ) : ZMod r'.length) = ((i.val + 1 : ℕ) : ZMod r'.length) :=
    fun i => by
    simp only [Diagram.rowSucc, cut', length_rowValues]
    rw [Nat.mod_eq_of_lt (by have := i.val_lt.trans_eq hlen.symm; omega)]
  have hden₂ : ∀ (i : ZMod r.length) (u : ZMod r.length),
      denominator r u = denominator r' (i.val : ZMod r'.length) →
        (rowValues e' r')[cut' i].2 = (rowValues e r)[cut u].2 ∧
        (r'[i.val]'(i.val_lt.trans_eq hlen.symm)).den = (r[u.val]'u.val_lt).den ∧
        (rowValues e' r')[cut' i].1 = (r'[i.val]'(i.val_lt.trans_eq hlen.symm)).num ∧
        (rowValues e r)[cut u].1 = (r[u.val]'u.val_lt).num ∧
        (rowValues e r)[cut u].2 = ((r[u.val]'u.val_lt).den : ℤ) := fun i u e₁ => by
    have hi := i.val_lt.trans_eq hlen.symm
    rw [denominator, denominator, List.getD_eq_getElem _ _ u.val_lt,
      ZMod.val_natCast_of_lt hi, List.getD_eq_getElem _ _ hi] at e₁
    simp only [cut, cut', Fin.getElem_fin, getElem_rowValues hi, getElem_rowValues u.val_lt]
    exact ⟨by rw [e₁], e₁.symm, trivial, trivial, trivial⟩
  rcases hs with hs | hs
  · have hsign := sign_eq_of_rotate ht hlen hs hA.ne' hT hT'
    refine Or.inl (isRotated_map_fract (k := r.length) rfl hlen s fun i => ?_)
    have hu := (hs i.val).2
    rw [ZMod.natCast_zmod_val] at hu
    obtain ⟨h2, hd₁, hp', hp, hd₂⟩ := hden₂ i (s + i) hu
    refine ⟨hd₁, ?_⟩
    have hmod := modEq_of_conj f htw hinj (X := X) h2
      (hπ.exists_eq_conj hπ' hg (i := cut' i) (by
        rw [(hs _).1, (hcut (s + i)).1]; simp [cut']))
      (hπ.exists_eq_conj hπ' hg (i := Diagram.rowSucc _ (cut' i)) (by
        rw [hcut', (hs _).1, (hcut (s + i)).2]; simp [add_assoc]))
    rw [hp', hp, hd₂, hsign] at hmod
    rcases hs1 with e₁ | e₁ <;> simp only [paritySign] at e₁ hmod <;> rw [e₁] at hmod
    · simpa using hmod
    · simpa using hmod.neg
  · have hsign := sign_eq_of_reflect ht hlen hs hA.ne' hT hT'
    refine Or.inr (isRotated_reverse_map_fract (k := r.length) rfl hlen s fun i => ?_)
    have hu := (hs i.val).2
    rw [ZMod.natCast_zmod_val] at hu
    obtain ⟨h2, hd₁, hp', hp, hd₂⟩ := hden₂ i (s - i - 1) hu
    refine ⟨hd₁, ?_⟩
    have hmod := modEq_of_conj_swap f htw hinj (X := X) h2
      (hπ.exists_eq_conj hπ' hg (i := cut' i) (by
        rw [(hs _).1, (hcut (s - i - 1)).2, sub_add_cancel]; simp [cut']))
      (hπ.exists_eq_conj hπ' hg (i := Diagram.rowSucc _ (cut' i)) (by
        rw [hcut', (hs _).1, (hcut (s - i - 1)).1]; simp [sub_sub]))
    rw [hp', hp, hd₂, hsign] at hmod
    rcases hs1 with e₁ | e₁ <;> simp only [paritySign] at e₁ hmod <;> rw [e₁] at hmod
    · simpa using hmod.neg
    · simpa using hmod

end Montesinos

end
