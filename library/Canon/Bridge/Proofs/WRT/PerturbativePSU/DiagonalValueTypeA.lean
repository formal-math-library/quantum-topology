/-
The root lattice colour of type `A` at a prime level on a link with diagonal linking.
-/
import Canon.Bridge.Proofs.QuantumLie.LevelFolding
import Canon.Bridge.Proofs.QuantumLie.LevelFoldingTypeA
import Canon.Bridge.Proofs.WRT.PerturbativePSU.DiagonalValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The `PSU(n)` value of a link with diagonal linking

At a prime `p` above `n` the colour whose coefficients are the quantum dimensions of the root
weights of the alcove gives, through the folded values of a braid of the link and of the two
curls, the normalised value as a quotient of box sums in the coordinates `ρ + ∑ a j h_j`.

## Main results

* `Canon.SpatialFramedLink.IsKirbyColourValue.jacobiSym_pow_mul_eq_boxSum_div_typeA`
-/

noncomputable section

open Finset CyclotomicAdic OhtsukiGauss

namespace Canon.SpatialFramedLink

open CartanDatum LusztigSpecialisation Matrix

variable {m p : ℕ} [NeZero m] [hp : Fact p.Prime]

/-- **The value of the root lattice colour with diagonal linking.**  Here `G` and `G' ε` are
functions with the values at dominant weights, the invariance and the vanishing of the folded
value of a braid with closure the link, resp. of the curl of sign `ε`. -/
theorem IsKirbyColourValue.jacobiSym_pow_mul_eq_boxSum_div_typeA (hmp : m + 1 < p)
    {Ω : CartanDatum.Colour (Fin m) ℂ}
    [DecidablePred fun w : Fin m → ℕ => (fun i => (w i : ℤ)) ∈ (typeA m).fundamentalAlcove p ∧
      (fun i => (w i : ℤ)) ∈ LinearMap.range (typeA m).weightLattice.rootHom]
    (hΩ : ∀ w, Ω w = if (fun i => (w i : ℤ)) ∈ (typeA m).fundamentalAlcove p ∧
        (fun i => (w i : ℤ)) ∈ LinearMap.range (typeA m).weightLattice.rootHom
      then (typeA m).weylQuantumDimension
        ((typeA m).quantumParameter ((typeA m).kirbyLevelRoot p)) w else 0)
    {F : SpatialFramedLink} {g : Fin F.numComponents → ℤ}
    (hgd : F.linkingMatrix = Matrix.diagonal g) (hg : ∀ i, (g i : ZMod p) ≠ 0) {v : ℂ}
    (hv : F.IsKirbyColourValue (typeA m) ((typeA m).kirbyLevelRoot p) Ω v) {k : ℕ}
    {β : BraidGroup k} {f : Fin k → Fin F.numComponents} (hl : β.IsLabelledClosure F f)
    {G : (Fin F.numComponents → Fin m → ℤ) → ℂ} {G' : ℤˣ → (Unit → Fin m → ℤ) → ℂ}
    (hG : ∀ (h : Fin F.numComponents → Fin m → ℕ) (x : ℂ),
      IsColouredInvariant (typeA m) ((typeA m).quantumParameter ((typeA m).kirbyLevelRoot p))
          ((typeA m).rMatrixRoot ((typeA m).kirbyLevelRoot p))
          (fun j => WeylModule (typeA m) ((typeA m).quantumParameter ((typeA m).kirbyLevelRoot p))
            (h j)) β f x →
        (∏ j, (typeA m).weylQuantumDimension
            ((typeA m).quantumParameter ((typeA m).kirbyLevelRoot p)) (h j)) * x =
          G fun j => (fun i => (h j i : ℤ)) + (typeA m).weylVector)
    (hGW : ∀ y z : Fin F.numComponents → Fin m → ℤ,
      (∀ j, ∃ w ∈ (typeA m).weightLattice.weylGroup,
        z j - w (y j) ∈ (typeA m).trivialWeights ((typeA m).levelRoot p)) → G z = G y)
    (hG0 : ∀ (y : Fin F.numComponents → Fin m → ℤ) (j : Fin F.numComponents),
      (∀ x, (typeA m).alternatingCharacter ((typeA m).levelRoot p) x (y j) = 0) → G y = 0)
    (hG' : ∀ (ε : ℤˣ) (h : Unit → Fin m → ℕ) (x : ℂ),
      IsColouredInvariant (typeA m) ((typeA m).quantumParameter ((typeA m).kirbyLevelRoot p))
          ((typeA m).rMatrixRoot ((typeA m).kirbyLevelRoot p))
          (fun j => WeylModule (typeA m) ((typeA m).quantumParameter ((typeA m).kirbyLevelRoot p))
            (h j)) (BraidGroup.σ (n := 2) 0 ^ (ε : ℤ)) (fun _ => ()) x →
        (∏ j, (typeA m).weylQuantumDimension
            ((typeA m).quantumParameter ((typeA m).kirbyLevelRoot p)) (h j)) * x =
          G' ε fun j => (fun i => (h j i : ℤ)) + (typeA m).weylVector)
    (hGW' : ∀ (ε : ℤˣ) (y z : Unit → Fin m → ℤ),
      (∀ j, ∃ w ∈ (typeA m).weightLattice.weylGroup,
        z j - w (y j) ∈ (typeA m).trivialWeights ((typeA m).levelRoot p)) → G' ε z = G' ε y)
    (hG0' : ∀ (ε : ℤˣ) (y : Unit → Fin m → ℤ) (j : Unit),
      (∀ x, (typeA m).alternatingCharacter ((typeA m).levelRoot p) x (y j) = 0) → G' ε y = 0)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    (jacobiSym ((∏ i, g i).natAbs : ℤ) p : ℂ) ^ m * v =
      boxSum hζ (fun x : Fin F.numComponents × Fin m => g x.1 * ((x.2 : ℕ) + 2).choose 2)
          (fun x => g x.1 * ((x.2 : ℕ) + 2).choose 2)
          (fun a => character hζ
              ((-∑ x, (g x.1 * ((x.2 : ℕ) + 2).choose 2 * a x ^ 2 +
                g x.1 * ((x.2 : ℕ) + 2).choose 2 * a x) : ℤ) : ZMod p) *
            G fun i => (typeA m).weylVector + (typeA m).weightLattice.rootHom
              (Finsupp.equivFunOnFinite.symm (TypeA.boxMatrix m *ᵥ fun j => a (i, j)))) /
        ∏ i, boxSum hζ (fun x : Unit × Fin m => (g i).sign * ((x.2 : ℕ) + 2).choose 2)
          (fun x => (g i).sign * ((x.2 : ℕ) + 2).choose 2)
          (fun a => character hζ
              ((-∑ x, ((g i).sign * ((x.2 : ℕ) + 2).choose 2 * a x ^ 2 +
                (g i).sign * ((x.2 : ℕ) + 2).choose 2 * a x) : ℤ) : ZMod p) *
            G' (if 0 < g i then 1 else -1) fun u => (typeA m).weylVector +
              (typeA m).weightLattice.rootHom
                (Finsupp.equivFunOnFinite.symm (TypeA.boxMatrix m *ᵥ fun j => a (u, j)))) := by
  classical
  have hD : (typeA m).IsNormalisedSimple := TypeA.isNormalisedSimple
  have hfin := hD.1.1
  let P : (Fin m → ℕ) → Prop := fun w => (fun i => (w i : ℤ)) ∈ (typeA m).fundamentalAlcove p ∧
    (fun i => (w i : ℤ)) ∈ LinearMap.range (typeA m).weightLattice.rootHom
  let _ : Fintype {w // P w} :=
    ((hD.1.finite_natCast_mem_fundamentalAlcove p).subset fun w (hw : P w) => hw.1).fintype
  have hW : (Nat.card (typeA m).weightLattice.weylGroup : ℂ) ≠ 0 := by
    have := hfin.finite_weightLattice_weylGroup
    exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hT : ∀ j : Fin m, (((((j : ℕ) + 2).choose 2 : ℕ) : ℤ) : ZMod p) ≠ 0 := fun j h => by
    have hd : p ∣ ((j : ℕ) + 1) * ((j : ℕ) + 2) := by
      rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff] at h
      refine (Nat.dvd_trans h (Dvd.intro_left 2 ?_))
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
      simp [mul_comm]
    rcases hp.out.dvd_mul.1 hd with h' | h' <;>
    · have := Nat.le_of_dvd (by omega) h'
      have := j.isLt
      omega
  -- a sum over the support is one over the root weights of the alcove
  have hsum : ∀ {J : Type} [Fintype J] [DecidableEq J] (G : (J → Fin m → ℤ) → ℂ),
      (∀ h : J → Fin m → ℕ, (∀ j, P (h j)) → ∃ x : ℂ, (∏ j, (typeA m).weylQuantumDimension
          ((typeA m).quantumParameter ((typeA m).kirbyLevelRoot p)) (h j)) * x =
            G fun j => (fun i => (h j i : ℤ)) + (typeA m).weylVector) →
        ∑ h ∈ Fintype.piFinset fun _ : J => Ω.support,
            G (fun j => (fun i => (h j i : ℤ)) + (typeA m).weylVector) =
          ∑ h : J → {w // P w}, G fun j => (fun i => ((h j).1 i : ℤ)) + (typeA m).weylVector := by
    intro J _ _ G hx
    symm
    refine sum_bij_ne_zero (fun h _ _ j => (h j).1) (fun h _ hne => ?_)
      (fun h _ _ h' _ _ e => funext fun j => Subtype.ext (congrFun e j)) (fun h hh hne => ?_)
      fun h _ _ => rfl
    · obtain ⟨x, hx⟩ := hx (fun j => (h j).1) fun j => (h j).2
      rw [← hx] at hne
      simp only [Fintype.mem_piFinset, Finsupp.mem_support_iff]
      intro j
      rw [hΩ, if_pos (h j).2]
      exact prod_ne_zero_iff.1 (left_ne_zero_of_mul hne) j (mem_univ j)
    · simp only [Fintype.mem_piFinset, Finsupp.mem_support_iff] at hh
      exact ⟨fun j => ⟨h j, by_contra fun hP => hh j (by rw [hΩ, if_neg hP])⟩, mem_univ _, hne, rfl⟩
  have hfix : ∀ q, f (BraidGroup.toPerm β q) = f q := fun q =>
    (hl.apply_eq_iff _ q).2 (Equiv.Perm.SameCycle.refl _ _).apply_left
  have hdim : ∀ {J : Type} [Fintype J] [DecidableEq J] {h : J → Fin m → ℕ},
      h ∈ Fintype.piFinset (fun _ : J => Ω.support) → ∏ j, Ω (h j) =
        ∏ j, (typeA m).weylQuantumDimension
          ((typeA m).quantumParameter ((typeA m).kirbyLevelRoot p)) (h j) := by
    intro J _ _ h hh
    refine prod_congr rfl fun j _ => ?_
    have := Finsupp.mem_support_iff.1 (Fintype.mem_piFinset.1 hh j)
    rw [hΩ] at this ⊢
    split_ifs at this with hP
    · exact if_pos hP
    · exact absurd rfl this
  have hbox := fun {J : Type} [Fintype J] [DecidableEq J] =>
    hD.card_pow_mul_sum_alcove_root (fun _ => rfl) (ℓ := p)
      (TypeA.isCoprime_det_boxMatrix hp.out (show m < p by omega)) (J := J)
  conv_lhs => rw [← Fintype.card_fin m]
  refine hv.jacobiSym_pow_mul_eq_boxSum_div hζ (by have := NeZero.pos m; omega) hgd hg hT
    (shift := fun w => (fun i => (w i : ℤ)) + (typeA m).weylVector)
    (pt := fun a => (typeA m).weylVector + (typeA m).weightLattice.rootHom
      (Finsupp.equivFunOnFinite.symm (TypeA.boxMatrix m *ᵥ a))) hW ?_ ?_ ?_ fun ε => ?_
  · intro h hh x hx
    rw [hdim hh]
    exact hG h x (hx.isColouredInvariant_of_single hl)
  · rw [hsum G fun h _ =>
      let ⟨x, hx⟩ := exists_isColouredInvariant_weylModule (k := ℂ) h hfin
        (hfin.rMatrixRoot_pow _) β f hfix
      ⟨x, hG h x hx⟩]
    exact hbox G hGW hG0
  · intro ε h hh x hx
    rw [hdim hh]
    exact hG' ε h x hx
  · rw [hsum (G' ε) fun h _ =>
      let ⟨x, hx⟩ := exists_isColouredInvariant_weylModule (k := ℂ) h hfin
        (hfin.rMatrixRoot_pow _) (BraidGroup.σ (n := 2) 0 ^ (ε : ℤ)) (fun _ => ()) fun _ => rfl
      ⟨x, hG' ε h x hx⟩]
    simpa using hbox (G' ε) (hGW' ε) (hG0' ε)

end Canon.SpatialFramedLink

end
