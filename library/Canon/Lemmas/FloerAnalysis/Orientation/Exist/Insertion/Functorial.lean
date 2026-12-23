/-
An insertion keeps relative signs.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Framing

/-!
# Relative signs after an insertion

The framings that two framings `f` and `g` give after an insertion, or any field that carries one
operator to another, are compared by the matrix that compares `f` and `g`, since `M` carries the solutions for the one to those for the
other, with no value on the new coordinates.  So the sign of an insertion relative to one
orientation does not depend on the framing.

## Main definitions

* `FloerAnalysis.Orientation.IsLift`: a border read through an insertion.

## Main results

* `FloerAnalysis.Orientation.IsZeroMap.relSign_sphereSumBorder`: relative signs are kept.
* `FloerAnalysis.Orientation.IsInsertion.relSign_sphereSumBorder`: relative signs are kept.
* `FloerAnalysis.Orientation.IsInsertion.mul_eq_of_isLift`: the sign of the insertion.
-/

open Set HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- The forms `Q` on sections read the equations of `f` through `M`. -/
structure IsLift (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f : StripBorder d)
    (Q : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ) : Prop where
  mem : ∀ i, (fun u => Q u i) ∈ stripForms d
  eq : ∀ ξ ∈ stripSections d, Q (fun q => M q (ξ q)) = f.Q ξ

namespace IsZeroMap

variable {n : ℕ} {D D' : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
  {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : Fin n → ℝ × ℝ}
  {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ}

set_option maxHeartbeats 800000 in
-- the comparison matrices are large terms
/-- **Relative signs are kept.** -/
theorem relSign_sphereSumBorder (h : IsZeroMap D D' M p v)
    (hlin : IsLinearMap ℝ fun u : sectionSubmodule d => D u)
    (hlin' : IsLinearMap ℝ fun u : sectionSubmodule d => D' u) {f g : StripBorder d}
    (hf : f.IsFraming D (stripSections d) (stripTargets d) (stripForms d))
    (hg : g.IsFraming D (stripSections d) (stripTargets d) (stripForms d))
    {Qf : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ} (hQf : IsLift M f Qf)
    {Qg : (ℝ × ℝ → Fin d → ℂ) → Fin g.n → ℝ} (hQg : IsLift M g Qg)
    (hF : (StripRep.sphereSumBorder f M Qf p v).IsFraming D' (stripSections d) (stripTargets d)
      (stripForms d))
    (hG : (StripRep.sphereSumBorder g M Qg p v).IsFraming D' (stripSections d) (stripTargets d)
      (stripForms d)) :
    relSign D' (stripSections d) (stripTargets d) (stripForms d)
        (StripRep.sphereSumBorder f M Qf p v) (StripRep.sphereSumBorder g M Qg p v) =
      relSign D (stripSections d) (stripTargets d) (stripForms d) f g := by
  replace hf : f.IsFraming D (sectionSubmodule d) (targetSubmodule d)
      (stripForms d) := hf
  replace hg : g.IsFraming D (sectionSubmodule d) (targetSubmodule d)
      (stripForms d) := hg
  have hidx := hf.index_eq hlin hg
  let f' : StripBorder d := ⟨f.m, f.n, fun j => fieldMul M (f.ψ j), Qf, f.M⟩
  let g' : StripBorder d := ⟨g.m, g.n, fun j => fieldMul M (g.ψ j), Qg, g.M⟩
  let c : StripBorder d := Border.ofComplex id 0 n Fin.elim0 (fun ξ k => v k (ξ (p k))) 0
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = f.m + g.m := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = f.n + g.m := ⟨_, rfl⟩
  have hμg : μ = g.m + f.m := by omega
  have hνg : ν = g.n + f.m := by omega
  have hG' : (g'.append c).IsFraming D' (sectionSubmodule d)
      (targetSubmodule d) (stripForms d) := hG
  have hF' : (f'.append c).IsFraming D' (sectionSubmodule d)
      (targetSubmodule d) (stripForms d) := hF
  have hpad : Border.IsFraming (Border.append (⟨μ, ν, g'.padψ μ, g'.padQ ν, g'.padM μ ν⟩ :
      StripBorder d) c) D' (sectionSubmodule d) (targetSubmodule d)
      (stripForms d) :=
    stabilise_eq_pad' g' hμg hνg ▸ isFraming_stabilise_append zero_mem_stripForms hG' f.m
  have hsign : relSign D' (sectionSubmodule d : Set _) (targetSubmodule d)
      (stripForms d) (f'.append c) (g'.append c) = (SignType.sign (appendMinor D'
        (sectionSubmodule d : Set _) (f'.padψ μ) (g'.padψ μ) (f'.padQ ν) (g'.padQ ν)
        (f'.padM μ ν) (g'.padM μ ν) c).det : ℤ) := by
    rw [relSign_append_eq_minor hlin' zero_mem_stripForms hF' hG' (a := g.m) (b := f.m) hμ hν
      hμg hνg]
    have : Even ((g.m + f.m) * (0 * 2 + n * 2)) := Even.mul_left ⟨n, by ring⟩ _
    rw [show c.m + c.n = 0 * 2 + n * 2 from rfl, this.neg_one_pow, one_mul]
  show relSign D' (sectionSubmodule d : Set _) (targetSubmodule d)
    (stripForms d) (f'.append c) (g'.append c) = relSign D
      (sectionSubmodule d : Set _) (targetSubmodule d) (stripForms d) f g
  rw [hsign, relSign_eq hlin hf hg hμ hν hμg hνg]
  refine congrArg (fun A : Matrix (Fin μ ⊕ Fin ν) (Fin μ ⊕ Fin ν) ℝ =>
    (SignType.sign A.det : ℤ)) ?_
  have Hg := hg.isUniquelySolvable_pad f.m hμg hνg
  have Hf := hf.isUniquelySolvable_pad g.m hμ hν
  -- the padded data correspond
  have hψ : ∀ (q : StripBorder d) (R : (ℝ × ℝ → Fin d → ℂ) → Fin q.n → ℝ) (j : Fin μ),
      Border.padψ (⟨q.m, q.n, fun j => fieldMul M (q.ψ j), R, q.M⟩ : StripBorder d) μ j =
        fieldMul M (q.padψ μ j) := fun q R j => by
    show (if hj : (j : ℕ) < q.m then fieldMul M (q.ψ ⟨j, hj⟩) else 0) =
      fieldMul M (if hj : (j : ℕ) < q.m then q.ψ ⟨j, hj⟩ else 0)
    split <;> simp
  have hQ : ∀ (q : StripBorder d) (R : (ℝ × ℝ → Fin d → ℂ) → Fin q.n → ℝ), IsLift M q R →
      ∀ u ∈ stripSections d,
      Border.padQ (⟨q.m, q.n, fun j => fieldMul M (q.ψ j), R, q.M⟩ : StripBorder d) ν
        (fieldMul M u) = q.padQ ν u := fun q R hR u hu => funext fun i => by
    show (if hi : (i : ℕ) < q.n then R (fieldMul M u) ⟨i, hi⟩ else 0) =
      (if hi : (i : ℕ) < q.n then q.Q u ⟨i, hi⟩ else 0)
    split
    · exact congrFun (hR.eq u hu) _
    · rfl
  set G : StripBorder d := Border.append
    (⟨μ, ν, g'.padψ μ, g'.padQ ν, g'.padM μ ν⟩ : StripBorder d) c
  have hzero : ∀ {X : Type} [AddCommMonoid X] (F : Fin c.m → X), ∑ j, F j = 0 := fun F =>
    Finset.sum_eq_zero fun j _ =>
      absurd ((j.2 : (j : ℕ) < 0 * 2).trans_le (Nat.zero_mul 2).le) (Nat.not_lt_zero _)
  -- the solutions correspond
  have key : ∀ w ∈ stripTargets d, ∀ y : Fin ν → ℝ, ∃ (u : ℝ × ℝ → Fin d → ℂ) (x : Fin μ → ℝ),
      u ∈ stripSections d ∧
      Border.solve D (sectionSubmodule d : Set _) (g.padψ μ) (g.padQ ν)
        (g.padM μ ν) (w, y) = (u, x) ∧
      Border.solve D' (sectionSubmodule d : Set _) G.ψ G.Q G.M
        (fieldMul M w, Fin.append y 0) = (fieldMul M u, Fin.append x 0) := by
    intro w hw y
    obtain ⟨hu, hux⟩ := Border.solve_spec (Hg.existsUnique w hw y).exists
    refine ⟨_, _, hu, rfl, Border.solve_eq
      (hpad.2.2.2.2 _ (h.mapsTo_targets _ hw) (Fin.append y 0))
      ⟨h.mapsTo_sections _ hu, ?_⟩⟩
    set u := (Border.solve D (sectionSubmodule d : Set _) (g.padψ μ) (g.padQ ν)
      (g.padM μ ν) (w, y)).1
    set x := (Border.solve D (sectionSubmodule d : Set _) (g.padψ μ) (g.padQ ν)
      (g.padM μ ν) (w, y)).2
    obtain ⟨h1, h2⟩ := Prod.mk.inj hux
    refine Prod.ext ?_ (funext fun i => ?_)
    · show D' (fieldMul M u) + ∑ j : Fin (μ + c.m),
        Fin.append x (0 : Fin c.m → ℝ) j • Fin.append (g'.padψ μ) c.ψ j = fieldMul M w
      rw [h.operator_comp u hu,
        Fin.sum_univ_add, hzero, add_zero, ← h1, map_add, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.append_left, Fin.append_left, map_smul]
      exact congrArg _ (hψ g Qg j)
    · change Fin (ν + c.n) at i
      show Fin.append (g'.padQ ν (fieldMul M u)) (c.Q (fieldMul M u)) i +
        ∑ j : Fin (μ + c.m), G.M i j * Fin.append x (0 : Fin c.m → ℝ) j = Fin.append y 0 i
      rw [Fin.sum_univ_add, hzero, add_zero]
      induction i using Fin.addCases with
      | left i =>
        rw [Fin.append_left, Fin.append_left, hQ g Qg hQg u hu]
        refine Eq.trans ?_ (congrFun h2 i)
        refine congrArg (g.padQ ν u i + ·) (Finset.sum_congr rfl fun j _ => ?_)
        rw [Fin.append_left]
        refine congrArg (· * x j) ?_
        show Fin.addCases (motive := fun _ => ℝ) (fun i₁ => Fin.addCases (motive := fun _ => ℝ)
          (g'.padM μ ν i₁) (0 : Fin c.m → ℝ) (Fin.castAdd c.m j))
          (fun i₂ => Fin.addCases (motive := fun _ => ℝ) (0 : Fin μ → ℝ) (c.M i₂)
            (Fin.castAdd c.m j)) (Fin.castAdd c.n i) = g.padM μ ν i j
        rw [Fin.addCases_left, Fin.addCases_left]
        rfl
      | right i =>
        have h0 : ∀ k, v k (fieldMul M u (p k)) = 0 := fun k => (h.eq_zero_iff _ _).2 ⟨_, rfl⟩
        rw [Fin.append_right, Fin.append_right, Finset.sum_eq_zero (fun j _ => ?_), add_zero]
        · show (if ((Fin.modNat (m := n) (n := 2) i : Fin 2) : ℕ) = 0
            then (v _ (fieldMul M u (p _))).re else (v _ (fieldMul M u (p _))).im) = 0
          rw [h0]
          simp only [Complex.zero_re, Complex.zero_im, ite_self]
        · refine mul_eq_zero_of_left ?_ _
          show Fin.addCases (motive := fun _ => ℝ) (fun i₁ => Fin.addCases (motive := fun _ => ℝ)
            (g'.padM μ ν i₁) (0 : Fin c.m → ℝ) (Fin.castAdd c.m j))
            (fun i₂ => Fin.addCases (motive := fun _ => ℝ) (0 : Fin μ → ℝ) (c.M i₂)
              (Fin.castAdd c.m j)) (Fin.natAdd ν i) = 0
          rw [Fin.addCases_right]
          exact Fin.addCases_left j
  ext l k
  simp only [Border.compMatrix, appendMinor, Matrix.of_apply]
  congr 1
  rcases k with j | i
  · obtain ⟨u, x, hu, hs, hs'⟩ := key (f.padψ μ j - g.padψ μ j)
      ((targetSubmodule d).sub_mem (Hf.mem j) (Hg.mem j)) 0
    have e : fieldMul M (f.padψ μ j - g.padψ μ j) = f'.padψ μ j - g'.padψ μ j := by
      rw [map_sub, ← hψ f Qf j, ← hψ g Qg j]
    have e0 : Fin.append (0 : Fin ν → ℝ) (0 : Fin c.n → ℝ) = 0 := funext fun i => by
      induction i using Fin.addCases <;> simp
    have hs'' : Border.solve D' (sectionSubmodule d : Set _) G.ψ G.Q G.M
        (f'.padψ μ j - g'.padψ μ j, (0 : Fin (ν + c.n) → ℝ)) =
          (fieldMul M u, Fin.append x 0) := by
      rw [← e, ← e0]
      exact hs'
    simp only [Sum.elim_inl]
    refine Eq.trans ?_ (congrArg (fun z : (ℝ × ℝ → Fin d → ℂ) × (Fin μ → ℝ) => Sum.elim z.2
      (f.padQ ν z.1 - g.padQ ν z.1 + (f.padM μ ν - g.padM μ ν).mulVec z.2) l) hs).symm
    refine (congrArg (fun z : (ℝ × ℝ → Fin d → ℂ) × (Fin (μ + c.m) → ℝ) =>
      Sum.elim (fun j => z.2 (Fin.castAdd c.m j)) (f'.padQ ν z.1 - g'.padQ ν z.1 +
        (f'.padM μ ν - g'.padM μ ν).mulVec fun j => z.2 (Fin.castAdd c.m j)) l) hs'').trans ?_
    show Sum.elim (fun j => Fin.append x (0 : Fin c.m → ℝ) (Fin.castAdd c.m j))
      (f'.padQ ν (fieldMul M u) - g'.padQ ν (fieldMul M u) + (f'.padM μ ν - g'.padM μ ν).mulVec
        fun j => Fin.append x (0 : Fin c.m → ℝ) (Fin.castAdd c.m j)) l =
      Sum.elim x (f.padQ ν u - g.padQ ν u + (f.padM μ ν - g.padM μ ν).mulVec x) l
    rw [show (fun j => Fin.append x (0 : Fin c.m → ℝ) (Fin.castAdd c.m j)) = x from
      funext fun j => Fin.append_left _ _ _, hQ f Qf hQf u hu, hQ g Qg hQg u hu]
    rfl
  · obtain ⟨u, x, hu, hs, hs'⟩ := key 0 (targetSubmodule d).zero_mem (Pi.single i 1)
    rw [map_zero] at hs'
    simp only [Sum.elim_inr]
    refine Eq.trans ?_ (congrArg (fun z : (ℝ × ℝ → Fin d → ℂ) × (Fin μ → ℝ) => Sum.elim z.2
      (f.padQ ν z.1 - g.padQ ν z.1 + (f.padM μ ν - g.padM μ ν).mulVec z.2) l) hs).symm
    refine (congrArg (fun z : (ℝ × ℝ → Fin d → ℂ) × (Fin (μ + c.m) → ℝ) =>
      Sum.elim (fun j => z.2 (Fin.castAdd c.m j)) (f'.padQ ν z.1 - g'.padQ ν z.1 +
        (f'.padM μ ν - g'.padM μ ν).mulVec fun j => z.2 (Fin.castAdd c.m j)) l) hs').trans ?_
    show Sum.elim (fun j => Fin.append x (0 : Fin c.m → ℝ) (Fin.castAdd c.m j))
      (f'.padQ ν (fieldMul M u) - g'.padQ ν (fieldMul M u) + (f'.padM μ ν - g'.padM μ ν).mulVec
        fun j => Fin.append x (0 : Fin c.m → ℝ) (Fin.castAdd c.m j)) l =
      Sum.elim x (f.padQ ν u - g.padQ ν u + (f.padM μ ν - g.padM μ ν).mulVec x) l
    rw [show (fun j => Fin.append x (0 : Fin c.m → ℝ) (Fin.castAdd c.m j)) = x from
      funext fun j => Fin.append_left _ _ _, hQ f Qf hQf u hu, hQ g Qg hQg u hu]
    rfl

end IsZeroMap

namespace IsInsertion

variable {n : ℕ} {a b : Fin d → ℝ} {S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {p : Fin n → ℝ × ℝ} {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ}

/-- The lift of a framing is a framing. -/
theorem isFraming_of_isLift (h : IsInsertion a b S S' M p v) (ha : IsGeneric a)
    (hb : IsGeneric b) {f : StripBorder d} (hf : IsModelFraming f S)
    {Q : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ} (hQ : IsLift M f Q) :
    IsModelFraming (StripRep.sphereSumBorder f M Q p v) S' :=
  h.isFraming_sphereSumBorder ha hb hf hQ.mem hQ.eq

/-- **An insertion keeps relative signs.** -/
theorem relSign_sphereSumBorder (h : IsInsertion a b S S' M p v) (ha : IsGeneric a)
    (hb : IsGeneric b) {f g : StripBorder d} (hf : IsModelFraming f S) (hg : IsModelFraming g S)
    {Qf : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ} (hQf : IsLift M f Qf)
    {Qg : (ℝ × ℝ → Fin d → ℂ) → Fin g.n → ℝ} (hQg : IsLift M g Qg) :
    modelRelSign S' (StripRep.sphereSumBorder f M Qf p v)
        (StripRep.sphereSumBorder g M Qg p v) = modelRelSign S f g :=
  h.isZeroMap.relSign_sphereSumBorder
    ((stripModel d).realises a b S ha hb h.potential).isLinearMap
    ((stripModel d).realises a _ S' ha (isGeneric_shiftEnd _ hb) h.potential').isLinearMap hf hg
    hQf hQg (h.isFraming_of_isLift ha hb hf hQf) (h.isFraming_of_isLift ha hb hg hQg)

/-- The sign after an insertion, relative to the sign before, does not depend on the framing. -/
theorem mul_eq_of_isLift (h : IsInsertion a b S S' M p v) (ha : IsGeneric a) (hb : IsGeneric b)
    {sgn sgn' : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (hs : IsModelSign a b sgn) (hs' : IsModelSign a (shiftEnd n b) sgn') {f g : StripBorder d}
    (hf : IsModelFraming f S) (hg : IsModelFraming g S)
    {Qf : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ} (hQf : IsLift M f Qf)
    {Qg : (ℝ × ℝ → Fin d → ℂ) → Fin g.n → ℝ} (hQg : IsLift M g Qg) :
    sgn' S' (StripRep.sphereSumBorder g M Qg p v) * sgn S g =
      sgn' S' (StripRep.sphereSumBorder f M Qf p v) * sgn S f := by
  have hlin := ((stripModel d).realises a b S ha hb h.potential).isLinearMap
  have key := h.relSign_sphereSumBorder ha hb hf hg hQf hQg
  rw [hs'.mul_relSign _ _ _ h.potential' (h.isFraming_of_isLift ha hb hf hQf)
      (h.isFraming_of_isLift ha hb hg hQg), hs.mul_relSign _ _ _ h.potential hf hg, key]
  have h1 : modelRelSign S f g * modelRelSign S f g = 1 := by
    have := relSign_trans (U0 := sectionSubmodule d) (T0 := targetSubmodule d) hlin hf hg hf
    rw [relSign_comm (T0 := targetSubmodule d) (Q0 := stripForms d) hlin (f := g) (g := f),
      relSign_self (U0 := (sectionSubmodule d : Set _)) hf (sectionSubmodule d).zero_mem
        (targetSubmodule d).zero_mem hlin.map_zero] at this
    exact this
  linear_combination (sgn' S' (StripRep.sphereSumBorder f M Qf p v) * sgn S f) * h1

end IsInsertion

end FloerAnalysis.Orientation
