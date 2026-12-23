import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Defs

/-!
# The formulas over maps of extended simplices

The new link vectors and the moved vectors of a bordism pulled back along a map of extended
simplices are those of the bordism, when the functions of the parameters and the approximations
are pulled back.

## Main results

* `CobordismSingularities.Extend.reLink_spatial`, `moveVector_spatial`.
* `CobordismSingularities.Extend.moveVector_snd`: the moved vectors keep times and parameter.
-/

open HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l l' : ℕ} {K : Fin n → ℕ} (X : SingularityShape n k) (i : Fin k)
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {W : ℝ} {τ A C : (Fin (l + 1) → ℝ) → ℝ} {τ' A' C' : (Fin (l' + 1) → ℝ) → ℝ}
  {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
  {G' : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l' → ℕ → ℝ}
  {φ : Fin (l' + 1) → Fin (l + 1)} (p : X.toStructured.Tuple m K l)
  (j : Fin ((i : ℕ) + 1)) (β : Fin m)

/-- The moved vectors keep times and parameter. -/
theorem moveVector_snd (z : FamilyVector n l) :
    (moveVector X i R W τ A C G p j β z).1.2 = z.1.2 ∧
      (moveVector X i R W τ A C G p j β z).2.2 = z.2.2 := by
  unfold moveVector
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- The old link vectors of a pulled back bordism. -/
theorem oldLink_spatial (z : FamilyVector n l') :
    oldLink X i j β (p.spatial φ) z = oldLink X i j β p (TotalInf.map φ z.1, z.2) :=
  rfl

variable (hτ : ∀ s : ExtSimplex l', τ' s.1 = τ (ExtSimplex.map φ s).1)
  (hG : ∀ j β a b, G' j β a b = G j β a (TotalInf.map φ b))

include hτ hG in
/-- **The new link vectors of a pulled back bordism.** -/
theorem reLink_spatial (z : FamilyVector n l') :
    reLink X i R W τ' G' (p.spatial φ) j β z =
      reLink X i R W τ G p j β (TotalInf.map φ z.1, z.2) := by
  have hc : ∀ x e, reCurve X i R W τ' G' x j β z e =
      reCurve X i R W τ G x j β (TotalInf.map φ z.1, z.2) e := fun x e => by
    funext h
    simp only [reCurve, reSegment, approxValue, lineMap, hτ, hG]
    rfl
  unfold reLink
  rw [oldLink_spatial]
  by_cases h : ∃ zS ∈ (p.spatial φ).strata i.succ β, zS.1 = stratumPart k i z
  · have h' : ∃ zS ∈ p.strata i.succ β,
        zS.1 = stratumPart k i ((TotalInf.map φ z.1, z.2) : FamilyVector n l) := by
      obtain ⟨zS, hS, he⟩ := h
      exact ⟨GraphInf.map φ zS, hS,
        congrArg (fun w : FamilyVector n l' => (TotalInf.map φ w.1, w.2)) he⟩
    rw [dif_pos h, dif_pos h']
    obtain ⟨hS, he⟩ := h.choose_spec
    obtain ⟨hS', he'⟩ := h'.choose_spec
    have hx : h.choose.2.proj = h'.choose.2.proj :=
      congrArg (fun w => w.2.proj) (eq_of_fst_eq (p.2.1 i.succ) β (z := GraphInf.map φ h.choose)
        hS hS' ((congrArg (fun w : FamilyVector n l' => (TotalInf.map φ w.1, w.2)) he).trans
          he'.symm))
    rw [hx, hc]
  · have h' : ¬ ∃ zS ∈ p.strata i.succ β,
        zS.1 = stratumPart k i ((TotalInf.map φ z.1, z.2) : FamilyVector n l) := by
      rintro ⟨zS, hS, he⟩
      have hw : zS.1.1.2 = (z.1.2.1, ExtSimplex.map φ z.1.2.2) := congrArg (fun w => w.1.2) he
      have e1 : GraphInf.map φ (((zS.1.1.1, z.1.2), zS.1.2), zS.2) = zS :=
        Prod.ext (Prod.ext (Prod.ext rfl hw.symm) rfl) rfl
      exact h ⟨_, e1.symm ▸ hS, Prod.ext (Prod.ext (congrArg (fun w => w.1.1) he :) rfl)
        (congrArg (fun w => w.2) he :)⟩
    rw [dif_neg h, dif_neg h']

variable (hA : ∀ s : ExtSimplex l', A' s.1 = A (ExtSimplex.map φ s).1)
  (hC : ∀ s : ExtSimplex l', C' s.1 = C (ExtSimplex.map φ s).1)

include hτ hG hA hC in
/-- **The moved vectors of a pulled back bordism.** -/
theorem moveVector_spatial (z : FamilyVector n l') :
    moveVector X i R W τ' A' C' G' (p.spatial φ) j β z =
      (((moveVector X i R W τ A C G p j β (TotalInf.map φ z.1, z.2)).1.1, z.1.2),
        ((moveVector X i R W τ A C G p j β (TotalInf.map φ z.1, z.2)).2.1, z.2.2)) := by
  have hc : ∀ x, (fun t => movedPoint X i R W τ' A' C' G' x j β (lineMap z t)) =
      fun t => movedPoint X i R W τ A C G x j β
        (lineMap ((TotalInf.map φ z.1, z.2) : FamilyVector n l) t) := fun x => by
    funext t
    simp only [movedPoint, approxValue, lineMap, hτ, hA, hC, hG]
    rfl
  unfold moveVector
  by_cases h : ∃ zS ∈ (p.spatial φ).strata i.succ β, zS.1 = stratumPart k i z
  · have h' : ∃ zS ∈ p.strata i.succ β,
        zS.1 = stratumPart k i ((TotalInf.map φ z.1, z.2) : FamilyVector n l) := by
      obtain ⟨zS, hS, he⟩ := h
      exact ⟨GraphInf.map φ zS, hS,
        congrArg (fun w : FamilyVector n l' => (TotalInf.map φ w.1, w.2)) he⟩
    rw [dif_pos h, dif_pos h']
    obtain ⟨hS, he⟩ := h.choose_spec
    obtain ⟨hS', he'⟩ := h'.choose_spec
    have hx : h.choose.2.proj = h'.choose.2.proj :=
      congrArg (fun w => w.2.proj) (eq_of_fst_eq (p.2.1 i.succ) β (z := GraphInf.map φ h.choose)
        hS hS' ((congrArg (fun w : FamilyVector n l' => (TotalInf.map φ w.1, w.2)) he).trans
          he'.symm))
    simp only [hx, hc]
  · have h' : ¬ ∃ zS ∈ p.strata i.succ β,
        zS.1 = stratumPart k i ((TotalInf.map φ z.1, z.2) : FamilyVector n l) := by
      rintro ⟨zS, hS, he⟩
      have hw : zS.1.1.2 = (z.1.2.1, ExtSimplex.map φ z.1.2.2) := congrArg (fun w => w.1.2) he
      have e1 : GraphInf.map φ (((zS.1.1.1, z.1.2), zS.1.2), zS.2) = zS :=
        Prod.ext (Prod.ext (Prod.ext rfl hw.symm) rfl) rfl
      exact h ⟨_, e1.symm ▸ hS, Prod.ext (Prod.ext (congrArg (fun w => w.1.1) he :) rfl)
        (congrArg (fun w => w.2) he :)⟩
    rw [dif_neg h, dif_neg h']
    rfl

end CobordismSingularities.Extend
