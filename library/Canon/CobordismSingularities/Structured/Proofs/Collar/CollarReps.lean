import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Coordinates
import Canon.CobordismSingularities.Structured.Proofs.Excision.Band
import Canon.CobordismSingularities.Structured.Proofs.Excision.ProductValues
import Canon.CobordismSingularities.Structured.Proofs.Excision.Walls

/-!
# The recorded representatives of a collar family

In a collar family the class recorded at a point is that at every point over the same point of
the collar; each of its representatives has walls and vectors in the coordinates of the collar,
and the points over the point of the collar are those of the product with it.

## Main results

* `CobordismSingularities.Collar.exists_collarRep`: a point of a collar records a class.
* `CobordismSingularities.Collar.isWalls_of_get`, `vec_support_of_get`: its representatives.
* `CobordismSingularities.Collar.mem_productSet_of_get`,
  `exists_of_mem_productSet_of_get`: the product with any of them.
-/

open Set Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (collarPoint collarCoords coordPart)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep StratumValue Rep IsWalls
  IsOver IsCollarRep IsCollarFamily boxComb compWalls forgetCollar collarType foldedPoint mkValue
  padSMul productSet productSet_eq_of_mkValue_eq)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ}

/-- Rotated vectors keep the vanishing of coordinates. -/
theorem padSMul_fst_eq_zero {c p : ℕ} (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ)
    {v : Fin n → Ambient n} (hv : ∀ d, (v d).1 p = 0) (d : Fin n) :
    (padSMul g v d).1 p = 0 := by
  unfold padSMul
  split_ifs
  · simp [Canon.frameSMul, Prod.fst_sum, hv]
  · exact hv d

variable {X : ConfigShape n (k + 1)} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {τ : StructuredFamily (fieldStructure (collarType X)) m K a}

/-- A point over the collar records the class of a representative of it. -/
theorem exists_collarRep (hτ : IsCollarFamily τ) (p : τ.family.total)
    (hp : Structured.Excision.codim (value (forgetCollar τ) p) ≤ k) :
    ∃ β : StratumRep X (Fin.last k).succ, IsCollarRep β ∧ IsWalls (Fin.last k) β ∧
      (value τ p).2.get = some (Quotient.mk _ β) := by
  obtain ⟨β, hβ, hw, hall, -⟩ := hτ.product p hp (mem_univ _)
  exact ⟨β, hβ, hw, (hall p rfl hp).2 (mem_univ _)⟩

/-- A point recording a class lies over the collar. -/
theorem codim_le_of_get (hτ : IsCollarFamily τ) {p : τ.family.total}
    {c : StratumValue X (Fin.last k).succ} (h : (value τ p).2.get = some c) :
    Structured.Excision.codim (value (forgetCollar τ) p) ≤ k :=
  le_of_not_gt fun hk ↦ Option.some_ne_none _ (h.symm.trans (hτ.off p (Or.inl hk)))

/-- Over one point of the collar one class is recorded. -/
theorem get_eq_of_collarPoint_eq (hτ : IsCollarFamily τ) {p q : τ.family.total}
    (hp : Structured.Excision.codim (value (forgetCollar τ) p) ≤ k)
    (hq : Structured.Excision.codim (value (forgetCollar τ) q) ≤ k)
    (h : collarPoint k q.1 = collarPoint k p.1) : (value τ q).2.get = (value τ p).2.get := by
  obtain ⟨β, -, -, hall, -⟩ := hτ.product p hp (mem_univ _)
  exact ((hall q h hq).2 (mem_univ _)).trans ((hall p rfl hp).2 (mem_univ _)).symm

/-- Representatives of a recorded class have walls. -/
theorem isWalls_of_get (hτ : IsCollarFamily τ) {p : τ.family.total}
    {r : StratumRep X (Fin.last k).succ} (h : (value τ p).2.get = some (Quotient.mk _ r)) :
    IsWalls (Fin.last k) r := by
  obtain ⟨β, -, hw, hβ⟩ := exists_collarRep hτ p (codim_le_of_get hτ h)
  obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 (Quotient.exact (Option.some.inj (h.symm.trans hβ)))
  exact hw.smul g

/-- Their vectors use only the coordinates of the collar. -/
theorem vec_support_of_get (hτ : IsCollarFamily τ) {p : τ.family.total}
    {r : StratumRep X (Fin.last k).succ} (h : (value τ p).2.get = some (Quotient.mk _ r))
    (d : Fin n) {q : ℕ} (hq : q ∉ collarCoords k) : (r.vec d).1 q = 0 := by
  obtain ⟨β, hc, -, hβ⟩ := exists_collarRep hτ p (codim_le_of_get hτ h)
  obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 (Quotient.exact (Option.some.inj (h.symm.trans hβ)))
  exact padSMul_fst_eq_zero g (fun d ↦ (hc.2.1 d).1 q hq) d

/-- The points over one point of the collar are in the product with any representative of the
recorded class, with that class. -/
theorem mem_productSet_of_get (hτ : IsCollarFamily τ) {p q : τ.family.total}
    {r : StratumRep X (Fin.last k).succ} (h : (value τ p).2.get = some (Quotient.mk _ r))
    (hq : Structured.Excision.codim (value (forgetCollar τ) q) ≤ k)
    (he : collarPoint k q.1 = collarPoint k p.1) :
    foldedPoint q.1 (value (forgetCollar τ) q) ∈
      productSet (Fin.last k) {(collarPoint k p.1, r)} := by
  obtain ⟨β, -, -, hall, -⟩ := hτ.product p (codim_le_of_get hτ h) (mem_univ _)
  have hβ := (hall p rfl (codim_le_of_get hτ h)).2 (mem_univ _)
  rw [productSet_eq_of_mkValue_eq _ (show mkValue (Fin.last k).succ r =
    mkValue (Fin.last k).succ β from congrArg (Sigma.mk _) (Option.some.inj (h.symm.trans hβ)))]
  exact (hall q he hq).1

/-- The points of such a product are points of the family in the parts of the point. -/
theorem exists_of_mem_productSet_of_get (hτ : IsCollarFamily τ) {p : τ.family.total}
    {r : StratumRep X (Fin.last k).succ} (h : (value τ p).2.get = some (Quotient.mk _ r))
    {z : Point n a.len × Structured.Excision.ConfigValue X}
    (hz : z ∈ productSet (Fin.last k) {(collarPoint k p.1, r)}) :
    ∃ q : τ.family.total, collarPoint k q.1 = collarPoint k p.1 ∧
      foldedPoint q.1 (value (forgetCollar τ) q) = z ∧
      ∀ β, p.1 ∈ τ.family.part β → q.1 ∈ τ.family.part β := by
  obtain ⟨β, -, -, hall, hex⟩ := hτ.product p (codim_le_of_get hτ h) (mem_univ _)
  have hβ := (hall p rfl (codim_le_of_get hτ h)).2 (mem_univ _)
  rw [productSet_eq_of_mkValue_eq _ (show mkValue (Fin.last k).succ r =
    mkValue (Fin.last k).succ β from congrArg (Sigma.mk _) (Option.some.inj (h.symm.trans hβ)))]
    at hz
  obtain ⟨q, he, hqz⟩ := hex z hz
  have hq : Structured.Excision.codim (value (forgetCollar τ) q) ≤ k := by
    rw [show value (forgetCollar τ) q = z.2 from congrArg Prod.snd hqz]
    exact Structured.Excision.codim_le_of_mem_productSet hz
  exact ⟨q, he, hqz, hτ.part p q (codim_le_of_get hτ h) hq (mem_univ _) he⟩

end CobordismSingularities.Collar
