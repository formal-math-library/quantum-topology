import Canon.CobordismSingularities.Structured.Proofs.Collar.IdentifiedStrata
import Canon.CobordismSingularities.Structured.Proofs.Excision.Band
import Canon.CobordismSingularities.Structured.Proofs.Excision.ProductValues

/-!
# The values given by an identification

At a point of a part given by an identification there is one value of the strata and one recorded
class: on the wall the value of the moved representative and no class, on a product the value over
the point of the link and the class of the representative over the point of the collar.

## Main definitions

* `CobordismSingularities.Collar.IsIdentifiedValue σ ω p x`: `x` is the value and class at `p`.

## Main results

* `CobordismSingularities.Collar.IsIdentifiedValue.eq`: there is one at each point.
* `CobordismSingularities.Collar.IsIdentifiedValue.exists_top`, `exists_collar`: the two kinds.
-/

open Set Canon.Bordism
open CobordismSingularities.Excision (IsStandIn coordPart fold dropPoint collarCoords)
open CobordismSingularities.Structured.Excision (ConfigShape ConfigValue StratumRep StratumValue
  TopDatum Walls IsLinkData productSet mkValue mkValue_eq_iff foldedPoint foldedCoord codim
  codim_le_of_mem_productSet value_eq_of_mem_productSet productSet_smul)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  (σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a)
  (ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n)

/-- `x` is a value at `p` of the strata given by an identification, with the recorded class. -/
def IsIdentifiedValue (p : Point n a.len) (x : ConfigValue X × TopDatum X) : Prop :=
  IsStandIn n (codim x.1) p.1.1 ∧
    ∃ β, (∃ w ∈ identifiedReps σ ω β (k + 1),
        foldedPoint p x.1 = (w.1, mkValue (Fin.last k).succ w.2) ∧ x.2.get = none) ∨
      ∃ w ∈ identifiedReps σ ω β k, foldedPoint p x.1 ∈ productSet (Fin.last k) {w} ∧
        x.2.get = some (Quotient.mk _ w.2)

variable {σ ω} {β : Fin m} {p q : Point n a.len} {x x' : ConfigValue X × TopDatum X}

/-- A point of a part has a value. -/
theorem exists_isIdentifiedValue (hp : p ∈ identifiedPart σ ω β) :
    ∃ x, IsIdentifiedValue σ ω p x := by
  obtain ⟨v, hs, ⟨w, hw, h₁, h₂⟩ | ⟨w, hw, h⟩⟩ := hp
  · exact ⟨(v, ⟨none⟩), hs, β, Or.inl ⟨w, hw, Prod.ext h₁ h₂, rfl⟩⟩
  · exact ⟨(v, ⟨some (Quotient.mk _ w.2)⟩), hs, β, Or.inr ⟨w, hw, ⟨w, rfl, h⟩, rfl⟩⟩

variable (hk : k < n) (hσ : IsClassConfig σ) (hω : IsIdentification σ ω)

/-- The value of a point in the parts of the family. -/
theorem IsIdentifiedValue.exists_strata (h : IsIdentifiedValue σ ω p x) :
    ∃ β, p ∈ identifiedPart σ ω β ∧ foldedPoint p x.1 ∈ identifiedStrata σ ω β := by
  obtain ⟨hs, β, ⟨w, hw, he, -⟩ | ⟨w, hw, ⟨w', hw', he⟩, -⟩⟩ := h
  · have hz : foldedPoint p x.1 ∈ identifiedStrata σ ω β :=
      Or.inl ⟨w, hw, congrArg Prod.fst he, congrArg Prod.snd he⟩
    exact ⟨β, ⟨_, hs, hz⟩, hz⟩
  · obtain rfl : w' = w := hw'
    exact ⟨β, ⟨_, hs, Or.inr ⟨w', hw, he⟩⟩, Or.inr ⟨w', hw, he⟩⟩

include hk hσ hω in
/-- The value in the part of a point. -/
theorem IsIdentifiedValue.mem_strata (h : IsIdentifiedValue σ ω p x)
    (hp : p ∈ identifiedPart σ ω β) : foldedPoint p x.1 ∈ identifiedStrata σ ω β := by
  obtain ⟨β', hp', hz⟩ := h.exists_strata
  by_cases hne : β = β'
  · exact hne ▸ hz
  · exact absurd hp' (Set.disjoint_left.1 (disjoint_identifiedPart hω hσ hk hne) hp)

include hk in
/-- A moved point of the wall is its own point of the collar. -/
theorem collarPoint_eq_of_top (hσ : IsClassConfigPart σ β) {v : ConfigValue X}
    {w : Point n a.len × StratumRep X (Fin.last k).succ}
    (hw : w ∈ identifiedReps σ ω β (k + 1)) (hc : codim v = k + 1)
    (he : (foldedPoint p v).1 = w.1) : Excision.collarPoint k p = w.1 := by
  have hpos : coordPart n p.1.1 = w.1.1.1 := by
    rw [← congrArg (fun q : Point n a.len ↦ q.1.1) he]
    show coordPart n p.1.1 = fold (k + 1 - codim v) (coordPart n p.1.1)
    rw [hc, Nat.sub_self]
    exact funext fun q ↦ (if_neg q.not_lt_zero).symm
  refine Prod.ext (Prod.ext (funext fun q ↦ ?_) (congrArg (fun q : Point n a.len ↦ q.1.2) he :))
    (congrArg Prod.snd he :)
  show (collarCoords k).indicator (fold 1 (coordPart n p.1.1)) q = w.1.1.1 q
  rw [hpos]
  by_cases hq : q ∈ collarCoords k
  · rw [indicator_of_mem hq]
    show (if q < 1 then |w.1.1.1 q| else w.1.1.1 q) = _
    split_ifs with h1
    · obtain rfl : q = 0 := by omega
      exact abs_of_nonneg (hσ.nonneg_of_mem_identifiedReps hk hw)
    · rfl
  · rw [indicator_of_notMem hq, apply_eq_zero_of_mem_identifiedReps hw hq]

include hω in
/-- A point in a product over a representative lies over its point of the collar. -/
theorem collarPoint_eq_of_product {v : ConfigValue X}
    {w : Point n a.len × StratumRep X (Fin.last k).succ}
    (hw : w ∈ identifiedReps σ ω β k) (he : foldedPoint p v ∈ productSet (Fin.last k) {w}) :
    Excision.collarPoint k p = w.1 :=
  eq_collarPoint_of_mem_productSet (r := w.2) (hω.walls β k w hw)
    (fun _ hq ↦ apply_eq_zero_of_mem_identifiedReps hw hq) he

include hk hσ in
/-- **The two kinds of values.** At codimension `k + 1` the value is that of a representative over
the point of the collar, with no class. -/
theorem IsIdentifiedValue.exists_top (h : IsIdentifiedValue σ ω p x) (hc : codim x.1 = k + 1) :
    ∃ β, ∃ w ∈ identifiedReps σ ω β (k + 1), Excision.collarPoint k p = w.1 ∧
      (foldedPoint p x.1).1 = w.1 ∧ x.1 = mkValue (Fin.last k).succ w.2 ∧ x.2.get = none := by
  obtain ⟨-, β, ⟨w, hw, he, hget⟩ | ⟨w, -, he, -⟩⟩ := h
  · exact ⟨β, w, hw, collarPoint_eq_of_top hk (hσ β) hw hc (congrArg Prod.fst he),
      congrArg Prod.fst he, congrArg Prod.snd he, hget⟩
  · have : codim x.1 ≤ k := codim_le_of_mem_productSet he
    omega

include hω in
/-- At codimension at most `k` the value is that of a product with a representative over the
point of the collar, whose class is recorded. -/
theorem IsIdentifiedValue.exists_collar (h : IsIdentifiedValue σ ω p x) (hc : codim x.1 ≤ k) :
    ∃ β, ∃ w ∈ identifiedReps σ ω β k, Excision.collarPoint k p = w.1 ∧
      foldedPoint p x.1 ∈ productSet (Fin.last k) {w} ∧
        x.2.get = some (Quotient.mk _ w.2) := by
  obtain ⟨-, β, ⟨w, -, he, -⟩ | ⟨w, hw, he, hget⟩⟩ := h
  · have : codim x.1 = k + 1 := congrArg (fun z ↦ codim (Prod.snd z)) he
    omega
  · exact ⟨β, w, hw, collarPoint_eq_of_product hω hw he, he, hget⟩

include hk hσ hω in
/-- **One value and one class at each point.** -/
theorem IsIdentifiedValue.eq (hX : IsLinkData X) (h : IsIdentifiedValue σ ω p x)
    (h' : IsIdentifiedValue σ ω p x') : x = x' := by
  have hc : codim x.1 = codim x'.1 := Nat.cast_injective (h.1.tag.symm.trans h'.1.tag)
  suffices hv : x.1 = x'.1 ∧ x.2.get = x'.2.get by
    obtain ⟨v, ⟨d⟩⟩ := x
    obtain ⟨v', ⟨d'⟩⟩ := x'
    exact Prod.ext hv.1 (congrArg TopDatum.mk hv.2)
  rcases le_or_gt (codim x.1) k with hle | hlt
  · obtain ⟨β, w, hw, e, he, hg⟩ := h.exists_collar hω hle
    obtain ⟨β', w', hw', e', he', hg'⟩ := h'.exists_collar hω (hc ▸ hle)
    obtain rfl := hσ.eq_of_fst_eq hk hw hw' (e.symm.trans e')
    obtain ⟨g, hg₂⟩ := hω.exists_smul_eq hk hσ hw hw' (e.symm.trans e')
    obtain ⟨w₁, r₁⟩ := w
    obtain ⟨w₂, r₂⟩ := w'
    obtain rfl : w₁ = w₂ := e.symm.trans e'
    obtain rfl : g • r₁ = r₂ := hg₂
    rw [productSet_smul] at he'
    refine ⟨congrArg Prod.snd (value_eq_of_mem_productSet (hω.walls β k _ hw)
      (fun j e r r' ↦ hX.exists_smul _ _ j e r r') he he' ?_ hc), hg.trans (Eq.trans ?_ hg'.symm)⟩
    · show (((foldedCoord p.1.1 x.1, p.1.2), p.2) : Point n a.len) =
        ((foldedCoord p.1.1 x'.1, p.1.2), p.2)
      simp only [foldedCoord, hc]
    · exact congrArg some (Quotient.sound ⟨g⁻¹, inv_smul_smul g r₁⟩)
  · have hle : codim x.1 ≤ k + 1 := Nat.lt_succ_iff.1 x.1.1.isLt
    obtain ⟨β, w, hw, e, -, hv, hg⟩ := h.exists_top hk hσ (by omega)
    obtain ⟨β', w', hw', e', -, hv', hg'⟩ := h'.exists_top hk hσ (by omega)
    obtain rfl := hσ.eq_of_fst_eq hk hw hw' (e.symm.trans e')
    obtain ⟨g, hg₂⟩ := hω.exists_smul_eq hk hσ hw hw' (e.symm.trans e')
    refine ⟨hv.trans (Eq.trans ?_ hv'.symm), hg.trans hg'.symm⟩
    exact mkValue_eq_iff.2 ⟨g⁻¹, by rw [← hg₂, inv_smul_smul]⟩

end CobordismSingularities.Collar
