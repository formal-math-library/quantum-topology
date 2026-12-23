import Canon.CobordismSingularities.Collar.Proofs.BulkCoord
import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Injective
import Canon.CobordismSingularities.Proofs.Excision.StrataExt
import Canon.CobordismSingularities.Proofs.Excision.Theorem

/-!
# The product with a link as an equivalence onto collar parts

A product with a link has a top stratum exactly when the factor has one, and its top stratum
avoids the odd collar coordinates.  So a natural product with a link which is not empty identifies
the configurations of the point with the collar parts avoiding them as soon as these all come from
factors, and those without top stratum with all collar parts without top stratum.

## Main definitions

* `CobordismSingularities.Collar.lowerProduct`: the product on configurations without top stratum.

## Main results

* `CobordismSingularities.Collar.IsProductConfig.codim_le_iff`: the top strata of products.
* `CobordismSingularities.Collar.isEquivFor_lowerProduct`, `isEquivFor_product`: the equivalences.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord HigherCat CobordismLow
  CobordismLow.Local
open CobordismLow.Opens (fieldBord value)
open CobordismProgram.Retract (IsEquivFor)
open CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : SingularityShape n (k + 1)}
  {x : X.Label (Fin.last k).succ}

/-- A family is without top stratum when its strata are. -/
theorem forall_codim_le_iff (σ : StructuredFamily (fieldStructure (configType X)) m K a) :
    (∀ p, codim (value σ p) ≤ k) ↔ ∀ β, ∀ z ∈ strata σ β, codim z.2 ≤ k := by
  refine ⟨?_, fun h p ↦ ?_⟩
  · rintro h β - ⟨p, hp, rfl⟩
    exact h _
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    exact h β _ ⟨p.1, hβ, rfl⟩

/-- **A product is without top stratum exactly when the factor is.** -/
theorem IsProductConfig.codim_le_iff {Y : SingularityShape n (k + 1)}
    {σ : StructuredFamily (fieldStructure (configType Y)) m K a}
    {τ : StructuredFamily (fieldStructure (configType X)) m K a} (h : IsProductConfig x σ τ) :
    (∀ p, codim (value τ p) ≤ k) ↔ ∀ p, codim (value σ p) ≤ k := by
  rw [forall_codim_le_iff, forall_codim_le_iff]
  refine forall_congr' fun β ↦ ?_
  rw [h.strata_eq β]
  constructor
  · intro hτ zS hS
    by_contra hc
    have hk : codim zS.2 = k + 1 :=
      le_antisymm (Nat.le_of_lt_succ zS.2.1.ofTopology.1.isLt) (not_le.1 hc)
    have := hτ ((moveFactor k zS).1, (WithTopology.toTopology ⊥ ⟨(Fin.last k).succ, x⟩,
      (moveFactor k zS).2)) (Or.inl ⟨rfl, zS, hS, hk, rfl⟩)
    simp [codim] at this
  · rintro hσ z (⟨-, zS, hS, hk, -⟩ | hz)
    · have := hσ zS hS
      omega
    · exact codim_le_of_mem_productSet hz

/-- Moving coordinates of the top stratum avoids the odd collar coordinates. -/
theorem collarMove_eq_zero_of_odd {v : ℕ → ℝ} (hv : ∀ p ∉ stratumCoords (k + 1) (k + 1), v p = 0)
    {p : ℕ} (hp : p ∈ oddCollarCoords k) : collarMove k v p = 0 := by
  by_cases hr : p ∈ Set.range (wallCoord k)
  · obtain ⟨q, rfl⟩ := hr
    refine (push_apply (wallCoord_injective k) (v ∘ bulkCoord k) q).trans (hv _ fun hq ↦ ?_)
    obtain ⟨hq0, heven⟩ := (bulkCoord_mem_stratumCoords_iff k q).1 hq
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    refine hp.2 ?_
    rw [show wallCoord k (r + 1) = bodyCoord k r + 1 from rfl, Nat.add_sub_add_right,
      bodyCoord_sub_add_one, pow_succ 2 (k + 1)]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero heven)
  · exact push_apply_of_notMem hr _

/-- **The top stratum of a product avoids the odd collar coordinates.** -/
theorem IsProductConfig.top_avoids_odd (hn : k < n) {Y : SingularityShape n (k + 1)}
    {σ : StructuredFamily (fieldStructure (configType Y)) m K a}
    {τ : StructuredFamily (fieldStructure (configType X)) m K a} (h : IsProductConfig x σ τ)
    (hσ : IsConfig σ) (p : τ.family.total) (hp : codim (value τ p) = k + 1) {q : ℕ}
    (hq : q ∈ oddCollarCoords k) : coordPart n p.1.1.1 q = 0 := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  have hz : ((((foldedCoord p.1.1.1 (value τ p)), p.1.1.2), p.1.2), value τ p) ∈ strata τ β :=
    ⟨p.1, hβ, rfl⟩
  rw [h.strata_eq β] at hz
  obtain ⟨-, zS, hS, hc, e⟩ | hz := hz
  · have e' : fold (k + 1 - codim (value τ p)) (coordPart n p.1.1.1) =
        collarMove k zS.1.1.1 := congrArg (fun w ↦ w.1.1.1) e
    rw [hp, Nat.sub_self] at e'
    have := congrFun e' q
    simp only [fold, Nat.not_lt_zero, if_false] at this
    rw [this]
    refine collarMove_eq_zero_of_odd (fun r hr ↦ ?_) hq
    exact ((hσ β).strata_support (hc.trans_le hn) hS).1 r (hc.symm ▸ hr)
  · exact absurd (hp.symm.trans_le (codim_le_of_mem_productSet hz)) (Nat.not_succ_le_self k)

section Maps

variable (r₁ : (configSub (pointShape n k)).toDiagram ⟶ (collarPartSub X x).toDiagram)
  (hr : ∀ {d : Index n} {L : SimplexCategoryᵒᵖ}
    (σ : ((configSub (pointShape n k)).toDiagram.obj d).obj L),
    IsProductConfig x (σ.1 : StructuredFamily (fieldStructure (configType (pointShape n k))) d.1
        (fun i ↦ (d.2.unop i).len) L.unop)
      (((r₁.app d).app L σ).1 : StructuredFamily (fieldStructure (configType X)) d.1
        (fun i ↦ (d.2.unop i).len) L.unop))

/-- The product on the configurations without top stratum. -/
def lowerProduct : (lowerSub (pointShape n k)).toDiagram ⟶
    (Sub.inter (lowerSub X) (collarPartSub X x)).toDiagram :=
  Sub.lift (Sub.homOfLE (lowerSub_le_configSub _) ≫ r₁ ≫ (collarPartSub X x).ι) _ fun {d L} z ↦
    ⟨⟨((r₁.app d).app L ⟨z.1, z.2.1⟩).2.1, (hr ⟨z.1, z.2.1⟩).codim_le_iff.2 z.2.2⟩,
      ((r₁.app d).app L ⟨z.1, z.2.1⟩).2⟩

variable (hn : k < n) (hx : X.IsLink (Fin.last k) x) {j : Fin (k + 1)}
  (hne : (X.link (Fin.last k) x j).Nonempty)
  (hdec : ∀ {d : Index n} {L : SimplexCategoryᵒᵖ}
    (τ : ((fieldBord (configType X)).obj d).obj L), (collarPartSub X x).Mem τ →
    (∀ p, codim (value (τ : StructuredFamily (fieldStructure (configType X)) d.1
        (fun i ↦ (d.2.unop i).len) L.unop) p) = k + 1 →
      ∀ q ∈ oddCollarCoords k, coordPart n p.1.1.1 q = 0) →
    ∃ σ : ((fieldBord (configType (pointShape n k))).obj d).obj L,
      (configSub (pointShape n k)).Mem σ ∧
        IsProductConfig x (σ : StructuredFamily (fieldStructure (configType (pointShape n k))) d.1
            (fun i ↦ (d.2.unop i).len) L.unop)
          (τ : StructuredFamily (fieldStructure (configType X)) d.1
            (fun i ↦ (d.2.unop i).len) L.unop))
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hC : IsTarget C)

include hr hn hx hne in
/-- The product is injective. -/
theorem product_injective {d : Index n} {L : SimplexCategoryᵒᵖ} :
    Function.Injective ((r₁.app d).app L) := fun σ σ' e ↦
  Subtype.ext ((hr σ).injective hx hn hne σ.2 σ'.2 (e.symm ▸ hr σ'))

include hr hn hx hne hdec in
/-- **The configurations of the point without top stratum are the collar parts without one.** -/
theorem isIso_lowerProduct : IsIso (lowerProduct r₁ hr) := by
  refine Sub.isIso_lift _ _ (fun {d L} z ↦ ((lowerProduct r₁ hr).app d).app L z |>.2)
    (fun {d L} ⦃σ σ'⦄ e ↦ ?_) fun {d L} τ hτ ↦ ?_
  · exact Subtype.ext (congrArg Subtype.val
      (product_injective r₁ hr hn hx hne (Subtype.ext e : (r₁.app d).app L ⟨σ.1, σ.2.1⟩ =
        (r₁.app d).app L ⟨σ'.1, σ'.2.1⟩)) :)
  · obtain ⟨σ, hσ, hp⟩ := hdec τ hτ.2 fun p hp ↦
      absurd (hp.symm.trans_le (hτ.1.2 p)) (Nat.not_succ_le_self k)
    exact ⟨⟨σ, hσ, hp.codim_le_iff.1 hτ.1.2⟩,
      (hr ⟨σ, hσ⟩).unique hp ((r₁.app d).app L ⟨σ, hσ⟩).2.1 hτ.2.1⟩

include hr hn hx hne hdec hC in
/-- A target sees the product without top stratum as an equivalence. -/
theorem isEquivFor_lowerProduct : IsEquivFor C (lowerProduct r₁ hr) :=
  have := isIso_lowerProduct r₁ hr hn hx hne hdec
  .of_isLocal (isLocal_of_isIso _) hC

include hr hn hx hne hdec hC in
/-- **A target sees the product as an equivalence**, when the collar parts whose top stratum avoids
the odd collar coordinates include by weak equivalences. -/
theorem isEquivFor_product {T : Sub (fieldBord (configType X))}
    (hT : ∀ {d : Index n} {L : SimplexCategoryᵒᵖ}
      (τ : ((fieldBord (configType X)).obj d).obj L), T.Mem τ ↔
        ∀ p, codim (value (τ : StructuredFamily (fieldStructure (configType X)) d.1
            (fun i ↦ (d.2.unop i).len) L.unop) p) = k + 1 →
          ∀ q ∈ oddCollarCoords k, coordPart n p.1.1.1 q = 0)
    (hTw : ∀ d, HigherCat.IsWeakEquivalence
      ((Sub.homOfLE (Sub.inter_le_left (collarPartSub X x) T)).app d)) :
    IsEquivFor C r₁ := by
  have hmem : ∀ {d : Index n} {L : SimplexCategoryᵒᵖ}
      (σ : ((configSub (pointShape n k)).toDiagram.obj d).obj L),
      (Sub.inter (collarPartSub X x) T).Mem (((r₁ ≫ (collarPartSub X x).ι).app d).app L σ) :=
    fun {d L} σ ↦ ⟨((r₁.app d).app L σ).2,
      (hT _).2 fun p hp _ hq ↦ (hr σ).top_avoids_odd hn σ.2 p hp hq⟩
  have : IsIso (Sub.lift (r₁ ≫ (collarPartSub X x).ι) _ hmem) := by
    refine Sub.isIso_lift _ _ _ (fun {_ _} ⦃_ _⦄ e ↦
      product_injective r₁ hr hn hx hne (Subtype.ext e)) fun {d L} τ hτ ↦ ?_
    obtain ⟨σ, hσ, hp⟩ := hdec τ hτ.1 ((hT τ).1 hτ.2)
    exact ⟨⟨σ, hσ⟩, (hr ⟨σ, hσ⟩).unique hp ((r₁.app d).app L ⟨σ, hσ⟩).2.1 hτ.1.1⟩
  exact show IsEquivFor C (Sub.lift (r₁ ≫ (collarPartSub X x).ι) _ hmem ≫
      Sub.homOfLE (Sub.inter_le_left _ _)) from
    IsEquivFor.comp (.of_isLocal (isLocal_of_isIso _) hC)
      (.of_isLocal (isLocal_of_levelwise hTw) hC)

end Maps

end CobordismSingularities.Collar
