/-
The homology of a complex that splits into blocks is the product over the blocks.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.HomologyExact
import Canon.Lemmas.FloerAnalysis.Flavours.SpinBlocks

/-!
# Labelled generators

When the differential joins only generators with equal labels, reading off the parts of a cycle
gives an isomorphism of the homology with the product over the labels, linear over the
polynomials.  Any coefficients, whether they respect labels or not, are then the matrix of their
restrictions to pairs of labels.

## Main results

* `FloerAnalysis.FlavourLevels.exists_piEquiv`: the isomorphism, given on cycles.
* `FloerAnalysis.FlavourLevels.toBlock_levelMap_ofBlock`: the entries of a map.
-/

open HeegaardFloer Set
open scoped Polynomial

noncomputable section

namespace FloerAnalysis.FlavourLevels

variable {R : Type*} [CommRing R] {G G' ι : Type*} {L : Set ℤ}

/-- The entry of a map between two parts. -/
theorem toBlock_levelMap_ofBlock [Finite G'] {f : G → G' → ℤ → R} (hfin : IsSummable f L)
    (S : Set G) (S' : Set G') (v : S × L →₀ R) :
    toBlock S' L (levelMap f L (ofBlock S L v)) = levelMap (restrictCoeff f S S') L v := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    ext ⟨y, k⟩
    rw [toBlock_apply,
      show ofBlock S L (Finsupp.single (x, i) r) = Finsupp.single (x.1, i) r from
        Finsupp.mapDomain_single,
      levelMap_single_apply hfin, levelMap_single_apply (hfin.restrictCoeff S S')]

open Classical in
/-- A coordinate of `U` times a chain. -/
private theorem lowerLevel_coord (v : G × L →₀ R) (x : G) (k : L) :
    lowerLevel R G L v (x, k) =
      if h : (k : ℤ) + 1 ∈ L then v (x, ⟨(k : ℤ) + 1, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [lowerLevel, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) = k + 1
    · have hk : (k : ℤ) + 1 ∈ L := by rw [← he]; exact i.2
      have hi : (i : ℤ) - 1 ∈ L := by rw [he, add_sub_cancel_right]; exact k.2
      have e₁ : (⟨(i : ℤ) - 1, hi⟩ : L) = k := Subtype.ext (show (i : ℤ) - 1 = k by omega)
      have e₂ : (⟨(k : ℤ) + 1, hk⟩ : L) = i := Subtype.ext he.symm
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · refine Eq.trans (b := 0) ?_ (Eq.symm ?_)
      · by_cases hi : (i : ℤ) - 1 ∈ L
        · rw [dif_pos hi, Finsupp.smul_single, Finsupp.single_apply, if_neg]
          intro e
          have e' : (i : ℤ) - 1 = k := congrArg (fun p : G × L => (p.2 : ℤ)) e
          omega
        · rw [dif_neg hi, smul_zero, Finsupp.zero_apply]
      · by_cases hk : (k : ℤ) + 1 ∈ L
        · rw [dif_pos hk, Finsupp.single_apply, if_neg]
          intro e
          exact he (congrArg (fun p : G × L => (p.2 : ℤ)) e)
        · rw [dif_neg hk]

/-- Reading off a part commutes with `U`. -/
theorem toBlock_lowerLevel (S : Set G) (v : G × L →₀ R) :
    toBlock S L (lowerLevel R G L v) = lowerLevel R S L (toBlock S L v) := by
  refine Finsupp.ext fun ⟨x, k⟩ => ?_
  simp only [toBlock_apply, lowerLevel_coord]

/-- The part of a chain of another part is zero. -/
theorem toBlock_ofBlock_of_disjoint {S S' : Set G} (h : Disjoint S S') (v : S × L →₀ R) :
    toBlock S' L (ofBlock S L v) = 0 := by
  refine Finsupp.ext fun ⟨y, k⟩ => ?_
  rw [toBlock_apply]
  exact Finsupp.mapDomain_of_notMem_range (f := fun p : S × L => (p.1.1, p.2)) v (y.1, k) (by
    rintro ⟨p, hp⟩
    have he : p.1.1 = y.1 := congrArg Prod.fst hp
    exact Set.disjoint_left.1 h p.1.2 (he ▸ y.2))

variable [Fintype ι]

/-- A chain is the sum of its parts. -/
theorem sum_ofBlock_toBlock (σ : G → ι) (v : G × L →₀ R) :
    ∑ a, ofBlock (σ ⁻¹' {a}) L (toBlock (σ ⁻¹' {a}) L v) = v := by
  classical
  refine Finsupp.ext fun ⟨x, k⟩ => ?_
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (σ x)]
  · exact Finsupp.mapDomain_apply (Subtype.val_injective.prodMap Function.injective_id) _
      ((⟨x, rfl⟩ : (σ ⁻¹' {σ x} : Set G)), k)
  · intro a _ ha
    exact Finsupp.mapDomain_of_notMem_range (f := fun p : (σ ⁻¹' {a} : Set G) × L => (p.1.1, p.2)) _
      (x, k) (by
        rintro ⟨p, hp⟩
        exact ha ((congrArg σ (congrArg Prod.fst hp : p.1.1 = x)).symm.trans p.1.2).symm)
  · exact fun h => absurd (Finset.mem_univ _) h

open PolynomialHomology HeegaardFloer.PolynomialHomology in
/-- **The homology is the product over the labels**, by the parts of cycles. -/
theorem exists_piEquiv [Finite G] {c : G → G → ℤ → R} (σ : G → ι) (hfin : IsSummable c L)
    (hσ : ∀ x y n, c x y n ≠ 0 → σ x = σ y)
    (h : Commute (lowerLevel R G L) (levelDifferential c L))
    (hblock : ∀ a, Commute (lowerLevel R (σ ⁻¹' {a} : Set G) L)
      (levelDifferential (restrictCoeff c (σ ⁻¹' {a}) (σ ⁻¹' {a})) L)) :
    ∃ E : levelHomology c L ≃ₗ[R[X]]
        ∀ a, levelHomology (restrictCoeff c (σ ⁻¹' {a}) (σ ⁻¹' {a})) L,
      ∀ v hv a hv', E (cycleClass h v hv) a = cycleClass (hblock a) (toBlock (σ ⁻¹' {a}) L v) hv' := by
  classical
  have hr : ∀ a, RespectsBlock c (σ ⁻¹' {a}) (σ ⁻¹' {a}) := fun a => respectsBlock_of_label hσ {a}
  have hd : ∀ a v, toBlock (σ ⁻¹' {a}) L (levelDifferential c L v) =
      levelDifferential (restrictCoeff c (σ ⁻¹' {a}) (σ ⁻¹' {a})) L (toBlock (σ ⁻¹' {a}) L v) :=
    fun a v => toBlock_levelMap (hr a) hfin v
  have hd' : ∀ a w, levelDifferential c L (ofBlock (σ ⁻¹' {a}) L w) =
      ofBlock (σ ⁻¹' {a}) L (levelDifferential (restrictCoeff c (σ ⁻¹' {a}) (σ ⁻¹' {a})) L w) :=
    fun a w => levelMap_ofBlock (hr a) hfin w
  choose Ψ hΨ using fun a => PolynomialHomology.exists_map h (hblock a) (toBlock (σ ⁻¹' {a}) L)
    (fun v hv => by rw [← hd, hv, map_zero]) (fun v => ⟨_, (hd a v).symm⟩)
    (fun v _ => by rw [toBlock_lowerLevel, sub_self]; exact zero_mem _)
  refine ⟨LinearEquiv.ofBijective (LinearMap.pi Ψ)
    ⟨(injective_iff_map_eq_zero _).2 fun q hq => ?_, fun w => ?_⟩, fun v hv a hv' => hΨ a v hv⟩
  · obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq h q
    choose e he using fun a => (cycleClass_eq_zero (hblock a)).1
      ((hΨ a v hv).symm.trans (congrFun hq a))
    refine (cycleClass_eq_zero h).2 ⟨∑ a, ofBlock (σ ⁻¹' {a}) L (e a), ?_⟩
    simp only [map_sum, hd', he]
    exact sum_ofBlock_toBlock σ v
  · choose v hv hvw using fun a => exists_cycleClass_eq (hblock a) (w a)
    refine ⟨cycleClass h (∑ a, ofBlock (σ ⁻¹' {a}) L (v a)) (by simp [hd', hv]), funext fun a => ?_⟩
    refine (hΨ a _ _).trans ((cycleClass_eq _ ?_).trans (hvw a))
    rw [map_sum, Finset.sum_eq_single a (fun b _ hb => toBlock_ofBlock_of_disjoint
      (Set.disjoint_left.2 fun x hx hx' => hb (hx.symm.trans hx')) _)
      (fun h => absurd (Finset.mem_univ a) h), toBlock_ofBlock, sub_self]
    exact zero_mem _

end FloerAnalysis.FlavourLevels
