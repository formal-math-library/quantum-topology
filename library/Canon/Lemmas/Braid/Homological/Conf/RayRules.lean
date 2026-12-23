import Canon.Lemmas.Braid.Homological.Conf.PairExchange
import Canon.Lemmas.Braid.Homological.Conf.RayFunctional

/-!
# The exchange rules of the functionals of the rays

A relation between the classes of slots with translates along a map of the covering gives the
same relation between the pairings, read at `q = u`, `t = -u⁻¹`.  For the lift of a half twist
`σ_i` this gives `ψ_J ∘ σ_i = ψ_J'` when `J` holds `i + 1` only,
`ψ_J ∘ σ_i = (1 - u) ψ_J + u ψ_J'` when it holds `i` only, and `ψ_J ∘ σ_i = ψ_J` when it holds
both or neither.

## Main results

* `Braid.Config.pairing_map_eq_sum`, `Braid.Config.specialise_pairing_map`: relations of classes
  give relations of pairings and of functionals.
* `Braid.Config.rayFunctional_map_of_avoid`, `Braid.Config.rayFunctional_map_of_right`,
  `Braid.Config.rayFunctional_map_of_left`, `Braid.Config.rayFunctional_map_of_both`: the rules.
-/

open Set Metric Function CategoryTheory UnorderedConfigurationSpace AlgebraicTopology

namespace Braid.Config

variable {Λ : Type*} [CommRing Λ] {d n : ℕ} (u : Λˣ)
  (ε : relativeHomology ℤ (univ : Set (Fin n → ℝ)) ({0}ᶜ : Set (Fin n → ℝ)) (subset_univ _) n
    →ₗ[ℤ] ℤ)

omit [CommRing Λ] in
/-- **Relations of classes give relations of pairings.**  If the class of `D` after a map `F`
commuting with the covering transformations is a combination of classes of `D' k` after covering
transformations, so are the pairings, the transformations becoming monomials. -/
theorem pairing_map_eq_sum {K : Type*} [Fintype K]
    {F : C(LogCover.Total (funs (P := standardPunctures d) (n := n)),
      LogCover.Total (funs (P := standardPunctures d) (n := n)))}
    (hF : ∀ a x, F (LogCover.deck a x) = LogCover.deck a (F x))
    (D : SlotData (funs (P := standardPunctures d) (n := n)))
    (D' : K → SlotData (funs (P := standardPunctures d) (n := n))) (c : K → ℤ)
    (b : K → Fin 2 → ℤ)
    (h : coverMap ℤ F ≫ D.chart.localClass ℤ n =
      ∑ k, c k • (coverMap ℤ (LogCover.deckMap (b k)) ≫ (D' k).chart.localClass ℤ n))
    (y : (singularChainComplexB ℤ
      (LogCover.Total (funs (P := standardPunctures d) (n := n)))).homology n) :
    D.chart.pairing ℤ ε D.translatesLocallyFinite ((coverMap ℤ F).hom y) =
      ∑ k, (D' k).chart.pairing ℤ ε (D' k).translatesLocallyFinite y *
        MonoidAlgebra.single (Multiplicative.ofAdd (b k)) (c k) := by
  have hequiv : ∀ (g : Multiplicative (Fin 2 → ℤ)) x, F (g • x) = g • F x := fun g x => hF _ x
  have hcF : (D.chart.comap F).TranslatesLocallyFinite (Multiplicative (Fin 2 → ℤ)) :=
    fun C hC => by
    refine (D.translatesLocallyFinite _ (hC.image F.continuous)).subset ?_
    rintro g ⟨x, hx, hg⟩
    rw [ZeroSetChart.zeroSet_comap] at hg
    exact ⟨F x, mem_image_of_mem _ hx, by rw [← hequiv]; exact hg⟩
  rw [coverMap, ← ZeroSetChart.pairing_eq_of_localClass_eq ℤ (D.chart.comap F) ε hcF D.chart F
    hequiv D.translatesLocallyFinite (ZeroSetChart.localClass_comap ℤ _ F n) y]
  rw [ZeroSetChart.pairing_eq_sum ℤ (D.chart.comap F) ε hcF (fun k => (D' k).chart)
    (ContinuousMap.id _) (fun _ _ => rfl) c (fun k => Multiplicative.ofAdd (-b k))
    (fun k => (D' k).translatesLocallyFinite) ?_ y]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← ofAdd_neg, neg_neg, singularChainMap_id, HomologicalComplex.homologyMap_id]
    rfl
  · rw [ZeroSetChart.localClass_comap]
    refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
    have e : (ZeroSetChart.smulMap (Multiplicative.ofAdd (-b k))⁻¹ :
        C(LogCover.Total (funs (P := standardPunctures d) (n := n)),
          LogCover.Total (funs (P := standardPunctures d) (n := n)))).comp (ContinuousMap.id _) =
        LogCover.deckMap (b k) := by
      ext x
      show (Multiplicative.ofAdd (-b k))⁻¹ • x = LogCover.deck (b k) x
      rw [← ofAdd_neg, neg_neg, LogCover.smul_eq_deck, toAdd_ofAdd]
    rw [e]
    exact ModuleCat.hom_ext (LinearMap.ext fun z => (int_smul_eq_zsmul (relativeHomology ℤ
      (univ : Set (Fin n → ℝ)) ({0}ᶜ : Set (Fin n → ℝ)) (subset_univ _) n).isModule (c k) _).symm)

/-- **Relations of classes give relations of functionals**: those of the pairings at `q = u`,
`t = -u⁻¹`. -/
theorem specialise_pairing_map {K : Type*} [Fintype K]
    {F : C(LogCover.Total (funs (P := standardPunctures d) (n := n)),
      LogCover.Total (funs (P := standardPunctures d) (n := n)))}
    (hF : ∀ a x, F (LogCover.deck a x) = LogCover.deck a (F x))
    (D : SlotData (funs (P := standardPunctures d) (n := n)))
    (D' : K → SlotData (funs (P := standardPunctures d) (n := n))) (c : K → ℤ)
    (b : K → Fin 2 → ℤ)
    (h : coverMap ℤ F ≫ D.chart.localClass ℤ n =
      ∑ k, c k • (coverMap ℤ (LogCover.deckMap (b k)) ≫ (D' k).chart.localClass ℤ n))
    (y : (singularChainComplexB ℤ
      (LogCover.Total (funs (P := standardPunctures d) (n := n)))).homology n) :
    specialise u (D.chart.pairing ℤ ε D.translatesLocallyFinite ((coverMap ℤ F).hom y)) =
      ∑ k, (c k : Λ) * ((u ^ b k 0 * (-u⁻¹) ^ b k 1 : Λˣ) : Λ) *
        specialise u ((D' k).chart.pairing ℤ ε (D' k).translatesLocallyFinite y) := by
  rw [pairing_map_eq_sum ε hF D D' c b h y, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, specialise_single, toAdd_ofAdd]
  ring

variable {ε}

/-- The functional of the increasing enumeration of a set of the right size. -/
theorem rayFunctional_eq {J : Finset (Fin d)} (h : J.card = n) {e : Fin n → Fin d}
    (hmem : ∀ x, e x ∈ J) (he : StrictMono e)
    (y : (singularChainComplexB ℤ
      (LogCover.Total (funs (P := standardPunctures d) (n := n)))).homology n) :
    rayFunctional u ε J y = specialise u ((raySlots e he.injective).toSlotData.chart.pairing ℤ ε
      (raySlots e he.injective).toSlotData.translatesLocallyFinite y) := by
  obtain rfl : e = J.orderEmbOfFin h := Finset.orderEmbOfFin_unique h hmem he
  rw [rayFunctional, dif_pos h]

variable {i : Fin (d - 1)}
  {F : C(LogCover.Total (funs (P := standardPunctures d) (n := n)),
    LogCover.Total (funs (P := standardPunctures d) (n := n)))}

/-- **Neither of the exchanged punctures.** -/
theorem rayFunctional_map_of_avoid (hF : IsTwistLift i F) {J : Finset (Fin d)} (hJ : J.card = n)
    (hi : ∀ x ∈ J, (x : ℕ) ≠ i ∧ (x : ℕ) ≠ i + 1)
    (y : (singularChainComplexB ℤ
      (LogCover.Total (funs (P := standardPunctures d) (n := n)))).homology n) :
    rayFunctional u ε J ((coverMap ℤ F).hom y) = rayFunctional u ε J y := by
  have he := (J.orderEmbOfFin hJ).strictMono
  have hmem := J.orderEmbOfFin_mem hJ
  rw [rayFunctional_eq u hJ hmem he, rayFunctional_eq u hJ hmem he]
  refine (specialise_pairing_map u ε hF.map_deck _
    (fun _ : Unit => (raySlots _ he.injective).toSlotData) (fun _ => 1) (fun _ => 0) ?_ y).trans ?_
  · rw [Fintype.sum_unique, one_smul, coverMap_deckMap_zero, Category.id_comp]
    exact lift_comp_rayClass_of_avoid ℤ hF _ he.injective fun k => hi _ (hmem k)
  · simp

/-- Exchanging a member of an increasing sequence with a neighbour outside it keeps it
increasing. -/
theorem strictMono_update_of_neighbour {e : Fin n → Fin d} (he : StrictMono e) {k₀ : Fin n}
    {b : Fin d} (hb : ((b : ℕ) = e k₀ + 1 ∨ (b : ℕ) + 1 = e k₀) ∧ ∀ k, e k ≠ b) :
    StrictMono (Function.update e k₀ b) := by
  intro k l hkl
  have h := Fin.lt_def.1 (he hkl)
  by_cases hk : k = k₀
  · subst hk
    rw [Function.update_self, Function.update_of_ne hkl.ne', Fin.lt_def]
    have := Fin.val_injective.ne (hb.2 l)
    omega
  · rw [Function.update_of_ne hk]
    by_cases hl : l = k₀
    · subst hl
      rw [Function.update_self, Fin.lt_def]
      have := Fin.val_injective.ne (hb.2 k)
      omega
    · rw [Function.update_of_ne hl]
      exact he hkl

/-- The sequence that has a neighbour in the place of one member lists the changed set. -/
theorem update_mem_insert_erase {J : Finset (Fin d)} {e : Fin n → Fin d}
    (hmem : ∀ k, e k ∈ J) (he : Function.Injective e) (k₀ : Fin n) (b : Fin d) (k : Fin n) :
    Function.update e k₀ b k ∈ insert b (J.erase (e k₀)) := by
  by_cases hk : k = k₀
  · subst hk
    simp
  · rw [Function.update_of_ne hk]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨he.ne hk, hmem k⟩)

/-- **The right one of the exchanged punctures.** -/
theorem rayFunctional_map_of_right (hF : IsTwistLift i F) {J : Finset (Fin d)} (hJ : J.card = n)
    {a b : Fin d} (ha : (a : ℕ) = i) (hb : (b : ℕ) = i + 1) (hbJ : b ∈ J) (haJ : a ∉ J)
    (y : (singularChainComplexB ℤ
      (LogCover.Total (funs (P := standardPunctures d) (n := n)))).homology n) :
    rayFunctional u ε J ((coverMap ℤ F).hom y) = rayFunctional u ε (insert a (J.erase b)) y := by
  have he := (J.orderEmbOfFin hJ).strictMono
  have hmem := J.orderEmbOfFin_mem hJ
  obtain ⟨k₀, hk₀⟩ : ∃ k, J.orderEmbOfFin hJ k = b := by
    rw [← Set.mem_range, Finset.range_orderEmbOfFin]
    exact hbJ
  have hoff : ∀ k, J.orderEmbOfFin hJ k ≠ a := fun k e => haJ (e ▸ hmem k)
  have he' : StrictMono (Function.update (J.orderEmbOfFin hJ) k₀ a) :=
    strictMono_update_of_neighbour he ⟨Or.inr (by rw [hk₀]; omega), hoff⟩
  have hmem' : ∀ k, Function.update (J.orderEmbOfFin hJ) k₀ a k ∈ insert a (J.erase b) :=
    fun k => hk₀ ▸ update_mem_insert_erase hmem he.injective k₀ a k
  have hcard : (insert a (J.erase b)).card = n := by
    rw [Finset.card_insert_of_notMem fun h => haJ (Finset.mem_of_mem_erase h),
      Finset.card_erase_add_one hbJ, hJ]
  have hother : ∀ k, k ≠ k₀ → (J.orderEmbOfFin hJ k : ℕ) ≠ i ∧
      (J.orderEmbOfFin hJ k : ℕ) ≠ i + 1 := fun k hk =>
    ⟨fun e => hoff k (Fin.ext (e.trans ha.symm)),
      fun e => hk (he.injective ((Fin.ext (e.trans hb.symm)).trans hk₀.symm))⟩
  rw [rayFunctional_eq u hJ hmem he, rayFunctional_eq u hcard hmem' he']
  refine (specialise_pairing_map u ε hF.map_deck _
    (fun _ : Unit => (raySlots _ he'.injective).toSlotData) (fun _ => 1) (fun _ => 0) ?_ y).trans
      ?_
  · rw [Fintype.sum_unique, one_smul, coverMap_deckMap_zero, Category.id_comp]
    exact lift_comp_rayClass_of_right ℤ hF _ he.injective k₀ (by rw [hk₀, hb]) hother _
      he'.injective (by rw [Function.update_self, ha]) fun k hk => Function.update_of_ne hk _ _
  · simp

/-- **The left one of the exchanged punctures.** -/
theorem rayFunctional_map_of_left (hF : IsTwistLift i F) {J : Finset (Fin d)} (hJ : J.card = n)
    {a b : Fin d} (ha : (a : ℕ) = i) (hb : (b : ℕ) = i + 1) (haJ : a ∈ J) (hbJ : b ∉ J)
    (y : (singularChainComplexB ℤ
      (LogCover.Total (funs (P := standardPunctures d) (n := n)))).homology n) :
    rayFunctional u ε J ((coverMap ℤ F).hom y) =
      (1 - (u : Λ)) * rayFunctional u ε J y +
        u * rayFunctional u ε (insert b (J.erase a)) y := by
  have he := (J.orderEmbOfFin hJ).strictMono
  have hmem := J.orderEmbOfFin_mem hJ
  obtain ⟨k₀, hk₀⟩ : ∃ k, J.orderEmbOfFin hJ k = a := by
    rw [← Set.mem_range, Finset.range_orderEmbOfFin]
    exact haJ
  have hoff : ∀ k, J.orderEmbOfFin hJ k ≠ b := fun k e => hbJ (e ▸ hmem k)
  have he' : StrictMono (Function.update (J.orderEmbOfFin hJ) k₀ b) :=
    strictMono_update_of_neighbour he ⟨Or.inl (by rw [hk₀]; omega), hoff⟩
  have hmem' : ∀ k, Function.update (J.orderEmbOfFin hJ) k₀ b k ∈ insert b (J.erase a) :=
    fun k => hk₀ ▸ update_mem_insert_erase hmem he.injective k₀ b k
  have hcard : (insert b (J.erase a)).card = n := by
    rw [Finset.card_insert_of_notMem fun h => hbJ (Finset.mem_of_mem_erase h),
      Finset.card_erase_add_one haJ, hJ]
  have hother : ∀ k, k ≠ k₀ → (J.orderEmbOfFin hJ k : ℕ) ≠ i ∧
      (J.orderEmbOfFin hJ k : ℕ) ≠ i + 1 := fun k hk =>
    ⟨fun e => hk (he.injective ((Fin.ext (e.trans ha.symm)).trans hk₀.symm)),
      fun e => hoff k (Fin.ext (e.trans hb.symm))⟩
  rw [rayFunctional_eq u hJ hmem he, rayFunctional_eq u hJ hmem he,
    rayFunctional_eq u hcard hmem' he']
  refine (specialise_pairing_map u ε hF.map_deck _
    ![(raySlots _ he.injective).toSlotData, (raySlots _ he.injective).toSlotData,
      (raySlots _ he'.injective).toSlotData] ![1, -1, 1] ![0, ![1, 0], ![1, 0]] ?_ y).trans ?_
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_smul, neg_one_smul,
      coverMap_deckMap_zero, Category.id_comp, ← sub_eq_add_neg]
    exact lift_comp_rayClass_of_left ℤ hF _ he.injective k₀ (by rw [hk₀, ha]) hother _
      he'.injective (by rw [Function.update_self, hb]) fun k hk => Function.update_of_ne hk _ _
  · simp [Fin.sum_univ_three]
    ring

/-- **Both exchanged punctures.**  Here the relation at `q t = -1` is used. -/
theorem rayFunctional_map_of_both (hF : IsTwistLift i F) {J : Finset (Fin d)} (hJ : J.card = n)
    {a b : Fin d} (ha : (a : ℕ) = i) (hb : (b : ℕ) = i + 1) (haJ : a ∈ J) (hbJ : b ∈ J)
    (y : (singularChainComplexB ℤ
      (LogCover.Total (funs (P := standardPunctures d) (n := n)))).homology n) :
    rayFunctional u ε J ((coverMap ℤ F).hom y) = rayFunctional u ε J y := by
  have he := (J.orderEmbOfFin hJ).strictMono
  have hmem := J.orderEmbOfFin_mem hJ
  obtain ⟨k₀, hk₀⟩ : ∃ k, J.orderEmbOfFin hJ k = a := by
    rw [← Set.mem_range, Finset.range_orderEmbOfFin]
    exact haJ
  obtain ⟨k₁, hk₁⟩ : ∃ k, J.orderEmbOfFin hJ k = b := by
    rw [← Set.mem_range, Finset.range_orderEmbOfFin]
    exact hbJ
  have hlt : k₀ < k₁ := he.lt_iff_lt.1 (by rw [hk₀, hk₁, Fin.lt_def]; omega)
  have hbet : ∀ k, ¬(k₀ < k ∧ k < k₁) := fun k ⟨h, h'⟩ => by
    have := Fin.lt_def.1 (he h)
    have := Fin.lt_def.1 (he h')
    rw [hk₀] at *
    rw [hk₁] at *
    omega
  have hother : ∀ k, k ≠ k₀ → k ≠ k₁ → (J.orderEmbOfFin hJ k : ℕ) ≠ i ∧
      (J.orderEmbOfFin hJ k : ℕ) ≠ i + 1 := fun k h h' =>
    ⟨fun e => h (he.injective ((Fin.ext (e.trans ha.symm)).trans hk₀.symm)),
      fun e => h' (he.injective ((Fin.ext (e.trans hb.symm)).trans hk₁.symm))⟩
  obtain ⟨D, -, hD⟩ := lift_comp_rayClass_of_both ℤ hF _ he.injective k₀ k₁ hlt hbet
    (by rw [hk₀, ha]) (by rw [hk₁, hb]) hother
  rw [rayFunctional_eq u hJ hmem he, rayFunctional_eq u hJ hmem he]
  refine (specialise_pairing_map u ε hF.map_deck _
    ![D.toSlotData, D.toSlotData, (raySlots _ he.injective).toSlotData] ![1, 1, -1]
    ![0, ![1, 1], ![1, 1]] ?_ y).trans ?_
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_smul, neg_one_smul,
      coverMap_deckMap_zero, Category.id_comp, ← sub_eq_add_neg]
    exact hD.trans (by rw [Preadditive.comp_sub, add_sub_assoc])
  · simp [Fin.sum_univ_three]

end Braid.Config
