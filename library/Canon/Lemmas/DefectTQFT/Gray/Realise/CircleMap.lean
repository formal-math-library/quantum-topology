/-
A decorated circle mapped onto the middle square.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.CyclicOrder
import Canon.Lemmas.DefectTQFT.Gray.Realise.SquareLoop

/-!
# Decorated circles on the middle square

A strictly increasing choice of parameters of the loop around the middle square for the vertices
of a circle in their cyclic order, over one period, gives a piecewise linear homeomorphism of the
realisation with the boundary of the square: on an edge it is the loop after the affine
interpolation of the parameters.

## Main results

* `DefectTQFT.StratifiedComplex.CyclicOrder.exists_squareMap`
-/

open Set

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex.CyclicOrder

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 2} (C : CyclicOrder S) (r : ℕ → ℝ)

/-- The parameter of a point of the edge after the vertex `i`. -/
def param (i : ℕ) (x : ℕ → ℝ) : ℝ :=
  x (C.vertex i) * r i + x (C.vertex (i + 1)) * r (i + 1)

/-- The weights of a point of an edge sum to one. -/
theorem add_eq_one {x : S.Space} {i : ℕ}
    (hx : S.support x.1 ⊆ {C.vertex i, C.vertex (i + 1)}) :
    x.1 (C.vertex i) + x.1 (C.vertex (i + 1)) = 1 := by
  have h := sum_eq_one S x (subset_vertexFinset (C.edge_mem i)) hx
  rwa [Finset.sum_pair (C.vertex_ne_succ i)] at h

/-- An edge determines its first vertex. -/
theorem eq_of_edge_eq {i j : ℕ} (hi : i < C.size) (hj : j < C.size)
    (h : ({C.vertex i, C.vertex (i + 1)} : Finset ℕ) = {C.vertex j, C.vertex (j + 1)}) :
    i = j := by
  have h3 := C.three_le
  have hm : C.vertex i ∈ ({C.vertex j, C.vertex (j + 1)} : Finset ℕ) := h ▸ by simp
  have hm' : C.vertex (i + 1) ∈ ({C.vertex j, C.vertex (j + 1)} : Finset ℕ) := h ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton, C.vertex_eq_iff, Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt hj] at hm hm'
  have hsucc : ∀ k < C.size, (k + 1) % C.size = if k + 1 = C.size then 0 else k + 1 := by
    intro k hk
    split_ifs with h'
    · rw [h', Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hsucc i hi, hsucc j hj] at hm'
  rw [hsucc j hj] at hm
  rcases hm with hm | hm <;> [exact hm; skip]
  rcases hm' with hm' | hm' <;> split_ifs at hm hm' <;> omega

/-- The parameters give a map of the realisation onto a period of the loop. -/
theorem exists_squareMap (hr : ∀ i < C.size, r i < r (i + 1)) (h0 : 0 ≤ r 0) (h0' : r 0 < 1)
    (hN : r C.size = r 0 + 4) {X : Set (Fin 3 → ℝ)}
    (hX : squareLoop '' Ico (r 0) (r 0 + 4) = X) :
    ∃ e : S.Space ≃ₜ X,
      (∀ x, PL.IsAffineSelectionAt Subtype.val (Subtype.val ∘ e) x) ∧
      (∀ y, PL.IsAffineSelectionAt Subtype.val (Subtype.val ∘ e.symm) y) ∧
      ∀ (x : S.Space), ∀ i < C.size, S.support x.1 ⊆ {C.vertex i, C.vertex (i + 1)} →
        (e x).1 = squareLoop (C.param r i x.1) := by
  classical
  have hmono : ∀ i j, i ≤ j → j ≤ C.size → r i ≤ r j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun hj => (ih (by omega)).trans (hr j (by omega)).le
  have hex : ∀ x : S.Space, ∃ i, i < C.size ∧
      S.support x.1 ⊆ {C.vertex i, C.vertex (i + 1)} ∧ x.1 (C.vertex i) ≠ 0 := fun x => by
    obtain ⟨i, hi, h | h⟩ := (C.isSome_label _).1 x.2.2.2.1
    · exact ⟨i, hi, h.le.trans (by simp), (ne_zero_iff_mem_support x _).2 (by simp [h])⟩
    · exact ⟨i, hi, h.le, (ne_zero_iff_mem_support x _).2 (by simp [h])⟩
  choose idx hidx hsupp hpos using hex
  let φ : S.Space → Fin 3 → ℝ := fun x => squareLoop (C.param r (idx x) x.1)
  have hkey : ∀ (x : S.Space), ∀ i < C.size,
      S.support x.1 ⊆ {C.vertex i, C.vertex (i + 1)} → φ x = squareLoop (C.param r i x.1) := by
    intro x i hi hs
    have hi' := hidx x
    have hs' := hsupp x
    have ht := hpos x
    change squareLoop (C.param r (idx x) x.1) = _
    generalize idx x = j at hi' hs' ht
    rcases eq_or_ne j i with rfl | hne
    · rfl
    have hone : S.support x.1 = {C.vertex j} := by
      have hmem := (ne_zero_iff_mem_support x _).1 ht
      by_contra hne'
      have hfull : S.support x.1 = {C.vertex j, C.vertex (j + 1)} := by
        refine subset_antisymm hs' fun v hv => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact hmem
        · by_contra hv
          refine hne' (subset_antisymm (fun w hw => ?_) (Finset.singleton_subset_iff.2 hmem))
          have hw' := hs' hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw' ⊢
          exact hw'.resolve_right fun e => hv (e ▸ hw)
      have hsub := hfull ▸ hs
      exact hne (C.eq_of_edge_eq hi' hi (Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_pair (C.vertex_ne_succ j), Finset.card_pair (C.vertex_ne_succ i)])))
    have hx := eq_single_of_support_subset_singleton x hone.le
    have hpj : C.param r j x.1 = r j := by
      simp [param, hx, (C.vertex_ne_succ j).symm]
    rw [hpj]
    have hji := hs (hone ▸ Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hji
    rcases hji with hji | hji
    · have := C.vertex_eq_iff.1 hji
      rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hi] at this
      exact absurd this hne
    have hpi : C.param r i x.1 = r (i + 1) := by
      rw [param, hx, hji, Pi.single_eq_same, Pi.single_eq_of_ne (C.vertex_ne_succ i)]
      ring
    have hm := C.vertex_eq_iff.1 hji
    rw [Nat.mod_eq_of_lt hi'] at hm
    rw [hpi]
    rcases (by omega : i + 1 < C.size ∨ i + 1 = C.size) with h | h
    · rw [hm, Nat.mod_eq_of_lt h]
    · rw [hm, h, Nat.mod_self, hN, squareLoop_add_four h0 h0'.le]
  have hrange : ∀ x, C.param r (idx x) x.1 ∈ Ico (r (idx x)) (r (idx x + 1)) := fun x => by
    have h1 := C.add_eq_one (hsupp x)
    have h2 := x.2.1 (C.vertex (idx x))
    have h3 := x.2.1 (C.vertex (idx x + 1))
    have h4 := hr _ (hidx x)
    have h5 : 0 < x.1 (C.vertex (idx x)) := lt_of_le_of_ne h2 (hpos x).symm
    constructor <;> simp only [param] <;>
      nlinarith [mul_pos h5 (sub_pos.2 h4), mul_nonneg h3 (sub_nonneg.2 h4.le),
        congrArg (· * r (idx x)) h1, congrArg (· * r (idx x + 1)) h1]
  have hperiod : ∀ x, C.param r (idx x) x.1 ∈ Ico (r 0) (r 0 + 4) := fun x =>
    ⟨(hmono 0 _ (Nat.zero_le _) (hidx x).le).trans (hrange x).1,
      (hrange x).2.trans_le (hN ▸ hmono _ _ (hidx x) le_rfl)⟩
  have hinj : Function.Injective φ := fun x y hxy => by
    have hp := squareLoop_injOn h0 h0' (hperiod x) (hperiod y) hxy
    have hx := hrange x
    have hy := hrange y
    rw [← hp] at hy
    have hij : idx x = idx y := by
      rcases lt_trichotomy (idx x) (idx y) with h | h | h
      · linarith [hx.2, hy.1, hmono _ _ h (hidx y).le]
      · exact h
      · linarith [hy.2, hx.1, hmono _ _ h (hidx x).le]
    have hsx := hsupp x
    have hsy := hsupp y
    rw [← hij] at hp hsy
    have h4 := hr _ (hidx x)
    have h1 := C.add_eq_one hsx
    have h2 := C.add_eq_one hsy
    simp only [param] at hp
    refine Subtype.ext (funext fun v => ?_)
    by_cases hv : v ∈ ({C.vertex (idx x), C.vertex (idx x + 1)} : Finset ℕ)
    · have hw : x.1 (C.vertex (idx x)) = y.1 (C.vertex (idx x)) := by
        refine mul_left_cancel₀ (sub_ne_zero.2 h4.ne) ?_
        linear_combination hp - r (idx x + 1) * h1 + r (idx x + 1) * h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hw
      · linarith
    · rw [eq_zero_of_support_subset x hsx hv, eq_zero_of_support_subset y hsy hv]
  have hsurj : range φ = X := by
    rw [← hX]
    refine subset_antisymm (range_subset_iff.2 fun x => mem_image_of_mem _ (hperiod x)) ?_
    rintro _ ⟨s, hs, rfl⟩
    have hfind : ∃ i, s < r (i + 1) := ⟨C.size - 1, by
      rw [Nat.sub_add_cancel (by have := C.three_le; omega), hN]
      exact hs.2⟩
    set i := Nat.find hfind with hidef
    have hi : i < C.size := (Nat.find_le (n := C.size - 1) (by
      rw [Nat.sub_add_cancel (by have := C.three_le; omega), hN]
      exact hs.2)).trans_lt (by have := C.three_le; omega)
    have hlt : s < r (i + 1) := Nat.find_spec hfind
    have hle : r i ≤ s := by
      rcases Nat.eq_zero_or_pos i with h | h
      · rw [h]; exact hs.1
      · have := Nat.find_min hfind (show i - 1 < i by omega)
        rw [Nat.sub_add_cancel h] at this
        exact not_lt.1 this
    have hd : 0 < r (i + 1) - r i := sub_pos.2 (hr i hi)
    let t := (s - r i) / (r (i + 1) - r i)
    have ht : 0 ≤ t ∧ t < 1 :=
      ⟨div_nonneg (sub_nonneg.2 hle) hd.le, (div_lt_one hd).2 (by linarith)⟩
    let w : ℕ → ℝ := fun v =>
      if v = C.vertex i then 1 - t else if v = C.vertex (i + 1) then t else 0
    have hne := C.vertex_ne_succ i
    have hw : w ∈ S.points := mem_points_of_mem_faces (C.edge_mem i)
      (fun v => by simp only [w]; split_ifs <;> linarith [ht.1, ht.2])
      (fun v hv => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        simp [w, hv.1, hv.2])
      (by rw [Finset.sum_pair hne]; simp [w, hne.symm])
    refine ⟨⟨w, hw⟩, (hkey _ i hi ?_).trans ?_⟩
    · intro v hv
      by_contra hv'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv'
      exact (Finset.mem_filter.1 hv).2 (by simp [w, hv'.1, hv'.2])
    · congr 1
      simp only [param, w, t, if_true, if_neg hne.symm]
      field_simp
      ring
  have hcont : Continuous φ := by
    refine (locallyFinite_of_finite fun i : Fin C.size =>
      {x : S.Space | S.support x.1 ⊆ {C.vertex i, C.vertex (i + 1)}}).continuous
        (eq_univ_iff_forall.2 fun x => mem_iUnion.2 ⟨⟨idx x, hidx x⟩, hsupp x⟩) (fun i => ?_)
        fun i => ?_
    · have : {x : S.Space | S.support x.1 ⊆ {C.vertex i, C.vertex (i + 1)}} =
          ⋂ v ∈ {v | v ∉ ({C.vertex i, C.vertex (i + 1)} : Finset ℕ)},
            {x : S.Space | x.1 v = 0} := by
        ext x
        simp only [mem_iInter, Set.mem_ofPred_eq, Finset.subset_iff, ← ne_zero_iff_mem_support]
        exact forall_congr' fun v => not_imp_comm
      rw [this]
      exact isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply v).comp continuous_subtype_val) continuous_const
    · refine (continuous_squareLoop.comp ?_).continuousOn.congr fun x hx => hkey x i i.2 hx
      exact (((continuous_apply _).comp continuous_subtype_val).mul continuous_const).add
        (((continuous_apply _).comp continuous_subtype_val).mul continuous_const)
  let F : S.Space ≃ X := (Equiv.ofInjective φ hinj).trans (Equiv.setCongr hsurj)
  have hF : Continuous F := continuous_induced_rng.2 hcont
  refine ⟨hF.homeoOfEquivCompactToT2, fun x => ?_, fun y => ?_, hkey⟩
  · let line : ℕ → ℝ →ᵃ[ℝ] Fin 3 → ℝ := fun b =>
      (AffineMap.lineMap (squareLoop b) (squareLoop (b + 1))).comp
        (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (b : ℝ))
    let a : ℕ × ℕ → (ℕ → ℝ) →ᵃ[ℝ] Fin 3 → ℝ := fun k => (line k.2).comp
      (r k.1 • (LinearMap.proj (C.vertex k.1) : (ℕ → ℝ) →ₗ[ℝ] ℝ) +
        r (k.1 + 1) • LinearMap.proj (C.vertex (k.1 + 1))).toAffineMap
    refine ⟨univ, Filter.univ_mem, (Finset.range C.size ×ˢ Finset.range 5).image a, fun z _ => ?_⟩
    have hp := hperiod z
    obtain ⟨b, hb, hb0, hb1⟩ := exists_nat_le (h0.trans hp.1) (by linarith [hp.2])
    refine ⟨a (idx z, b), Finset.mem_image_of_mem _ (Finset.mem_product.2
      ⟨Finset.mem_range.2 (hidx z), Finset.mem_range.2 hb⟩), ?_⟩
    change φ z = _
    simp only [φ, a, line, AffineMap.comp_apply, LinearMap.coe_toAffineMap, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, AffineMap.coe_sub,
      AffineMap.coe_id, AffineMap.const_apply, Pi.sub_apply, id_eq]
    rw [squareLoop_eq_lineMap hb hb0 hb1.le]
    simp only [param, mul_comm]
  · let a : ℕ × ℕ → (Fin 3 → ℝ) →ᵃ[ℝ] ℕ → ℝ := fun k =>
      (AffineMap.lineMap (Pi.single (C.vertex k.1) (1 : ℝ) : ℕ → ℝ)
          (Pi.single (C.vertex (k.1 + 1)) 1)).comp
        ((r (k.1 + 1) - r k.1)⁻¹ • (squareParam k.2 - AffineMap.const ℝ _ (r k.1)))
    refine ⟨univ, Filter.univ_mem, (Finset.range C.size ×ˢ Finset.range 5).image a, fun z _ => ?_⟩
    obtain ⟨x, rfl⟩ := F.surjective z
    have hp := hperiod x
    obtain ⟨b, hb, hb0, hb1⟩ := exists_nat_le (h0.trans hp.1) (by linarith [hp.2])
    refine ⟨a (idx x, b), Finset.mem_image_of_mem _ (Finset.mem_product.2
      ⟨Finset.mem_range.2 (hidx x), Finset.mem_range.2 hb⟩), ?_⟩
    change (F.symm (F x)).1 = a (idx x, b) (φ x)
    rw [Equiv.symm_apply_apply]
    simp only [φ, a, AffineMap.comp_apply, AffineMap.coe_smul, AffineMap.coe_sub, Pi.smul_apply,
      Pi.sub_apply, AffineMap.const_apply, smul_eq_mul, squareParam_squareLoop hb hb0 hb1.le]
    have hd := sub_pos.2 (hr _ (hidx x))
    have h1 := C.add_eq_one (hsupp x)
    have ht : (r (idx x + 1) - r (idx x))⁻¹ * (C.param r (idx x) x.1 - r (idx x)) =
        x.1 (C.vertex (idx x + 1)) := by
      rw [inv_mul_eq_iff_eq_mul₀ hd.ne', param]
      linear_combination r (idx x) * h1
    rw [ht, AffineMap.lineMap_apply_module]
    funext v
    have hne := C.vertex_ne_succ (idx x)
    rcases eq_or_ne v (C.vertex (idx x)) with rfl | hv
    · simp [hne]; linarith
    rcases eq_or_ne v (C.vertex (idx x + 1)) with rfl | hv'
    · simp [hne.symm]
    · simp [hv, hv', eq_zero_of_support_subset x (hsupp x)
        (show v ∉ ({C.vertex (idx x), C.vertex (idx x + 1)} : Finset ℕ) by simp [hv, hv'])]

end DefectTQFT.StratifiedComplex.CyclicOrder

end
