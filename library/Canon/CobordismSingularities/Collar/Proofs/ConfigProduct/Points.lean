import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Values

/-!
# The points of products of configurations with a link

The points of the product of a part are those at which it has a value.  They form, for each
codimension, the product of a stand-in with the moved wall or with the sum of the moved double and
the double of the link; products of different parts are disjoint, they use only the coordinates of
their strata, and their folded points with values are the strata of the product.

## Main definitions

* `CobordismSingularities.Collar.productPart x σ β`: the points.

## Main results

* `CobordismSingularities.Collar.mem_productPart_iff`: the points by doubles.
* `CobordismSingularities.Collar.disjoint_productPart`: different parts have no common point.
* `CobordismSingularities.Collar.coordPart_eq_zero_of_isProductValue`: the coordinates used.
* `CobordismSingularities.Collar.image_productPart`: their folded points with values.
-/

open Set Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ} {X Y : SingularityShape n (k + 1)} {m : ℕ} {K : Fin n → ℕ}
  {a : SimplexCategory} {σ : StructuredFamily (fieldStructure (configType Y)) m K a} {β : Fin m}
  {x : X.Label (Fin.last k).succ}

/-- The points of the product of a part with the link at `x`. -/
def productPart (x : X.Label (Fin.last k).succ)
    (σ : StructuredFamily (fieldStructure (configType Y)) m K a) (β : Fin m) :
    Set (Point n a.len) :=
  {p | ∃ v, IsProductValue x σ β p v}

/-- **The points of a product.** -/
theorem mem_productPart_iff (hn : k < n) (hx : X.IsLink (Fin.last k) x) (h : IsConfigPart σ β)
    {p : Point n a.len} :
    p ∈ productPart x σ β ↔
      (IsStandIn n (k + 1) p.1.1 ∧ linkBack k (coordPart n p.1.1) = 0 ∧
        collarPoint k p ∈ doublePart σ β (k + 1)) ∨
      ∃ j : Fin (k + 1), IsStandIn n j p.1.1 ∧
        fold (k - (j : ℕ)) (linkBack k (coordPart n p.1.1)) ∈ linkPositions x j ∧
        collarPoint k p ∈ doublePart σ β k := by
  constructor
  · rintro ⟨v, hv⟩
    rcases (isProductValue_iff hn hx h).1 hv with ⟨hs, h0, hp, -⟩ | ⟨j, w, hs, hw, hp, -⟩
    · exact Or.inl ⟨hs, h0, hp⟩
    · exact Or.inr ⟨j, hs, hw.fold_mem, hp⟩
  · rintro (⟨hs, h0, hp⟩ | ⟨j, hs, he, hp⟩)
    · exact ⟨_, (isProductValue_iff hn hx h).2 (Or.inl ⟨hs, h0, hp, rfl⟩)⟩
    · obtain ⟨w, hw, -⟩ := exists_isLinkFrame hx he
      exact ⟨_, (isProductValue_iff hn hx h).2 (Or.inr ⟨j, w, hs, hw, hp, rfl⟩)⟩

/-- The products of different parts are disjoint. -/
theorem disjoint_productPart (hn : k < n) (hx : X.IsLink (Fin.last k) x) (hσ : IsConfig σ)
    {β β' : Fin m} (hne : β ≠ β') : Disjoint (productPart x σ β) (productPart x σ β') := by
  refine Set.disjoint_left.2 fun p hp hp' ↦ ?_
  have key : ∀ {i : ℕ}, collarPoint k p ∈ doublePart σ β i →
      collarPoint k p ∈ doublePart σ β' i → False := fun h h' ↦
    Set.disjoint_left.1 (σ.family.disjoint hne) h h'
  rcases (mem_productPart_iff hn hx (hσ β)).1 hp with ⟨hs, -, hd⟩ | ⟨j, hs, -, hd⟩ <;>
  rcases (mem_productPart_iff hn hx (hσ β')).1 hp' with ⟨hs', -, hd'⟩ | ⟨j', hs', -, hd'⟩
  · exact key hd hd'
  · have := Nat.cast_injective (R := ℝ) (hs.tag.symm.trans hs'.tag)
    omega
  · have := Nat.cast_injective (R := ℝ) (hs.tag.symm.trans hs'.tag)
    omega
  · exact key hd hd'

/-- A point of a product uses only the coordinates of its stratum. -/
theorem coordPart_eq_zero_of_isProductValue (hn : k < n) (hx : X.IsLink (Fin.last k) x)
    (h : IsConfigPart σ β) {p : Point n a.len} {v : ConfigValue X}
    (hv : IsProductValue x σ β p v) {q : ℕ} (hq : q ∉ stratumCoords (k + 1) (codim v)) :
    coordPart n p.1.1 q = 0 := by
  have hsplit := collarMove_collarBack_add (k := k) (coordPart n p.1.1)
  rw [← hsplit]
  rcases (isProductValue_iff hn hx h).1 hv with ⟨-, h0, hp, rfl⟩ | ⟨j, w, -, hw, hp, rfl⟩
  · rw [codim_wallValue] at hq
    have hzero : linkEmb (k + 1) k 0 = 0 := push_zero (linkCoord_injective k.le_succ)
    rw [h0, hzero, add_zero]
    refine collarMove_eq_zero_of_notMem_top ?_ hq
    exact h.doublePart_support hp fun h' ↦ h'.elim (by omega) fun h' ↦ by omega
  · rw [codim_linkSumValue] at hq
    have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
    obtain ⟨z, hz, hze⟩ := hw.fold_mem
    have hlink : ∀ r ∉ stratumCoords k j, linkBack k (coordPart n p.1.1) r = 0 := fun r hr ↦ by
      have h0 := congrFun hze r
      simp only [(hx.1.2.1 j 0 z hz r hr).1, fold] at h0
      split_ifs at h0
      · exact abs_eq_zero.1 h0.symm
      · exact h0.symm
    have hnot : q ∉ collarCoords k := by
      rintro (rfl | h')
      · exact hq (zero_mem_stratumCoords hj)
      · rcases h' with h' | ⟨h', hd⟩
        · omega
        · exact hq (Or.inr ⟨h', (pow_dvd_pow 2 (hj.trans k.le_succ)).trans hd⟩)
    rw [Pi.add_apply, collarMove_eq_zero _ hnot,
      linkEmb_mem_stratumCoords hj k.le_succ _ hlink hq, add_zero]

/-- Folding twice is folding. -/
theorem fold_fold (c : ℕ) (u : ℕ → ℝ) : fold c (fold c u) = fold c u := by
  funext p
  simp only [fold]
  split_ifs <;> simp

/-- **The strata of a product are the folded points with their values.** -/
theorem image_productPart (hn : k < n) (hx : X.IsLink (Fin.last k) x) (h : IsConfigPart σ β)
    (v : Point n a.len → ConfigValue X)
    (hv : ∀ p ∈ productPart x σ β, IsProductValue x σ β p (v p)) :
    (fun p ↦ ((((foldedCoord p.1.1 (v p), p.1.2), p.2) : Point n a.len), v p)) ''
        productPart x σ β = productStrata x (strata σ β) := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (hv p hp).2
  · intro hz
    obtain ⟨⟨⟨c, t⟩, s⟩, u⟩ := z
    have hcod : codim u ≤ n := by
      have : codim u < k + 2 := u.1.ofTopology.1.isLt
      omega
    have hfold : fold (k + 1 - codim u) c = c := by
      rcases (mem_productStrata_iff hn hx).1 hz with
        ⟨zS, -, -, he⟩ | ⟨zS, hS, hc, j, xE, w, hxE, -, he⟩
      · obtain rfl : u = _ := congrArg Prod.snd he
        rw [codim_wallValue, Nat.sub_self]
        exact funext fun q ↦ if_neg (Nat.not_lt_zero q)
      · obtain rfl : u = _ := congrArg Prod.snd he
        obtain rfl : c = _ := congrArg (fun y ↦ y.1.1.1) he
        obtain ⟨q, hq, rfl⟩ := (mem_strata_codim_iff h (by omega)).1 ⟨hS, hc⟩
        rw [codim_linkSumValue, add_comm (linkEmb _ _ _),
          fold_collarMove_add (Nat.lt_succ_iff.1 j.isLt) (fun r hr ↦ by
            simp [fold, h.doublePart_support hq hr]), hxE, Nat.add_sub_cancel_left, fold_fold]
    let p : Point n a.len := ((placeCoord n (codim u) c, t), s)
    have hfc : foldedCoord p.1.1 u = c := by
      show fold _ (coordPart n (placeCoord n (codim u) c)) = c
      rw [coordPart_placeCoord, hfold]
    have hp : IsProductValue x σ β p u := ⟨isStandIn_placeCoord hcod c, by rw [hfc]; exact hz⟩
    refine ⟨p, ⟨u, hp⟩, ?_⟩
    have hvp := (hv p ⟨u, hp⟩).unique hn hx h hp
    simp only [hvp, hfc]
    rfl

/-- The value of a product is kept when the stand-in or the signs of radial coordinates change. -/
theorem IsProductValue.of_fold {p : Point n a.len} {v : ConfigValue X}
    (hv : IsProductValue x σ β p v) {y : ℕ → ℝ} (hy : IsStandIn n (codim v) y)
    (hf : foldedCoord y v = foldedCoord p.1.1 v) : IsProductValue x σ β ((y, p.1.2), p.2) v :=
  ⟨hy, by rw [hf]; exact hv.2⟩

end CobordismSingularities.Collar
