import Canon.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld
import Canon.Lemmas.ComplementaryLemmas.SplitReductive.MultiplicativeGroup

/-!
# Tests for the quotient of the Beilinson–Drinfeld Grassmannian by the jet group

* For one leg and one step the points of `Gr_I/G_{Σ nᵢxᵢ}` are the double cosets
  `G(O) \ G(K) / G(O)`: the class of a chain is the relative position of its step.
* For the multiplicative group over a field, one leg and one step, the points of
  `Gr_I/G_{Σ nᵢxᵢ}` are the integers; for any legs and steps every point is the class of a bounded
  chain.
-/

noncomputable section

open HopfAlgebra

namespace AlgebraicGeometry.BeilinsonDrinfeldSanity

open BeilinsonDrinfeld

section OneStep

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H] {C : Type*}

/-- The single part `I₁ = I` of a one-element set of legs. -/
abbrev onePart : Fin 1 → Fin 1 := fun _ => 0

/-- The chain `g G(O), G(O)` of a loop `g` at the point `x` of the curve: the torsor `G₀` glued
by `g`, with `G₁` trivial. -/
def oneStep (x : Fin 1 → C) (g : LoopGroup k H k) :
    ComplementaryLemmas.BeilinsonDrinfeld.fibreAction k H x onePart :=
  ⟨fun _ => ![QuotientGroup.mk g, QuotientGroup.mk 1], fun y => ⟨rfl, fun j hj => by
    obtain ⟨i, hi⟩ := y.2
    exact absurd hi (hj i (Subsingleton.elim _ _))⟩⟩

/-- Two loops give the same point of `Gr_I/G_{Σ nᵢxᵢ}`, for one leg and one step, exactly when they
have the same relative position, that is, the same double coset of the arc group. -/
theorem mk_oneStep_eq_iff (x : Fin 1 → C) (g g' : LoopGroup k H k) :
    (Quotient.mk _ (oneStep k H x g) : ChainsModJets k H x onePart) =
        Quotient.mk _ (oneStep k H x g') ↔
      DoubleCoset.mk (ArcGroup.toLoopGroup k H k).range (ArcGroup.toLoopGroup k H k).range g =
        DoubleCoset.mk _ _ g' := by
  rw [DoubleCoset.eq, Quotient.eq]
  constructor
  · rintro ⟨a, ha⟩
    have h := congrFun (congrFun (congrArg Subtype.val ha) ⟨x 0, 0, rfl⟩) 0
    obtain ⟨b, hb⟩ := QuotientGroup.eq.1 (show (QuotientGroup.mk
      (ArcGroup.toLoopGroup k H k (a ⟨x 0, 0, rfl⟩) * g') : AffineGrassmannian k H k) =
        QuotientGroup.mk g from h)
    refine ⟨_, ⟨(a ⟨x 0, 0, rfl⟩)⁻¹, rfl⟩, _, ⟨b⁻¹, rfl⟩, ?_⟩
    rw [map_inv, map_inv, hb]
    group
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, h⟩
    refine ⟨fun _ => a⁻¹, Subtype.ext (funext fun y => funext fun j => ?_)⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · change (QuotientGroup.mk (ArcGroup.toLoopGroup k H k a⁻¹ * g') :
        AffineGrassmannian k H k) = QuotientGroup.mk g
      refine QuotientGroup.eq.2 ⟨b⁻¹, ?_⟩
      rw [h, map_inv, map_inv]
      group
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      change (QuotientGroup.mk (ArcGroup.toLoopGroup k H k a⁻¹ * 1) :
        AffineGrassmannian k H k) = QuotientGroup.mk 1
      exact QuotientGroup.eq.2 ⟨a, by rw [map_inv]; group⟩

/-- For one leg and one step every point of `Gr_I/G_{Σ nᵢxᵢ}` is the class of the chain of a loop:
with `mk_oneStep_eq_iff`, the points are the double cosets `G(O) \ G(K) / G(O)`. -/
theorem exists_mk_oneStep (x : Fin 1 → C) (q : ChainsModJets k H x onePart) :
    ∃ g, Quotient.mk _ (oneStep k H x g) = q := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := Quotient.exists_rep q
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (c ⟨x 0, 0, rfl⟩ 0)
  refine ⟨g, congrArg _ (Subtype.ext (funext fun y => funext fun j => ?_))⟩
  obtain ⟨y, i, rfl⟩ := y
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine Fin.cases hg (fun j => ?_) j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact (hc _).1.symm

end OneStep

section MultiplicativeGroup

open ComplementaryLemmas.MultiplicativeGroup

variable (F : Type) [Field F]

/-- For `𝔾_m` over a field, one leg and one step, the points of `Gr_I/G_{Σ nᵢxᵢ}` are the integers:
they are the classes of the chains of the loops `tⁿ`, one for each `n`. -/
theorem bijective_mk_oneStep (x : Fin 1 → Fin 1) :
    Function.Bijective fun n : ℤ =>
      (Quotient.mk _ (oneStep F (LaurentPolynomial F) x (gmPointOfUnit F (LaurentSeries F)
        (LaurentSeries.singleUnit F n))) : ChainsModJets F (LaurentPolynomial F) x onePart) := by
  have key (g g' : LoopGroup F (LaurentPolynomial F) F) :
      (Quotient.mk _ (oneStep F (LaurentPolynomial F) x g) :
          ChainsModJets F (LaurentPolynomial F) x onePart) =
        Quotient.mk _ (oneStep F (LaurentPolynomial F) x g') ↔
      (gmPointValue F (LaurentSeries F) g : LaurentSeries F).order =
        (gmPointValue F (LaurentSeries F) g' : LaurentSeries F).order := by
    rw [mk_oneStep_eq_iff, DoubleCoset.eq]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      have ha' := (mem_range_pointsMap_iff_order_eq_zero F _ (fun _ => rfl) _).1 ha
      have hb' := (mem_range_pointsMap_iff_order_eq_zero F _ (fun _ => rfl) _).1 hb
      rw [map_mul, map_mul, LaurentSeries.order_units_mul, LaurentSeries.order_units_mul, ha', hb',
        zero_add, add_zero]
    · intro h
      refine ⟨1, one_mem _, g⁻¹ * g',
        (mem_range_pointsMap_iff_order_eq_zero F _ (fun _ => rfl) _).2 ?_, by group⟩
      rw [map_mul, map_inv, LaurentSeries.order_units_mul, LaurentSeries.order_units_inv, h,
        neg_add_cancel]
  constructor
  · intro n m h
    simpa using (key _ _).1 h
  · intro q
    obtain ⟨g, rfl⟩ := exists_mk_oneStep F (LaurentPolynomial F) x q
    exact ⟨(gmPointValue F (LaurentSeries F) g : LaurentSeries F).order, (key _ _).2 (by simp)⟩

/-- For `𝔾_m` over a field, any legs and any number of steps, every point of `Gr_I/G_{Σ nᵢxᵢ}` is
the class of a bounded chain. -/
theorem exists_chainClass_eq {C I : Type} [Fintype I] [DecidableEq C] (x : I → C) {n : ℕ}
    (p : I → Fin n) (q : ChainsModJets F (LaurentPolynomial F) x p) :
    ∃ (l : I → ℤ) (c : _),
      chainClass F (LaurentPolynomial F) (splitGm F) rootPairingBase x p l c = q := by
  classical
  obtain ⟨⟨c, hc⟩, rfl⟩ := Quotient.exists_rep q
  let m (y : Set.range x) (j : Fin n) : ℤ := (gmPointValue F (LaurentSeries F)
    ((c y j.succ).out⁻¹ * (c y j.castSucc).out) : LaurentSeries F).order
  let r (i : I) : I := (⟨i, rfl, rfl⟩ : ∃ i', x i' = x i ∧ p i' = p i).choose
  have hr (i : I) : x (r i) = x i ∧ p (r i) = p i :=
    (⟨i, rfl, rfl⟩ : ∃ i', x i' = x i ∧ p i' = p i).choose_spec
  have hrr {i i' : I} (hx : x i = x i') (hp : p i = p i') : r i = r i' := by
    simp only [r, hx, hp]
  let l (i : I) : ℤ := if i = r i then m ⟨x i, i, rfl⟩ (p i) else 0
  have hl (y : Set.range x) (j : Fin n) :
      ∑ i ∈ Finset.univ.filter (fun i => p i = j ∧ x i = y), l i = m y j := by
    by_cases h : ∃ i, p i = j ∧ x i = y
    · obtain ⟨i, rfl, hi⟩ := h
      obtain rfl : y = ⟨x i, i, rfl⟩ := Subtype.ext hi.symm
      rw [Finset.sum_eq_single (r i)]
      · have h1 : r i = r (r i) := hrr (hr i).1.symm (hr i).2.symm
        simp only [l]
        rw [if_pos h1, (hr i).2]
        congr 1
        exact Subtype.ext (hr i).1
      · intro i' hi' hne
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hi').2
        exact if_neg fun h => hne (h.trans (hrr h2 h1))
      · intro h'
        exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hr i).2, (hr i).1⟩) h'
    · rw [Finset.sum_eq_zero fun i hi => absurd ⟨i, (Finset.mem_filter.1 hi).2⟩ h]
      have h1 := (hc y).2 j fun i hi hi' => h ⟨i, hi, hi'⟩
      simp only [m, h1, inv_mul_cancel, map_one, Units.val_one, HahnSeries.order_one]
  refine ⟨l, ⟨c, hc, fun y j => ⟨(c y j.succ).out, (c y j.castSucc).out, QuotientGroup.out_eq' _,
    QuotientGroup.out_eq' _, Set.mem_iUnion₂.2 ⟨m y j, ⟨fun i => i.elim, ?_⟩, 1, ?_⟩⟩⟩, rfl⟩
  · rw [hl, sub_self]
    exact zero_mem _
  · refine QuotientGroup.eq.2 ((mem_range_pointsMap_iff_order_eq_zero F _ (fun _ => rfl) _).2 ?_)
    rw [map_one, one_mul, map_mul, map_inv, gmPointValue_tPow, LaurentSeries.order_units_mul,
      LaurentSeries.order_units_inv, LaurentSeries.order_singleUnit]
    exact neg_add_cancel (m y j)

end MultiplicativeGroup

end AlgebraicGeometry.BeilinsonDrinfeldSanity

end
