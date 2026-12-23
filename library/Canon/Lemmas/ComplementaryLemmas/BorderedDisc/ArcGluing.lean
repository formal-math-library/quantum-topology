import Canon.Lemmas.Topology.Bruschlinsky

/-!
# The classes of maps to the circle of a space glued along arcs

Let pairs of arcs of a compact space be glued.  Every map from the space to the circle is homotopic
to one that agrees on the two arcs of each pair, so it comes from the glued space.  The maps that
become null on the space before it is glued count the cycles of the graph whose vertices are the
pieces and whose edges are the pairs of arcs.

## Main results

* `ComplementaryLemmas.ArcGluing.range_pullback`: every class comes from the glued space.
* `ComplementaryLemmas.ArcGluing.add_card_le_rank`: the rank of the classes of the glued space.
-/

open Topology Module Bruschlinsky

noncomputable section

namespace ComplementaryLemmas.ArcGluing

variable {S I J : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
  [TopologicalSpace I] [CompactSpace I]

/-- Real functions on disjoint arcs extend to the space. -/
theorem exists_extension [Finite J] {c : J → C(I, S)}
    (hc : Function.Injective fun p : J × I => c p.1 p.2) (f : J → C(I, ℝ)) :
    ∃ F : C(S, ℝ), ∀ j t, F (c j t) = f j t := by
  let _ : TopologicalSpace J := ⊥
  have _ : DiscreteTopology J := ⟨rfl⟩
  have hcont : Continuous fun p : J × I => c p.1 p.2 :=
    continuous_prod_of_discrete_left.2 fun j => (c j).continuous
  let f' : C(J × I, ℝ) :=
    ⟨fun p => f p.1 p.2, continuous_prod_of_discrete_left.2 fun j => (f j).continuous⟩
  obtain ⟨F, hF⟩ := f'.exists_extension' (hcont.isClosedEmbedding hc)
  exact ⟨F, fun j t => congrFun hF (j, t)⟩

variable {a b : J → C(I, S)} {r : S → S → Prop}

/-- The projection to the glued space. -/
def proj (r : S → S → Prop) : C(S, Quot r) :=
  ⟨Quot.mk r, continuous_quot_mk⟩

section

variable (hab : Function.Injective fun p : (J ⊕ J) × I => Sum.elim a b p.1 p.2)
  (hr : ∀ x y, r x y ↔ ∃ j t, x = a j t ∧ y = b j t)
include hab hr

/-- Every class of maps to the circle comes from the glued space. -/
theorem range_pullback [Finite J] [ContractibleSpace I] :
    LinearMap.range (pullback (proj r)) = ⊤ := by
  refine LinearMap.range_eq_top.2 fun α => ?_
  obtain ⟨u, rfl⟩ := cls_surjective α
  choose f hf using fun j => isNull_of_contractibleSpace (u.comp (b j) / u.comp (a j))
  obtain ⟨F, hF⟩ := exists_extension hab (Sum.elim f 0)
  have hnull : IsNull (Circle.exp.comp F) := ⟨F, fun _ => rfl⟩
  refine ⟨cls ⟨Quot.lift (u * Circle.exp.comp F : C(S, Circle)) fun x y hxy => ?_,
    continuous_quot_lift _ (map_continuous _)⟩, ?_⟩
  · obtain ⟨j, t, rfl, rfl⟩ := (hr x y).1 hxy
    have h1 := hF (.inl j) t
    have h2 := hF (.inr j) t
    have h3 := hf j t
    simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
    simp [h1, h2, ← h3]
  · rw [pullback_cls]
    trans cls (u * Circle.exp.comp F)
    · rfl
    · rw [cls_mul, cls_eq_zero_iff.2 hnull, add_zero]

/-- For each pair of arcs there is a map from the glued space to the circle that becomes null on
the space, with a logarithm that jumps by `2π` at this pair alone. -/
theorem exists_jump [Finite J] [DecidableEq J] (j : J) :
    ∃ (F : C(S, ℝ)) (w : C(Quot r, Circle)), (∀ x, w (Quot.mk r x) = Circle.exp (F x)) ∧
      ∀ i t, F (a i t) - F (b i t) = if i = j then 2 * Real.pi else 0 := by
  obtain ⟨F, hF⟩ := exists_extension hab (Sum.elim
    (fun i => ContinuousMap.const I (if i = j then 2 * Real.pi else 0)) 0)
  have h1 (i : J) (t : I) := hF (.inl i) t
  have h2 (i : J) (t : I) := hF (.inr i) t
  simp only [Sum.elim_inl, Sum.elim_inr, ContinuousMap.const_apply, Pi.zero_apply,
    ContinuousMap.zero_apply] at h1 h2
  refine ⟨F, ⟨Quot.lift (Circle.exp.comp F) fun x y hxy => ?_,
    continuous_quot_lift _ (map_continuous _)⟩, fun x => rfl, fun i t => by rw [h1, h2, sub_zero]⟩
  obtain ⟨i, t, rfl, rfl⟩ := (hr x y).1 hxy
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, h1, h2]
  split_ifs <;> simp

/-- The rank of the classes of maps to the circle of the glued space is at least that of the
space, plus the number of pairs of arcs, plus one, minus the number of pieces. -/
theorem add_card_le_rank [Fintype J] [ContractibleSpace I] {V : Type*} [Fintype V] [Nonempty V]
    (κ : S → V) (hκ : ∀ m : S → ℤ, IsLocallyConstant m → ∃ f : V → ℤ, ∀ x, m x = f (κ x))
    {M N : ℕ} (hM : M ≤ Module.rank ℤ (H1 S)) (hN : Module.rank ℤ (H1 (Quot r)) ≤ N) :
    M + Fintype.card J + 1 ≤ N + Fintype.card V := by
  classical
  obtain ⟨t₀⟩ : Nonempty I := inferInstance
  choose F w hw hF using exists_jump hab hr
  let δ : (J → ℤ) →ₗ[ℤ] H1 (Quot r) := Fintype.linearCombination ℤ fun j => cls (w j)
  let π (v : V) : (V → ℤ) →ₗ[ℤ] ℤ := LinearMap.proj v
  let d : (V → ℤ) →ₗ[ℤ] (J → ℤ) := LinearMap.pi fun j => π (κ (a j t₀)) - π (κ (b j t₀))
  have hδ : LinearMap.range δ ≤ LinearMap.ker (pullback (proj r)) := by
    rintro _ ⟨n, rfl⟩
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_zsmul, pullback_cls, cls_eq_zero_iff.2 ⟨F j, hw j⟩, smul_zero]
  have hd : LinearMap.ker δ ≤ LinearMap.range d := by
    intro n hn
    have hcls (s : Finset J) : cls (∏ j ∈ s, w j ^ n j) = ∑ j ∈ s, n j • cls (w j) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, cls_mul, ih, cls_zsmul]
    obtain ⟨G, hG⟩ := cls_eq_zero_iff.1 ((hcls Finset.univ).trans hn)
    obtain ⟨m, hm, hm'⟩ := exists_isLocallyConstant_of_exp_eq_one
      (∑ j, n j • F j - G.comp (proj r)) fun x => by
        have h1 : ∏ j, w j (Quot.mk r x) ^ n j = Circle.exp (G (Quot.mk r x)) := by
          simpa using hG (Quot.mk r x)
        have h2 : Circle.exp (∑ j, n j • F j x) = ∏ j, Circle.exp (F j x) ^ n j :=
          (map_sum Circle.expHom _ _).trans (Finset.sum_congr rfl fun j _ => map_zsmul _ _ _)
        rw [ContinuousMap.sub_apply, Circle.exp_sub, ContinuousMap.sum_apply, div_eq_one]
        exact h2.trans ((Finset.prod_congr rfl fun j _ => by rw [hw]).trans h1)
    obtain ⟨f, hf⟩ := hκ m hm
    refine ⟨f, funext fun j => ?_⟩
    have h1 : Quot.mk r (a j t₀) = Quot.mk r (b j t₀) := Quot.sound ((hr _ _).2 ⟨j, t₀, rfl, rfl⟩)
    have h2 := hm' (a j t₀)
    have h3 := hm' (b j t₀)
    have h4 : ∑ i, n i • F i (a j t₀) - ∑ i, n i • F i (b j t₀) = n j * (2 * Real.pi) := by
      simp_rw [← Finset.sum_sub_distrib, ← smul_sub, hF]
      simp
    rw [ContinuousMap.sub_apply, ContinuousMap.sum_apply] at h2 h3
    have h5 : G.comp (proj r) (a j t₀) = G.comp (proj r) (b j t₀) := congrArg G h1
    have h6 : ((m (a j t₀) - m (b j t₀) : ℤ) : ℝ) = n j := by
      refine mul_right_cancel₀ Real.two_pi_pos.ne' ?_
      rw [← h4, Int.cast_sub, sub_mul, ← h2, ← h3, h5]
      simp
    show f (κ (a j t₀)) - f (κ (b j t₀)) = n j
    rw [← hf, ← hf]
    exact_mod_cast h6
  have h1 : finrank ℤ (LinearMap.range δ) + finrank ℤ (LinearMap.ker δ) = Fintype.card J := by
    rw [← δ.quotKerEquivRange.finrank_eq, Submodule.finrank_quotient_add_finrank,
      finrank_fintype_fun_eq_card]
  have h2 : finrank ℤ (LinearMap.range d) + finrank ℤ (LinearMap.ker d) = Fintype.card V := by
    rw [← d.quotKerEquivRange.finrank_eq, Submodule.finrank_quotient_add_finrank,
      finrank_fintype_fun_eq_card]
  have h3 : 0 < finrank ℤ (LinearMap.ker d) := by
    have : Nontrivial (LinearMap.ker d) := by
      refine ⟨⟨⟨1, ?_⟩, 0, fun h => ?_⟩⟩
      · ext j
        simp [d, π]
      · exact one_ne_zero (congrArg Subtype.val h)
    exact finrank_pos
  have h4 := Submodule.finrank_mono hd
  have h5 := LinearMap.rank_range_add_rank_ker (pullback (proj r))
  have h6 := Submodule.rank_mono hδ
  rw [range_pullback hab hr, rank_top] at h5
  rw [← finrank_eq_rank] at h6
  have h7 : ((M + finrank ℤ (LinearMap.range δ) : ℕ) : Cardinal) ≤ N := by
    rw [Nat.cast_add]
    exact (add_le_add hM h6).trans (h5.le.trans hN)
  have h8 := Nat.cast_le.1 h7
  omega

end

omit [CompactSpace S] [T2Space S] [CompactSpace I] in
/-- Away from the arcs the space is an open part of the glued space. -/
theorem isOpenEmbedding_mk (hr : ∀ x y, r x y → ∃ j t, x = a j t ∧ y = b j t) {U : Set S}
    (hU : IsOpen U) (ha : ∀ j t, a j t ∉ U) (hb : ∀ j t, b j t ∉ U) :
    IsOpenEmbedding fun x : U => Quot.mk r (x : S) := by
  have key (x : U) (y : S) (h : Quot.mk r (x : S) = Quot.mk r y) : (x : S) = y := by
    let p : Quot r → Prop := Quot.lift (fun z => (x : S) = z) fun y z hyz => by
      obtain ⟨j, t, rfl, rfl⟩ := hr y z hyz
      exact propext ⟨fun h => (ha j t (h ▸ x.2)).elim, fun h => (hb j t (h ▸ x.2)).elim⟩
    exact (congrArg p h).mp rfl
  refine .of_continuous_injective_isOpenMap (continuous_quot_mk.comp continuous_subtype_val)
    (fun x y h => Subtype.ext (key x y h)) fun O hO => ?_
  refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
  convert hU.isOpenMap_subtype_val O hO using 1
  ext y
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, key x y h⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

end ComplementaryLemmas.ArcGluing
