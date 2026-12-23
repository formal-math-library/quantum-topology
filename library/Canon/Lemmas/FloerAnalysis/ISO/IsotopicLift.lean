/-
Lifted domains of a diagram with translates of one family.
-/
import Canon.Lemmas.FloerAnalysis.ISO.CircleWitness
import Canon.Lemmas.FloerAnalysis.ISO.MultiLift

/-!
# Domains of isotopic families

Isotopic circles have collapse maps that differ by a real function.  So in four families, the last
three isotopic circle by circle, the lift of a multi-periodic domain gives a periodic lift of the
first two with the first coefficient and the sum of the other three.  If the first two families
have no periodic domain, both are zero.

## Main results

* `FloerAnalysis.Isotopy.exists_cutFamily_isotopic`: cuts along isotopic circles.
* `FloerAnalysis.Isotopy.coeff_eq_zero_of_isotopic`: the coefficients.
-/

noncomputable section

open Set Filter Topology Function Manifold3
open scoped Manifold unitInterval

namespace FloerAnalysis.Isotopy

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {n : ℕ} {b b' : Fin n → Circle → S}

/-- **Cuts along isotopic circles.**  Their combinations differ from those of the given ones by
real functions. -/
theorem exists_cutFamily_isotopic (F : CutFamily S (Fin n)) (hF : ∀ j, F.curve j = range (b j))
    (hd : Pairwise fun i j => Disjoint (range (b' i)) (range (b' j)))
    (hiso : ∀ j, IsSmoothCircleIsotopy ∅ (fun _ : Fin 1 => b j) fun _ : Fin 1 => b' j) :
    ∃ G : CutFamily S (Fin n), (∀ j, G.curve j = range (b' j)) ∧ ∀ m : Fin n → ℤ, ∃ l : C(S, ℝ),
      ∀ x, (l x : AddCircle (1 : ℝ)) = ((G.combo m x - F.combo m x : ℝ) : AddCircle (1 : ℝ)) := by
  classical
  choose e he he0 _ hrange using fun j => exists_homeomorphs_of_isotopy isClosed_empty (hiso j)
  have hcurve : ∀ j, e j 1 ⁻¹' range (b j) = range (b' j) := fun j =>
    singleton_eq_singleton_iff.1 (by simpa [comp_def, range_const] using hrange j)
  let G : CutFamily S (Fin n) :=
    { curve := fun j => e j 1 ⁻¹' F.curve j
      cut := fun j => F.cut j ∘ e j 1
      isCut := fun j => (F.isCut j).comp_homeomorph (e j 1)
      disjoint := fun i j hij => by simpa only [hF, hcurve] using hd hij
      isConnected := fun j => (e j 1).isConnected_preimage.2 (F.isConnected j) }
  refine ⟨G, fun j => by show e j 1 ⁻¹' F.curve j = _; rw [hF, hcurve], fun m => ?_⟩
  have key : ∀ j, ∃ l : C(S, ℝ), ∀ x,
      (l x : AddCircle (1 : ℝ)) = ((G.cut j x - F.cut j x : ℝ) : AddCircle (1 : ℝ)) := by
    intro j
    have hone : ∀ (C : CutFamily S (Fin n)) (c : ℤ) (x : S),
        C.combo (Pi.single j c) x = c * C.cut j x := fun C c x => by
      simp [CutFamily.combo, Pi.single_apply, apply_ite (Int.cast : ℤ → ℝ), ite_mul]
    have hsplit : ∀ y x : S, F.combo (Pi.single j 1) y + F.combo (Pi.single j (-1)) x =
        F.cut j y - F.cut j x := fun y x => by
      rw [hone, hone]; push_cast; ring
    obtain ⟨L, hL, -⟩ := exists_periodicLift_move (F := F) (G := F) (b := (∅ : Set S)) (e := e j)
      (e' := fun _ => Homeomorph.refl S) (he j) continuous_snd (fun y hy => hy.elim) 0 1
      (n := Pi.single j 1) (m := Pi.single j (-1)) (L := 0) ⟨fun x => by
        rw [CutFamily.combo_comap, CutFamily.combo_comap, hsplit, he0]
        simp, fun y hy => hy.elim⟩
    refine ⟨L, fun x => ?_⟩
    rw [← hL.1 x, CutFamily.combo_comap, CutFamily.combo_comap, hsplit]
    rfl
  choose l hl using key
  refine ⟨⟨fun x => ∑ j, (m j : ℝ) * l j x, continuous_finsetSum _ fun j _ =>
    continuous_const.mul (l j).continuous⟩, fun x => ?_⟩
  show ((∑ j, (m j : ℝ) * l j x : ℝ) : AddCircle (1 : ℝ)) = _
  rw [CutFamily.combo, CutFamily.combo, ← Finset.sum_sub_distrib]
  simp only [← QuotientAddGroup.mk'_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub, ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul, map_zsmul]
  exact congrArg (m j • ·) (hl j x)

omit [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] in
/-- **The coefficients of a lift.**  When the combinations of the last two families differ from
those of the second by real functions and the first two have no periodic domain zero at `w`, the
first coefficient and the sum of the other three vanish. -/
theorem coeff_eq_zero_of_isotopic [LocallyConnectedSpace S]
    {C : Fin 4 → CutFamily S (Fin n)}
    {φ : S → ℤ} {N : Fin 4 → Fin n → ℤ} {L : C(S, ℝ)}
    (hL : ∀ x ∉ ⋃ a, (C a).union, L x = φ x + ∑ a, (C a).combo (N a) x)
    (hlift : ∀ a : Fin 4, a = 2 ∨ a = 3 → ∀ m : Fin n → ℤ, ∃ l : C(S, ℝ), ∀ x,
      (l x : AddCircle (1 : ℝ)) = (((C a).combo m x - (C 1).combo m x : ℝ) : AddCircle (1 : ℝ)))
    (hX : ∀ p ∈ (C 0).union ∩ (C 1).union,
      ∃ c, IsCrossingChart univ (C 0).union (C 1).union p c) {w : S}
    (hnone : ∀ f : S → ℤ, IsPeriodicDomain univ (C 0).union (C 1).union {w} f →
      ∀ x ∉ (C 0).union ∪ (C 1).union, f x = 0) :
    N 0 = 0 ∧ ∀ j, N 1 j + N 2 j + N 3 j = 0 := by
  obtain ⟨l₂, hl₂⟩ := hlift 2 (Or.inl rfl) (N 2)
  obtain ⟨l₃, hl₃⟩ := hlift 3 (Or.inr rfl) (N 3)
  set M := N 1 + N 2 + N 3 with hM
  have hint : ∀ z, ((L z : ℝ) : AddCircle (1 : ℝ)) =
      ((∑ a, (C a).combo (N a) z : ℝ) : AddCircle (1 : ℝ)) := by
    refine congrFun (Continuous.ext_on (dense_compl_iUnion (F := C))
      ((AddCircle.continuous_mk' 1).comp L.continuous) ?_ fun z hz => ?_)
    · simp only [← QuotientAddGroup.mk'_apply, map_sum]
      exact continuous_finsetSum _ fun a _ => (C a).continuous_coe_combo (N a)
    · show ((L z : ℝ) : AddCircle (1 : ℝ)) = _
      rw [hL z hz, AddCircle.coe_add, (AddCircle.coe_eq_zero_iff 1).2 ⟨φ z, by simp⟩, zero_add]
  have hsum : ∀ x, (C 1).combo M x =
      (C 1).combo (N 1) x + (C 1).combo (N 2) x + (C 1).combo (N 3) x := fun x => by
    simp [hM, CutFamily.combo, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hmod : ∀ x, ((L x - l₂ x - l₃ x : ℝ) : AddCircle (1 : ℝ)) =
      (((C 0).combo (N 0) x + (C 1).combo M x : ℝ) : AddCircle (1 : ℝ)) := fun x => by
    rw [AddCircle.coe_sub, AddCircle.coe_sub, hint, hl₂, hl₃, ← AddCircle.coe_sub,
      ← AddCircle.coe_sub]
    refine congrArg _ ?_
    rw [hsum, Fin.sum_univ_four]
    ring
  obtain ⟨k, hk⟩ : ∃ k : ℤ, L w - l₂ w - l₃ w - ((C 0).combo (N 0) w + (C 1).combo M w) = k := by
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)
      (x := L w - l₂ w - l₃ w - ((C 0).combo (N 0) w + (C 1).combo M w))).1
      (by rw [AddCircle.coe_sub, sub_eq_zero]; exact hmod w)
    exact ⟨k, by simpa using hk.symm⟩
  let L' : C(S, ℝ) := ⟨fun x => L x - l₂ x - l₃ x - k,
    ((L.continuous.sub l₂.continuous).sub l₃.continuous).sub continuous_const⟩
  have hper : IsPeriodicLift (C 0) (C 1) {w} (N 0) M L' := by
    refine ⟨fun x => ?_, fun y hy => ?_⟩
    · show _ = ((L x - l₂ x - l₃ x - k : ℝ) : AddCircle (1 : ℝ))
      rw [AddCircle.coe_sub (p := (1 : ℝ)) (L x - l₂ x - l₃ x), hmod,
        show ((k : ℝ) : AddCircle (1 : ℝ)) = 0 from (AddCircle.coe_eq_zero_iff 1).2 ⟨k, by simp⟩,
        sub_zero]
    · obtain rfl : y = w := hy
      show L y - l₂ y - l₃ y - k - _ = 0
      linarith
  have hw : IsWitness (C 0) (C 1) {w} ((C 0).union ∪ (C 1).union)ᶜ :=
    isWitness_of_periodicDomain_eq_zero hX
      (fun x hx => ⟨x, hx, mem_connectedComponentIn ⟨mem_univ x, hx⟩⟩)
      fun f hf _ => hnone f hf
  obtain ⟨f, hf, hv⟩ := hper.exists_isPeriodicDomain
  obtain ⟨h0, h1⟩ := hw _ _ _ hper fun q hq => by
    rw [hv q, hnone f hf q hq, Int.cast_zero]
  exact ⟨h0, fun j => congrFun h1 j⟩

end FloerAnalysis.Isotopy
