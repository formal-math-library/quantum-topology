import Canon.Bridge.Proofs.HigherBord.SmoothFamily.Submanifold
import Canon.CobordismSingularities.Collar.Proofs.ProductSimplex
import Canon.Other.Proofs.HigherCategory.Bordism.PBordOfDim
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Canon.Other.Proofs.Lemmas.HigherCategory.BordismFamily

/-!
# Continuous families of bordisms times closed manifolds, in moved coordinates

A family of dimension `d` over the standard simplex, whose positions are supported on selected
coordinates, times a compact manifold of dimension `e`, both moved to disjoint coordinates, is a
family of dimension `d + e` with the same intervals, tangent to the moved tangent vectors of the
factors.

## Main definitions

* `CobordismSingularities.Collar.sumFamily ι κ L M K`: the product in moved coordinates.

## Main results

* `Canon.Bordism.IsFibrewiseSubmanifold.prod`: products of fibrewise submanifolds over the same
  parameters.
* `CobordismSingularities.Collar.isBordismFamilyOfDim_sumFamily`: the product with a closed
  manifold.
* `CobordismSingularities.Collar.mem_verticalTangent_sumFamily`: its tangent vectors.
* `CobordismSingularities.Collar.isBordismFamilyOfDim_image_push`,
  `mem_verticalTangent_image_push`: moved families.
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace Canon.Bordism

variable {E F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace P] {d e : ℕ}

/-- The fibrewise product of two fibrewise submanifolds over the same parameters is one. -/
theorem IsFibrewiseSubmanifold.prod {S : Set (E × P)} {T : Set (F × P)}
    (hS : IsFibrewiseSubmanifold d S) (hT : IsFibrewiseSubmanifold e T) :
    IsFibrewiseSubmanifold (d + e)
      {q : (E × F) × P | (q.1.1, q.2) ∈ S ∧ (q.1.2, q.2) ∈ T} := by
  rintro p ⟨hpS, hpT⟩
  obtain ⟨Φ, A, hpΦ, hA, hfst, hs, hs', hmem⟩ := hS _ hpS
  obtain ⟨Ψ, B, hpΨ, hB, hfst', ht, ht', hmem'⟩ := hT _ hpT
  have hsymm : ∀ q ∈ Φ.target, (Φ.symm q).2 = q.2 := fun q hq ↦ by
    rw [← hfst _ (Φ.map_target hq), Φ.right_inv hq]
  have hsymm' : ∀ q ∈ Ψ.target, (Ψ.symm q).2 = q.2 := fun q hq ↦ by
    rw [← hfst' _ (Ψ.map_target hq), Ψ.right_inv hq]
  have eΦ : ∀ q ∈ Φ.source, ((Φ q).1, q.2) = Φ q := fun q hq ↦ Prod.ext rfl (hfst q hq).symm
  have eΨ : ∀ q ∈ Ψ.source, ((Ψ q).1, q.2) = Ψ q := fun q hq ↦ Prod.ext rfl (hfst' q hq).symm
  have eΦ' : ∀ q ∈ Φ.target, ((Φ.symm q).1, q.2) = Φ.symm q := fun q hq ↦
    Prod.ext rfl (hsymm q hq).symm
  have eΨ' : ∀ q ∈ Ψ.target, ((Ψ.symm q).1, q.2) = Ψ.symm q := fun q hq ↦
    Prod.ext rfl (hsymm' q hq).symm
  have c₁ : Continuous fun q : (E × F) × P ↦ (q.1.1, q.2) := by fun_prop
  have c₂ : Continuous fun q : (E × F) × P ↦ (q.1.2, q.2) := by fun_prop
  let Θ : OpenPartialHomeomorph ((E × F) × P) ((E × F) × P) :=
    { toFun := fun q ↦ (((Φ (q.1.1, q.2)).1, (Ψ (q.1.2, q.2)).1), q.2)
      invFun := fun q ↦ (((Φ.symm (q.1.1, q.2)).1, (Ψ.symm (q.1.2, q.2)).1), q.2)
      source := {q | (q.1.1, q.2) ∈ Φ.source ∧ (q.1.2, q.2) ∈ Ψ.source}
      target := {q | (q.1.1, q.2) ∈ Φ.target ∧ (q.1.2, q.2) ∈ Ψ.target}
      map_source' := fun q hq ↦
        ⟨(eΦ _ hq.1).symm ▸ Φ.map_source hq.1, (eΨ _ hq.2).symm ▸ Ψ.map_source hq.2⟩
      map_target' := fun q hq ↦
        ⟨(eΦ' _ hq.1).symm ▸ Φ.map_target hq.1, (eΨ' _ hq.2).symm ▸ Ψ.map_target hq.2⟩
      left_inv' := fun q hq ↦ by
        simp only [eΦ _ hq.1, eΨ _ hq.2, Φ.left_inv hq.1, Ψ.left_inv hq.2]
      right_inv' := fun q hq ↦ by
        simp only [eΦ' _ hq.1, eΨ' _ hq.2, Φ.right_inv hq.1, Ψ.right_inv hq.2]
      open_source := (Φ.open_source.preimage c₁).inter (Ψ.open_source.preimage c₂)
      open_target := (Φ.open_target.preimage c₁).inter (Ψ.open_target.preimage c₂)
      continuousOn_toFun := ((continuous_fst.comp_continuousOn (Φ.continuousOn.comp
          c₁.continuousOn fun _ h ↦ h.1)).prodMk (continuous_fst.comp_continuousOn
          (Ψ.continuousOn.comp c₂.continuousOn fun _ h ↦ h.2))).prodMk
        continuous_snd.continuousOn
      continuousOn_invFun := ((continuous_fst.comp_continuousOn (Φ.symm.continuousOn.comp
          c₁.continuousOn fun _ h ↦ h.1)).prodMk (continuous_fst.comp_continuousOn
          (Ψ.symm.continuousOn.comp c₂.continuousOn fun _ h ↦ h.2))).prodMk
        continuous_snd.continuousOn }
  refine ⟨Θ, A.prod B, ⟨hpΦ, hpΨ⟩, ?_, fun _ _ ↦ rfl, ?_, ?_, fun q hq ↦ ?_⟩
  · let f : A.prod B ≃ₗ[ℝ] A × B :=
      { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun y ↦ ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [f.finrank_eq, Module.finrank_prod, hA, hB]
  · convert (((hs.comp_right Φ.open_source (ContinuousLinearMap.fst ℝ E F)).comp_left
      (ContinuousLinearMap.inl ℝ E F)).mono (V := Θ.source) fun q hq ↦ hq.1).add
      (((ht.comp_right Ψ.open_source (ContinuousLinearMap.snd ℝ E F)).comp_left
        (ContinuousLinearMap.inr ℝ E F)).mono (V := Θ.source) fun q hq ↦ hq.2) using 1
    exact funext fun q ↦ Prod.ext (add_zero _).symm (zero_add _).symm
  · convert (((hs'.comp_right Φ.open_target (ContinuousLinearMap.fst ℝ E F)).comp_left
      (ContinuousLinearMap.inl ℝ E F)).mono (V := Θ.target) fun q hq ↦ hq.1).add
      (((ht'.comp_right Ψ.open_target (ContinuousLinearMap.snd ℝ E F)).comp_left
        (ContinuousLinearMap.inr ℝ E F)).mono (V := Θ.target) fun q hq ↦ hq.2) using 1
    exact funext fun q ↦ Prod.ext (add_zero _).symm (zero_add _).symm
  · exact and_congr (hmem _ hq.1) (hmem' _ hq.2)

end Canon.Bordism

namespace CobordismSingularities.Collar

open Canon Canon.Bordism HigherBord

variable {n l d e r : ℕ} {k : Fin n → ℕ} {I : IntervalGrid k l} {M : Set (Point n l)}
  {ι κ L : ℕ → ℕ}

/-- The points of `M`, their coordinates `κ` moved to `ι`, plus the points of `K ⊆ ℝ^r` placed at
`L`. -/
def sumFamily (ι κ L : ℕ → ℕ) (M : Set (Point n l)) (K : Set (Fin r → ℝ)) : Set (Point n l) :=
  {p | ∃ w ∈ M, ∃ u ∈ K,
    p.1.1 = push ι (w.1.1 ∘ κ) + push L (extendZero r u) ∧ p.1.2 = w.1.2 ∧ p.2 = w.2}

/-! ### Moved coordinates -/

/-- Two moves agree on a sequence if they agree on its support. -/
theorem push_eq_push_comp {σ : ℕ → ℕ} (hσ : Injective σ) (hι : Injective ι) (x : ℕ → ℝ)
    (hsupp : ∀ q, q ∉ range κ → x q = 0) (h : ∀ p, x (κ p) ≠ 0 → σ (κ p) = ι p) :
    push σ x = push ι (x ∘ κ) := by
  funext j
  by_cases hj : ∃ q, σ q = j ∧ x q ≠ 0
  · obtain ⟨q, rfl, hq⟩ := hj
    obtain ⟨p, rfl⟩ : q ∈ range κ := not_imp_comm.1 (hsupp q) hq
    rw [push_apply hσ, h p hq, push_apply hι]
    rfl
  · push Not at hj
    have h1 : push σ x j = 0 := by
      by_cases hj' : j ∈ range σ
      · obtain ⟨q, rfl⟩ := hj'
        rw [push_apply hσ, hj q rfl]
      · exact push_apply_of_notMem hj' x
    rw [h1]
    by_cases hj' : j ∈ range ι
    · obtain ⟨p, rfl⟩ := hj'
      rw [push_apply hι]
      by_contra hp
      exact hp (hj (κ p) (h p (Ne.symm hp))).symm
    · exact (push_apply_of_notMem hj' _).symm

/-- Sums in disjoint coordinates are read back. -/
theorem push_add_push_comp (hι : Injective ι) (hd : Disjoint (range ι) (range L)) (v u : ℕ → ℝ) :
    (push ι v + push L u) ∘ ι = v :=
  funext fun p ↦ by
    rw [comp_apply, Pi.add_apply, push_apply hι,
      push_apply_of_notMem (disjoint_left.1 hd ⟨p, rfl⟩), add_zero]

/-- Moving coordinates is continuous. -/
theorem continuous_push (hι : Injective ι) : Continuous (push ι) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hj : j ∈ range ι
  · obtain ⟨p, rfl⟩ := hj
    simpa only [push_apply hι] using continuous_apply p
  · simpa only [push_apply_of_notMem hj] using continuous_const

/-- Finitely many coordinates as a sequence, linearly. -/
def pushExtend (hι : Injective ι) (r : ℕ) : (Fin r → ℝ) →L[ℝ] (ℕ → ℝ) where
  toFun u := push ι (extendZero r u)
  map_add' u v := by
    rw [← push_add hι]
    congr 1
    funext q
    by_cases h : q < r <;> simp [extendZero, h]
  map_smul' c u := by
    rw [RingHom.id_apply, ← push_smul hι]
    congr 1
    funext q
    by_cases h : q < r <;> simp [extendZero, h]
  cont := by
    refine (continuous_push hι).comp (continuous_pi fun q ↦ ?_)
    by_cases h : q < r
    · simpa [extendZero, h] using continuous_apply (⟨q, h⟩ : Fin r)
    · simpa [extendZero, h] using continuous_const

/-- An affine map carries tangent cones into tangent cones. -/
theorem mapsTo_tangentConeAt_add {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] (f : V →L[ℝ] W) (c : W) {S : Set V}
    {T : Set W} (h : ∀ x ∈ S, c + f x ∈ T) (x : V) :
    MapsTo f (tangentConeAt ℝ S x) (tangentConeAt ℝ T (c + f x)) := fun v hv ↦ by
  obtain ⟨α, G, hG, a, b, hb, hmem, hlim⟩ := exists_fun_of_mem_tangentConeAt hv
  have := hG
  exact mem_tangentConeAt_of_seq G a (f ∘ b)
    (by simpa using (f.continuous.tendsto 0).comp hb)
    (hmem.mono fun i hi ↦ by simpa [add_assoc] using h _ hi)
    (by simpa [comp_def] using (f.continuous.tendsto v).comp hlim)

/-! ### Tangent vectors -/

section Tangent

variable {K : Set (Fin r → ℝ)} {w : Point n l} {u : Fin r → ℝ}

/-- The moved tangent vectors of the family are tangent to the product. -/
theorem mem_verticalTangent_sumFamily_left (hι : Injective ι) (hL : Injective L)
    (hu : u ∈ K) {v : Ambient n} (hv : v ∈ verticalTangent M w) :
    (push ι (v.1 ∘ κ), v.2) ∈ verticalTangent (sumFamily ι κ L M K)
      ((push ι (w.1.1 ∘ κ) + push L (extendZero r u), w.1.2), w.2) := by
  let f : Ambient n →L[ℝ] Ambient n :=
    { toFun := fun v ↦ (push ι (v.1 ∘ κ), v.2)
      map_add' := fun a b ↦ Prod.ext (push_add hι (a.1 ∘ κ) (b.1 ∘ κ)) rfl
      map_smul' := fun c a ↦ Prod.ext (push_smul hι c (a.1 ∘ κ)) rfl
      cont := ((continuous_push hι).comp (continuous_pi fun p ↦
        (continuous_apply (κ p)).comp continuous_fst)).prodMk continuous_snd }
  have hadd : ∀ x : Ambient n, (pushExtend hL r u, 0) + f x =
      (push ι (x.1 ∘ κ) + push L (extendZero r u), x.2) :=
    fun x ↦ Prod.ext (add_comm _ _) (zero_add _)
  have h : MapsTo f (tangentConeAt ℝ (fibre M w.2) w.1)
      (tangentConeAt ℝ (fibre (sumFamily ι κ L M K) w.2) ((pushExtend hL r u, 0) + f w.1)) :=
    mapsTo_tangentConeAt_add f _ (fun x hx ↦ by
      rw [hadd]
      exact ⟨(x, w.2), hx, u, hu, rfl, rfl, rfl⟩) w.1
  rw [hadd] at h
  have hle : verticalTangent M w ≤ (verticalTangent (sumFamily ι κ L M K)
      ((push ι (w.1.1 ∘ κ) + push L (extendZero r u), w.1.2), w.2)).comap f.toLinearMap :=
    Submodule.span_le.2 fun x hx ↦ Submodule.subset_span (h hx)
  exact hle hv

/-- The placed tangent vectors of the compact factor are tangent to the product. -/
theorem mem_verticalTangent_sumFamily_right (hL : Injective L) (hw : w ∈ M) {vE : Fin r → ℝ}
    (hv : vE ∈ Submodule.span ℝ (tangentConeAt ℝ K u)) :
    (push L (extendZero r vE), 0) ∈ verticalTangent (sumFamily ι κ L M K)
      ((push ι (w.1.1 ∘ κ) + push L (extendZero r u), w.1.2), w.2) := by
  let f : (Fin r → ℝ) →L[ℝ] Ambient n := (pushExtend hL r).prod 0
  have hadd : ∀ x : Fin r → ℝ, (push ι (w.1.1 ∘ κ), w.1.2) + f x =
      (push ι (w.1.1 ∘ κ) + push L (extendZero r x), w.1.2) :=
    fun x ↦ Prod.ext rfl (add_zero _)
  have h : MapsTo f (tangentConeAt ℝ K u)
      (tangentConeAt ℝ (fibre (sumFamily ι κ L M K) w.2)
        ((push ι (w.1.1 ∘ κ), w.1.2) + f u)) :=
    mapsTo_tangentConeAt_add f _ (fun x hx ↦ by
      rw [hadd]
      exact ⟨w, hw, x, hx, rfl, rfl, rfl⟩) u
  rw [hadd] at h
  have hle : Submodule.span ℝ (tangentConeAt ℝ K u) ≤ (verticalTangent (sumFamily ι κ L M K)
      ((push ι (w.1.1 ∘ κ) + push L (extendZero r u), w.1.2), w.2)).comap f.toLinearMap :=
    Submodule.span_le.2 fun x hx ↦ Submodule.subset_span (h hx)
  exact hle hv

end Tangent

/-! ### The family -/

section Sum

variable {K : Set (Fin r → ℝ)} (hM : IsBordismFamilyOfDim d I M) (hι : Injective ι)
  (hκ : Injective κ) (hL : Injective L) (hd : Disjoint (range ι) (range L))
  (hsupp : ∀ p ∈ M, ∀ q, q ∉ range κ → p.1.1 q = 0)

include hM hι hκ hL hd hsupp in
/-- In one chart the product is the fibrewise product, embedded linearly. -/
theorem exists_chart_sumFamily
    (hK : IsFibrewiseSubmanifold e
      {q : ((Fin r → ℝ) × (Fin 0 → ℝ)) × TopologicalSimplex l | q.1.1 ∈ K}) :
    ∃ N, (∀ p ∈ sumFamily ι κ L M K, ∀ j, N ≤ j → p.1.1 j = 0) ∧
      IsFibrewiseSubmanifold (d + e) (inclPoint N ⁻¹' sumFamily ι κ L M K) := by
  classical
  obtain ⟨N, hN, hfam⟩ := hM.exists_chart
  obtain ⟨B, hB₁, hB₂⟩ :
      ∃ B, (∀ q, q < N → ι (invFun κ q) < B) ∧ ∀ q, q < r → L q < B :=
    ⟨((Finset.range N).sup fun q ↦ ι (invFun κ q) + 1) + ((Finset.range r).sup fun q ↦ L q + 1),
      fun q hq ↦ (Finset.le_sup (f := fun q ↦ ι (invFun κ q) + 1) (Finset.mem_range.2 hq)).trans
        (Nat.le_add_right _ _),
      fun q hq ↦ (Finset.le_sup (f := fun q ↦ L q + 1) (Finset.mem_range.2 hq)).trans
        (Nat.le_add_left _ _)⟩
  let σ : ℕ → ℕ := fun q ↦ if q < N ∧ q ∈ range κ then ι (invFun κ q) else B + 2 * q
  let L' : ℕ → ℕ := fun q ↦ if q < r then L q else B + 2 * q + 1
  let N' : ℕ := B + 2 * N
  have hσ : Injective σ := fun q q' h ↦ by
    simp only [σ] at h
    split_ifs at h with h₁ h₂ h₂
    · rw [← invFun_eq h₁.2, ← invFun_eq h₂.2, hι h]
    · have := hB₁ q h₁.1; omega
    · have := hB₁ q' h₂.1; omega
    · omega
  have hL' : Injective L' := fun q q' h ↦ by
    simp only [L'] at h
    split_ifs at h with h₁ h₂ h₂
    · exact hL h
    · have := hB₂ q h₁; omega
    · have := hB₂ q' h₂; omega
    · omega
  have hd' : Disjoint (range σ) (range L') := by
    refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ ⟨q', h⟩
    simp only [σ, L'] at h
    split_ifs at h with h₁ h₂ h₂
    · exact disjoint_left.1 hd ⟨_, rfl⟩ ⟨_, h⟩
    · have := hB₂ q' h₁; omega
    · have := hB₁ q h₂.1; omega
    · omega
  have hσN : ∀ q, q < N → σ q < N' := fun q hq ↦ by
    simp only [σ, N']
    split_ifs
    · have := hB₁ q hq; omega
    · omega
  have hL'N : ∀ q, q < r → L' q < N' := fun q hq ↦ by
    simp only [L', N', if_pos hq]
    have := hB₂ q hq
    omega
  have hpushL : ∀ u : Fin r → ℝ, push L' (extendZero r u) = push L (extendZero r u) :=
    fun u ↦ push_eq_push_comp (κ := id) hL' hL _ (fun q hq ↦ absurd ⟨q, rfl⟩ hq) fun p hp ↦ by
      have hpr : p < r := not_not.1 fun h ↦ hp (dif_neg h)
      simp [L', hpr]
  have hpushι : ∀ w ∈ M, push σ w.1.1 = push ι (w.1.1 ∘ κ) := fun w hw ↦
    push_eq_push_comp hσ hι _ (hsupp w hw) fun p hp ↦ by
      have hpN : κ p < N := not_le.1 fun h ↦ hp (hN w hw _ h)
      simp only [σ, hpN, mem_range_self, and_self, if_true]
      exact congrArg ι (leftInverse_invFun hκ p)
  have hsum : ∀ (v : Fin N → ℝ) (u : Fin r → ℝ) (t : Fin n → ℝ) (s : TopologicalSimplex l),
      inclPoint N ((v, t), s) ∈ M →
      extendZero N' (place σ N N' v + place L' r N' u) =
        push ι ((inclPoint N ((v, t), s)).1.1 ∘ κ) + push L (extendZero r u) := fun v u t s h ↦ by
    rw [extendZero_place_add hσ hL' hσN hL'N, hpushL, ← hpushι _ h]
    rfl
  refine ⟨N', fun p hp j hj ↦ ?_, ?_⟩
  · obtain ⟨w, hw, u, hu, hp, -, -⟩ := hp
    obtain ⟨⟨⟨v, t⟩, s⟩, rfl⟩ := exists_inclPoint (hN w hw)
    rw [hp, ← hsum v u t s hw]
    exact dif_neg (not_lt.2 hj)
  let R : (Fin N' → ℝ) →L[ℝ] (Fin N → ℝ) :=
    { toFun := readBack σ N N'
      map_add' := readBack_map_add σ N N'
      map_smul' := readBack_map_smul σ N N'
      cont := continuous_readBack σ N N' }
  let R' : (Fin N' → ℝ) →L[ℝ] (Fin r → ℝ) :=
    { toFun := readBack L' r N'
      map_add' := readBack_map_add L' r N'
      map_smul' := readBack_map_smul L' r N'
      cont := continuous_readBack L' r N' }
  let Λ : ((Fin N → ℝ) × (Fin n → ℝ)) × ((Fin r → ℝ) × (Fin 0 → ℝ)) →L[ℝ]
      (Fin N' → ℝ) × (Fin n → ℝ) :=
    (((place σ N N').comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))) +
      ((place L' r N').comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))).prod
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))
  let Ρ : (Fin N' → ℝ) × (Fin n → ℝ) →L[ℝ]
      ((Fin N → ℝ) × (Fin n → ℝ)) × ((Fin r → ℝ) × (Fin 0 → ℝ)) :=
    ((R.comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)).prod
      ((R'.comp (ContinuousLinearMap.fst ℝ _ _)).prod 0)
  have hΡ : ∀ x, Ρ (Λ x) = x := fun x ↦ by
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ (Subsingleton.elim _ _))
    · exact readBack_add hσ hd' hσN _ _
    · exact (congrArg (readBack L' r N') (add_comm _ _)).trans
        (readBack_add hL' hd'.symm hL'N _ _)
  convert (hfam.prod hK).image_of_retraction Λ Ρ hΡ using 1
  ext q
  constructor
  · rintro ⟨w, hw, u, hu, hq, hqt, hqs⟩
    obtain ⟨⟨⟨v, t⟩, s⟩, rfl⟩ := exists_inclPoint (hN w hw)
    refine ⟨(((v, t), (u, 0)), s), ⟨hw, hu⟩, Prod.ext (Prod.ext ?_ hqt.symm) hqs.symm⟩
    exact funext fun j : Fin N' ↦ by
      have h := congrFun ((hsum v u t s hw).trans hq.symm) (j : ℕ)
      simpa [Λ, inclPoint, extendZero] using h
  · rintro ⟨⟨⟨⟨v, t⟩, u, z⟩, s⟩, ⟨hv, hu⟩, rfl⟩
    refine ⟨_, hv, u, hu, ?_, rfl, rfl⟩
    exact hsum v u t s hv

include hM hι hκ hL hd hsupp in
/-- **The product with a compact manifold is a family of bordisms.** -/
theorem isBordismFamilyOfDim_sumFamily_of_isFibrewiseSubmanifold (hKc : IsCompact K)
    (hK : IsFibrewiseSubmanifold e
      {q : ((Fin r → ℝ) × (Fin 0 → ℝ)) × TopologicalSimplex l | q.1.1 ∈ K}) :
    IsBordismFamilyOfDim (d + e) I (sumFamily ι κ L M K) := by
  have hbox : ∀ p ∈ sumFamily ι κ L M K, timeParam p ∈ I.box := by
    rintro p ⟨w, hw, u, -, -, ht, hs⟩
    rw [show timeParam p = timeParam w from Prod.ext ht hs]
    exact hM.mem_box w hw
  have cι : Continuous fun x : ℕ → ℝ ↦ push κ (x ∘ ι) :=
    (continuous_push hκ).comp (continuous_pi fun p ↦ continuous_apply (ι p))
  have cL : Continuous fun x : ℕ → ℝ ↦ fun q : Fin r ↦ x (L q) :=
    continuous_pi fun q ↦ continuous_apply (L q)
  have hback : ∀ w ∈ M, ∀ u : Fin r → ℝ,
      push κ ((push ι (w.1.1 ∘ κ) + push L (extendZero r u)) ∘ ι) = w.1.1 ∧
        (fun q : Fin r ↦ (push ι (w.1.1 ∘ κ) + push L (extendZero r u)) (L q)) = u := by
    refine fun w hw u ↦ ⟨?_, funext fun q ↦ ?_⟩
    · rw [push_add_push_comp hι hd, push_comp hκ (hsupp w hw)]
    · rw [Pi.add_apply, push_apply hL,
        push_apply_of_notMem (disjoint_left.1 hd.symm ⟨q, rfl⟩), zero_add]
      exact dif_pos q.2
  have hclosed : ∀ p ∈ closure (sumFamily ι κ L M K), timeParam p ∈ I.box →
      p ∈ sumFamily ι κ L M K := fun p hp hb ↦ by
    let g : Point n l → Point n l := fun p ↦ ((push κ (p.1.1 ∘ ι), p.1.2), p.2)
    let h : Point n l → Fin r → ℝ := fun p q ↦ p.1.1 (L q)
    have cfst : Continuous fun p : Point n l ↦ p.1.1 := continuous_fst.comp continuous_fst
    have cg : Continuous g :=
      ((cι.comp cfst).prodMk (continuous_snd.comp continuous_fst)).prodMk continuous_snd
    have ch : Continuous h := cL.comp cfst
    have hgh : ∀ q ∈ sumFamily ι κ L M K, g q ∈ M ∧ h q ∈ K ∧
        q.1.1 = push ι ((g q).1.1 ∘ κ) + push L (extendZero r (h q)) := by
      rintro q ⟨w, hw, u, hu, hq, ht, hs⟩
      have hg : g q = w := Prod.ext (Prod.ext (by
        show push κ (q.1.1 ∘ ι) = _
        rw [hq]; exact (hback w hw u).1) ht) hs
      have hh : h q = u := by
        show (fun i : Fin r ↦ q.1.1 (L i)) = u
        rw [hq]; exact (hback w hw u).2
      rw [hg, hh]
      exact ⟨hw, hu, hq⟩
    have hgM : g p ∈ M := hM.isClosed _ (map_mem_closure cg hp fun q hq ↦ (hgh q hq).1) hb
    have hhK : h p ∈ K :=
      hKc.isClosed.closure_subset (map_mem_closure ch hp fun q hq ↦ (hgh q hq).2.1)
    refine ⟨g p, hgM, h p, hhK, ?_, rfl, rfl⟩
    exact closure_minimal (fun q hq ↦ (hgh q hq).2.2)
      (isClosed_eq cfst (((continuous_push hι).comp
        ((continuous_pi fun p ↦ continuous_apply (κ p)).comp (cι.comp cfst))).add
          ((pushExtend hL r).continuous.comp ch))) hp
  have hbdd : Bornology.IsBounded ((fun p : Point n l ↦ p.1.1) '' sumFamily ι κ L M K) := by
    refine Bornology.forall_isBounded_image_eval_iff.1 fun j ↦ ?_
    have h₂ : Bornology.IsBounded ((fun u ↦ pushExtend hL r u j) '' K) :=
      (hKc.image ((continuous_apply j).comp (pushExtend hL r).continuous)).isBounded
    have h₁ : ∃ A : Set ℝ, Bornology.IsBounded A ∧ ∀ w ∈ M, push ι (w.1.1 ∘ κ) j ∈ A := by
      by_cases hj : j ∈ range ι
      · obtain ⟨p, rfl⟩ := hj
        exact ⟨_, Bornology.forall_isBounded_image_eval_iff.2 hM.bounded (κ p),
          fun w hw ↦ ⟨_, mem_image_of_mem _ hw, (push_apply hι (w.1.1 ∘ κ) p).symm⟩⟩
      · exact ⟨{0}, Bornology.isBounded_singleton, fun w _ ↦ push_apply_of_notMem hj _⟩
    obtain ⟨A, hA, hAM⟩ := h₁
    refine (hA.add h₂).subset ?_
    rintro _ ⟨_, ⟨p, ⟨w, hw, u, hu, hp, -, -⟩, rfl⟩, rfl⟩
    exact ⟨_, hAM w hw, _, ⟨u, hu, rfl⟩, (congrFun hp j).symm⟩
  refine .intro hbox (exists_chart_sumFamily hM hι hκ hL hd hsupp hK) hclosed
    (fun C hC hCb ↦ isCompact_of_isClosed_of_bounded hclosed hbdd hC hCb) hbdd ?_
  rintro p ⟨w, hw, u, hu, hp, ht, hs⟩ i j hij x
  rw [ht, hs] at hij
  obtain ⟨v, hv, hvx⟩ := hM.submersive w hw i j hij x
  refine ⟨(push ι (v.1 ∘ κ), v.2), ?_, hvx⟩
  obtain rfl : p = ((push ι (w.1.1 ∘ κ) + push L (extendZero r u), w.1.2), w.2) :=
    Prod.ext (Prod.ext hp ht) hs
  exact mem_verticalTangent_sumFamily_left hι hL hu hv

end Sum

/-! ### The product with a closed manifold -/

section Closed

variable (hM : IsBordismFamilyOfDim d I M) (hι : Injective ι) (hκ : Injective κ)
  (hL : Injective L) (hd : Disjoint (range ι) (range L))
  (hsupp : ∀ p ∈ M, ∀ q, q ∉ range κ → p.1.1 q = 0) (P : PBordSimplex r e 0 ![] 0)

include hM hι hκ hL hd hsupp in
/-- **The product of a family with a closed manifold is a family of bordisms.** -/
theorem isBordismFamilyOfDim_sumFamily (hP : IsCompact P.M) :
    IsBordismFamilyOfDim (d + e) I (sumFamily ι κ L M (Prod.fst '' P.M)) := by
  refine isBordismFamilyOfDim_sumFamily_of_isFibrewiseSubmanifold hM hι hκ hL hd hsupp
    (hP.image continuous_fst) ?_
  let c : ExtSimplex 0 := ⟨fun _ ↦ 1, by simp⟩
  convert (isFibrewiseSubmanifold_of_submersion P.submersion).preimage
    (f := fun _ : TopologicalSimplex l ↦ c) continuous_const using 1
  ext q
  constructor
  · rintro ⟨b, hb, hbq⟩
    show ((q.1.1, q.1.2, c) : Total r 0 0) ∈ P.M
    rwa [total_ext_zero (a := ((q.1.1, q.1.2, c) : Total r 0 0)) hbq.symm]
  · exact fun hq ↦ ⟨_, hq, rfl⟩

variable {P}

include hι hL in
/-- The sums of the moved tangent vectors are tangent to the product. -/
theorem mem_verticalTangent_sumFamily {w : Point n l} (hw : w ∈ M) {b : Total r 0 0}
    (hb : b ∈ P.M) {p : Point n l}
    (hp : p.1.1 = push ι (w.1.1 ∘ κ) + push L (extendZero r b.1)) (ht : p.1.2 = w.1.2)
    (hs : p.2 = w.2) {v : Ambient n} (hv : v ∈ verticalTangent M w)
    {vE : (Fin r → ℝ) × (Fin 0 → ℝ)} (hvE : vE ∈ verticalSpace P.M b) :
    (push ι (v.1 ∘ κ) + push L (extendZero r vE.1), v.2) ∈
      verticalTangent (sumFamily ι κ L M (Prod.fst '' P.M)) p := by
  obtain rfl : p = ((push ι (w.1.1 ∘ κ) + push L (extendZero r b.1), w.1.2), w.2) :=
    Prod.ext (Prod.ext hp ht) hs
  have hb' : b.1 ∈ Prod.fst '' P.M := mem_image_of_mem _ hb
  have hspan : vE.1 ∈ Submodule.span ℝ (tangentConeAt ℝ (Prod.fst '' P.M) b.1) := by
    rw [← span_tangentConeAt_eq_verticalSpace hb (P.submersion b hb)] at hvE
    have hle : Submodule.span ℝ (tangentConeAt ℝ {x | (x, b.2.2) ∈ bundleSet P.M} (b.1, b.2.1)) ≤
        (Submodule.span ℝ (tangentConeAt ℝ (Prod.fst '' P.M) b.1)).comap
          (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin 0 → ℝ)).toLinearMap :=
      Submodule.span_le.2 fun x hx ↦ Submodule.subset_span
        (mapsTo_tangentConeAt (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin 0 → ℝ))
          (T := Prod.fst '' P.M) (fun y hy ↦ ⟨(y.1, y.2, b.2.2), hy, rfl⟩) (b.1, b.2.1) hx)
    exact hle hvE
  convert add_mem (mem_verticalTangent_sumFamily_left hι hL hb' hv)
    (mem_verticalTangent_sumFamily_right hL hw hspan) using 1
  exact Prod.ext rfl (add_zero _).symm

end Closed

/-! ### Moved families -/

section Image

variable (hι : Injective ι) (hL : Injective L)

include hL in
/-- A moved family is a product with the point. -/
theorem sumFamily_univ (M : Set (Point n l)) :
    sumFamily ι κ L M (univ : Set (Fin 0 → ℝ)) =
      (fun p : Point n l ↦ ((push ι (p.1.1 ∘ κ), p.1.2), p.2)) '' M := by
  have h0 : ∀ u : Fin 0 → ℝ, push L (extendZero 0 u) = 0 := fun u ↦ by
    rw [show extendZero 0 u = 0 from funext fun q ↦ dif_neg (Nat.not_lt_zero q), push_zero hL]
  ext p
  constructor
  · rintro ⟨w, hw, u, -, hp, ht, hs⟩
    exact ⟨w, hw, Prod.ext (Prod.ext (by rw [hp, h0, add_zero]) ht.symm) hs.symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, 0, trivial, by rw [h0, add_zero], rfl, rfl⟩

include hι hL in
/-- **A moved family is a family.** -/
theorem isBordismFamilyOfDim_image_push (hM : IsBordismFamilyOfDim d I M) (hκ : Injective κ)
    (hd : Disjoint (range ι) (range L))
    (hsupp : ∀ p ∈ M, ∀ q, q ∉ range κ → p.1.1 q = 0) :
    IsBordismFamilyOfDim d I ((fun p : Point n l ↦ ((push ι (p.1.1 ∘ κ), p.1.2), p.2)) '' M) := by
  rw [← sumFamily_univ hL]
  refine isBordismFamilyOfDim_sumFamily_of_isFibrewiseSubmanifold (e := 0) hM hι hκ hL hd hsupp
    isCompact_univ fun q _ ↦ ⟨.refl _, ⊥, trivial, finrank_bot ℝ _, fun _ _ ↦ rfl,
      .of_contDiff contDiff_id, .of_contDiff contDiff_id, fun x _ ↦ ?_⟩
  exact iff_of_true trivial (Subsingleton.elim _ _)

include hι hL in
/-- Moved tangent vectors are tangent to the moved family. -/
theorem mem_verticalTangent_image_push {w : Point n l} {v : Ambient n}
    (hv : v ∈ verticalTangent M w) :
    (push ι (v.1 ∘ κ), v.2) ∈
      verticalTangent ((fun p : Point n l ↦ ((push ι (p.1.1 ∘ κ), p.1.2), p.2)) '' M)
        ((push ι (w.1.1 ∘ κ), w.1.2), w.2) := by
  have h := mem_verticalTangent_sumFamily_left (κ := κ) (K := (univ : Set (Fin 0 → ℝ))) (u := 0)
    hι hL trivial hv
  rwa [sumFamily_univ hL, show extendZero 0 (0 : Fin 0 → ℝ) = 0 from
    funext fun q ↦ dif_neg (Nat.not_lt_zero q), push_zero hL, add_zero] at h

end Image

end CobordismSingularities.Collar
