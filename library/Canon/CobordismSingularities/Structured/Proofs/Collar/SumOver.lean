import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.SumFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TangentCone

/-!
# The sum of a family of bordisms and a family of compact manifolds over it

Over the points of a family of bordisms let compact manifolds vary, smoothly along the family and
continuously in the parameter: the pairs of a point and a point of the manifold over it form a
fibrewise submanifold which submerses onto the family.  Put in disjoint coordinates the sums of
the two form a family of bordisms, whose tangent vectors are the sums of the tangent pairs: the
lifts of the tangent vectors of the family and the tangent vectors of the manifolds.  This is the
converse of reading off a factor of a product.

## Main definitions

* `CobordismSingularities.Collar.totalChart N R`: the pairs in a chart.
* `CobordismSingularities.Collar.overTangent R x`: the tangent pairs.
* `CobordismSingularities.Collar.IsFamilyOver d e M R`: a family of compact manifolds over `M`.
* `CobordismSingularities.Collar.sumOver ι κ L R`: the sums in moved coordinates.

## Main results

* `CobordismSingularities.Collar.isBordismFamilyOfDim_sumOver`: the sums form a family.
* `CobordismSingularities.Collar.verticalTangent_sumOver`: their tangent vectors.
-/

open Filter Function Set Topology Canon Canon.Bordism HigherBord
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Collar

variable {n l d e r m : ℕ} {k : Fin n → ℕ} {I : IntervalGrid k l} {M : Set (Point n l)}
  {ι κ L : ℕ → ℕ} {R : Set (Point n l × (Fin r → ℝ))}

/-! ### Images under linear maps inverted on the set -/

/-- A linear map with a left inverse on a set carries the span of its tangent directions onto
that of the image. -/
theorem span_tangentConeAt_image_of_leftInvOn {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W]
    (f : V →L[ℝ] W) (g : W →L[ℝ] V) {S : Set V} (h : ∀ x ∈ S, g (f x) = x) {x : V} (hx : x ∈ S) :
    Submodule.span ℝ (tangentConeAt ℝ (f '' S) (f x)) =
      (Submodule.span ℝ (tangentConeAt ℝ S x)).map f.toLinearMap := by
  refine le_antisymm (Submodule.span_le.2 fun v hv ↦ ?_) ?_
  · have hfix : ∀ y ∈ f '' S, f (g y) = y := by
      rintro _ ⟨y, hy, rfl⟩
      rw [h y hy]
    obtain ⟨α, G, hG, a, b, hb, hmem, hlim⟩ := exists_fun_of_mem_tangentConeAt hv
    have := hG
    have hgx : g (f x) = x := h x hx
    refine ⟨g v, Submodule.subset_span (mem_tangentConeAt_of_seq G a (g ∘ b)
      (by simpa using (g.continuous.tendsto 0).comp hb) (hmem.mono fun i hi ↦ ?_)
      (by simpa [comp_def] using (g.continuous.tendsto v).comp hlim)), ?_⟩
    · obtain ⟨y, hy, hyi⟩ := hi
      have : x + g (b i) = y := by
        rw [← h y hy, hyi, map_add, hgx]
      exact this ▸ hy
    · show f (g v) = v
      refine tendsto_nhds_unique (f.continuous.tendsto _ |>.comp
        ((g.continuous.tendsto v).comp hlim)) (hlim.congr' (hmem.mono fun i hi ↦ ?_))
      have h₁ := hfix _ hi
      rw [map_add, map_add, hgx] at h₁
      simp only [comp_apply, map_smul, add_left_cancel h₁]
  · rintro _ ⟨v, hv, rfl⟩
    have hle : Submodule.span ℝ (tangentConeAt ℝ S x) ≤
        (Submodule.span ℝ (tangentConeAt ℝ (f '' S) (f x))).comap f.toLinearMap :=
      Submodule.span_le.2 fun w hw ↦ Submodule.subset_span <| by
        simpa using mapsTo_tangentConeAt_add f (0 : W) (T := f '' S)
          (fun y hy ↦ by simpa using mem_image_of_mem f hy) x hw
    exact hle hv

/-! ### Families over a family -/

/-- The pairs over the member at a parameter. -/
def fibreOver (R : Set (Point n l × (Fin r → ℝ))) (s : TopologicalSimplex l) :
    Set (Ambient n × (Fin r → ℝ)) :=
  {a | ((a.1, s), a.2) ∈ R}

/-- The pairs of tangent vectors at a pair of a point and a point over it. -/
def overTangent (R : Set (Point n l × (Fin r → ℝ))) (x : Point n l × (Fin r → ℝ)) :
    Submodule ℝ (Ambient n × (Fin r → ℝ)) :=
  Submodule.span ℝ (tangentConeAt ℝ (fibreOver R x.1.2) (x.1.1, x.2))

/-- The pairs in the chart of the first `N` coordinates. -/
def totalChart (N : ℕ) (R : Set (Point n l × (Fin r → ℝ))) :
    Set ((((Fin N → ℝ) × (Fin n → ℝ)) × (Fin r → ℝ)) × TopologicalSimplex l) :=
  {q | (inclPoint N (q.1.1, q.2), q.1.2) ∈ R}

/-- The pairs `R` form a family of compact `e`-dimensional manifolds over the family `M` of
dimension `d`, smooth along `M` and continuous in the parameter. -/
structure IsFamilyOver (d e : ℕ) (M : Set (Point n l)) (R : Set (Point n l × (Fin r → ℝ))) :
    Prop where
  mem : ∀ x ∈ R, x.1 ∈ M
  chart : ∃ N, (∀ w ∈ M, ∀ j, N ≤ j → w.1.1 j = 0) ∧
    IsFibrewiseSubmanifold (d + e) (totalChart N R)
  lift : ∀ x ∈ R, ∀ v ∈ verticalTangent M x.1, ∃ y ∈ overTangent R x, y.1 = v
  isClosed : ∀ x ∈ closure R, x.1 ∈ M → x ∈ R
  bounded : Bornology.IsBounded (Prod.snd '' R)

/-- The inclusion of the chart of the pairs. -/
def inclPair (n r N : ℕ) :
    ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin r → ℝ) →L[ℝ] Ambient n × (Fin r → ℝ) :=
  (inclLinear n N).prodMap (ContinuousLinearMap.id ℝ (Fin r → ℝ))

/-- The projection to the chart of the pairs. -/
def projPair (n r N : ℕ) :
    Ambient n × (Fin r → ℝ) →L[ℝ] ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin r → ℝ) :=
  (projLinear n N).prodMap (ContinuousLinearMap.id ℝ (Fin r → ℝ))

/-- The chart is read back. -/
theorem projPair_inclPair {N : ℕ} (v : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin r → ℝ)) :
    projPair n r N (inclPair n r N v) = v :=
  Prod.ext (projLinear_inclLinear _) rfl

/-- The tangent pairs are those of the chart. -/
theorem overTangent_inclPair {N : ℕ} (hN : ∀ x ∈ R, ∀ j, N ≤ j → x.1.1.1 j = 0)
    (v : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin r → ℝ)) (s : TopologicalSimplex l) :
    overTangent R (inclPoint N (v.1, s), v.2) =
      (Submodule.span ℝ (tangentConeAt ℝ {a | (a, s) ∈ totalChart N R} v)).map
        (inclPair n r N).toLinearMap := by
  have hfib : fibreOver R s = inclPair n r N '' {a | (a, s) ∈ totalChart N R} := by
    refine subset_antisymm (fun a ha ↦ ?_) (image_subset_iff.2 fun a ha ↦ ?_)
    · have h : inclPoint N (projLinear n N a.1, s) = (a.1, s) :=
        inclPoint_projLinear (p := (a.1, s)) (hN _ ha)
      refine ⟨projPair n r N a, ?_, ?_⟩
      · show (inclPoint N (projLinear n N a.1, s), a.2) ∈ R
        rw [h]
        exact ha
      · rw [inclPoint_eq, Prod.ext_iff] at h
        exact Prod.ext h.1 rfl
    · have ha' : (inclPoint N (a.1, s), a.2) ∈ R := ha
      rwa [inclPoint_eq] at ha'
  rw [overTangent, inclPoint_eq, hfib, show ((inclLinear n N v.1, s) : Point n l).1 =
    inclLinear n N v.1 from rfl,
    show (inclLinear n N v.1, v.2) = inclPair n r N v from rfl,
    tangentConeAt_image _ _ projPair_inclPair, Submodule.map_span]
  rfl

/-! ### The sums -/

/-- Moved first vectors plus placed second ones. -/
def sumPairs (n r : ℕ) (κ : ℕ → ℕ) (hι : Injective ι) (hL : Injective L) :
    Ambient n × (Fin r → ℝ) →L[ℝ] Ambient n :=
  let A : Ambient n →L[ℝ] (ℕ → ℝ) :=
    { toFun := fun v ↦ push ι (v.1 ∘ κ)
      map_add' := fun a b ↦ push_add hι (a.1 ∘ κ) (b.1 ∘ κ)
      map_smul' := fun c a ↦ push_smul hι c (a.1 ∘ κ)
      cont := (continuous_push hι).comp (continuous_pi fun p ↦
        (continuous_apply (κ p)).comp continuous_fst) }
  (A.comp (ContinuousLinearMap.fst ℝ _ _) +
      (pushExtend hL r).comp (ContinuousLinearMap.snd ℝ _ _)).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))

/-- The value of the sum of vectors. -/
theorem sumPairs_apply (hι : Injective ι) (hL : Injective L)
    (y : Ambient n × (Fin r → ℝ)) :
    sumPairs n r κ hι hL y = (push ι (y.1.1 ∘ κ) + push L (extendZero r y.2), y.1.2) :=
  rfl

/-- The pairs read back from the sums. -/
def readPairs (n r : ℕ) (ι L : ℕ → ℕ) (hκ : Injective κ) :
    Ambient n →L[ℝ] Ambient n × (Fin r → ℝ) :=
  let B : Ambient n →L[ℝ] (ℕ → ℝ) :=
    { toFun := fun v ↦ push κ (v.1 ∘ ι)
      map_add' := fun a b ↦ push_add hκ (a.1 ∘ ι) (b.1 ∘ ι)
      map_smul' := fun c a ↦ push_smul hκ c (a.1 ∘ ι)
      cont := (continuous_push hκ).comp (continuous_pi fun p ↦
        (continuous_apply (ι p)).comp continuous_fst) }
  (B.prod (ContinuousLinearMap.snd ℝ _ _)).prod (ContinuousLinearMap.pi fun q : Fin r ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) (L q)).comp
      (ContinuousLinearMap.fst ℝ _ _))

/-- Sums of supported vectors are read back. -/
theorem readPairs_sumPairs (hι : Injective ι) (hκ : Injective κ) (hL : Injective L)
    (hd : Disjoint (range ι) (range L)) {y : Ambient n × (Fin r → ℝ)}
    (hy : ∀ q, q ∉ range κ → y.1.1 q = 0) :
    readPairs n r ι L hκ (sumPairs n r κ hι hL y) = y := by
  refine Prod.ext (Prod.ext ?_ rfl) (funext fun q ↦ ?_)
  · show push κ ((push ι (y.1.1 ∘ κ) + push L (extendZero r y.2)) ∘ ι) = y.1.1
    rw [push_add_push_comp hι hd, push_comp hκ hy]
  · show (push ι (y.1.1 ∘ κ) + push L (extendZero r y.2)) (L q) = y.2 q
    rw [Pi.add_apply, push_apply hL,
      push_apply_of_notMem (disjoint_left.1 hd.symm ⟨q, rfl⟩), zero_add]
    exact dif_pos q.2

/-- The sums of the points, their coordinates `κ` moved to `ι`, and the points over them placed
at `L`. -/
def sumOver (ι κ L : ℕ → ℕ) (R : Set (Point n l × (Fin r → ℝ))) : Set (Point n l) :=
  {p | ∃ x ∈ R, p.1.1 = push ι (x.1.1.1 ∘ κ) + push L (extendZero r x.2) ∧
    p.1.2 = x.1.1.2 ∧ p.2 = x.1.2}

section Sum

variable (hR : IsFamilyOver d e M R) (hι : Injective ι) (hκ : Injective κ) (hL : Injective L)
  (hd : Disjoint (range ι) (range L)) (hsupp : ∀ w ∈ M, ∀ q, q ∉ range κ → w.1.1 q = 0)

include hR hι hκ hL hd hsupp

/-- **The tangent vectors of the sums** are the sums of the tangent pairs. -/
theorem verticalTangent_sumOver {x : Point n l × (Fin r → ℝ)} (hx : x ∈ R) :
    verticalTangent (sumOver ι κ L R)
        ((push ι (x.1.1.1 ∘ κ) + push L (extendZero r x.2), x.1.1.2), x.1.2) =
      (overTangent R x).map (sumPairs n r κ hι hL).toLinearMap := by
  have hfib : fibre (sumOver ι κ L R) x.1.2 =
      sumPairs n r κ hι hL '' fibreOver R x.1.2 := by
    ext a
    constructor
    · rintro ⟨⟨⟨w, s⟩, u⟩, hwu, ha₁, ha₂, hs⟩
      obtain rfl : x.1.2 = s := hs
      exact ⟨(w, u), hwu, (Prod.ext ha₁ ha₂ : a = sumPairs n r κ hι hL (w, u)).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨((y.1, x.1.2), y.2), hy, rfl, rfl, rfl⟩
  show Submodule.span ℝ (tangentConeAt ℝ (fibre (sumOver ι κ L R) x.1.2)
    (sumPairs n r κ hι hL (x.1.1, x.2))) = _
  rw [hfib]
  exact span_tangentConeAt_image_of_leftInvOn _ (readPairs n r ι L hκ)
    (fun y hy ↦ readPairs_sumPairs hι hκ hL hd (hsupp _ (hR.mem _ hy))) hx

/-- In one chart the sums are the pairs, embedded linearly. -/
theorem exists_chart_sumOver :
    ∃ N, (∀ p ∈ sumOver ι κ L R, ∀ j, N ≤ j → p.1.1 j = 0) ∧
      IsFibrewiseSubmanifold (d + e) (inclPoint N ⁻¹' sumOver ι κ L R) := by
  classical
  obtain ⟨N, hN, hfam⟩ := hR.chart
  obtain ⟨B, hB₁, hB₂⟩ :
      ∃ B, (∀ q, q < N → ι (invFun κ q) < B) ∧ ∀ q, q < r → L q < B :=
    ⟨((Finset.range N).sup fun q ↦ ι (invFun κ q) + 1) + ((Finset.range r).sup fun q ↦ L q + 1),
      fun q hq ↦ (Finset.le_sup (f := fun q ↦ ι (invFun κ q) + 1) (Finset.mem_range.2 hq)).trans
        (Nat.le_add_right _ _),
      fun q hq ↦ (Finset.le_sup (f := fun q ↦ L q + 1) (Finset.mem_range.2 hq)).trans
        (Nat.le_add_left _ _)⟩
  -- the moves, changed outside the first coordinates so that they fit into finitely many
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
  · obtain ⟨⟨w, u⟩, hwu, hp, -, -⟩ := hp
    have hw : w ∈ M := hR.mem _ hwu
    obtain ⟨⟨⟨v, t⟩, s⟩, rfl⟩ := exists_inclPoint (hN w hw)
    rw [hp, ← hsum v u t s hw]
    exact dif_neg (not_lt.2 hj)
  let R₁ : (Fin N' → ℝ) →L[ℝ] (Fin N → ℝ) :=
    { toFun := readBack σ N N'
      map_add' := readBack_map_add σ N N'
      map_smul' := readBack_map_smul σ N N'
      cont := continuous_readBack σ N N' }
  let R₂ : (Fin N' → ℝ) →L[ℝ] (Fin r → ℝ) :=
    { toFun := readBack L' r N'
      map_add' := readBack_map_add L' r N'
      map_smul' := readBack_map_smul L' r N'
      cont := continuous_readBack L' r N' }
  let Λ : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin r → ℝ) →L[ℝ] (Fin N' → ℝ) × (Fin n → ℝ) :=
    ((place σ N N').comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)) +
      (place L' r N').comp (ContinuousLinearMap.snd ℝ _ _)).prod
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))
  let Ρ : (Fin N' → ℝ) × (Fin n → ℝ) →L[ℝ] ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin r → ℝ) :=
    ((R₁.comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)).prod
      (R₂.comp (ContinuousLinearMap.fst ℝ _ _))
  have hΡ : ∀ x, Ρ (Λ x) = x := fun x ↦ by
    refine Prod.ext (Prod.ext ?_ rfl) ?_
    · exact readBack_add hσ hd' hσN _ _
    · exact (congrArg (readBack L' r N') (add_comm _ _)).trans
        (readBack_add hL' hd'.symm hL'N _ _)
  convert hfam.image_of_retraction Λ Ρ hΡ using 1
  ext q
  constructor
  · rintro ⟨⟨w, u⟩, hwu, hq, hqt, hqs⟩
    have hw : w ∈ M := hR.mem _ hwu
    obtain ⟨⟨⟨v, t⟩, s⟩, rfl⟩ := exists_inclPoint (hN w hw)
    refine ⟨(((v, t), u), s), hwu, Prod.ext (Prod.ext ?_ hqt.symm) hqs.symm⟩
    exact funext fun j : Fin N' ↦ by
      have h := congrFun ((hsum v u t s hw).trans hq.symm) (j : ℕ)
      simpa [Λ, inclPoint, extendZero] using h
  · rintro ⟨⟨⟨⟨v, t⟩, u⟩, s⟩, hv, rfl⟩
    exact ⟨_, hv, hsum v u t s (hR.mem _ hv), rfl, rfl⟩

/-- **The sums form a family of bordisms.** -/
theorem isBordismFamilyOfDim_sumOver (hM : IsBordismFamilyOfDim d I M) :
    IsBordismFamilyOfDim (d + e) I (sumOver ι κ L R) := by
  have hbox : ∀ p ∈ sumOver ι κ L R, timeParam p ∈ I.box := by
    rintro p ⟨x, hx, -, ht, hs⟩
    rw [show timeParam p = timeParam x.1 from Prod.ext ht hs]
    exact hM.mem_box _ (hR.mem x hx)
  let f : Point n l × (Fin r → ℝ) → Point n l := fun x ↦
    (sumPairs n r κ hι hL (x.1.1, x.2), x.1.2)
  let g : Point n l → Point n l × (Fin r → ℝ) := fun p ↦
    (((readPairs n r ι L hκ p.1).1, p.2), (readPairs n r ι L hκ p.1).2)
  have hclosed : ∀ p ∈ closure (sumOver ι κ L R), timeParam p ∈ I.box →
      p ∈ sumOver ι κ L R := fun p hp hb ↦ by
    have hg : ∀ q ∈ sumOver ι κ L R, g q ∈ R ∧ f (g q) = q := by
      rintro q ⟨x, hx, hq, ht, hs⟩
      have hgq : g q = x := by
        have hq₁ : q.1 = sumPairs n r κ hι hL (x.1.1, x.2) := Prod.ext hq ht
        have := readPairs_sumPairs (r := r) (y := (x.1.1, x.2)) hι hκ hL hd
          (hsupp _ (hR.mem x hx))
        show (((readPairs n r ι L hκ q.1).1, q.2), (readPairs n r ι L hκ q.1).2) = x
        rw [hq₁, this, hs]
      rw [hgq]
      exact ⟨hx, (Prod.ext (Prod.ext hq ht) hs : q = f x).symm⟩
    have cg : Continuous g :=
      (((continuous_fst.comp ((readPairs n r ι L hκ).continuous.comp continuous_fst))).prodMk
        continuous_snd).prodMk
          (continuous_snd.comp ((readPairs n r ι L hκ).continuous.comp continuous_fst))
    have cf : Continuous f :=
      ((sumPairs n r κ hι hL).continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
          (continuous_snd.comp continuous_fst)
    have hfg : f (g p) = p :=
      closure_minimal (fun q hq ↦ (hg q hq).2) (isClosed_eq (cf.comp cg) continuous_id) hp
    have hgR : g p ∈ closure R := map_mem_closure cg hp fun q hq ↦ (hg q hq).1
    have hgM : (g p).1 ∈ M :=
      hM.isClosed _ (map_mem_closure continuous_fst hgR hR.mem) hb
    exact ⟨g p, hR.isClosed _ hgR hgM, (congrArg (fun q : Point n l ↦ q.1.1) hfg).symm, rfl,
      rfl⟩
  have hbdd : Bornology.IsBounded ((fun p : Point n l ↦ p.1.1) '' sumOver ι κ L R) := by
    refine Bornology.forall_isBounded_image_eval_iff.1 fun j ↦ ?_
    have h₂ : Bornology.IsBounded ((fun u ↦ pushExtend hL r u j) '' (Prod.snd '' R)) :=
      (hR.bounded.isCompact_closure.image ((continuous_apply j).comp
        (pushExtend hL r).continuous)).isBounded.subset (image_mono subset_closure)
    have h₁ : ∃ A : Set ℝ, Bornology.IsBounded A ∧ ∀ w ∈ M, push ι (w.1.1 ∘ κ) j ∈ A := by
      by_cases hj : j ∈ range ι
      · obtain ⟨p, rfl⟩ := hj
        exact ⟨_, Bornology.forall_isBounded_image_eval_iff.2 hM.bounded (κ p),
          fun w hw ↦ ⟨_, mem_image_of_mem _ hw, (push_apply hι (w.1.1 ∘ κ) p).symm⟩⟩
      · exact ⟨{0}, Bornology.isBounded_singleton, fun w _ ↦ push_apply_of_notMem hj _⟩
    obtain ⟨A, hA, hAM⟩ := h₁
    refine (hA.add h₂).subset ?_
    rintro _ ⟨_, ⟨p, ⟨x, hx, hp, -, -⟩, rfl⟩, rfl⟩
    exact ⟨_, hAM _ (hR.mem x hx), _, ⟨x.2, ⟨x, hx, rfl⟩, rfl⟩, (congrFun hp j).symm⟩
  refine .intro hbox (exists_chart_sumOver hR hι hκ hL hd hsupp) hclosed
    (fun C hC hCb ↦ isCompact_of_isClosed_of_bounded hclosed hbdd hC hCb) hbdd ?_
  rintro p ⟨x, hx, hp, ht, hs⟩ i j hij w
  rw [ht, hs] at hij
  obtain ⟨v, hv, hvw⟩ := hM.submersive _ (hR.mem x hx) i j hij w
  obtain ⟨y, hy, rfl⟩ := hR.lift x hx v hv
  obtain rfl : p = ((push ι (x.1.1.1 ∘ κ) + push L (extendZero r x.2), x.1.1.2), x.1.2) :=
    Prod.ext (Prod.ext hp ht) hs
  rw [verticalTangent_sumOver hR hι hκ hL hd hsupp hx]
  exact ⟨_, Submodule.mem_map_of_mem hy, hvw⟩

/-- The sums of lifts and tangent vectors of the manifolds are tangent to the sums. -/
theorem mem_verticalTangent_sumOver {x : Point n l × (Fin r → ℝ)} (hx : x ∈ R)
    {y : Ambient n × (Fin r → ℝ)} (hy : y ∈ overTangent R x) {v : Fin r → ℝ}
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ {u | (x.1, u) ∈ R} x.2)) :
    (push ι (y.1.1 ∘ κ) + push L (extendZero r (y.2 + v)), y.1.2) ∈
      verticalTangent (sumOver ι κ L R)
        ((push ι (x.1.1.1 ∘ κ) + push L (extendZero r x.2), x.1.1.2), x.1.2) := by
  rw [verticalTangent_sumOver hR hι hκ hL hd hsupp hx]
  have hle : Submodule.span ℝ (tangentConeAt ℝ {u | (x.1, u) ∈ R} x.2) ≤
      (overTangent R x).comap (LinearMap.inr ℝ (Ambient n) (Fin r → ℝ)) :=
    Submodule.span_le.2 fun w hw ↦ Submodule.subset_span <| by
      simpa using mapsTo_tangentConeAt_add
        (ContinuousLinearMap.inr ℝ (Ambient n) (Fin r → ℝ)) (x.1.1, (0 : Fin r → ℝ))
        (T := fibreOver R x.1.2) (fun u hu ↦ by simpa [fibreOver] using hu) x.2 hw
  refine ⟨y + (0, v), add_mem hy (hle hv), ?_⟩
  show sumPairs n r κ hι hL (y + (0, v)) = _
  rw [sumPairs_apply, Prod.fst_add, add_zero, Prod.snd_add]

end Sum

end CobordismSingularities.Collar
