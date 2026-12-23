import Canon.Bridge.Proofs.HigherBord.Embedded.SlabPull
import Canon.Bridge.Proofs.HigherBord.Embedded.Transport

/-!
# Carrying a bordism along the pull of two bands to their midpoints

An element whose times are pulled, by a growing weight, in bands around two distinct midpoints is a
fibrewise submanifold over these bands and does not change outside. So a bordism embedded onto the
slab between the midpoints is carried to an embedding with product ends, and its class is that of
the element.

## Main results

* `Canon.Bordism.IsPull.exists_slab_carried`, `Canon.Bordism.IsSlabEmbedding.exists_productEnded`.
* `Canon.Bordism.IsSlabEmbedding.bordismFunctor_map_comp_midIso`.
-/

open CategoryTheory Simplicial Opposite Set Function Metric Filter
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace Canon.Bordism

open SimplicialSpace.HomotopyCategory (imageEdge)

attribute [local instance] kanComplex_segalSpaces_pBordOfDim

variable {d : ℕ} {M N : ClosedManifold d} {W : UnorientedBordism M N}
  {v : BordismFamilyOfDim (d + 1) 1 1 (stepIndex ⦋1⦌) (⦋0⦌ : SimplexCategory).len}
  {e₀ : M.carrier → ℕ → ℝ} {e₁ : N.carrier → ℕ → ℝ} {ι : W.carrier → (ℕ → ℝ) × ℝ}
  {G : ℝ → ℝ} {J : IntervalGrid (stepIndex ⦋1⦌) (⦋0⦌ : SimplexCategory).len} {r : ℝ}

/-- Over bands of times inside the intervals a family is a fibrewise submanifold whose time is
nowhere constant to first order. -/
theorem IsBordismFamilyOfDim.band {l R : ℕ} {k : Fin 1 → ℕ} {K : IntervalGrid k l}
    {S : Set (Point 1 l)} (hS : IsBordismFamilyOfDim (d + 1) K S)
    (hR : ∀ p ∈ S, ∀ j, R ≤ j → p.1.1 j = 0)
    (hfam : IsFibrewiseSubmanifold (d + 1) (inclPoint R ⁻¹' S)) {U : Set ℝ} (hU : IsOpen U)
    (hK : ∀ t ∈ U, ∀ s, ∃ j, t ∈ Icc ((K 0).lo j s) ((K 0).hi j s)) :
    let T : Set (((Fin R → ℝ) × (Fin 1 → ℝ)) × TopologicalSimplex l) :=
      inclPoint R ⁻¹' S ∩ {q | q.1.2 0 ∈ U}
    IsFibrewiseSubmanifold (d + 1) T ∧
      ∀ p ∈ T, ∃ w ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ T} p.1), w.2 0 ≠ 0 := by
  intro T
  have hc : Continuous fun e : (Fin R → ℝ) × (Fin 1 → ℝ) ↦ e.2 0 := by fun_prop
  refine ⟨.of_local fun p hp ↦ ⟨_, {q | q.1.2 0 ∈ U}, hfam, hp.1,
    hU.preimage (hc.comp continuous_fst), hp.2, fun q hq ↦ and_iff_left hq⟩, fun p hp ↦ ?_⟩
  obtain ⟨j, hj⟩ := hK _ hp.2 p.2
  obtain ⟨e, he, he'⟩ := hS.submersive _ hp.1 0 j hj fun _ ↦ 1
  rw [verticalTangent_inclPoint hR] at he
  obtain ⟨e', he₀, rfl⟩ := he
  refine ⟨e', ?_, fun h ↦ zero_ne_one (h.symm.trans (he' 0 le_rfl))⟩
  have hn : ({e | e.2 0 ∈ U} : Set ((Fin R → ℝ) × (Fin 1 → ℝ))) ∈ 𝓝 p.1 :=
    (hU.preimage hc).mem_nhds hp.2
  rwa [show {e | (e, p.2) ∈ T} = {e | (e, p.2) ∈ inclPoint R ⁻¹' S} ∩ {e | e.2 0 ∈ U} from rfl,
    tangentConeAt_inter_nhds hn]

/-- A map of a bordism which lies in `ℝ^R × ℝ` and is immersed in some coordinates is immersed
there. -/
theorem IsImmersedIn.of_eq_zero {R R' : ℕ} (h : IsImmersedIn W R' ι)
    (hR : ∀ w j, R ≤ j → (ι w).1 j = 0) : IsImmersedIn W R ι := by
  have h' := h.mono (le_max_right R R')
  have hs : ContMDiff (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞ (truncate R ∘ ι) := by
    have h'' := (contMDiff_prod_module_iff _).1 h'.contMDiff
    exact (contMDiff_prod_module_iff _).2 ⟨contMDiff_pi_space.2 fun j ↦
      contMDiff_pi_space.1 h''.1 (Fin.castLE (le_max_left R R') j), h''.2⟩
  refine ⟨hR, hs, fun w ↦ injective_mfderiv_of_comp ((hs w).mdifferentiableAt (by simp))
    (φ := fun x : (Fin R → ℝ) × ℝ ↦
      ((fun i : Fin (max R R') ↦ if hi : (i : ℕ) < R then x.1 ⟨i, hi⟩ else 0), x.2))
    ?_ (Eventually.of_forall fun z ↦ ?_) (h'.injective_mfderiv w)⟩
  · refine DifferentiableAt.prodMk (differentiableAt_pi.2 fun i ↦ ?_) (by fun_prop)
    by_cases hi : (i : ℕ) < R <;> simp only [hi, dite_true, dite_false] <;> fun_prop
  · refine Prod.ext (funext fun i ↦ ?_) rfl
    by_cases hi : (i : ℕ) < R
    · simp [truncate, hi]
    · simp [truncate, hi, hR z i (not_lt.1 hi)]

variable (v G) in
/-- The slab between the two midpoints of the element whose times are pulled by the weight `0` or
`1` times `G`. -/
def pullSlab (a : Fin 2) : Set ((ℕ → ℝ) × ℝ) :=
  {q | q.2 ∈ Icc (midOf v 0) (midOf v 1) ∧
    ((q.1, fun _ ↦ q.2 + (if a = 1 then (1 : ℝ) else 0) * G q.2), stdSimplex.vertex 0) ∈ v.part 0}

/-- A bordism embedded onto the slab of one end of the pull is carried onto that of each end, and
the points at times which are not pulled stay. -/
theorem IsPull.exists_slab_carried (hG : IsPull v G J) (hr : 0 < r)
    (hlen : ∀ i : Fin 2, 4 * r < ((v.intervals 0).hi i (stdSimplex.vertex 0) -
      (v.intervals 0).lo i (stdSimplex.vertex 0)) / 2)
    (hGout : ∀ t, t ∉ midBand v (2 * r) → G t = 0) (a b : Fin 2) (hi : ∃ R, IsImmersedIn W R ι)
    (hinj : Injective ι) (hrange : range ι = pullSlab v G a) :
    ∃ f : W.carrier → (ℕ → ℝ) × ℝ, (∃ R, IsImmersedIn W R f) ∧ Injective f ∧
      range f = pullSlab v G b ∧ ∀ w, G (ι w).2 = 0 → f w = ι w := by
  set c₀ := midOf v 0
  set c₁ := midOf v 1
  -- the times pulled by a growing weight, over the intervals of the element
  let μ := simplexCoord (b := ⦋1⦌) (𝟙 ⦋1⦌) 1
  let Γ := hG.pulled (b := ⦋1⦌) (.const _ 0) μ
  obtain ⟨R, hR, hfam⟩ := (Γ.isBordismFamily 0).exists_chart
  have hgrid : ∀ s j, (Γ.intervals 0).lo j s = (v.intervals 0).lo j (stdSimplex.vertex 0) ∧
        (Γ.intervals 0).hi j s = (v.intervals 0).hi j (stdSimplex.vertex 0) := fun s j ↦ by
    have h := IntervalGrid.combine_of_zero
      (IntervalGrid.reindex (b := ⦋0⦌) v.intervals (fun _ ↦ OrderHom.id)
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
      (IntervalGrid.reindex (b := ⦋0⦌) J (fun _ ↦ OrderHom.id) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
      (u := .const (TopologicalSimplex (⦋1⦌ : SimplexCategory).len) 0) fun _ ↦ rfl
    rw [show Γ.intervals = _ from h]
    constructor <;> simp [IntervalGrid.reindex, IntervalFamily.reindex, map_const_eq_vertex]
  have hbox : ∀ {p : Point 1 (⦋1⦌ : SimplexCategory).len}, timeParam p ∈ Γ.intervals.box ↔
      p.1.2 0 ∈ Ioo ((v.intervals 0).lo 0 (stdSimplex.vertex 0))
        ((v.intervals 0).hi (Fin.last (stepIndex ⦋1⦌ 0)) (stdSimplex.vertex 0)) := fun {p} ↦ by
    rw [IntervalGrid.mem_box_one, show (timeParam p).2 = p.2 from rfl,
      (hgrid p.2 _).1, (hgrid p.2 _).2]
    rfl
  have hA : Icc c₀ c₁ ⊆ Ioo ((v.intervals 0).lo 0 (stdSimplex.vertex 0))
      ((v.intervals 0).hi (Fin.last (stepIndex ⦋1⦌ 0)) (stdSimplex.vertex 0)) := fun t ht ↦
    ⟨(midOf_mem v 0).1.trans_le ht.1, ht.2.trans_lt (midOf_mem v 1).2⟩
  -- membership in the pulled family
  let E := (Fin R → ℝ) × (Fin 1 → ℝ)
  let P := TopologicalSimplex (⦋1⦌ : SimplexCategory).len
  have : PreconnectedSpace P := Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  have : CompactSpace P := isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
  let X : P → Set E := fun s ↦ {e | e.2 0 ∈ Icc c₀ c₁ ∧ inclPoint R (e, s) ∈ Γ.part 0}
  have hmem : ∀ (e : E) (s : P), e ∈ X s ↔ e.2 0 ∈ Icc c₀ c₁ ∧
      ((extendByZero e.1, fun _ ↦ e.2 0 + (μ s : ℝ) * G (e.2 0)), stdSimplex.vertex 0) ∈
        v.part 0 := fun e s ↦
    and_congr_right fun ht ↦ (BordismFamilyOfDim.mem_retime (hG.isRetiming _ _)).trans
      (and_iff_right (hbox.2 (hA ht)))
  let τ : E →L[ℝ] ℝ := (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)
  let B := midBand v (2 * r)
  let B' := midBand v (3 * r)
  let U := interior (midBand v (4 * r))
  obtain ⟨hT, hTτ⟩ := (Γ.isBordismFamily 0).band hR hfam (U := U) isOpen_interior fun t ht s ↦ by
    obtain ⟨j, hj⟩ := exists_mem_Ioo_of_mem_midBand hlen (interior_subset ht)
    exact ⟨j, by rw [(hgrid s j).1, (hgrid s j).2]; exact Ioo_subset_Icc_self hj⟩
  have hB'U : B' ⊆ U := midBand_subset_interior (by linarith)
  have hK : IsCompact ({q | q.1 ∈ X q.2 ∧ τ q.1 ∈ B'} : Set (E × P)) := by
    let L : Set ((Fin 1 → ℝ) × P) :=
      (fun y : ℝ × P ↦ ((fun _ ↦ y.1), y.2)) '' ((Icc c₀ c₁ ∩ B') ×ˢ univ)
    have hL : IsCompact L :=
      ((isCompact_Icc.inter_right (isCompact_midBand _).isClosed).prod isCompact_univ).image
        (by fun_prop)
    have hLb : L ⊆ Γ.intervals.box := by
      rintro _ ⟨⟨t, s⟩, ⟨⟨ht, -⟩, -⟩, rfl⟩
      exact (hbox (p := ((fun _ ↦ 0, fun _ ↦ t), s))).2 (hA ht)
    convert ((Γ.isBordismFamily 0).proper L hL hLb).image
      (f := fun p : Point 1 (⦋1⦌ : SimplexCategory).len ↦ (projLinear 1 R p.1, p.2))
      (((projLinear 1 R).continuous.comp continuous_fst).prodMk continuous_snd) using 1
    ext q
    constructor
    · rintro ⟨⟨ht, hq⟩, hq'⟩
      refine ⟨inclPoint R q, ⟨hq, ⟨(q.1.2 0, q.2), ⟨⟨ht, hq'⟩, trivial⟩, ?_⟩⟩, ?_⟩
      · refine Prod.ext (funext fun i ↦ ?_) rfl
        rw [Subsingleton.elim i 0]
        rfl
      · show ((projLinear 1 R (inclPoint R q).1, (inclPoint R q).2) : E × P) = q
        rw [inclPoint_eq]
        exact Prod.ext (projLinear_inclLinear q.1) rfl
    · rintro ⟨p, ⟨hp, ⟨y, ⟨⟨ht, ht'⟩, -⟩, hy⟩⟩, rfl⟩
      have hy0 : y.1 = p.1.2 0 := congrFun (congrArg Prod.fst hy :) 0
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show p.1.2 0 ∈ Icc c₀ c₁
        exact hy0 ▸ ht
      · rw [inclPoint_projLinear (hR p hp)]
        exact hp
      · show p.1.2 0 ∈ B'
        exact hy0 ▸ ht'
  -- the bordism over the first parameter
  let L : (Fin R → ℝ) × ℝ →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.snd ℝ _ _)
  have hLinj : Injective L := fun a b h ↦
    Prod.ext (congrArg Prod.fst h :) (congrFun (congrArg Prod.snd h :) 0)
  have hL1 : ∀ a, (L a).1 = a.1 := fun _ ↦ rfl
  have hL2 : ∀ a i, (L a).2 i = a.2 := fun _ _ ↦ rfl
  have hμ : ∀ i : Fin 2, (μ (stdSimplex.vertex i) : ℝ) = if i = 1 then 1 else 0 := fun i ↦ by
    fin_cases i <;> simp [μ, simplexCoord, stdSimplex.vertex]
  have hslab : ∀ (q : (ℕ → ℝ) × ℝ) (i : Fin 2), q ∈ pullSlab v G i ↔ q.2 ∈ Icc c₀ c₁ ∧
      ((q.1, fun _ ↦ q.2 + (μ (stdSimplex.vertex i) : ℝ) * G q.2), stdSimplex.vertex 0) ∈
        v.part 0 := fun q i ↦ by
    rw [hμ]
    rfl
  have hzero : ∀ (q : (ℕ → ℝ) × ℝ) (i : Fin 2), q ∈ pullSlab v G i → ∀ j, R ≤ j → q.1 j = 0 :=
    fun q i hq j hj ↦ by
    obtain ⟨ht, hp⟩ := (hslab q i).1 hq
    exact hR ((q.1, fun _ ↦ q.2), stdSimplex.vertex i)
      ((BordismFamilyOfDim.mem_retime (hG.isRetiming _ _)).2 ⟨hbox.2 (hA ht), hp⟩) j hj
  have hmemb : ∀ w, ι w ∈ pullSlab v G a := fun w ↦ hrange.le ⟨w, rfl⟩
  have hι0 : ∀ w j, R ≤ j → (ι w).1 j = 0 := fun w ↦ hzero _ a (hmemb w)
  obtain ⟨R', hR'⟩ := hi
  have himm := hR'.of_eq_zero hι0
  let ι₀ : W.carrier → E := fun w ↦ L (truncate R (ι w))
  have hext : ∀ w, extendByZero (ι₀ w).1 = (ι w).1 := fun w ↦ funext fun j ↦ by
    by_cases hj : j < R
    · simp [ι₀, hL1, truncate, extendByZero, hj]
    · simp [extendByZero, hj, hι0 w j (not_lt.1 hj)]
  have hι₀ : IsCarried (collarModel d) X ι₀ (stdSimplex.vertex a) ι₀ := by
    refine ⟨L.contMDiff.comp himm.contMDiff, fun x y h ↦ ?_, fun w ↦ ?_, ?_, fun _ _ ↦ rfl⟩
    · refine hinj (Prod.ext ((hext x).symm.trans (h ▸ hext y)) ?_)
      exact (congrArg Prod.snd (hLinj h) :)
    · show Injective (mfderiv (collarModel d) 𝓘(ℝ, E) (L ∘ truncate R ∘ ι) w)
      rw [mfderiv_comp w L.mdifferentiableAt (himm.contMDiff.mdifferentiableAt (by simp)),
        mfderiv_eq_fderiv, L.fderiv]
      exact hLinj.comp (himm.injective_mfderiv w)
    · ext e
      rw [hmem]
      constructor
      · rintro ⟨w, rfl⟩
        rw [hext]
        exact (hslab _ a).1 (hmemb w)
      · intro he
        obtain ⟨w, hw⟩ : (extendByZero e.1, e.2 0) ∈ range ι := hrange.ge ((hslab _ a).2 he)
        refine ⟨w, Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)⟩
        · simp [ι₀, hL1, truncate, hw, extendByZero]
        · simp [ι₀, hL2, truncate, hw, Subsingleton.elim i 0]
  obtain ⟨ι', hs', hi', hd', hr', hfix⟩ := hT.exists_carried (X := X) (A := Icc c₀ c₁) (τ := τ)
    (isCompact_midBand (2 * r)).isClosed (midBand_subset_interior (r' := 3 * r) (by linarith))
    (fun e s hes ↦ ⟨fun h ↦ ⟨⟨h.2, hB'U hes⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.1⟩⟩)
    (fun e x y ht he ↦ (hmem e y).2 (by
      have he' := (hmem e x).1 he
      rw [show G (e.2 0) = 0 from hGout _ ht, mul_zero] at he' ⊢
      exact he'))
    hK hTτ hι₀ (stdSimplex.vertex b)
  let L' : E →L[ℝ] (Fin R → ℝ) × ℝ := (ContinuousLinearMap.fst ℝ _ _).prod τ
  have h' : ∀ w, truncate R ((extendByZero (ι' w).1, (ι' w).2 0) : (ℕ → ℝ) × ℝ) = L' (ι' w) :=
    fun w ↦ Prod.ext (funext fun i ↦ by simp [L', truncate, extendByZero]; rfl) rfl
  refine ⟨fun w ↦ (extendByZero (ι' w).1, (ι' w).2 0), ⟨R, fun w j hj ↦ ?_, ?_, fun w ↦ ?_⟩,
    fun x y h ↦ ?_, ?_, fun w hw ↦ ?_⟩
  · simp [extendByZero, not_lt.2 hj]
  · exact (L'.contMDiff.comp hs').congr fun w ↦ h' w
  · rw [show (truncate R ∘ fun w ↦ ((extendByZero (ι' w).1, (ι' w).2 0) : (ℕ → ℝ) × ℝ)) = L' ∘ ι'
        from funext h', mfderiv_comp w L'.mdifferentiableAt (hs'.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, L'.fderiv]
    refine Injective.comp (g := L') (fun x y hxy ↦ Prod.ext (congrArg Prod.fst hxy :) ?_) (hd' w)
    funext i
    rw [Subsingleton.elim i 0]
    exact (congrArg Prod.snd hxy :)
  · refine hi' (Prod.ext (extendByZero_injective (congrArg Prod.fst h :)) (funext fun i ↦ ?_))
    rw [Subsingleton.elim i 0]
    exact (congrArg Prod.snd h :)
  · refine subset_antisymm (range_subset_iff.2 fun w ↦ ?_) fun q hq ↦ ?_
    · exact (hslab _ b).2 ((hmem _ _).1 (hr'.le (mem_range_self w)))
    · have hq₀ : extendByZero (fun i : Fin R ↦ q.1 i) = q.1 := funext fun j ↦ by
        by_cases hj : j < R
        · simp [extendByZero, hj]
        · simp only [extendByZero, hj, dite_false]
          exact (hzero q b hq j (not_lt.1 hj)).symm
      obtain ⟨w, hw⟩ := hr'.ge ((hmem ((fun i : Fin R ↦ q.1 i), fun _ ↦ q.2) _).2
        (by simpa [hq₀] using (hslab q b).1 hq))
      exact ⟨w, by simp [hw, hq₀]⟩
  · have ht2 : (ι₀ w).2 0 = (ι w).2 := rfl
    obtain ⟨ht, hp⟩ := (hslab _ a).1 (hmemb w)
    have h := hfix w fun s ↦ (hmem _ s).2 ⟨ht2 ▸ ht, by
      rw [hext, ht2, hw, mul_zero, add_zero]
      rwa [hw, mul_zero, add_zero] at hp⟩
    show ((extendByZero (ι' w).1, (ι' w).2 0) : (ℕ → ℝ) × ℝ) = ι w
    rw [h, hext, ht2]

/-- A bordism on the slab is carried to an embedding with product ends onto the pulled slab. -/
theorem IsSlabEmbedding.exists_productEnded (hι : IsSlabEmbedding W v e₀ e₁ ι)
    (h₀ : range e₀ = {a | ((a, fun _ ↦ midOf v 0), stdSimplex.vertex 0) ∈ v.part 0})
    (h₁ : range e₁ = {a | ((a, fun _ ↦ midOf v 1), stdSimplex.vertex 0) ∈ v.part 0})
    (hG : IsPull v G J) (hr : 0 < r) (hc : 4 * r < midOf v 1 - midOf v 0)
    (hlen : ∀ i : Fin 2, 4 * r < ((v.intervals 0).hi i (stdSimplex.vertex 0) -
      (v.intervals 0).lo i (stdSimplex.vertex 0)) / 2)
    (hGout : ∀ t, t ∉ midBand v (2 * r) → G t = 0)
    (hGin : ∀ (i : Fin 2) (t : ℝ), t ∈ closedBall (midOf v i) r → G t = midOf v i - t) :
    ∃ f : W.carrier → (ℕ → ℝ) × ℝ,
      IsProductEnded W e₀ e₁ (midOf v 0) (midOf v 1) r f ∧
        range f = {q | q.2 ∈ Icc (midOf v 0) (midOf v 1) ∧
          ((q.1, fun _ ↦ q.2 + G q.2), stdSimplex.vertex 0) ∈ v.part 0} := by
  set c₀ := midOf v 0
  set c₁ := midOf v 1
  have hslab₀ : range ι = pullSlab v G 0 := by
    rw [hι.range_eq]
    simp [pullSlab]
  obtain ⟨f, himm, hinj, hrange', hfix⟩ :=
    hG.exists_slab_carried hr hlen hGout 0 1 hι.exists_immersed hι.injective hslab₀
  have hrange : range f = {q | q.2 ∈ Icc c₀ c₁ ∧
      ((q.1, fun _ ↦ q.2 + G q.2), stdSimplex.vertex 0) ∈ v.part 0} := by
    rw [hrange']
    simp [pullSlab, c₀, c₁]
  have hends : ∀ {x : ℕ → ℝ} {w : W.carrier} {i : Fin 2},
      ι w = (x, midOf v i) → f w = (x, midOf v i) := fun {x w i} hw ↦ by
    rw [hfix w (by rw [hw]; exact (hGin i _ (mem_closedBall_self hr.le)).trans (sub_self _)), hw]
  refine ⟨f, ⟨himm, hinj, hr, by linarith,
    fun x ↦ hends (hι.apply_in x), fun y ↦ hends (hι.apply_out y),
    fun w ↦ (hrange.le (mem_range_self w)).1, fun x t ht ↦ hrange.ge ⟨?_, ?_⟩,
    fun y t ht ↦ hrange.ge ⟨?_, ?_⟩, fun w hw ↦ ?_, fun w hw ↦ ?_⟩, hrange⟩
  · exact ⟨ht.1, by linarith [ht.2]⟩
  · have hGt := hGin 0 t (by
      rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [ht.1, ht.2])
    rw [hGt, add_sub_cancel]
    exact h₀.le ⟨x, rfl⟩
  · exact ⟨by linarith [ht.1], ht.2⟩
  · have hGt := hGin 1 t (by
      rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [ht.1, ht.2])
    rw [hGt, add_sub_cancel]
    exact h₁.le ⟨y, rfl⟩
  · obtain ⟨ht, hp⟩ := hrange.le (mem_range_self w)
    have hGt := hGin 0 (f w).2 (by
      rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [ht.1])
    rw [hGt, add_sub_cancel] at hp
    exact h₀.ge hp
  · obtain ⟨ht, hp⟩ := hrange.le (mem_range_self w)
    have hGt := hGin 1 (f w).2 (by
      rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [ht.2])
    rw [hGt, add_sub_cancel] at hp
    exact h₁.ge hp

/-- The pull of two bands around distinct midpoints, onto small intervals centred at them. -/
theorem exists_isPull (hc : midOf v 0 < midOf v 1) :
    ∃ (r : ℝ) (G : ℝ → ℝ) (J : IntervalGrid (stepIndex ⦋1⦌) (⦋0⦌ : SimplexCategory).len),
      IsPull v G J ∧ 0 < r ∧ 4 * r < midOf v 1 - midOf v 0 ∧
      (∀ i : Fin 2, 4 * r < ((v.intervals 0).hi i (stdSimplex.vertex 0) -
        (v.intervals 0).lo i (stdSimplex.vertex 0)) / 2) ∧
      (∀ t, t ∉ midBand v (2 * r) → G t = 0) ∧
      (∀ (i : Fin 2) (t : ℝ), t ∈ closedBall (midOf v i) r → G t = midOf v i - t) ∧
      ∀ (i : Fin 2) (s : TopologicalSimplex (⦋0⦌ : SimplexCategory).len),
        (J 0).lo i s = midOf v i - r / 2 ∧ (J 0).hi i s = midOf v i + r / 2 := by
  obtain ⟨r, G, hr, hcr, hlen, hGs, hGout, hGin, hGmove⟩ := exists_bandPull hc
  set x := v with hx
  set c₀ := midOf x 0
  set c₁ := midOf x 1
  have hmono : Monotone ![c₀, c₁] := Fin.monotone_iff_le_succ.2 fun i ↦ by
    fin_cases i
    exact hc.le
  let J := centredGrid ⦋1⦌ ![c₀, c₁] hmono (half_pos hr) (⦋0⦌ : SimplexCategory).len
  have hin : ∀ {i : Fin 2} {t : ℝ}, t ∈ closedBall (midOf x i) (2 * r) →
      t ∈ Ioo ((x.intervals 0).lo i (stdSimplex.vertex 0))
        ((x.intervals 0).hi i (stdSimplex.vertex 0)) := fun {i t} ht ↦ by
    rw [mem_closedBall, Real.dist_eq, abs_le] at ht
    have := hlen i
    simp only [midOf] at ht
    constructor <;> linarith
  have hJi : ∀ i : Fin 2, (J 0).lo i (stdSimplex.vertex 0) = midOf x i - r / 2 ∧
      (J 0).hi i (stdSimplex.vertex 0) = midOf x i + r / 2 :=
    Fin.forall_fin_two.2 ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  have hflat : ∀ {i : Fin 2} {t : ℝ}, midOf x i - r / 2 ≤ t → t ≤ midOf x i + r / 2 →
      t ∈ closedBall (midOf x i) r := fun {i t} h h' ↦ by
    rw [mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith
  refine ⟨r, G, J, ?_, hr, hcr, hlen, hGout, hGin,
    Fin.forall_fin_two.2 ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩⟩⟩
  exact
    { smooth := hGs
      within := fun a j s ↦ by
        obtain rfl : a = 0 := Subsingleton.elim _ _
        rw [eq_vertex_zero s]
        revert j
        refine show ∀ j : Fin 2, _ from fun j ↦ ?_
        have := hlen j
        obtain ⟨h, h'⟩ := hJi j
        rw [h, h']
        simp only [midOf] at *
        constructor <;> linarith
      drawn := fun i t ht ↦ by
        rw [(hJi i).1, (hJi i).2] at ht
        exact hGin i t (hflat ht.1.le ht.2.le)
      moved := fun t _ ↦ by
        by_cases ht : t ∈ midBand x (2 * r)
        · obtain ⟨i, hi, hi'⟩ := hGmove t ht
          exact .inl ⟨i, hin hi, hin hi'⟩
        · exact .inr ((eventually_of_mem ((isCompact_midBand _).isClosed.isOpen_compl.mem_nhds ht)
            fun u hu ↦ hGout u hu :)) }

variable (hP : (PBordOfDim (d + 1) 1).IsSymmetricMonoidalNFoldSegalSpace)

/-- The functor of closed manifolds takes the class of a bordism embedded onto the slab between the
midpoints of an element to the class of the element. -/
theorem IsSlabEmbedding.bordismFunctor_map_comp_midIso {M N : UnorientedBord d}
    {W : UnorientedBordism M.manifold N.manifold} {v : ((segalSpaceOne d) _⦋1⦌) _⦋0⦌}
    {e₀ : M.manifold.carrier → ℕ → ℝ} {e₁ : N.manifold.carrier → ℕ → ℝ}
    {ι : W.carrier → (ℕ → ℝ) × ℝ} (hι : IsSlabEmbedding W v e₀ e₁ ι)
    (h₀ : IsMidSlice (((segalSpaceOne d).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) v) M.manifold e₀)
    (h₁ : IsMidSlice (((segalSpaceOne d).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) v) N.manifold e₁) :
    (bordismFunctor hP).map (UnorientedBord.homMk W) ≫ (midIso hP N _ e₁ h₁).hom =
      (midIso hP M _ e₀ h₀).hom ≫
        imageEdge (hP.isSegalSpace_segalSpaces (SegalGamma.mk 1)) (segalSpaceOneId d) v := by
  let x : BordismFamilyOfDim (d + 1) 1 1 (stepIndex ⦋1⦌) (⦋0⦌ : SimplexCategory).len := v
  rcases (midOf_zero_le_one (v := x)).eq_or_lt with hc | hc
  · exact hι.bordismFunctor_map_comp_midIso_of_eq hP h₀ h₁ hc
  obtain ⟨r, G, J, hG, hr, hcr, hlen, hGout, hGin, hJlh⟩ := exists_isPull (v := x) hc
  set c₀ := midOf x 0
  set c₁ := midOf x 1
  have hJ : IsInEnds c₀ c₁ r J := fun s ↦ by
    have h₀ := (hJlh 0 s).2
    have h₁ := (hJlh 1 s).1
    constructor
    · show (J 0).hi 0 s < c₀ + r
      linarith!
    · show c₁ - r < (J 0).lo 1 s
      linarith!
  obtain ⟨f, hf, hrange⟩ := hι.exists_productEnded h₀.range_eq_midOf h₁.range_eq_midOf hG hr hcr
    hlen hGout hGin
  refine hG.bordismFunctor_map_comp_midIso hP h₀ h₁ hf hJ
    (BordismFamilyOfDim.ext ?_ (funext fun β ↦ Set.ext fun p ↦ ?_))
  · exact IntervalGrid.combine_of_one _ _ (fun _ ↦ rfl) |>.trans
      ((congrArg (IntervalGrid.reindex (b := ⦋0⦌) J _) (SimplexCategory.hom_zero_zero _)).trans
        (IntervalGrid.reindex_id (a := ⦋0⦌) J))
  · obtain rfl : β = 0 := Subsingleton.elim _ _
    rw [IsPull.mem_pulledEnd]
    refine and_congr_right fun hb ↦ ?_
    have hlo : c₀ - r / 2 < p.1.2 0 := (hJlh 0 (timeParam p).2).1 ▸ (hb 0).1
    have hhi : p.1.2 0 < c₁ + r / 2 := (hJlh 1 (timeParam p).2).2 ▸ (hb 0).2
    rcases lt_or_ge (p.1.2 0) (c₀ + r) with h | h
    · rw [hf.mem_extendedImage_in (p := (p.1.1, p.1.2 0)) h, hGin 0 (p.1.2 0) (by
        rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith), add_sub_cancel]
      exact ⟨fun hp ↦ h₀.range_eq_midOf.ge hp, fun hp ↦ h₀.range_eq_midOf.le hp⟩
    rcases lt_or_ge (c₁ - r) (p.1.2 0) with h' | h'
    · rw [hf.mem_extendedImage_out (p := (p.1.1, p.1.2 0)) h', hGin 1 (p.1.2 0) (by
        rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith), add_sub_cancel]
      exact ⟨fun hp ↦ h₁.range_eq_midOf.ge hp, fun hp ↦ h₁.range_eq_midOf.le hp⟩
    refine ⟨fun hp ↦ .inl (.inl (hrange.ge ⟨⟨by linarith, by linarith⟩, hp⟩)), ?_⟩
    rintro ((hp | ⟨-, hp⟩) | ⟨-, hp⟩)
    · exact (hrange.le hp).2
    · exact absurd (mem_Iic.1 hp) (by linarith)
    · exact absurd (mem_Ici.1 hp) (by linarith)

end Canon.Bordism
