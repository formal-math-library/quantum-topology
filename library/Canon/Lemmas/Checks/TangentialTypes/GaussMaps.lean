/-
Vector bundles over paracompact spaces are pulled back from the infinite Grassmannian.
-/
import Canon.CobordismProgram.TangentialStructure
import Canon.Lemmas.Checks.TangentialTypes.Frames
import Canon.Lemmas.FurtherTheory.VectorBundleCharts
import Canon.Topology.VectorBundle.IsomorphismClass
import Mathlib.Topology.PartitionOfUnity

/-!
# Bundles over paracompact spaces come from maps to `BO(d)`

A Gauss map of a vector bundle of rank `d` carries its fibres injectively into `ℝ^∞`. It gives a
map to `BO(d)` whose bundle is the given one. Over a paracompact Hausdorff space every bundle has
a Gauss map.

## Main results

* `Checks.TangentialTypes.IsGaussMap.isomorphic`
* `Checks.TangentialTypes.exists_isomorphic`
-/

open Bundle Set Topology Filter TopCat CobordismProgram

noncomputable section

namespace Checks.TangentialTypes

variable {d : ℕ}

/-- Linear maps of the fibres of a bundle to `ℝ^∞` form a *Gauss map* when they are injective,
continuous in each coordinate and near every point with values in one `ℝ^q`. -/
structure IsGaussMap {X : Type*} [TopologicalSpace X] (ξ : VectorBundleOfRank ℝ X d)
    (g : ∀ x, ξ.E x →ₗ[ℝ] ℕ →₀ ℝ) : Prop where
  injective : ∀ x, Function.Injective (g x)
  continuous_coord : ∀ n, Continuous fun p : TotalSpace (EuclideanSpace ℝ (Fin d)) ξ.E =>
    g p.proj p.snd n
  exists_bound : ∀ x₀, ∃ q, ∀ᶠ x in 𝓝 x₀, ∀ v n, q ≤ n → g x v n = 0

section Map

variable {X : Type*} [TopologicalSpace X] {ξ : VectorBundleOfRank ℝ X d}
  {g : ∀ x, ξ.E x →ₗ[ℝ] ℕ →₀ ℝ}

/-- The images of the fibres have dimension `d`. -/
theorem IsGaussMap.rank_range (h : IsGaussMap ξ g) (x : X) :
    Module.rank ℝ (LinearMap.range (g x)) = d := by
  have e := ((LinearEquiv.ofInjective (g x) (h.injective x)).symm.trans
    ((trivializationAt (EuclideanSpace ℝ (Fin d)) ξ.E x).linearEquivAt ℝ x
      (mem_baseSet_trivializationAt _ _ x))).rank_eq
  rw [e, rank_eq_card_basis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis, Fintype.card_fin]

/-- The map to `BO(d)` of a Gauss map: a point goes to the image of its fibre. -/
def IsGaussMap.toMap (h : IsGaussMap ξ g) : C(X, infiniteGrassmannian d) where
  toFun x := ⟨LinearMap.range (g x), h.rank_range x⟩
  continuous_toFun := by
    refine continuous_of_frames fun x₀ => ?_
    obtain ⟨q, hq⟩ := h.exists_bound x₀
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hq
    let e := trivializationAt (EuclideanSpace ℝ (Fin d)) ξ.E x₀
    let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    refine ⟨q, U ∩ e.baseSet, fun x i => g x (e.symm x (b i)), hUo.inter e.open_baseSet,
      ⟨hxU, mem_baseSet_trivializationAt _ _ x₀⟩, fun i n => ?_,
      fun x hx i n hn => hU x hx.1 _ n hn, fun x hx => ?_, fun x hx => ?_⟩
    · have hs : ContinuousOn (fun x => TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) x
          (e.symm x (b i))) (U ∩ e.baseSet) :=
        (e.continuousOn_symm.comp (f := fun y => (y, b i)) (by fun_prop)
          fun y hy => ⟨hy.2, trivial⟩).congr fun y _ => rfl
      exact (h.continuous_coord n).comp_continuousOn hs
    · have hl := b.linearIndependent.map' ((g x) ∘ₗ (e.linearEquivAt ℝ x hx.2).symm.toLinearMap)
        (LinearMap.ker_eq_bot.2 ((h.injective x).comp (e.linearEquivAt ℝ x hx.2).symm.injective))
      exact hl
    · change LinearMap.range (g x) = _
      have hr := congrArg (Submodule.map ((g x) ∘ₗ (e.linearEquivAt ℝ x hx.2).symm.toLinearMap))
        b.span_eq
      rw [Submodule.map_span, ← range_comp, Submodule.map_top, LinearMap.range_comp,
        LinearEquiv.range, Submodule.map_top] at hr
      exact hr.symm

end Map

section Existence

variable {X : Type} [TopologicalSpace X] {ξ : VectorBundleOfRank ℝ X d}

/-- The bundle of a map to `BO(d)`. -/
abbrev ofMap (θ : C(X, infiniteGrassmannian d)) : VectorBundleOfRank ℝ X d where
  E := TangentialFibre θ

/-- A bundle with a Gauss map is the bundle of the map to `BO(d)`. -/
theorem IsGaussMap.isomorphic {g : ∀ x, ξ.E x →ₗ[ℝ] ℕ →₀ ℝ} (h : IsGaussMap ξ g) :
    ξ.Isomorphic (ofMap h.toMap) := by
  let e : ∀ x, ξ.E x ≃ₗ[ℝ] TangentialFibre h.toMap x := fun x =>
    LinearEquiv.ofInjective (g x) (h.injective x)
  have he : Continuous fun p : TotalSpace (EuclideanSpace ℝ (Fin d)) ξ.E =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) p.proj (e p.proj p.snd) :=
    continuous_induced_rng.2 ((FiberBundle.continuous_proj _ _).prodMk
      (continuous_pi h.continuous_coord))
  exact ⟨e, he, FurtherTheory.VectorBundleCharts.continuous_symm_of_continuous e he⟩

end Existence

section Parts

variable {X : Type*} [TopologicalSpace X] {ξ : VectorBundleOfRank ℝ X d}

/-- The placing of `ℝ^d` in `ℝ^∞` on the coordinates paired with `n`. -/
def place (d n : ℕ) : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℕ →₀ ℝ where
  toFun v := ∑ i : Fin d, Finsupp.single (Nat.pair n i) (v i)
  map_add' v w := by simp [Finsupp.single_add, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum]

/-- The coordinates of a placed vector. -/
theorem place_pair (n m : ℕ) (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    place d n v (Nat.pair m i) = if n = m then v i else 0 := by
  change (∑ j : Fin d, Finsupp.single (Nat.pair n j) (v j)) (Nat.pair m i) = _
  rw [Finsupp.finsetSum_apply]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
    · simp
    · refine Finsupp.single_eq_of_ne fun h => hj (Fin.ext ?_)
      exact ((Nat.pair_eq_pair.1 h).2).symm
  · exact Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne fun e =>
      h (Nat.pair_eq_pair.1 e).1.symm

/-- Far coordinates of a placed vector vanish. -/
theorem place_eq_zero {n k m : ℕ} (hn : n ≤ k) (hm : (max k d + 1) ^ 2 ≤ m)
    (v : EuclideanSpace ℝ (Fin d)) : place d n v m = 0 := by
  change (∑ j : Fin d, Finsupp.single (Nat.pair n j) (v j)) m = _
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne fun e => ?_
  have h1 := Nat.pair_lt_max_add_one_sq n j
  have h2 : (max n j + 1) ^ 2 ≤ (max k d + 1) ^ 2 :=
    Nat.pow_le_pow_left (Nat.succ_le_succ (max_le_max hn j.2.le)) 2
  omega

/-- The coordinates of a placed vector are continuous. -/
theorem continuous_place (n m : ℕ) : Continuous fun v => place d n v m := by
  change Continuous fun v : EuclideanSpace ℝ (Fin d) =>
    (∑ j : Fin d, Finsupp.single (Nat.pair n j) (v j)) m
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
  refine continuous_finsetSum _ fun j _ => ?_
  split_ifs <;> fun_prop

variable (ρ : PartitionOfUnity X X univ)

variable (ξ) in
open Classical in
/-- The coordinates of a fibre in a chart chosen for a finite set of functions of a partition of
unity, multiplied with these functions. -/
def part (S : Finset X) (x : X) : ξ.E x →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  if h : S.Nonempty then (∏ i ∈ S, ρ i x) •
    (trivializationAt (EuclideanSpace ℝ (Fin d)) ξ.E h.choose).linearMapAt ℝ x else 0

/-- A part vanishes where one of its functions does. -/
theorem part_eq_zero {S : Finset X} {x : X} (h : ¬ S ⊆ ρ.finsupport x) : part ξ ρ S x = 0 := by
  obtain ⟨i, hi, h0⟩ := Finset.not_subset.1 h
  have h1 : ρ i x = 0 := by
    by_contra hne
    exact h0 ((ρ.mem_finsupport x).2 hne)
  rw [part, dif_pos ⟨i, hi⟩, Finset.prod_eq_zero hi h1, zero_smul]

variable {ρ}

/-- The parts are continuous. -/
theorem continuous_part (hρ : ρ.IsSubordinate fun y =>
    (trivializationAt (EuclideanSpace ℝ (Fin d)) ξ.E y).baseSet) (S : Finset X) :
    Continuous fun p : TotalSpace (EuclideanSpace ℝ (Fin d)) ξ.E => part ξ ρ S p.proj p.snd := by
  by_cases h : S.Nonempty
  · have hproj := FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin d)) ξ.E
    set e := trivializationAt (EuclideanSpace ℝ (Fin d)) ξ.E h.choose with he
    refine continuous_iff_continuousAt.2 fun p₀ => ?_
    by_cases hp : p₀.proj ∈ tsupport (ρ h.choose)
    · have hb : p₀.proj ∈ e.baseSet := hρ _ hp
      have hc : ContinuousAt (fun p : TotalSpace (EuclideanSpace ℝ (Fin d)) ξ.E =>
          (∏ i ∈ S, ρ i p.proj) • (e p).2) p₀ :=
        (continuous_finsetProd _ fun i _ => (ρ i).continuous.comp hproj).continuousAt.smul
          (continuousAt_snd.comp (e.continuousAt (e.mem_source.2 hb)))
      refine hc.congr ?_
      filter_upwards [hproj.continuousAt (e.open_baseSet.mem_nhds hb)] with p hp'
      rw [part, dif_pos h, LinearMap.smul_apply, Trivialization.coe_linearMapAt_of_mem _ hp']
    · refine (continuousAt_const (y := 0)).congr ?_
      filter_upwards [hproj.continuousAt ((isClosed_tsupport _).isOpen_compl.mem_nhds hp)]
        with p hp'
      rw [part_eq_zero ρ fun hS => hp' (subset_tsupport _
        ((ρ.mem_finsupport _).1 (hS h.choose_spec))), LinearMap.zero_apply]
  · simp only [part, dif_neg h, LinearMap.zero_apply]
    exact continuous_const

variable (ξ ρ) in
/-- The Gauss map made of the parts. -/
def sumParts (x : X) : ξ.E x →ₗ[ℝ] ℕ →₀ ℝ :=
  ∑ S ∈ (ρ.finsupport x).powerset, place d S.card ∘ₗ part ξ ρ S x

/-- Any larger finite set of functions gives the same sum. -/
theorem sumParts_eq {x : X} {T : Finset X} (hT : ρ.finsupport x ⊆ T) :
    sumParts ξ ρ x = ∑ S ∈ T.powerset, place d S.card ∘ₗ part ξ ρ S x :=
  Finset.sum_subset (Finset.powerset_mono.2 hT) fun S _ hS => by
    rw [part_eq_zero ρ fun h => hS (Finset.mem_powerset.2 h), LinearMap.comp_zero]

/-- The coordinates of the sum. -/
theorem sumParts_apply {x : X} {T : Finset X} (hT : ρ.finsupport x ⊆ T) (v : ξ.E x) (n : ℕ) :
    sumParts ξ ρ x v n = ∑ S ∈ T.powerset, place d S.card (part ξ ρ S x v) n := by
  rw [sumParts_eq hT, LinearMap.sum_apply, Finsupp.finsetSum_apply]
  rfl

/-- The sum of the parts is a Gauss map. -/
theorem isGaussMap_sumParts (hρ : ρ.IsSubordinate fun y =>
    (trivializationAt (EuclideanSpace ℝ (Fin d)) ξ.E y).baseSet) :
    IsGaussMap ξ (sumParts ξ ρ) where
  injective x := by
    set T := ρ.finsupport x with hT
    obtain ⟨i₀, hi₀⟩ := ρ.exists_pos (mem_univ x)
    have hne : T.Nonempty := ⟨i₀, (ρ.mem_finsupport x).2 hi₀.ne'⟩
    have hmem : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin d)) ξ.E hne.choose).baseSet :=
      hρ _ (subset_tsupport _ ((ρ.mem_finsupport _).1 hne.choose_spec))
    have hpart : Function.Injective (part ξ ρ T x) := by
      have h0 : ∏ i ∈ T, ρ i x ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun i hi => (ρ.mem_finsupport x).1 hi
      rw [part, dif_pos hne, Trivialization.linearMapAt_def_of_mem _ hmem]
      exact (smul_right_injective _ h0).comp (LinearEquiv.injective _)
    refine fun v w hvw => hpart (PiLp.ext fun i => ?_)
    have key : ∀ u, sumParts ξ ρ x u (Nat.pair T.card i) = part ξ ρ T x u i := fun u => by
      rw [sumParts_apply subset_rfl, Finset.sum_eq_single T, place_pair, if_pos rfl]
      · intro S hS hST
        rw [place_pair, if_neg fun h => hST
          (Finset.eq_of_subset_of_card_le (Finset.mem_powerset.1 hS) h.ge)]
      · exact fun h => absurd (Finset.mem_powerset_self T) h
    rw [← key, ← key, hvw]
  continuous_coord n := continuous_iff_continuousAt.2 fun p₀ => by
    have hproj := FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin d)) ξ.E
    have hc : Continuous fun p : TotalSpace (EuclideanSpace ℝ (Fin d)) ξ.E =>
        ∑ S ∈ (ρ.fintsupport p₀.proj).powerset, place d S.card (part ξ ρ S p.proj p.snd) n :=
      continuous_finsetSum _ fun S _ => (continuous_place _ n).comp (continuous_part hρ S)
    refine hc.continuousAt.congr ?_
    filter_upwards [hproj.continuousAt (ρ.eventually_finsupport_subset p₀.proj)] with p hp
    exact (sumParts_apply hp _ _).symm
  exists_bound x₀ := by
    refine ⟨(max (ρ.fintsupport x₀).card d + 1) ^ 2, ?_⟩
    filter_upwards [ρ.eventually_finsupport_subset x₀] with x hx v n hn
    rw [sumParts_apply hx]
    exact Finset.sum_eq_zero fun S hS =>
      place_eq_zero (Finset.card_le_card (Finset.mem_powerset.1 hS)) hn _

variable (ξ) in
/-- Every vector bundle of rank `d` over a paracompact Hausdorff space has a Gauss map. -/
theorem exists_isGaussMap [T2Space X] [ParacompactSpace X] : ∃ g, IsGaussMap ξ g :=
  let ⟨_, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun y => (trivializationAt (EuclideanSpace ℝ (Fin d)) ξ.E y).baseSet)
    (fun y => (trivializationAt _ ξ.E y).open_baseSet)
    fun x _ => mem_iUnion.2 ⟨x, mem_baseSet_trivializationAt _ _ x⟩
  ⟨_, isGaussMap_sumParts hρ⟩

end Parts

/-- **Bundles come from maps to `BO(d)`.** Every vector bundle of rank `d` over a paracompact
Hausdorff space is the bundle of a map to `BO(d)`. -/
theorem exists_isomorphic {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (ξ : VectorBundleOfRank ℝ X d) : ∃ θ : C(X, infiniteGrassmannian d), ξ.Isomorphic (ofMap θ) :=
  let ⟨_, hg⟩ := exists_isGaussMap ξ
  ⟨_, hg.isomorphic⟩

end Checks.TangentialTypes
