import Canon.CobordismProgram.CobordismCategory.Proofs.ArrowStrings
import Canon.CobordismProgram.CobordismCategory.Proofs.DimensionZero.Families
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.DiscreteEmbeddings
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Points

/-!
# Moving points as families of strings of cobordisms

Finitely many labelled points that move continuously between the cuts are a continuous family of
strings of cobordisms of dimension zero.
-/

open CategoryTheory
open CobordismProgram.Topological Set Function TopologicalSpace Manifold
open ComparisonTheorems.CobordismCategory ComparisonTheorems.StringFamilies
open TopCat (infiniteGrassmannian finiteCoordinates)
open scoped Topology ContDiff

noncomputable section

namespace ComparisonTheorems.DimensionZero

variable {N : ℕ} {Y W P : Type} [TopologicalSpace Y] [TopologicalSpace P]
  {η : C(Y, infiniteGrassmannian 0)} {φ : P → Arrow (Obj η)}

/-- Families of identities are continuous when their time is. -/
theorem continuous_identities (h : ∀ s, (φ s).left.time = (φ s).right.time)
    (ht : Continuous fun s ↦ (φ s).left.time) : Continuous[_, arrowTopology η] φ := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Empty := ChartedSpace.ofDiscreteTopology
  have : IsManifold (𝓡 0) ∞ Empty := IsManifold.of_discreteTopology _
  let q (s : P) : ObjectParam η 0 Empty := ⟨(φ s).left, embOfInjective Empty.elim (fun w ↦ w.elim),
    ⟨Empty.elim, continuous_of_discreteTopology⟩,
    (range_eq_empty _).trans (graph_eq_empty _).symm⟩
  have hq : Continuous q :=
    continuous_induced_rng.2 (ht.prodMk (continuous_const.prodMk continuous_const))
  let _ := arrowTopology η
  exact (funext fun s ↦ eq_mk_id (φ s) (h s) : φ = _) ▸ continuous_mk_id.comp hq

/-- Finitely many labelled points that move continuously between two walls are a continuous family
of cobordisms. -/
theorem continuous_cobordisms [Finite W] {e : W → C(P, EuclideanSpace ℝ (Fin (N + 1)))}
    {y : W → C(P, Y)} (hinj : ∀ s, Injective fun w ↦ e w s)
    (hφ : ∀ s, Hom.graph (φ s).hom = range fun w ↦ (finiteCoordinates (N + 1) (e w s), y w s))
    (hl : Continuous fun s ↦ (φ s).left.time) (hr : Continuous fun s ↦ (φ s).right.time)
    (hlr : ∀ s, (φ s).left.time < (φ s).right.time) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ s w, e w s 0 ∈ Ioo ((φ s).left.time + ε) ((φ s).right.time - ε)) :
    Continuous[_, arrowTopology η] φ := by
  let _ : TopologicalSpace W := ⊥
  have : DiscreteTopology W := ⟨rfl⟩
  have : CompactSpace W := Finite.compactSpace
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) W := ChartedSpace.ofDiscreteTopology
  have : IsManifold (𝓡 0) ∞ W := IsManifold.of_discreteTopology _
  let j (s : P) : Emb (EuclideanSpace ℝ (Fin (N + 1))) (𝓡 0) W :=
    embOfInjective (fun w ↦ e w s) (hinj s)
  have hj : Continuous j := continuous_emb_iff.2 fun w ↦ (e w).continuous
  let l (s : P) : C(W, Y) := ⟨fun w ↦ y w s, continuous_of_discreteTopology⟩
  have hl' : Continuous l := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_prod_of_discrete_right.2 fun w ↦ (y w).continuous)
  let _ : ChartedSpace (BoundaryModel 0) W :=
    inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 0)) W)
  have : IsManifold (boundaryModel 0) ∞ W := inferInstanceAs (IsManifold (𝓡 0) ∞ W)
  choose f hf using fun s ↦ exists_eq_mk_cobordism (φ s) (hlr s).ne
  have hG : ∀ s, (range fun w ↦ (finiteCoordinates (N + 1) (e w s), y w s)) = (f s).graph :=
    fun s ↦ (hφ s).symm.trans (congrArg (fun a : Arrow (Obj η) ↦ Hom.graph a.hom) (hf s))
  have hno : ∀ s t v, t < (φ s).left.time + ε ∨ (φ s).right.time - ε < t →
      atTime t v ∉ Prod.fst '' (f s).graph := by
    rintro s t v ht hv
    rw [← hG] at hv
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hv
    have h₀ : e w s 0 = t := (finiteCoordinates_succ_zero _).symm.trans
      ((DFunLike.congr_fun hw 0).trans (atTime_zero t v))
    exact ht.elim (h₀ ▸ (h s w).1).not_gt (h₀ ▸ (h s w).2).not_gt
  let q (s : P) : CobordismParam η N ε W := ⟨(φ s).left, (φ s).right, f s, j s, l s, hG s, fun v ↦
    ⟨fun t ht ↦ iff_of_false (hno s t v (.inl ht.2)) (hno s _ v (.inl (lt_add_of_pos_right _ hε))),
      fun t ht ↦ iff_of_false (hno s t v (.inr ht.1)) (hno s _ v (.inr (sub_lt_self _ hε)))⟩⟩
  have hq : Continuous q := continuous_induced_rng.2 ((hl.prodMk hr).prodMk (hj.prodMk hl'))
  let _ := arrowTopology η
  exact (funext hf : φ = _) ▸ (continuous_mk_cobordism hε).comp hq

variable {p : ℕ} {x : P → StringGraph Y p}

/-- The points between two cuts are a morphism. -/
theorem IsPointFamily.exists_arrow (hx : IsPointFamily N x) (η : C(Y, infiniteGrassmannian 0))
    {i j : Fin (p + 1)} (hij : i ≤ j) (s : P) : ∃ A : Arrow (Obj η), A.left.time = (x s).1 i ∧
      A.right.time = (x s).1 j ∧
        Hom.graph A.hom = GMTW.restrict (x s).2 ((x s).1 i) ((x s).1 j) := by
  rcases (hx.monotone s hij).eq_or_lt with h | h
  · refine ⟨Arrow.mk (𝟙 (emptyObj η ((x s).1 i))), rfl, h, ?_⟩
    refine (eq_empty_of_forall_notMem fun z hz ↦ ?_).symm
    exact hx.time_ne s z hz.1 i (le_antisymm (hz.2.2.trans h.ge) hz.2.1)
  · obtain ⟨W, hW, U, e, y, hU, hey⟩ := hx.exists_points s
    obtain ⟨hinj, hG⟩ := hey ⟨s, hU⟩
    have hfst : InjOn Prod.fst (x s).2 := by
      rw [hG]
      rintro _ ⟨w, rfl⟩ _ ⟨w', rfl⟩ hw
      rw [hinj (TopCat.finiteCoordinates_injective _ hw)]
    obtain ⟨f, hf⟩ := exists_cobordism_iff (x := emptyObj η ((x s).1 i))
      (y := emptyObj η ((x s).1 j)) (G := GMTW.restrict (x s).2 ((x s).1 i) ((x s).1 j)).2
        ⟨h, (hG ▸ finite_range _).subset inter_subset_left, hfst.mono inter_subset_left,
          fun z hz ↦ ⟨lt_of_le_of_ne hz.2.1 (hx.time_ne s z hz.1 i).symm,
            lt_of_le_of_ne hz.2.2 (hx.time_ne s z hz.1 j)⟩⟩
    exact ⟨Arrow.mk (Hom.cobordism f : emptyObj η _ ⟶ emptyObj η _), rfl, rfl, hf⟩

/-- **Families of finite sets of points are continuous families of strings.** -/
theorem IsPointFamily.exists_stringData (hx : IsPointFamily N x)
    (η : C(Y, infiniteGrassmannian 0)) :
    ∃ σ : C(P, TopologicalCategory.Strings (arrowTopology η) p), ∀ s, stringData (σ s) = x s := by
  refine exists_continuous_strings (fun s ↦ inter_eq_left.2 fun z hz ↦
    Ioo_subset_Icc_self (hx.time_mem s z hz)) fun i j hij ↦ ?_
  choose A hl hr hA using hx.exists_arrow η hij
  let _ := arrowTopology η
  refine ⟨A, fun s ↦ ⟨hl s, hr s, hA s⟩, continuous_iff_continuousAt.2 fun s₀ ↦ ?_⟩
  have ht : ∀ i, Continuous fun s ↦ (x s).1 i := fun i ↦
    (continuous_apply i).comp hx.continuous_time
  by_cases h₀ : (x s₀).1 i = (x s₀).1 j
  · refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_)
      ((hx.isOpen_eq i j).mem_nhds h₀)
    exact continuous_identities (fun s ↦ (hl s).trans (s.2.trans (hr s).symm))
      (((ht i).comp continuous_subtype_val).congr fun s ↦ (hl s).symm)
  obtain ⟨W, hW, U, e, y, hU, hey⟩ := hx.exists_points s₀
  let u₀ : U := ⟨s₀, hU⟩
  have he : ∀ w, Continuous fun s ↦ e w s 0 := fun w ↦
    (PiLp.continuous_apply 2 _ 0).comp (e w).continuous
  have htU : ∀ i, Continuous fun s : U ↦ (x s).1 i := fun i ↦ (ht i).comp continuous_subtype_val
  have hne : ∀ w i, e w u₀ 0 ≠ (x s₀).1 i := fun w i ↦ finiteCoordinates_succ_zero (e w u₀) ▸
    hx.time_ne s₀ _ ((hey u₀).2.ge ⟨w, rfl⟩) i
  -- near `s₀` the same points lie between the walls
  let I (w : W) : Prop := e w u₀ 0 ∈ Icc ((x s₀).1 i) ((x s₀).1 j)
  have hW' : ∀ w, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ s : U in 𝓝 u₀,
      (I w → e w s 0 ∈ Ioo ((x s).1 i + ε) ((x s).1 j - ε)) ∧
        (e w s 0 ∈ Icc ((x s).1 i) ((x s).1 j) → I w) := fun w ↦ by
    by_cases hw : I w
    · have h₁ := sub_pos.2 (lt_of_le_of_ne hw.1 (hne w i).symm)
      have h₂ := sub_pos.2 (lt_of_le_of_ne hw.2 (hne w j))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min h₁ h₂))] with ε hε
      have hε := lt_min_iff.1 (mem_Iio.1 hε)
      filter_upwards [((he w).sub (htU i)).continuousAt.eventually_const_lt hε.1,
        ((htU j).sub (he w)).continuousAt.eventually_const_lt hε.2] with s h₁ h₂
      exact ⟨fun _ ↦ ⟨lt_sub_iff_add_lt'.1 h₁, lt_sub_comm.1 h₂⟩, fun _ ↦ hw⟩
    · refine .of_forall fun ε ↦ ?_
      rcases lt_or_gt_of_ne (hne w i) with h | h
      · filter_upwards [(he w).continuousAt.eventually_lt (htU i).continuousAt h] with s hs
        exact ⟨fun h ↦ absurd h hw, fun h ↦ absurd h.1 hs.not_ge⟩
      · have h' : (x s₀).1 j < e w u₀ 0 := lt_of_not_ge fun h' ↦ hw ⟨h.le, h'⟩
        filter_upwards [(htU j).continuousAt.eventually_lt (he w).continuousAt h'] with s hs
        exact ⟨fun h ↦ absurd h hw, fun h ↦ absurd h.2 hs.not_ge⟩
  obtain ⟨ε, hε, hε₀⟩ := ((Filter.eventually_all.2 hW').and self_mem_nhdsWithin).exists
  have hlt := ((htU i).continuousAt (x := u₀)).eventually_lt (htU j).continuousAt
    (lt_of_le_of_ne (hx.monotone s₀ hij) h₀)
  refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_)
    (U.isOpen.isOpenMap_subtype_val.image_mem_nhds ((Filter.eventually_all.2 hε).and hlt))
  set K := {s : U | _}
  have hKU : ∀ s : ↥(Subtype.val '' K), s.1 ∈ U := fun ⟨_, u, _, h⟩ ↦ h ▸ u.2
  let ι : C(↥(Subtype.val '' K), U) := ⟨fun s ↦ ⟨s, hKU s⟩, continuous_subtype_val.subtype_mk hKU⟩
  have hK : ∀ s, ι s ∈ K := fun s ↦ by
    obtain ⟨u, hu, h⟩ := s.2
    exact (Subtype.ext h.symm : ι s = u) ▸ hu
  refine continuous_cobordisms (W := {w // I w}) (e := fun w ↦ (e w).comp ι)
    (y := fun w ↦ (y w).comp ι) (fun s w w' h ↦ Subtype.ext ((hey (ι s)).1 h)) (fun s ↦ ?_)
    (((htU i).comp ι.continuous).congr fun s ↦ (hl s).symm)
    (((htU j).comp ι.continuous).congr fun s ↦ (hr s).symm) (fun s ↦ ?_) hε₀ fun s w ↦ ?_
  · have hG := (hey (ι s)).2
    refine (hA s).trans (subset_antisymm ?_ ?_)
    · rintro z ⟨hz, hzt⟩
      obtain ⟨w, rfl⟩ := hG.le hz
      exact ⟨⟨w, ((hK s).1 w).2 (finiteCoordinates_succ_zero (e w (ι s)) ▸ hzt)⟩, rfl⟩
    · rintro _ ⟨w, rfl⟩
      have h : e w.1 (ι s) 0 ∈ Ioo ((x s).1 i + ε) ((x s).1 j - ε) := ((hK s).1 w).1 w.2
      refine ⟨hG.ge ⟨w.1, rfl⟩, ?_⟩
      show finiteCoordinates (N + 1) (e w (ι s)) 0 ∈ Icc _ _
      rw [finiteCoordinates_succ_zero]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · exact (hl s).trans_lt ((hK s).2.trans_eq (hr s).symm)
  · have h : e w.1 (ι s) 0 ∈ Ioo ((x s).1 i + ε) ((x s).1 j - ε) := ((hK s).1 w).1 w.2
    rwa [← hl, ← hr] at h

end ComparisonTheorems.DimensionZero
