import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Frames
import Canon.CobordismSingularities.Structured.Proofs.Collar.SubmersedImage
import Canon.Other.Proofs.HigherCategory.Bordism.PBordOfDim
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Canon.Other.Proofs.Lemmas.HigherCategory.BordismFamily

/-!
# Projections of families of bordisms

Finitely many families of bordisms in the same intervals, projected to some of the coordinates,
form a family of dimension `e` when the projection has rank at most `e` on their tangent spaces
and is, at one point over each projected point, of rank `e` and open onto the projection.

## Main definitions

* `CobordismSingularities.Collar.projVector n ι κ`, `projPoint ι κ`: the projections.

## Main results

* `CobordismSingularities.Collar.map_verticalTangent_projPoint_le`: tangent vectors project.
* `CobordismSingularities.Collar.exists_chart_lift_projPoint`: its chart, and its local lifts.
* `CobordismSingularities.Collar.isBordismFamilyOfDim_projPoint`: the projection is a family.
-/

open Set Filter Function Module Canon Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

variable {n l : ℕ} {ι κ : ℕ → ℕ}

/-- The projection of vectors to the coordinates selected by `κ`, placed at those selected by
`ι`. -/
def projVector (n : ℕ) (hι : ι.Injective) (κ : ℕ → ℕ) : Ambient n →L[ℝ] Ambient n where
  toFun v := (moveCoord ι κ v.1, v.2)
  map_add' v w := Prod.ext (push_add hι (v.1 ∘ κ) (w.1 ∘ κ)) rfl
  map_smul' b v := Prod.ext (push_smul hι b (v.1 ∘ κ)) rfl
  cont := ((continuous_moveCoord hι κ).comp continuous_fst).prodMk continuous_snd

/-- The projection of points. -/
def projPoint (hι : ι.Injective) (κ : ℕ → ℕ) (p : Point n l) : Point n l :=
  (projVector n hι κ p.1, p.2)

/-- Projecting points is continuous. -/
theorem continuous_projPoint (hι : ι.Injective) (κ : ℕ → ℕ) :
    Continuous (projPoint (n := n) (l := l) hι κ) :=
  ((projVector n hι κ).continuous.comp continuous_fst).prodMk continuous_snd

/-- Projections of tangent vectors are tangent to sets containing the projection. -/
theorem map_verticalTangent_projPoint_le (hι : ι.Injective) {D G : Set (Point n l)}
    (h : MapsTo (projPoint hι κ) D G) (p : Point n l) :
    (verticalTangent D p).map (projVector n hι κ).toLinearMap ≤
      verticalTangent G (projPoint hι κ p) := by
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 fun v hv ↦ Submodule.subset_span ?_)
  exact mapsTo_tangentConeAt (projVector n hι κ) (fun x hx ↦ h hx) p.1 hv

variable {J : Type*} {k : Fin n → ℕ} {I : IntervalGrid k l} {d : J → ℕ} {e : ℕ}
  {D : J → Set (Point n l)} (hι : ι.Injective) (hκ : κ.Injective)
  (hD : ∀ i, IsBordismFamilyOfDim (d i) I (D i))
  (hle : ∀ i, ∀ p ∈ D i,
    finrank ℝ ((verticalTangent (D i) p).map (projVector n hι κ).toLinearMap) ≤ e)
  (hopen : ∀ g ∈ ⋃ i, projPoint hι κ '' D i, ∃ i, ∃ p ∈ D i, projPoint hι κ p = g ∧
    finrank ℝ ((verticalTangent (D i) p).map (projVector n hι κ).toLinearMap) = e ∧
      ∀ U ∈ 𝓝 p, projPoint hι κ '' (U ∩ D i) ∈ 𝓝[⋃ i, projPoint hι κ '' D i] g)

include hι hκ hD hle hopen

/-- In a chart the projection is a fibrewise submanifold, and near each of its points it lifts
continuously to one of the families. -/
theorem exists_chart_lift_projPoint [Finite J] :
    ∃ M : ℕ, (∀ g ∈ ⋃ i, projPoint hι κ '' D i, ∀ q, M ≤ q → g.1.1 q = 0) ∧
      IsFibrewiseSubmanifold e (inclPoint M ⁻¹' ⋃ i, projPoint hι κ '' D i) ∧
      ∀ g ∈ ⋃ i, projPoint hι κ '' D i,
        ∃ (i : J) (W : Set (Point n l)) (s : Point n l → Point n l), IsOpen W ∧ g ∈ W ∧
          ContinuousOn s W ∧ ∀ y ∈ W, s y ∈ D i ∧
            (y ∈ ⋃ i, projPoint hι κ '' D i → projPoint hι κ (s y) = y) := by
  cases nonempty_fintype J
  choose N₀ hN₀ using fun i ↦ (hD i).exists_chart_le
  set N := Finset.univ.sup N₀
  have hN := fun i ↦ hN₀ i N (Finset.le_sup (Finset.mem_univ i))
  obtain ⟨M, hM⟩ : ∃ M, ∀ q, κ q < N → ι q < M := by
    obtain ⟨M, hM⟩ := (((Set.finite_Iio N).preimage hκ.injOn).image ι).bddAbove
    exact ⟨M + 1, fun q hq ↦ Nat.lt_succ_of_le (hM ⟨q, hq, rfl⟩)⟩
  have hzero : ∀ i, ∀ p ∈ D i, ∀ q, M ≤ q → (projPoint hι κ p).1.1 q = 0 := fun i p hp q hq ↦ by
    show push ι (p.1.1 ∘ κ) q = 0
    by_cases hr : q ∈ range ι
    · obtain ⟨r, rfl⟩ := hr
      rw [push_apply hι]
      exact (hN i).1 p hp _ (not_lt.1 fun h ↦ absurd (hM r h) (not_lt.2 hq))
    · exact push_apply_of_notMem hr _
  refine ⟨M, fun g hg q hq ↦ ?_, ?_⟩
  · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hg
    exact hzero i p hp q hq
  let A : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin M → ℝ) × (Fin n → ℝ) :=
    (projLinear n M).comp ((projVector n hι κ).comp (inclLinear n N))
  have hcomp : ∀ v, inclLinear n M (A v) = projVector n hι κ (inclLinear n N v) := fun v ↦ by
    refine Prod.ext (funext fun q ↦ ?_) (by simp [A, projVector, inclLinear, projLinear])
    by_cases hq : q < M
    · simp [A, inclLinear, projLinear, hq]
    · have h0 : push ι ((inclLinear n N v).1 ∘ κ) q = 0 := by
        by_cases hr : q ∈ range ι
        · obtain ⟨r, rfl⟩ := hr
          rw [push_apply hι]
          have : ¬ κ r < N := fun h ↦ hq (hM r h)
          simp [inclLinear, this]
        · exact push_apply_of_notMem hr _
      rw [show (projVector n hι κ (inclLinear n N v)).1 q = 0 from h0]
      simp [inclLinear, hq]
  have hpoint : ∀ x : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l,
      inclPoint M (A x.1, x.2) = projPoint hι κ (inclPoint N x) := fun x ↦ by
    rw [inclPoint_eq, inclPoint_eq]
    exact Prod.ext (hcomp x.1) rfl
  have hfin : ∀ i, ∀ x ∈ inclPoint N ⁻¹' D i,
      finrank ℝ ((fibreSpan (inclPoint N ⁻¹' D i) x).map A.toLinearMap) =
        finrank ℝ ((verticalTangent (D i) (inclPoint N x)).map
          (projVector n hι κ).toLinearMap) := fun i x hx ↦ by
    rw [verticalTangent_inclPoint (hN i).1, ← Submodule.map_comp]
    rw [show (projVector n hι κ).toLinearMap ∘ₗ (inclLinear n N).toLinearMap =
      (inclLinear n M).toLinearMap ∘ₗ A.toLinearMap from LinearMap.ext fun v ↦ (hcomp v).symm,
      Submodule.map_comp]
    exact (Submodule.equivMapOfInjective _
      (Function.LeftInverse.injective projLinear_inclLinear) _).finrank_eq
  have hlocal : ∀ g ∈ inclPoint M ⁻¹' ⋃ i, projPoint hι κ '' D i, ∃ i, ∃ q ∈ inclPoint N ⁻¹' D i,
      (A q.1, q.2) = g ∧ finrank ℝ ((fibreSpan (inclPoint N ⁻¹' D i) q).map A.toLinearMap) = e ∧
        ∀ U ∈ 𝓝 q, (fun x ↦ (A x.1, x.2)) '' (U ∩ inclPoint N ⁻¹' D i) ∈
          𝓝[inclPoint M ⁻¹' ⋃ i, projPoint hι κ '' D i] g := fun g hg ↦ by
    obtain ⟨i, p, hp, hpg, heq, hU⟩ := hopen _ hg
    obtain ⟨x, rfl⟩ := exists_inclPoint ((hN i).1 p hp)
    have hg' : (A x.1, x.2) = g := inclPoint_injective ((hpoint x).trans hpg)
    refine ⟨i, x, hp, hg', (hfin i x hp).trans heq, fun U hU' ↦ ?_⟩
    -- neighbourhoods in a chart are traces of neighbourhoods
    let r : Point n l → ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l :=
      fun z ↦ (projLinear n N z.1, z.2)
    have hr : ∀ y, r (inclPoint N y) = y := fun y ↦
      Prod.ext (by simp [r, inclPoint, projLinear]) rfl
    have hrc : Continuous r :=
      ((projLinear n N).continuous.comp continuous_fst).prodMk continuous_snd
    have h := hU _ (hrc.continuousAt.preimage_mem_nhds (show U ∈ 𝓝 (r (inclPoint N x)) by rwa [hr]))
    rw [mem_nhdsWithin_iff_eventually, ← hpg] at h
    rw [mem_nhdsWithin_iff_eventually, ← hg']
    filter_upwards [((continuous_inclPoint M).continuousAt (x := (A x.1, x.2))).eventually
      (show _ from (hpoint x).symm ▸ h)] with y hy hyG
    obtain ⟨z, ⟨hzU, hzD⟩, hzy⟩ := hy hyG
    obtain ⟨z, rfl⟩ := exists_inclPoint ((hN i).1 z hzD)
    refine ⟨z, ⟨hr z ▸ hzU, hzD⟩, ?_⟩
    exact inclPoint_injective ((hpoint z).trans hzy)
  have hsub : ∀ i, ∀ x ∈ inclPoint N ⁻¹' D i,
      (A x.1, x.2) ∈ inclPoint M ⁻¹' ⋃ i, projPoint hι κ '' D i := fun i x hx ↦ by
    rw [mem_preimage, hpoint]
    exact mem_iUnion.2 ⟨i, _, hx, rfl⟩
  have hrank : ∀ i, ∀ x ∈ inclPoint N ⁻¹' D i,
      finrank ℝ ((fibreSpan (inclPoint N ⁻¹' D i) x).map A.toLinearMap) ≤ e :=
    fun i x hx ↦ (hfin i x hx).trans_le (hle i _ hx)
  refine ⟨isFibrewiseSubmanifold_image (fun i ↦ (hN i).2) A hsub hrank hlocal, fun g hg ↦ ?_⟩
  obtain ⟨x, rfl⟩ := exists_inclPoint (n := n) (l := l) (N := M) (p := g) fun q hq ↦ by
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hg
    exact hzero i p hp q hq
  obtain ⟨i, q, hq, rfl, heq, hU⟩ := hlocal x hg
  obtain ⟨-, W, s, hW, hqW, hs, hlift⟩ :=
    exists_graph_lift_image (hN i).2 A (hsub i) (hrank i) hq heq hU
  let r : Point n l → ((Fin M → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l :=
    fun z ↦ (projLinear n M z.1, z.2)
  have hr : ∀ y, r (inclPoint M y) = y := fun y ↦
    Prod.ext (by simp [r, inclPoint, projLinear]) rfl
  have hrc : Continuous r :=
    ((projLinear n M).continuous.comp continuous_fst).prodMk continuous_snd
  refine ⟨i, r ⁻¹' W, fun y ↦ inclPoint N (s (r y), y.2), hW.preimage hrc,
    by simpa [hr] using hqW,
    (continuous_inclPoint N).comp_continuousOn
      ((hs.comp hrc.continuousOn fun y hy ↦ hy).prodMk continuous_snd.continuousOn),
    fun y hy ↦ ⟨(hlift _ hy).1, fun hyG ↦ ?_⟩⟩
  obtain ⟨x, rfl⟩ := exists_inclPoint (n := n) (l := l) (N := M) (p := y) fun q hq' ↦ by
    obtain ⟨i', p, hp, rfl⟩ := mem_iUnion.1 hyG
    exact hzero i' p hp q hq'
  rw [mem_preimage, hr] at hy
  show projPoint hι κ (inclPoint N (s (r (inclPoint M x)), x.2)) = inclPoint M x
  rw [hr, ← hpoint]
  exact congrArg (inclPoint M) (Prod.ext ((hlift x hy).2 hyG) rfl)

/-- **Projections are families of bordisms.** -/
theorem isBordismFamilyOfDim_projPoint [Finite J] :
    IsBordismFamilyOfDim e I (⋃ i, projPoint hι κ '' D i) := by
  have htime : ∀ p : Point n l, timeParam (projPoint hι κ p) = timeParam p := fun _ ↦ rfl
  have hproper : ∀ C, IsCompact C → C ⊆ I.box →
      IsCompact ((⋃ i, projPoint hι κ '' D i) ∩ timeParam ⁻¹' C) := fun C hC hCb ↦ by
    have : (⋃ i, projPoint hι κ '' D i) ∩ timeParam ⁻¹' C =
        ⋃ i, projPoint hι κ '' (D i ∩ timeParam ⁻¹' C) := by
      ext g
      simp only [mem_inter_iff, mem_iUnion, mem_preimage, mem_image]
      constructor
      · rintro ⟨⟨i, p, hp, rfl⟩, hg⟩
        exact ⟨i, p, ⟨hp, hg⟩, rfl⟩
      · rintro ⟨i, p, ⟨hp, hg⟩, rfl⟩
        exact ⟨⟨i, p, hp, rfl⟩, hg⟩
    rw [this]
    exact isCompact_iUnion fun i ↦ ((hD i).proper C hC hCb).image (continuous_projPoint hι κ)
  refine IsBordismFamilyOfDim.intro ?_
    (let ⟨M, hM, hfam, _⟩ := exists_chart_lift_projPoint hι hκ hD hle hopen; ⟨M, hM, hfam⟩)
    ?_ hproper ?_ ?_
  · rintro g hg
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hg
    exact (hD i).mem_box p hp
  · intro g hg hb
    obtain ⟨C, hC, hgC, hCb⟩ := exists_compact_subset I.isOpen_box hb
    have hmem : g ∈ closure ((⋃ i, projPoint hι κ '' D i) ∩ timeParam ⁻¹' C) := by
      refine mem_closure_iff.2 fun o ho hgo ↦ ?_
      obtain ⟨x, ⟨hxo, hxC⟩, hxG⟩ := mem_closure_iff.1 hg (o ∩ timeParam ⁻¹' interior C)
        (ho.inter (isOpen_interior.preimage continuous_timeParam)) ⟨hgo, hgC⟩
      exact ⟨x, hxo, hxG, show timeParam x ∈ C from interior_subset hxC⟩
    rw [(hproper C hC hCb).isClosed.closure_eq] at hmem
    exact hmem.1
  · refine Bornology.forall_isBounded_image_eval_iff.1 fun q ↦ ?_
    have hb := fun i ↦ Bornology.forall_isBounded_image_eval_iff.2 (hD i).bounded
    by_cases hq : q ∈ range ι
    · obtain ⟨r, rfl⟩ := hq
      refine ((Bornology.isBounded_iUnion).2 fun i ↦ hb i (κ r)).subset ?_
      rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hg
      exact mem_iUnion.2 ⟨i, p.1.1, ⟨p, hp, rfl⟩,
        (push_apply hι (p.1.1 ∘ κ) r).symm⟩
    · refine (Bornology.isBounded_singleton (x := (0 : ℝ))).subset ?_
      rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hg
      exact push_apply_of_notMem hq _
  · intro g hg a b hab w
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hg
    obtain ⟨v, hv, hvw⟩ := (hD i).submersive p hp a b hab w
    exact ⟨projVector n hι κ v, map_verticalTangent_projPoint_le hι
      (D := D i) (G := ⋃ i, projPoint hι κ '' D i)
      (fun z hz ↦ mem_iUnion.2 ⟨i, z, hz, rfl⟩) p ⟨v, hv, rfl⟩, hvw⟩

end CobordismSingularities.Collar
