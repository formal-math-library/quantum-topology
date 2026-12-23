import Canon.CobordismLow.DimensionTwo.Proofs.Sites.PatchExtension
import Canon.CobordismLow.Structured.Proofs.Stage.Piece
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TotalTangent

/-!
# Patches of bordisms of every dimension

A patch of a part of a family of bordisms of dimension `n` is a map from an open set of `ℝ^n` times
the simplex of parameters, smooth along fibres, which parametrises the part by immersions of the
members.  The coordinates of a patch are local homeomorphisms onto the part and proper over the
box, the tangent spaces are the images of its derivative, so that a point is critical for the last
time exactly when the derivative of that time vanishes, and open sets of coordinates parametrise
open parts again.

## Main definitions

* `CobordismGeneral.Sites.IsPatchOf`: parametrised parts.

## Main results

* `IsPatchOf.restrict`, `IsPatchOf.piece`, `IsPatchOf.comp`: smaller parts, pieces, coordinates.
* `IsPatchOf.verticalTangent_eq`, `IsPatchOf.surjects_last_iff`, `IsPatchOf.not_surjects_last_iff`.
* `IsPatchOf.eventually_exists`, `IsPatchOf.isCompact_inter`.
* `exists_isPatchOf_of_immersion`, `IsPatchOf.exists_isPatchOf_subset`.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismLow.Sites (eventually_exists_of_immersion)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Sites

variable {n N : ℕ}

/-- Jointly injective immersions from an open set of `ℝ^n` times the parameters, smooth along
fibres, onto the points of `M` in `W`. -/
structure IsPatchOf {l : ℕ} (M W : Set (Point n l))
    (dom : Set ((Fin n → ℝ) × Canon.TopologicalSimplex l))
    (φ : (Fin n → ℝ) × Canon.TopologicalSimplex l → (Fin N → ℝ) × (Fin n → ℝ)) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen dom
  /-- The map is smooth along fibres. -/
  smooth : IsSmoothAlongFibres φ dom
  /-- It is injective on each member. -/
  injOn : InjOn (fun q ↦ (φ q, q.2)) dom
  /-- It is an immersion. -/
  injective_fibreDeriv : ∀ q ∈ dom, Function.Injective (fibreDeriv φ q)
  /-- Its points are the points of the part. -/
  image_eq : (fun q ↦ inclPoint N (φ q, q.2)) '' dom = W ∩ M

/-- Cutting the part by an open set cuts the coordinates of a patch. -/
theorem IsPatchOf.restrict {l : ℕ} {M W W' : Set (Point n l)}
    {dom : Set ((Fin n → ℝ) × Canon.TopologicalSimplex l)}
    {φ : (Fin n → ℝ) × Canon.TopologicalSimplex l → (Fin N → ℝ) × (Fin n → ℝ)}
    (h : IsPatchOf M W dom φ) (hW : IsOpen W') (hle : W' ∩ M ⊆ W) :
    IsPatchOf M W' (dom ∩ (fun q ↦ inclPoint N (φ q, q.2)) ⁻¹' W') φ := by
  refine ⟨?_, h.smooth.mono inter_subset_left, h.injOn.mono inter_subset_left,
    fun q hq ↦ h.injective_fibreDeriv q hq.1, ?_⟩
  · refine ContinuousOn.isOpen_inter_preimage ?_ h.isOpen hW
    exact (continuous_inclPoint N).comp_continuousOn (h.smooth.continuousOn.prodMk continuousOn_snd)
  · rw [image_inter_preimage, h.image_eq]
    ext p
    exact ⟨fun hp ↦ ⟨hp.2, hp.1.2⟩, fun hp ↦ ⟨⟨hle hp, hp.2⟩, hp.1⟩⟩

section Piece

variable {m m' i : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory} {D : FieldType n}
  {σ : StructuredFamily (fieldStructure D) m k a}
  {τ : StructuredFamily (fieldStructure D) m' k' b}
  {u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
  {W : Set (Point n a.len)}

/-- Read along the map of parameters, a patch parametrises its points in a piece. -/
theorem IsPatchOf.piece {dom : Set ((Fin n → ℝ) × Canon.TopologicalSimplex a.len)}
    {φ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin n → ℝ)}
    (h : IsPatchOf σ.family.total W dom φ) (hτ : Stage.IsPiece i σ τ u) :
    IsPatchOf τ.family.total ((fun q : Point n b.len ↦ ((q.1, u q.2) : Point n a.len)) ⁻¹' W)
      {q | (q.1, u q.2) ∈ dom ∧ inclPoint N (φ (q.1, u q.2), q.2) ∈ τ.family.total}
      (fun q ↦ φ (q.1, u q.2)) := by
  have hu : Continuous fun q : (Fin n → ℝ) × Canon.TopologicalSimplex b.len ↦ (q.1, u q.2) :=
    continuous_fst.prodMk (u.continuous.comp continuous_snd)
  have key : ∀ q : (Fin n → ℝ) × Canon.TopologicalSimplex b.len, (q.1, u q.2) ∈ dom →
      ((inclPoint N (φ (q.1, u q.2), q.2)).1, u (inclPoint N (φ (q.1, u q.2), q.2)).2) ∈
        W ∩ σ.family.total := fun q hq ↦ by
    rw [← h.image_eq]
    exact ⟨_, hq, by simp [inclPoint_eq]⟩
  have hU : IsOpen ((fun q : (Fin n → ℝ) × Canon.TopologicalSimplex b.len ↦ (q.1, u q.2)) ⁻¹'
      dom) := h.isOpen.preimage hu
  refine ⟨isOpen_iff_mem_nhds.2 fun q hq ↦ ?_, (h.smooth.pullback u.continuous).mono fun q hq ↦
    hq.1, fun q₁ hq₁ q₂ hq₂ he ↦ ?_, fun q hq ↦ h.injective_fibreDeriv _ hq.1, ?_⟩
  · obtain ⟨hqd, hqτ⟩ := hq
    have hq' : ContinuousAt φ (q.1, u q.2) :=
      h.smooth.continuousOn.continuousAt (h.isOpen.mem_nhds hqd)
    have hcont : ContinuousAt (fun q : (Fin n → ℝ) × Canon.TopologicalSimplex b.len ↦
        inclPoint N (φ (q.1, u q.2), q.2)) q :=
      (continuous_inclPoint N).continuousAt.comp
        ((ContinuousAt.comp (x := q) hq' hu.continuousAt).prodMk continuousAt_snd)
    filter_upwards [hU.mem_nhds hqd, hcont.eventually (hτ.eventually _ hqτ)] with q' h₁ h₂
    exact ⟨h₁, h₂ (key q' h₁).2⟩
  · obtain ⟨h₁, hs⟩ := Prod.ext_iff.1 he
    obtain ⟨h₂, -⟩ := Prod.ext_iff.1 (h.injOn hq₁.1 hq₂.1 (Prod.ext h₁ (congrArg u hs)))
    exact Prod.ext h₂ hs
  · ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(key q hq.1).1, hq.2⟩
    · rintro ⟨hpW, hpτ⟩
      obtain ⟨q, hq, hqp⟩ : (p.1, u p.2) ∈ (fun q ↦ inclPoint N (φ q, q.2)) '' dom := by
        rw [h.image_eq]
        exact ⟨hpW, hτ.mem_total p hpτ⟩
      simp only [inclPoint_eq, Prod.mk.injEq] at hqp
      obtain ⟨h₁, h₂⟩ := hqp
      have hq' : (q.1, u p.2) ∈ dom := by rwa [← h₂]
      have hp : inclPoint N (φ (q.1, u p.2), p.2) = p := by
        rw [← h₂, inclPoint_eq, h₁]
      refine ⟨(q.1, p.2), ⟨hq', ?_⟩, hp⟩
      rw [hp]
      exact hpτ

end Piece

section Family

variable {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory} {σ : BordismFamily n m k a.len}
  {W : Set (Point n a.len)} {dom : Set ((Fin n → ℝ) × Canon.TopologicalSimplex a.len)}
  {φ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin n → ℝ)}

/-- The points of a patch lie in the part. -/
theorem IsPatchOf.mem_inter (h : IsPatchOf σ.total W dom φ)
    {q : (Fin n → ℝ) × Canon.TopologicalSimplex a.len} (hq : q ∈ dom) :
    inclPoint N (φ q, q.2) ∈ W ∩ σ.total := by
  rw [← h.image_eq]
  exact mem_image_of_mem _ hq

/-- Along a patch the tangent spaces are the images of its derivative. -/
theorem IsPatchOf.verticalTangent_eq (h : IsPatchOf σ.total W dom φ)
    {q : (Fin n → ℝ) × Canon.TopologicalSimplex a.len} (hq : q ∈ dom) :
    verticalTangent σ.total (inclPoint N (φ q, q.2)) =
      (LinearMap.range (fibreDeriv φ q).toLinearMap).map (inclLinear n N).toLinearMap := by
  obtain ⟨u, s⟩ := q
  set p := inclPoint N (φ (u, s), s)
  have hU : {x : Fin n → ℝ | (x, s) ∈ dom} ∈ 𝓝 u :=
    (h.isOpen.preimage (Continuous.prodMk_left s)).mem_nhds hq
  have hle : (LinearMap.range (fibreDeriv φ (u, s)).toLinearMap).map
      (inclLinear n N).toLinearMap ≤ verticalTangent σ.total p := by
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    refine Submodule.subset_span ?_
    have h₁ : v ∈ tangentConeAt ℝ {x : Fin n → ℝ | (x, s) ∈ dom} u := by
      rw [← univ_inter {x : Fin n → ℝ | (x, s) ∈ dom}, tangentConeAt_inter_nhds hU,
        tangentConeAt_univ]
      trivial
    have h₂ := (h.smooth.hasFDerivAt hq).hasFDerivWithinAt.mapsTo_tangent_cone h₁
    have h₃ : inclLinear n N '' ((fun x ↦ φ (x, s)) '' {x | (x, s) ∈ dom}) ⊆
        fibre σ.total p.2 := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hmem := (h.mem_inter hx).2
      simp only [p, inclPoint_eq] at hmem ⊢
      exact hmem
    refine tangentConeAt_mono h₃ ?_
    rw [show p.1 = inclLinear n N (φ (u, s)) by simp [p, inclPoint_eq],
      tangentConeAt_image _ _ projLinear_inclLinear]
    exact mem_image_of_mem _ h₂
  obtain ⟨hd, hfin⟩ := σ.finrank_verticalTangent_total (h.mem_inter hq).2
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [← (Submodule.equivMapOfInjective (inclLinear n N).toLinearMap
    (Function.LeftInverse.injective projLinear_inclLinear) _).finrank_eq, hd]
  exact (LinearMap.finrank_range_of_inj (h.injective_fibreDeriv _ hq)).trans
    (Module.finrank_fin_fun ℝ)

/-- The times of a patch are in the box. -/
theorem IsPatchOf.mem_box (h : IsPatchOf σ.total W dom φ)
    {q : (Fin n → ℝ) × Canon.TopologicalSimplex a.len} (hq : q ∈ dom) :
    ((φ q).2, q.2) ∈ σ.intervals.box := by
  have h' := σ.isBordismFamily_total.mem_box _ (h.mem_inter hq).2
  simpa [timeParam, inclPoint] using h'

end Family

section LastTime

variable {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
  {σ : BordismFamily (n + 1) m k a.len} {W : Set (Point (n + 1) a.len)}
  {dom : Set ((Fin (n + 1) → ℝ) × Canon.TopologicalSimplex a.len)}
  {φ : (Fin (n + 1) → ℝ) × Canon.TopologicalSimplex a.len →
    (Fin N → ℝ) × (Fin (n + 1) → ℝ)}
  {q : (Fin (n + 1) → ℝ) × Canon.TopologicalSimplex a.len}

/-- A point of a patch submerses onto the last time exactly when the derivative of that time along
the coordinates is not zero. -/
theorem IsPatchOf.surjects_last_iff (h : IsPatchOf σ.total W dom φ) (hq : q ∈ dom) :
    SurjectsOntoTimesFrom (verticalTangent σ.total (inclPoint N (φ q, q.2))) (Fin.last n) ↔
      ∃ v, (fibreDeriv φ q v).2 (Fin.last n) ≠ 0 := by
  rw [h.verticalTangent_eq hq]
  refine ⟨fun hs ↦ ?_, fun ⟨v, hv⟩ w ↦ ?_⟩
  · obtain ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, hv⟩ := hs 1
    exact ⟨v, (hv _ le_rfl).trans_ne one_ne_zero⟩
  · refine ⟨_, Submodule.mem_map_of_mem (LinearMap.mem_range_self _
      ((w (Fin.last n) / (fibreDeriv φ q v).2 (Fin.last n)) • v)), fun j hj ↦ ?_⟩
    obtain rfl : j = Fin.last n := le_antisymm (Fin.le_last j) hj
    change (fibreDeriv φ q ((w (Fin.last n) / (fibreDeriv φ q v).2 (Fin.last n)) • v)).2
      (Fin.last n) = w (Fin.last n)
    rw [map_smul, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hv]

/-- So a point is critical exactly when the differential of any formula for the last time in the
coordinates vanishes there. -/
theorem IsPatchOf.not_surjects_last_iff (h : IsPatchOf σ.total W dom φ) (hq : q ∈ dom)
    {f : (Fin (n + 1) → ℝ) → ℝ} {f' : (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
    (hf : ∀ x, (x, q.2) ∈ dom → (φ (x, q.2)).2 (Fin.last n) = f x)
    (hf' : HasFDerivAt f f' q.1) :
    ¬ SurjectsOntoTimesFrom (verticalTangent σ.total (inclPoint N (φ q, q.2))) (Fin.last n) ↔
      f' = 0 := by
  let L : (Fin N → ℝ) × (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).comp
      (ContinuousLinearMap.snd ℝ _ _)
  have h₁ : HasFDerivAt (fun x ↦ (φ (x, q.2)).2 (Fin.last n)) (L.comp (fibreDeriv φ q)) q.1 :=
    L.hasFDerivAt.comp q.1 (h.smooth.hasFDerivAt (q := q) hq)
  have h₂ : HasFDerivAt (fun x ↦ (φ (x, q.2)).2 (Fin.last n)) f' q.1 :=
    hf'.congr_of_eventuallyEq (eventuallyEq_of_mem
      ((h.isOpen.preimage (Continuous.prodMk_left q.2)).mem_nhds hq) hf)
  rw [h.surjects_last_iff hq, ← h₁.unique h₂]
  simp [ContinuousLinearMap.ext_iff, L]

end LastTime

section Member

variable {l : ℕ} {k : Fin n → ℕ} {I : IntervalGrid k l} {M : Set (Point n l)}
  {dom : Set ((Fin n → ℝ) × Canon.TopologicalSimplex l)}
  {φ : (Fin n → ℝ) × Canon.TopologicalSimplex l → (Fin N → ℝ) × (Fin n → ℝ)}

/-- A patch covers a neighbourhood of each of its points in the whole family. -/
theorem IsPatchOf.eventually_exists (h : IsPatchOf M univ dom φ) (hM : IsBordismFamily I M)
    {q₀ : (Fin n → ℝ) × TopologicalSimplex l} (hq₀ : q₀ ∈ dom)
    {O' : Set ((Fin n → ℝ) × TopologicalSimplex l)} (hO' : O' ∈ 𝓝 q₀) :
    ∀ᶠ p in 𝓝 (inclPoint N (φ q₀, q₀.2)), p ∈ M →
      ∃ q ∈ O' ∩ dom, inclPoint N (φ q, q.2) = p := by
  obtain ⟨N₀, hN₀⟩ := hM.exists_chart_le
  obtain ⟨hz, hfam⟩ := hN₀ (max N₀ N) (le_max_left _ _)
  set ι : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin (max N₀ N) → ℝ) × (Fin n → ℝ) :=
    (projLinear n (max N₀ N)).comp (inclLinear n N)
  have hincl : ∀ v s, inclPoint (max N₀ N) (ι v, s) = (inclPoint N (v, s) : Point n l) :=
    fun v s ↦ by
      have : ∀ j, max N₀ N ≤ j → (inclPoint N (v, s) : Point n l).1.1 j = 0 := fun j hj ↦ by
        simp [inclPoint, not_lt.2 ((le_max_right N₀ N).trans hj)]
      have e := inclPoint_projLinear this
      rw [inclPoint_eq (q := (v, s))] at e ⊢
      exact e
  have hιinj : Injective ι := fun v w e ↦ by
    have := congrArg (fun x ↦ inclPoint (max N₀ N) (x, q₀.2)) e
    simp only [hincl] at this
    exact congrArg Prod.fst (inclPoint_injective this)
  have hmem : ∀ q ∈ dom, inclPoint N (φ q, q.2) ∈ M := fun q hq ↦ by
    have : inclPoint N (φ q, q.2) ∈ univ ∩ M := h.image_eq ▸ ⟨q, hq, rfl⟩
    exact this.2
  have hd : fibreDeriv (fun q ↦ ι (φ q)) q₀ = ι.comp (fibreDeriv φ q₀) :=
    (ι.hasFDerivAt.comp q₀.1 (h.smooth.hasFDerivAt hq₀)).fderiv
  have hev := eventually_exists_of_immersion hfam (Module.finrank_fin_fun ℝ) h.isOpen
    (h.smooth.comp_left ι) (fun q hq ↦ by
      change inclPoint (max N₀ N) (ι (φ q), q.2) ∈ M
      rw [hincl]
      exact hmem q hq) hq₀ (by rw [hd]; exact hιinj.comp (h.injective_fibreDeriv q₀ hq₀))
      (inter_mem hO' (h.isOpen.mem_nhds hq₀))
  have hπ : Continuous fun p : Point n l ↦ (projLinear n (max N₀ N) p.1, p.2) := by fun_prop
  have e₀ : (projLinear n (max N₀ N) (inclPoint N (φ q₀, q₀.2)).1,
      (inclPoint N (φ q₀, q₀.2)).2) = (ι (φ q₀), q₀.2) := by
    rw [inclPoint_eq]
    rfl
  rw [← e₀] at hev
  filter_upwards [hπ.continuousAt.eventually hev] with p hp hpM
  have hpS : inclPoint (max N₀ N) (projLinear n (max N₀ N) p.1, p.2) = p :=
    inclPoint_projLinear (hz p hpM)
  obtain ⟨v, hv, he⟩ := hp (by change inclPoint _ _ ∈ M; rwa [hpS])
  refine ⟨(v, p.2), hv, ?_⟩
  rw [← hincl, show (ι (φ (v, p.2))) = _ from he]
  exact hpS

/-- The coordinates of the points with times in a compact part of the box form a compact set. -/
theorem IsPatchOf.isCompact_inter (h : IsPatchOf M univ dom φ) (hM : IsBordismFamily I M)
    {K : Set ((Fin n → ℝ) × TopologicalSimplex l)} (hK : IsCompact K) (hKI : K ⊆ I.box) :
    IsCompact {q | q ∈ dom ∧ ((φ q).2, q.2) ∈ K} := by
  have hC : IsCompact (M ∩ timeParam ⁻¹' K) := hM.proper K hK hKI
  have himage : ∀ p : ↥(M ∩ timeParam ⁻¹' K), ∃ q ∈ dom, inclPoint N (φ q, q.2) = p.1 := fun p ↦ by
    have : p.1 ∈ (fun q ↦ inclPoint N (φ q, q.2)) '' dom := h.image_eq ▸ ⟨trivial, p.2.1⟩
    exact this
  choose f hfd hf using himage
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun p ↦ tendsto_def.2 fun O' hO' ↦ by
    have hev := h.eventually_exists hM (hfd p) hO'
    rw [hf p] at hev
    filter_upwards [continuous_subtype_val.continuousAt.eventually hev] with z hz
    obtain ⟨q, hq, hqz⟩ := hz z.2.1
    have he := inclPoint_injective (hqz.trans (hf z).symm)
    rw [mem_preimage, ← h.injOn hq.2 (hfd z) he]
    exact hq.1
  have : CompactSpace ↥(M ∩ timeParam ⁻¹' K) := isCompact_iff_compactSpace.1 hC
  convert isCompact_range hcont using 1
  ext q
  refine ⟨fun hq ↦ ?_, ?_⟩
  · have hqM : inclPoint N (φ q, q.2) ∈ M ∩ timeParam ⁻¹' K :=
      ⟨(h.image_eq ▸ (⟨q, hq.1, rfl⟩ : inclPoint N (φ q, q.2) ∈ _ '' dom) :
        inclPoint N (φ q, q.2) ∈ univ ∩ M).2, hq.2⟩
    exact ⟨⟨_, hqM⟩, h.injOn (hfd _) hq.1 (inclPoint_injective (hf ⟨_, hqM⟩))⟩
  · rintro ⟨p, rfl⟩
    have hpK : timeParam p.1 ∈ K := p.2.2
    rw [← hf p] at hpK
    exact ⟨hfd p, hpK⟩

end Member

section Immersion

variable {l : ℕ} {M : Set (Point n l)}
  {dom : Set ((Fin n → ℝ) × Canon.TopologicalSimplex l)}
  {φ : (Fin n → ℝ) × Canon.TopologicalSimplex l → (Fin N → ℝ) × (Fin n → ℝ)}

/-- An injective parametrisation of points of a family is a patch of an open part. -/
theorem exists_isPatchOf_of_immersion (hN : ∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0)
    (hS : IsFibrewiseSubmanifold n (inclPoint N ⁻¹' M)) (hdom : IsOpen dom)
    (hφ : IsSmoothAlongFibres φ dom) (hinj : InjOn (fun q ↦ (φ q, q.2)) dom)
    (himm : ∀ q ∈ dom, Injective (fibreDeriv φ q))
    (hmem : ∀ q ∈ dom, inclPoint N (φ q, q.2) ∈ M) :
    ∃ W, IsOpen W ∧ IsPatchOf M W dom φ := by
  have hπ : Continuous fun p : Point n l ↦ (projLinear n N p.1, p.2) := by fun_prop
  set I := (fun q ↦ inclPoint N (φ q, q.2)) '' dom
  refine ⟨interior (I ∪ Mᶜ), isOpen_interior, hdom, hφ, hinj, himm, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨mem_interior_iff_mem_nhds.2 ?_, hmem q hq⟩
    have hev := eventually_exists_of_immersion hS (Module.finrank_fin_fun ℝ) hdom hφ hmem hq
      (himm q hq) (hdom.mem_nhds hq)
    have e : (projLinear n N (inclPoint N (φ q, q.2)).1, (inclPoint N (φ q, q.2)).2) =
        (φ q, q.2) := by
      rw [inclPoint_eq]
      exact Prod.ext (projLinear_inclLinear _) rfl
    rw [← e] at hev
    filter_upwards [hπ.continuousAt.eventually hev] with p hp
    by_cases hpM : p ∈ M
    · have hpe := inclPoint_projLinear (hN p hpM)
      obtain ⟨v, hv, hve⟩ := hp (by change inclPoint N _ ∈ M; rwa [hpe])
      exact Or.inl ⟨(v, p.2), hv, by simp only [hve]; exact hpe⟩
    · exact Or.inr hpM
  · rintro p ⟨hp, hpM⟩
    exact (interior_subset hp).resolve_right fun h ↦ h hpM

/-- Other coordinates of a patch: composing with fibrewise diffeomorphisms of the domains. -/
theorem IsPatchOf.comp {W : Set (Point n l)}
    {D : Set ((Fin n → ℝ) × Canon.TopologicalSimplex l)} (h : IsPatchOf M W D φ)
    {ξ : (Fin n → ℝ) × Canon.TopologicalSimplex l → Fin n → ℝ} (hdom : IsOpen dom)
    (hξ : IsSmoothAlongFibres ξ dom) (hbij : BijOn (fun q ↦ (ξ q, q.2)) dom D)
    (himm : ∀ q ∈ dom, Function.Injective (fibreDeriv ξ q)) :
    IsPatchOf M W dom fun q ↦ φ (ξ q, q.2) where
  isOpen := hdom
  smooth := h.smooth.comp hξ hdom h.isOpen hbij.mapsTo
  injOn a ha b hb hab := hbij.injOn ha hb (h.injOn (hbij.mapsTo ha) (hbij.mapsTo hb) hab)
  injective_fibreDeriv q hq := by
    rw [show fibreDeriv (fun q ↦ φ (ξ q, q.2)) q =
      (fibreDeriv φ (ξ q, q.2)).comp (fibreDeriv ξ q) from
      (HasFDerivAt.comp (g := fun e ↦ φ (e, q.2)) q.1 (h.smooth.hasFDerivAt (hbij.mapsTo hq))
        (hξ.hasFDerivAt hq)).fderiv]
    exact (h.injective_fibreDeriv _ (hbij.mapsTo hq)).comp (himm q hq)
  image_eq := by
    rw [← h.image_eq, ← hbij.image_eq, image_image]

end Immersion

/-- An open set of coordinates of a patch parametrises an open part of the family. -/
theorem IsPatchOf.exists_isPatchOf_subset {F : FieldType n} {m : ℕ} {k : Fin n → ℕ}
    {a : SimplexCategory} {σ : StructuredFamily (fieldStructure F) m k a}
    {W : Set (Point n a.len)} {dom D : Set ((Fin n → ℝ) × Canon.TopologicalSimplex a.len)}
    {φ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin n → ℝ)}
    (h : IsPatchOf σ.family.total W dom φ) (hD : D ⊆ dom) (hDo : IsOpen D) :
    ∃ W' : Set (Point n a.len), IsOpen W' ∧ IsPatchOf σ.family.total W' D φ := by
  obtain ⟨N', hN', hfam⟩ := σ.family.isBordismFamily_total.exists_chart
  let L := (projLinear n N').comp (inclLinear n N)
  have hmem : ∀ q ∈ dom, inclPoint N' (L (φ q), q.2) = inclPoint N (φ q, q.2) ∧
      inclPoint N (φ q, q.2) ∈ σ.family.total := fun q hq ↦ by
    have hp := (h.mem_inter hq).2
    refine ⟨?_, hp⟩
    have e := inclPoint_projLinear (hN' _ hp)
    simp only [inclPoint_eq] at e ⊢
    exact e
  have hψ : IsSmoothAlongFibres (fun q ↦ L (φ q)) D := (h.smooth.mono hD).comp_left L
  obtain ⟨W', hW', hWp⟩ := exists_isPatchOf_of_immersion hN' hfam hDo hψ
    (fun q hq q' hq' he ↦ by
      obtain ⟨he₁, he₂⟩ : L (φ q) = L (φ q') ∧ q.2 = q'.2 := Prod.ext_iff.1 he
      have e₁ : inclPoint N (φ q, q.2) = inclPoint N (φ q', q'.2) := by
        rw [← (hmem q (hD hq)).1, ← (hmem q' (hD hq')).1, he₁, he₂]
      rw [inclPoint_eq, inclPoint_eq] at e₁
      exact h.injOn (hD hq) (hD hq') (Prod.ext (Function.LeftInverse.injective
        projLinear_inclLinear (Prod.ext_iff.1 e₁).1) he₂))
    (fun q hq u v huv ↦ by
      refine h.injective_fibreDeriv q (hD hq) ?_
      let M := (projLinear n N).comp (inclLinear n N')
      have hev : (fun e ↦ M (L (φ (e, q.2)))) =ᶠ[𝓝 q.1] fun e ↦ φ (e, q.2) :=
        eventually_of_mem ((hDo.preimage (Continuous.prodMk_left q.2)).mem_nhds hq) fun e he ↦ by
          have := congrArg Prod.fst (hmem (e, q.2) (hD he)).1
          simp only [inclPoint_eq] at this
          change projLinear n N (inclLinear n N' (L (φ (e, q.2)))) = _
          rw [this, projLinear_inclLinear]
      have hd := ((M.hasFDerivAt.comp q.1 (hψ.hasFDerivAt hq)).congr_of_eventuallyEq
        hev.symm).unique (h.smooth.hasFDerivAt (hD hq))
      exact (DFunLike.congr_fun hd u).symm.trans ((congrArg M huv).trans
        (DFunLike.congr_fun hd v)))
    (fun q hq ↦ by rw [(hmem q (hD hq)).1]; exact (hmem q (hD hq)).2)
  refine ⟨W', hW', hDo, h.smooth.mono hD, h.injOn.mono hD,
    fun q hq ↦ h.injective_fibreDeriv q (hD hq), ?_⟩
  rw [← hWp.image_eq]
  exact image_congr fun q hq ↦ ((hmem q (hD hq)).1).symm

end CobordismGeneral.Sites
