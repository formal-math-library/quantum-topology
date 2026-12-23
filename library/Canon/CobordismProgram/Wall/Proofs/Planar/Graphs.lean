import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart

/-!
# Graphs over a box of times

A map `G` of times and parameters into `ℝ^∞`, in finitely many coordinates, bounded, and smooth
along the times over the box of a grid has as graph a family of bordisms of dimension the number of
times.  A vertical tangent vector of the graph is determined by its time component `w`: it is
`(dG w, w)`.

## Main definitions

* `CobordismProgram.Walls.Planar.graphSet I G`: the graph over the box.
* `CobordismProgram.Walls.Planar.IsGraphMap I G`: the conditions on `G`.
* `CobordismProgram.Walls.Planar.graphVelocity G q`: the tangent vector with given times.

## Main results

* `CobordismProgram.Walls.Planar.IsGraphMap.isBordismFamily`: the graph is a family of bordisms.
* `CobordismProgram.Walls.Planar.IsGraphMap.mem_verticalTangent_iff`.
* `CobordismProgram.Walls.Planar.IsGraphMap.continuousOn_graphVelocity`.
-/

open Set Filter Canon Canon.Bordism
open scoped Topology ContDiff

noncomputable section

namespace CobordismProgram.Walls.Planar

variable {n l N : ℕ} {k : Fin n → ℕ}

/-- The graph of a map of times and parameters over the box of a grid. -/
def graphSet (I : IntervalGrid k l) (G : (Fin n → ℝ) × TopologicalSimplex l → ℕ → ℝ) :
    Set (Point n l) :=
  {p | timeParam p ∈ I.box ∧ p.1.1 = G (timeParam p)}

/-- A map whose graph over the box is a family of bordisms: in finitely many coordinates, bounded
and smooth along the times. -/
structure IsGraphMap (I : IntervalGrid k l) (G : (Fin n → ℝ) × TopologicalSimplex l → ℕ → ℝ) :
    Prop where
  /-- In finitely many coordinates, smooth along the times. -/
  exists_smooth : ∃ N, (∀ q ∈ I.box, ∀ j, N ≤ j → G q j = 0) ∧
    IsSmoothAlongFibres (fun q ↦ fun j : Fin N ↦ G q j) I.box
  /-- The values are bounded. -/
  bounded : Bornology.IsBounded (G '' I.box)

/-- The tangent vector of a graph with given times. -/
def graphVelocity (G : (Fin n → ℝ) × TopologicalSimplex l → ℕ → ℝ)
    (q : (Fin n → ℝ) × TopologicalSimplex l) : (Fin n → ℝ) →L[ℝ] Ambient n :=
  (ContinuousLinearMap.pi fun j ↦ fderiv ℝ (fun t ↦ G (t, q.2) j) q.1).prod
    (ContinuousLinearMap.id ℝ _)

/-- The velocity has the given times. -/
@[simp]
theorem graphVelocity_snd (G : (Fin n → ℝ) × TopologicalSimplex l → ℕ → ℝ)
    (q : (Fin n → ℝ) × TopologicalSimplex l) (w : Fin n → ℝ) : (graphVelocity G q w).2 = w :=
  rfl

variable {I : IntervalGrid k l} {G : (Fin n → ℝ) × TopologicalSimplex l → ℕ → ℝ}

namespace IsGraphMap

/-- The coordinates of the map are continuous on the box. -/
theorem continuousOn (h : IsGraphMap I G) : ContinuousOn G I.box := by
  obtain ⟨N, hN, hs⟩ := h.exists_smooth
  refine continuousOn_pi.2 fun j ↦ ?_
  by_cases hj : j < N
  · exact (continuous_apply (⟨j, hj⟩ : Fin N)).comp_continuousOn hs.continuousOn
  · exact continuousOn_const.congr fun q hq ↦ hN q hq j (not_lt.1 hj)

/-- The graph lies in the first coordinates in which the map does. -/
theorem eq_zero (hN : ∀ q ∈ I.box, ∀ j, N ≤ j → G q j = 0) (p : Point n l)
    (hp : p ∈ graphSet I G) (j : ℕ) (hj : N ≤ j) : p.1.1 j = 0 := by
  rw [hp.2]
  exact hN _ hp.1 j hj

/-- In the first coordinates the graph is that of the first coordinates of the map. -/
theorem inclPoint_mem_iff (hN : ∀ q ∈ I.box, ∀ j, N ≤ j → G q j = 0)
    (q : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l) :
    inclPoint N q ∈ graphSet I G ↔
      (q.1.2, q.2) ∈ I.box ∧ q.1.1 = fun j : Fin N ↦ G (q.1.2, q.2) j := by
  refine and_congr_right fun hbox ↦ ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ funext fun j ↦ ?_⟩
  · have := congrFun h (j : ℕ)
    simpa [inclPoint, timeParam] using this
  · by_cases hj : j < N
    · simpa [inclPoint, timeParam, hj] using congrFun h ⟨j, hj⟩
    · simpa [inclPoint, timeParam, hj] using (hN _ hbox j (not_lt.1 hj)).symm

/-- The derivatives of the coordinates are those of the map into the first coordinates. -/
theorem graphVelocity_eq (hN : ∀ q ∈ I.box, ∀ j, N ≤ j → G q j = 0)
    (hs : IsSmoothAlongFibres (fun q ↦ fun j : Fin N ↦ G q j) I.box)
    {q : (Fin n → ℝ) × TopologicalSimplex l} (hq : q ∈ I.box) (w : Fin n → ℝ) :
    graphVelocity G q w =
      inclLinear n N (fibreDeriv (fun q ↦ fun j : Fin N ↦ G q j) q w, w) := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  change fderiv ℝ (fun t ↦ G (t, q.2) j) q.1 w = _
  by_cases hj : j < N
  · have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ)
      ⟨j, hj⟩).hasFDerivAt.comp q.1 (hs.hasFDerivAt hq)).fderiv
    simp only [Function.comp_def, ContinuousLinearMap.proj_apply] at h
    rw [h]
    simp [inclLinear, hj]
  · have hev : (fun t ↦ G (t, q.2) j) =ᶠ[𝓝 q.1] fun _ ↦ (0 : ℝ) :=
      eventually_of_mem ((I.isOpen_box.preimage (Continuous.prodMk_left q.2)).mem_nhds hq)
        fun t ht ↦ hN _ ht j (not_lt.1 hj)
    rw [hev.fderiv_eq]
    simp [inclLinear, hj]

/-- The velocity depends continuously on the place in the box. -/
theorem continuousOn_graphVelocity (h : IsGraphMap I G) :
    ContinuousOn (fun x : ((Fin n → ℝ) × TopologicalSimplex l) × (Fin n → ℝ) ↦
      graphVelocity G x.1 x.2) (I.box ×ˢ univ) := by
  obtain ⟨N, hN, hs⟩ := h.exists_smooth
  have hd : ContinuousOn (fun x : ((Fin n → ℝ) × TopologicalSimplex l) × (Fin n → ℝ) ↦
      fibreDeriv (fun q ↦ fun j : Fin N ↦ G q j) x.1) (I.box ×ˢ univ) :=
    (hs.fibreDeriv I.isOpen_box).continuousOn.comp continuous_fst.continuousOn fun x hx ↦ hx.1
  refine ((inclLinear n N).continuous.comp_continuousOn
    ((hd.clm_apply continuous_snd.continuousOn).prodMk continuous_snd.continuousOn)).congr
      fun x hx ↦ graphVelocity_eq hN hs hx.1 x.2

/-- The section of the projection to the times whose values are the graph. -/
theorem exists_section (hs : IsSmoothAlongFibres (fun q ↦ fun j : Fin N ↦ G q j) I.box) :
    ∃ (T : Submodule ℝ ((Fin N → ℝ) × (Fin n → ℝ))) (π : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] T)
      (O : Set (T × TopologicalSimplex l))
      (σ : T × TopologicalSimplex l → (Fin N → ℝ) × (Fin n → ℝ)),
      Module.finrank ℝ T = n ∧ (∀ x : T, π x = x) ∧
        (∀ e, (π e : (Fin N → ℝ) × (Fin n → ℝ)).2 = e.2) ∧ IsOpen O ∧
        IsSmoothAlongFibres σ O ∧ (∀ x, x ∈ O ↔ ((x.1 : (Fin N → ℝ) × (Fin n → ℝ)).2,
          x.2) ∈ I.box) ∧
          (∀ x, σ x = (fun j : Fin N ↦ G ((x.1 : (Fin N → ℝ) × (Fin n → ℝ)).2, x.2) j,
            (x.1 : (Fin N → ℝ) × (Fin n → ℝ)).2)) ∧
            ∀ x ∈ O, π (σ x) = x.1 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ) × (Fin n → ℝ) := LinearMap.inr ℝ _ _
  let π : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] LinearMap.range L :=
    LinearMap.toContinuousLinearMap (L.rangeRestrict ∘ₗ LinearMap.snd ℝ _ _)
  let r : LinearMap.range L →L[ℝ] (Fin n → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin n → ℝ)).comp (LinearMap.range L).subtypeL
  have hπ : ∀ x : LinearMap.range L, π x = x := by
    rintro ⟨_, w, rfl⟩
    rfl
  refine ⟨LinearMap.range L, π, {x | (r x.1, x.2) ∈ I.box},
    fun x ↦ (fun j : Fin N ↦ G (r x.1, x.2) j, r x.1), ?_, hπ, fun e ↦ rfl,
    I.isOpen_box.preimage ((r.continuous.comp continuous_fst).prodMk continuous_snd),
    (hs.comp_right I.isOpen_box r).prodMk (IsSmoothAlongFibres.of_contDiff r.contDiff),
    fun x ↦ Iff.rfl, fun x ↦ rfl, ?_⟩
  · exact (LinearMap.finrank_range_of_inj fun a b hab ↦ congrArg Prod.snd hab).trans
      (by simp)
  · rintro ⟨⟨_, w, rfl⟩, s⟩ -
    rfl

/-- A graph is a fibrewise submanifold. -/
theorem isFibrewiseSubmanifold (hN : ∀ q ∈ I.box, ∀ j, N ≤ j → G q j = 0)
    (hs : IsSmoothAlongFibres (fun q ↦ fun j : Fin N ↦ G q j) I.box) :
    IsFibrewiseSubmanifold n (inclPoint N ⁻¹' graphSet I G) := by
  obtain ⟨T, π, O, σ, hT, hπ, hπ₂, hO, hσ, hmem, hval, hsec⟩ := exists_section hs
  intro p hp
  have hin : ∀ q : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l,
      (π q.1, q.2) ∈ O ↔ (q.1.2, q.2) ∈ I.box := fun q ↦ by rw [hmem, hπ₂]
  refine ⟨graphChart T π hπ O hO σ hσ hsec, T, (hin p).2 ((inclPoint_mem_iff hN p).1 hp).1, hT,
    fun q _ ↦ rfl, (isSmoothAlongFibres_graphChart (hπ := hπ)).1,
    (isSmoothAlongFibres_graphChart (hπ := hπ)).2, fun q hq ↦ ?_⟩
  rw [graphChart_mem_iff (hπ := hπ) hq, mem_preimage, inclPoint_mem_iff hN,
    and_iff_right ((hin q).1 hq), hval, hπ₂]
  exact ⟨fun h ↦ Prod.ext h.symm rfl, fun h ↦ (congrArg Prod.fst h).symm⟩

/-- The vertical tangent vectors of a graph are its velocities. -/
theorem mem_verticalTangent_iff (h : IsGraphMap I G) {p : Point n l} (hp : p ∈ graphSet I G)
    {v : Ambient n} :
    v ∈ verticalTangent (graphSet I G) p ↔ v = graphVelocity G (timeParam p) v.2 := by
  obtain ⟨N, hN, hs⟩ := h.exists_smooth
  obtain ⟨T, π, O, σ, hT, hπ, hπ₂, hO, hσ, hmem, hval, hsec⟩ := exists_section hs
  obtain ⟨q, rfl⟩ := exists_inclPoint (eq_zero hN p hp)
  obtain ⟨hbox, hq⟩ := (inclPoint_mem_iff hN q).1 hp
  have hin : (π q.1, q.2) ∈ O := by rw [hmem, hπ₂]; exact hbox
  rw [verticalTangent_inclPoint (eq_zero hN) q,
    span_tangentConeAt_of_graph π hπ hO (W := {x | (π x.1, x.2) ∈ O})
      (hO.preimage ((π.continuous.comp continuous_fst).prodMk continuous_snd)) hσ
      (fun x hx ↦ ⟨(inclPoint_mem_iff hN _).2 ⟨by rw [hval]; exact (hmem x).1 hx,
        by rw [hval]⟩, hsec x hx⟩)
      (fun x hx hxS ↦ ⟨hx, by
        obtain ⟨-, hx'⟩ := (inclPoint_mem_iff hN x).1 hxS
        rw [hval, hπ₂]
        exact Prod.ext hx'.symm rfl⟩) hin hp]
  -- the derivative of the section
  let r : T →L[ℝ] (Fin n → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin n → ℝ)).comp T.subtypeL
  have hd : fibreDeriv σ (π q.1, q.2) =
      ((fibreDeriv (fun q ↦ fun j : Fin N ↦ G q j) (q.1.2, q.2)).comp r).prod r := by
    refine HasFDerivAt.fderiv ?_
    have hf : HasFDerivAt (fun t : Fin n → ℝ ↦ fun j : Fin N ↦ G (t, q.2) j)
        (fibreDeriv (fun q ↦ fun j : Fin N ↦ G q j) (q.1.2, q.2)) (r (π q.1)) := by
      rw [show r (π q.1) = q.1.2 from hπ₂ q.1]
      exact hs.hasFDerivAt hbox
    simp only [hval]
    exact (hf.comp (π q.1) r.hasFDerivAt).prodMk r.hasFDerivAt
  have hr : Function.Surjective r := fun w ↦ ⟨π (0, w), hπ₂ _⟩
  rw [hd, Submodule.mem_map]
  change _ ↔ v = graphVelocity G (q.1.2, q.2) v.2
  rw [graphVelocity_eq hN hs hbox]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    rfl
  · intro hv
    obtain ⟨x, hx⟩ := hr v.2
    refine ⟨_, ⟨x, rfl⟩, ?_⟩
    rw [hv]
    simp [hx]

/-- **The graph is a family of bordisms.** -/
theorem isBordismFamily (h : IsGraphMap I G) : IsBordismFamily I (graphSet I G) := by
  obtain ⟨N, hN, hs⟩ := h.exists_smooth
  refine ⟨fun p hp ↦ hp.1, ⟨N, eq_zero hN, isFibrewiseSubmanifold hN hs⟩, ?_, ?_, ?_, ?_⟩
  · intro p hp hbox
    refine ⟨hbox, ?_⟩
    have hne : (𝓝[graphSet I G] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp
    have h₁ : Tendsto (fun x : Point n l ↦ x.1.1) (𝓝[graphSet I G] p) (𝓝 p.1.1) :=
      (continuous_fst.comp continuous_fst).continuousAt.mono_left nhdsWithin_le_nhds
    have h₂ : Tendsto (fun x : Point n l ↦ G (timeParam x)) (𝓝[graphSet I G] p)
        (𝓝 (G (timeParam p))) :=
      ((h.continuousOn.continuousAt (I.isOpen_box.mem_nhds hbox)).comp
        continuous_timeParam.continuousAt).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique_of_eventuallyEq h₁ h₂
      (eventually_of_mem self_mem_nhdsWithin fun x hx ↦ hx.2)
  · intro K hK hKI
    have e : graphSet I G ∩ timeParam ⁻¹' K = (fun q ↦ ((G q, q.1), q.2)) '' K := by
      ext p
      exact ⟨fun ⟨hp, hpK⟩ ↦ ⟨_, hpK, Prod.ext (Prod.ext hp.2.symm rfl) rfl⟩,
        fun ⟨q, hq, e⟩ ↦ e ▸ ⟨⟨hKI hq, rfl⟩, hq⟩⟩
    rw [e]
    exact hK.image_of_continuousOn (((h.continuousOn.mono hKI).prodMk
      continuous_fst.continuousOn).prodMk continuous_snd.continuousOn)
  · refine h.bounded.subset ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hp.1, hp.2.symm⟩
  · exact fun p hp i _ _ w ↦
      ⟨graphVelocity G (timeParam p) w, (mem_verticalTangent_iff h hp).2 rfl, fun j _ ↦ rfl⟩

end IsGraphMap

end CobordismProgram.Walls.Planar
