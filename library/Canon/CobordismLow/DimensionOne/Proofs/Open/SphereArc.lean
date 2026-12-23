import Canon.CobordismLow.DimensionOne.Proofs.Open.SphereKnots

/-!
# The arc of a list over the boundary of a simplex

The paths of one list over all boundary points are reparametrised by the values of an increasing
parameter, sent to the integers at the crossings.  This gives one arc, smooth in its parameter and
continuous in the boundary point.

## Main definitions

* `CobordismLow.DimensionOne.SphereArc`: an arc through the crossings of one list.

## Main results

* `CobordismLow.DimensionOne.IsSphereShrinking.exists_sphereArc`: each list has an arc.
-/

open CategoryTheory Simplicial Set Filter Topology Canon.Bordism
open scoped ContDiff

namespace CobordismLow.DimensionOne

variable {d : Index} {l : ℕ}

/-- An arc through the crossings of a list over the boundary, in the members of the wide sphere:
it passes its crossings at the times one, two and so on. -/
structure SphereArc (D' : IntervalData (BoundaryPoints (l + 1)) (d.2.unop 0).len)
    (σw σs : (∂Δ[l + 1] : SSet.{0}) ⟶ openBord.obj d)
    (τ : (Δ[l + 1] : SSet.{0}) ⟶ nerve (Lists.Family d.1 (d.2.unop 0).len)) (N : ℕ) (β : Fin d.1)
    (c : List (Lists.Pt (d.2.unop 0).len)) where
  /-- The parametrisation. -/
  curve : ℝ × BoundaryPoints (l + 1) → (Fin N → ℝ) × (Fin 1 → ℝ)
  /-- The parametrisation is smooth along the fibres. -/
  smooth : IsSmoothAlongFibres curve univ
  /-- The framing over the velocity. -/
  speed : C(ℝ × BoundaryPoints (l + 1), ℝ)
  /-- The speed is positive. -/
  speed_pos : ∀ q, 0 < speed q
  /-- Each arc is injective. -/
  injOn : ∀ s, InjOn (fun v ↦ curve (v, s)) (Icc (0 : ℝ) (c.length + 1))
  /-- The arcs lie in the part of the label. -/
  mem_part : ∀ v ∈ Icc (0 : ℝ) (c.length + 1), ∀ f t,
    (inclLinear 1 N (curve (v, facePoint f t)), t) ∈ (sphereFace σw f).family.part β
  /-- They lie in the components of the crossings of the list. -/
  mem_component : ∀ v ∈ Icc (0 : ℝ) (c.length + 1), ∀ f t, ∀ p ∈ c,
    inclLinear 1 N (curve (v, facePoint f t)) ∈
      connectedComponentIn (memberAt (sphereFace σw f).family t) (carriedPos σs τ f t p)
  /-- The framing is the speed times the velocity. -/
  vec : ∀ v ∈ Icc (0 : ℝ) (c.length + 1), ∀ f t,
    speed (v, facePoint f t) • inclLinear 1 N (fibreDeriv curve (v, facePoint f t) 1) =
      framingVec (sphereFace σw f).str (inclLinear 1 N (curve (v, facePoint f t)), t)
  /-- The arcs start outside the band of the small intervals. -/
  start_notMem : ∀ s, (curve (0, s)).2 0 ∉ timeBand D' s
  /-- They stop outside this band. -/
  stop_notMem : ∀ s, (curve ((c.length : ℝ) + 1, s)).2 0 ∉ timeBand D' s
  /-- At the integer parameters they pass the crossings of the list. -/
  knot : ∀ (j : Fin c.length) f t,
    inclLinear 1 N (curve ((j : ℝ) + 1, facePoint f t)) = carriedPos σs τ f t c[j]
  /-- They meet the centres only there. -/
  centre : ∀ v ∈ Icc (0 : ℝ) (c.length + 1), ∀ s j', (curve (v, s)).2 0 = D'.centre j' s →
    ∃ j : Fin c.length, v = (j : ℝ) + 1 ∧ c[j].1.1 = j'
  /-- They cover the components of the crossings over the band. -/
  cover : ∀ f t e, ∀ p ∈ c,
    e ∈ connectedComponentIn (memberAt (sphereFace σw f).family t) (carriedPos σs τ f t p) →
    e.2 0 ∈ Ioo (D'.centre 0 (facePoint f t) - D'.radius (facePoint f t))
      (D'.centre (Fin.last _) (facePoint f t) + D'.radius (facePoint f t)) →
    ∃ v ∈ Icc (0 : ℝ) (c.length + 1), inclLinear 1 N (curve (v, facePoint f t)) = e

variable {D D' : IntervalData (BoundaryPoints (l + 1)) (d.2.unop 0).len}
  {σw σs : (∂Δ[l + 1] : SSet.{0}) ⟶ openBord.obj d}
  {τ : (Δ[l + 1] : SSet.{0}) ⟶ nerve (Lists.Family d.1 (d.2.unop 0).len)} {N : ℕ}

variable {h : ((Fin N → ℝ) × (Fin 1 → ℝ)) × BoundaryPoints (l + 1) → ℝ}
  {β : Fin d.1} {c : List (Lists.Pt (d.2.unop 0).len)} {O : Set (ℝ × BoundaryPoints (l + 1))}
  {Γ : ℝ × BoundaryPoints (l + 1) → (Fin N → ℝ) × (Fin 1 → ℝ)}

/-- The framing is a positive multiple of the velocity of the inverse along a parameter. -/
theorem IsListInverse.smul_fibreDeriv (I : IsListInverse D D' σw σs τ h β c O Γ)
    {P : ℝ × BoundaryPoints (l + 1) → ℝ} (hΓP : IsSmoothAlongFibres (fun q ↦ Γ (P q, q.2)) univ)
    {v : ℝ} {s : BoundaryPoints (l + 1)} (hmem : (P (v, s), s) ∈ O) {k : ℝ} (hk : k ≠ 0)
    (hP : HasDerivAt (fun v' ↦ P (v', s)) k v)
    (hne : fibreDeriv h (Γ (P (v, s), s), s) (sphereField σw N (Γ (P (v, s), s), s)) ≠ 0) :
    (fibreDeriv h (Γ (P (v, s), s), s) (sphereField σw N (Γ (P (v, s), s), s)) / k) •
        fibreDeriv (fun q ↦ Γ (P q, q.2)) (v, s) 1 =
      sphereField σw N (Γ (P (v, s), s), s) := by
  have hcomp : HasDerivAt (fun v' ↦ Γ (P (v', s), s))
      (k • (fibreDeriv h (Γ (P (v, s), s), s) (sphereField σw N (Γ (P (v, s), s), s)))⁻¹ •
        sphereField σw N (Γ (P (v, s), s), s)) v :=
    HasDerivAt.scomp (g₁ := fun u ↦ Γ (u, s)) (h := fun v' ↦ P (v', s)) v
      (I.hasDerivAt _ hmem) hP
  have hvel : fibreDeriv (fun q ↦ Γ (P q, q.2)) (v, s) 1 =
      k • (fibreDeriv h (Γ (P (v, s), s), s) (sphereField σw N (Γ (P (v, s), s), s)))⁻¹ •
        sphereField σw N (Γ (P (v, s), s), s) :=
    ((hΓP.hasFDerivAt (q := (v, s)) trivial).hasDerivAt :).unique hcomp
  rw [hvel, smul_smul, smul_smul, div_mul_cancel₀ _ hk, mul_inv_cancel₀ hne, one_smul]

/-- A point of a path at a time in the band is a value of the inverse between the first and the
last value of a parameter. -/
theorem IsListPath.mem_Icc_of_mem_band {f : Fin (l + 2)} {t : Canon.TopologicalSimplex l}
    {γ : ℝ → Canon.Bordism.Ambient 1} {x₀ x₁ : ℝ} {x : Fin c.length → ℝ}
    (hx : IsListPath D D' σw σs τ h β c f t γ x₀ x₁ x) (H : IsSphereShrinking σw σs D D')
    (I : IsListInverse D D' σw σs τ h β c O Γ) {a b : ℝ} (hlen : 0 < c.length)
    (ha : (a, facePoint f t) ∈ O) (hb : (b, facePoint f t) ∈ O)
    (hax : ∀ j, a < h (projLinear 1 N (γ (x j)), facePoint f t))
    (hxb : ∀ j, h (projLinear 1 N (γ (x j)), facePoint f t) < b)
    (ha' : (Γ (a, facePoint f t)).2 0 ∉ timeBand D' (facePoint f t))
    (hb' : (Γ (b, facePoint f t)).2 0 ∉ timeBand D' (facePoint f t))
    {z : ℝ} (hz : z ∈ Icc x₀ x₁) (hzb : (γ z).2 0 ∈ timeBand D' (facePoint f t)) :
    h (projLinear 1 N (γ z), facePoint f t) ∈ Icc a b := by
  obtain ⟨hK, hxK, -, -⟩ := hx.band H
  obtain ⟨za, hza, rfl⟩ := I.exists_eq hx ha
  obtain ⟨zb, hzb', rfl⟩ := I.exists_eq hx hb
  rw [hx.time_inverse I hza] at ha'
  rw [hx.time_inverse I hzb'] at hb'
  have hI : ∀ {z}, z ∈ Ioo x₀ x₁ → z ∈ Icc x₀ x₁ := fun hz ↦ Ioo_subset_Icc_self hz
  have hax' := (hx.increasing.lt_iff_lt (hI hza) (hI (hx.mem_Ioo ⟨0, hlen⟩))).1 (hax _)
  have hxb' := (hx.increasing.lt_iff_lt (hI (hx.mem_Ioo ⟨0, hlen⟩)) (hI hzb')).1 (hxb _)
  exact ⟨(hx.increasing (hI hza) hz (lt_of_not_ge fun hle ↦
      ha' (hK.out ⟨hz, hzb⟩ (hxK _) ⟨hle, hax'.le⟩).2)).le,
    (hx.increasing hz (hI hzb') (lt_of_not_ge fun hle ↦
      hb' (hK.out (hxK _) ⟨hz, hzb⟩ ⟨hxb'.le, hle⟩).2)).le⟩

/-- The inverse along a parameter runs on every path of the list. -/
theorem IsListParameter.exists_path_point {u : Fin c.length → C(BoundaryPoints (l + 1), ℝ)}
    {P : ℝ × BoundaryPoints (l + 1) → ℝ} (hP : IsListParameter (D' := D') O Γ u P)
    (I : IsListInverse D D' σw σs τ h β c O Γ) (v : ℝ) {f : Fin (l + 2)}
    {t : Canon.TopologicalSimplex l} {γ : ℝ → Canon.Bordism.Ambient 1} {x₀ x₁ : ℝ}
    {x : Fin c.length → ℝ} (hx : IsListPath D D' σw σs τ h β c f t γ x₀ x₁ x)
    (hN : ∀ p ∈ (sphereFace σw f).family.total, ∀ j, N ≤ j → p.1.1 j = 0) :
    ∃ z ∈ Ioo x₀ x₁, h (projLinear 1 N (γ z), facePoint f t) = P (v, facePoint f t) ∧
      Γ (P (v, facePoint f t), facePoint f t) = projLinear 1 N (γ z) ∧
      inclLinear 1 N (Γ (P (v, facePoint f t), facePoint f t)) = γ z := by
  obtain ⟨z, hz, hzu⟩ := I.exists_eq hx (hP.mem (v, facePoint f t))
  have hΓz : Γ (P (v, facePoint f t), facePoint f t) = projLinear 1 N (γ z) := by
    rw [← hzu]
    exact (I.mem hx z hz).2
  exact ⟨z, hz, hzu, hΓz, hΓz ▸
    inclLinear_projLinear_of_mem hN (hx.isFramingPath.mem (Ioo_subset_Icc_self hz))⟩

/-- A point of a path in the band has a parameter between those of the ends of the arc. -/
theorem IsListParameter.exists_eq_of_mem_band {u : Fin c.length → C(BoundaryPoints (l + 1), ℝ)}
    {P : ℝ × BoundaryPoints (l + 1) → ℝ} (hP : IsListParameter (D' := D') O Γ u P)
    (H : IsSphereShrinking σw σs D D') (I : IsListInverse D D' σw σs τ h β c O Γ)
    (hlen : 0 < c.length) {f : Fin (l + 2)}
    {t : Canon.TopologicalSimplex l} {γ : ℝ → Canon.Bordism.Ambient 1} {x₀ x₁ : ℝ}
    {x : Fin c.length → ℝ} (hx : IsListPath D D' σw σs τ h β c f t γ x₀ x₁ x)
    (hu : ∀ j, u j (facePoint f t) = h (projLinear 1 N (γ (x j)), facePoint f t))
    {z : ℝ} (hz : z ∈ Icc x₀ x₁) (hzb : (γ z).2 0 ∈ timeBand D' (facePoint f t)) :
    ∃ v ∈ Icc (0 : ℝ) (c.length + 1),
      P (v, facePoint f t) = h (projLinear 1 N (γ z), facePoint f t) := by
  set s := facePoint f t
  have hL : (0 : ℝ) ≤ c.length + 1 := by positivity
  have hlt : ∀ j, P (0, s) < h (projLinear 1 N (γ (x j)), s) ∧
      h (projLinear 1 N (γ (x j)), s) < P ((c.length : ℝ) + 1, s) := fun j ↦ by
    have hj : ((j : ℕ) : ℝ) + 1 ≤ c.length := by exact_mod_cast j.2
    have hknot : ((j : ℝ) + 1) ∈ Icc (0 : ℝ) (c.length + 1) := ⟨by positivity, by linarith⟩
    rw [← hu, ← hP.knot]
    exact ⟨hP.strictMonoOn s (left_mem_Icc.2 hL) hknot (by positivity),
      hP.strictMonoOn s hknot (right_mem_Icc.2 hL) (by linarith)⟩
  exact intermediate_value_Icc hL
    (((continuousOn_univ.1 hP.smooth.continuousOn).comp
      (Continuous.prodMk_left s)).continuousOn)
    (hx.mem_Icc_of_mem_band H I hlen (hP.mem (0, s)) (hP.mem ((c.length : ℝ) + 1, s))
      (fun j ↦ (hlt j).1) (fun j ↦ (hlt j).2) (hP.start s) (hP.stop s) hz hzb)

namespace IsSphereShrinking

/-- Each list has an arc over the boundary. -/
theorem exists_sphereArc (H : IsSphereShrinking σw σs D D')
    (w : σs ≫ toListBord.app d = ∂Δ[l + 1].ι ≫ τ)
    (hN : ∀ q ∈ sphereTotal σw, ∀ j, N ≤ j → q.1.1 j = 0)
    (hS : IsTangentField (sphereCoords σw N) (sphereField σw N))
    (hh : IsSmoothAlongFibres h univ)
    (hpos : ∀ q ∈ sphereCoords σw N,
      q.1.2 0 ∈ Icc (windowStart D D' q.2) (windowEnd D D' q.2) →
        0 < fibreDeriv h q (sphereField σw N q))
    (hc : c ∈ ((simplexFunctor τ).obj 0).lists β) :
    Nonempty (SphereArc D' σw σs τ N β c) := by
  have hlen := length_pos_of_mem_lists w hc
  have hN' : ∀ f, ∀ p ∈ (sphereFace σw f).family.total, ∀ j, N ≤ j → p.1.1 j = 0 :=
    fun f p hp j hj ↦ hN _ (mem_sphereTotal_facePoint_iff.2 hp) j hj
  have hboundary := H.exists_isListPath_boundary w hN hh hpos hc
  -- the crossings in coordinates and the values of the parameter at them
  choose nm hnm using fun j : Fin c.length ↦
    exists_sphereName w (Lists.Family.mem_points hc (List.getElem_mem j.2))
  let y : Fin c.length → C(BoundaryPoints (l + 1), (Fin N → ℝ) × (Fin 1 → ℝ)) := fun j ↦
    ⟨fun s ↦ projLinear 1 N (nm j s, fun _ ↦ D'.centre c[j].1.1 s), by fun_prop⟩
  have hy : ∀ j f t, y j (facePoint f t) = projLinear 1 N (carriedPos σs τ f t c[j]) :=
      fun j f t ↦ congrArg (projLinear 1 N) (Prod.ext (congrArg Prod.snd (hnm j f t)).symm
        (time_ext (H.time_carriedPos f t c[j]).symm))
  let u : Fin c.length → C(BoundaryPoints (l + 1), ℝ) := fun j ↦
    ⟨fun s ↦ h (y j s, s), (continuousOn_univ.1 hh.continuousOn).comp
      ((y j).continuous.prodMk continuous_id)⟩
  have hu : ∀ {f t γ x₀ x₁ x}, IsListPath D D' σw σs τ h β c f t γ x₀ x₁ x → ∀ j,
      u j (facePoint f t) = h (projLinear 1 N (γ (x j)), facePoint f t) :=
        fun {f t _ _ _ _} hx j ↦ by
    show h (y j (facePoint f t), facePoint f t) = _
    rw [hy, hx.pos]
  -- the inverse and the parameter
  obtain ⟨O, Γ, I⟩ := H.exists_isListInverse w hN hh hpos hc hS hlen (y ⟨0, hlen⟩) (hy _)
  obtain ⟨P, hP⟩ := I.exists_isListParameter H hboundary hlen u hu
  obtain ⟨k, hk, hkd⟩ := hP.exists_deriv
  have hΓP : IsSmoothAlongFibres (fun q ↦ Γ (P q, q.2)) univ :=
    I.smooth.comp hP.smooth isOpen_univ I.isOpen fun q _ ↦ hP.mem q
  have hΓPc : Continuous fun q ↦ ((Γ (P q, q.2), q.2) : _ × BoundaryPoints (l + 1)) :=
    (continuousOn_univ.1 hΓP.continuousOn).prodMk continuous_snd
  have hnum : Continuous fun q ↦
      fibreDeriv h (Γ (P q, q.2), q.2) (sphereField σw N (Γ (P q, q.2), q.2)) :=
    ((continuousOn_univ.1 (hh.fibreDeriv isOpen_univ).continuousOn).comp hΓPc).clm_apply
      (hS.continuousOn.comp_continuous hΓPc fun q ↦ I.coords _ (hP.mem q))
  have hposq : ∀ q, 0 < fibreDeriv h (Γ (P q, q.2), q.2)
      (sphereField σw N (Γ (P q, q.2), q.2)) := fun q ↦
    hpos _ (I.coords _ (hP.mem q)) (I.window _ (hP.mem q))
  have hpath := fun v {f t γ x₀ x₁ x} (hx : IsListPath D D' σw σs τ h β c f t γ x₀ x₁ x) ↦
    hP.exists_path_point I v hx (hN' f)
  have hknot : ∀ j : Fin c.length, ((j : ℝ) + 1) ∈ Icc (0 : ℝ) (c.length + 1) := fun j ↦
    ⟨by positivity, by have := j.2; exact_mod_cast by omega⟩
  refine ⟨⟨fun q ↦ Γ (P q, q.2), hΓP, ⟨_, hnum.div k.continuous fun q ↦ (hk q).ne'⟩,
    fun q ↦ div_pos (hposq q) (hk q), fun s v hv v' hv' e ↦ ?_, fun v _ f t ↦ ?_,
    fun v _ f t p hp ↦ ?_, fun v hv f t ↦ ?_, hP.start, hP.stop, fun j f t ↦ ?_,
    fun v hv s j' hvt ↦ ?_, fun f t e p hp he het ↦ ?_⟩⟩
  · refine (hP.strictMonoOn s).injOn hv hv' ?_
    exact ((I.apply_eq _ (hP.mem (v, s))).symm.trans (congrArg (fun e ↦ h (e, s)) e)).trans
      (I.apply_eq _ (hP.mem (v', s)))
  · obtain ⟨γ, x₀, x₁, x, hx⟩ := H.exists_isListPath w hN hh hpos hc f t
    obtain ⟨z, hz, -, -, he⟩ := hpath v hx
    show (inclLinear 1 N (Γ (P (v, facePoint f t), facePoint f t)), t) ∈ _
    rw [he]
    exact hx.mem_part z (Ioo_subset_Icc_self hz)
  · obtain ⟨γ, x₀, x₁, x, hx⟩ := H.exists_isListPath w hN hh hpos hc f t
    obtain ⟨z, hz, -, -, he⟩ := hpath v hx
    show inclLinear 1 N (Γ (P (v, facePoint f t), facePoint f t)) ∈ _
    rw [he]
    exact ((hx.image_eq p hp).subset (mem_image_of_mem γ (Ioo_subset_Icc_self hz))).1
  · obtain ⟨γ, x₀, x₁, x, hx⟩ := H.exists_isListPath w hN hh hpos hc f t
    obtain ⟨z, hz, -, -, he⟩ := hpath v hx
    show (fibreDeriv h _ (sphereField σw N _) / k (v, facePoint f t)) •
      inclLinear 1 N (fibreDeriv (fun q ↦ Γ (P q, q.2)) (v, facePoint f t) 1) =
        framingVec (sphereFace σw f).str
          (inclLinear 1 N (Γ (P (v, facePoint f t), facePoint f t)), t)
    rw [← map_smul, I.smul_fibreDeriv hΓP (hP.mem (v, facePoint f t)) (hk _).ne' (hkd v hv _)
      (hposq (v, facePoint f t)).ne']
    show inclLinear 1 N (projLinear 1 N (sphereVec σw
      (inclLinear 1 N (Γ (P (v, facePoint f t), facePoint f t)), facePoint f t))) = _
    rw [sphereVec_facePoint]
    exact inclLinear_projLinear_framingVec _ (hN' f)
      (by rw [he]; exact hx.isFramingPath.mem (Ioo_subset_Icc_self hz))
  · obtain ⟨γ, x₀, x₁, x, hx⟩ := H.exists_isListPath w hN hh hpos hc f t
    obtain ⟨z, hz, hzP, -, he⟩ := hpath ((j : ℝ) + 1) hx
    rw [hP.knot, hu hx] at hzP
    show inclLinear 1 N (Γ (P ((j : ℝ) + 1, facePoint f t), facePoint f t)) = _
    rw [he, ← hx.pos, hx.increasing.injOn (Ioo_subset_Icc_self hz)
      (Ioo_subset_Icc_self (hx.mem_Ioo j)) hzP]
  · obtain ⟨f, t, γ, x₀, x₁, x, rfl, hx⟩ := hboundary s
    obtain ⟨z, hz, hzP, hzΓ, -⟩ := hpath v hx
    replace hvt : (Γ (P (v, facePoint f t), facePoint f t)).2 0 = D'.centre j' (facePoint f t) :=
      hvt
    rw [hzΓ] at hvt
    obtain ⟨j, rfl, hj⟩ := hx.centre z (Ioo_subset_Icc_self hz) j' hvt
    rw [← hu hx, ← hP.knot] at hzP
    exact ⟨j, ((hP.strictMonoOn _).injOn (hknot j) hv hzP).symm, hj⟩
  · obtain ⟨γ, x₀, x₁, x, hx⟩ := H.exists_isListPath w hN hh hpos hc f t
    obtain ⟨⟨-, hlo⟩, hhi, -⟩ := H.window_lt (facePoint f t)
    obtain ⟨z, hz, rfl⟩ := (hx.image_eq p hp).symm.subset ⟨he, show e.2 0 ∈ Icc _ _ by
      rw [H.centre_eq] at het
      exact ⟨by linarith [het.1], by linarith [het.2]⟩⟩
    obtain ⟨v, hv, hvz⟩ :=
      hP.exists_eq_of_mem_band H I hlen hx (hu hx) hz (Ioo_subset_Icc_self het)
    refine ⟨v, hv, ?_⟩
    obtain ⟨z', hz', hzP, -, he'⟩ := hpath v hx
    show inclLinear 1 N (Γ (P (v, facePoint f t), facePoint f t)) = _
    rw [he', hx.increasing.injOn (Ioo_subset_Icc_self hz') hz (hzP.trans hvz)]

end IsSphereShrinking

end CobordismLow.DimensionOne
