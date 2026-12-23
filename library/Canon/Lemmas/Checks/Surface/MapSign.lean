import Canon.Lemmas.Knot.ChartNormalChange
import Canon.Lemmas.Manifold.PlanarChart
import Canon.Lemmas.Topology.LocalSignComp
import Canon.Lemmas.Topology.PlanarSignConstant
import Canon.Manifold.Orientation.Euclidean

/-!
# The sign of a plane domain in an oriented surface

A continuous injective map of an open set of the plane into an oriented surface without boundary
preserves the orientation or reverses it, and on a connected open set it does the same at all
points.

* `Checks.MapSign.mapSign`: the sign at a point.
* `Checks.MapSign.mapSign_eq`: it is constant on connected open sets.
* `Checks.MapSign.mapSign_comp`: the effect of a change of parameters.
-/

open Filter Set Topology
open scoped Manifold

noncomputable section

namespace Checks.MapSign

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M] {o : Manifold.Orientation I M} {G G' : ℂ → M} {U : Set ℂ}

/-- The standard orientation of the plane. -/
abbrev planeOrientation :
    Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
  (Manifold.Orientation.euclidean 2).toFun 0

/-- The sign at `w` of a map of the plane into an oriented surface: `1` if it preserves the
orientation there, `-1` if not. -/
def mapSign (o : Manifold.Orientation I M) (G : ℂ → M) (w : ℂ) : ℝ :=
  o.sign planeOrientation (G w) *
    Complex.localSign (fun v => Manifold.planarChart I (G w) (G v)) w

omit [BoundarylessManifold I M] in
/-- The sign of an orientation is `1` or `-1`. -/
theorem sign_eq_one_or (o : Manifold.Orientation I M) (x : M) :
    o.sign planeOrientation x = 1 ∨ o.sign planeOrientation x = -1 :=
  (Classical.em _).imp Manifold.Orientation.sign_of_eq Manifold.Orientation.sign_of_ne

omit [BoundarylessManifold I M] in
/-- The sign of a map is `1` or `-1`. -/
theorem mapSign_eq_one_or (o : Manifold.Orientation I M) (G : ℂ → M) (w : ℂ) :
    mapSign o G w = 1 ∨ mapSign o G w = -1 := by
  rcases sign_eq_one_or o (G w) with h | h <;>
    rcases Complex.localSign_eq_one_or (fun v => Manifold.planarChart I (G w) (G v)) w
      with h' | h' <;>
    simp [mapSign, h, h']

omit [BoundarylessManifold I M] in
/-- The sign at a point is that of the germ of the map. -/
theorem mapSign_congr {w : ℂ} (h : G =ᶠ[𝓝 w] G') : mapSign o G w = mapSign o G' w := by
  have h0 : G w = G' w := h.self_of_nhds
  rw [mapSign, mapSign, h0]
  congr 1
  exact Complex.localSign_congr (h.mono fun v hv => congrArg _ hv)

/-- Every point of a surface without boundary is in its planar chart. -/
theorem mem_source (x : M) : x ∈ (Manifold.planarChart I x).source :=
  Manifold.mem_planarChart_source.2 ⟨mem_chart_source H x, BoundarylessManifold.isInteriorPoint⟩

omit [IsManifold I 1 M] [BoundarylessManifold I M] in
/-- Near a point the map is read in a planar chart, continuous and injective. -/
theorem exists_isOpen_reading (hU : IsOpen U) (hc : ContinuousOn G U) (hi : InjOn G U) {x : M}
    {w : ℂ} (hw : w ∈ U) (hx : G w ∈ (Manifold.planarChart I x).source) :
    ∃ V, IsOpen V ∧ w ∈ V ∧ V ⊆ U ∧ (∀ v ∈ V, G v ∈ (Manifold.planarChart I x).source) ∧
      ContinuousOn (fun v => Manifold.planarChart I x (G v)) V ∧
      InjOn (fun v => Manifold.planarChart I x (G v)) V :=
  ⟨U ∩ G ⁻¹' (Manifold.planarChart I x).source,
    hc.isOpen_inter_preimage hU (Manifold.planarChart I x).open_source, ⟨hw, hx⟩,
    inter_subset_left, fun _ hv => hv.2,
    (Manifold.planarChart I x).continuousOn.comp (hc.mono inter_subset_left) fun _ hv => hv.2,
    fun _ hv _ hv' h => hi hv.1 hv'.1 ((Manifold.planarChart I x).injOn hv.2 hv'.2 h)⟩

/-- **The sign is locally constant.** -/
theorem eventually_mapSign_eq (hU : IsOpen U) (hc : ContinuousOn G U) (hi : InjOn G U) {w₀ : ℂ}
    (hw₀ : w₀ ∈ U) : ∀ᶠ w in 𝓝 w₀, mapSign o G w = mapSign o G w₀ := by
  set x₀ := G w₀ with hx₀
  obtain ⟨V, hV, hw₀V, hVU, hVs, hVc, hVi⟩ :=
    exists_isOpen_reading hU hc hi hw₀ (mem_source (I := I) x₀)
  have hlim : Tendsto G (𝓝 w₀) (𝓝 x₀) := hc.continuousAt (hU.mem_nhds hw₀)
  filter_upwards [hV.mem_nhds hw₀V, Complex.eventually_localSign_eq hV hVc hVi hw₀V,
    hlim.eventually (o.eventually_sign_mul_det_pos planeOrientation x₀)] with w hwV hloc hsign
  set x := G w
  have hxx : x ∈ (Manifold.planarChart I x).source := mem_source x
  obtain ⟨W, hW, hwW, -, hWs, hWc, hWi⟩ := exists_isOpen_reading hU hc hi (hVU hwV) hxx
  -- the change of planar charts
  set Ψ := Manifold.planarChart I x
  set Ψ₀ := Manifold.planarChart I x₀
  have hτ : Complex.localSign (fun v => Ψ₀ (G v)) w =
      Complex.localSign (Ψ₀ ∘ Ψ.symm) (Ψ x) * Complex.localSign (fun v => Ψ (G v)) w := by
    have e : (fun v => Ψ₀ (G v)) =ᶠ[𝓝 w] (Ψ₀ ∘ Ψ.symm) ∘ fun v => Ψ (G v) := by
      filter_upwards [hW.mem_nhds hwW] with v hv
      show Ψ₀ _ = Ψ₀ (Ψ.symm (Ψ _))
      rw [Ψ.left_inv (hWs v hv)]
    rw [Complex.localSign_congr e]
    exact Complex.localSign_comp hW hWc hWi (Ψ.symm.trans Ψ₀).open_source
      (Ψ.symm.trans Ψ₀).continuousOn (Ψ.symm.trans Ψ₀).injOn hwW
      ⟨Ψ.map_source hxx, by
        show Ψ.symm (Ψ x) ∈ Ψ₀.source
        rw [Ψ.left_inv hxx]
        exact hVs w hwV⟩
  have hJ := Manifold.localSign_planarChart_mul_det_pos hxx (hVs w hwV)
  show o.sign planeOrientation x * Complex.localSign (fun v => Ψ (G v)) w =
    o.sign planeOrientation x₀ * Complex.localSign (fun v => Ψ₀ (G v)) w₀
  rw [← hloc, hτ]
  rcases sign_eq_one_or o x with a | a <;> rcases sign_eq_one_or o x₀ with b | b <;>
    rcases Complex.localSign_eq_one_or (Ψ₀ ∘ Ψ.symm) (Ψ x) with c | c <;>
    simp only [a, b, c, Ψ, Ψ₀] at hsign hJ ⊢ <;> linarith

/-- **The sign is constant on connected open sets.** -/
theorem mapSign_eq (hU : IsOpen U) (hp : IsPreconnected U) (hc : ContinuousOn G U)
    (hi : InjOn G U) {w w' : ℂ} (hw : w ∈ U) (hw' : w' ∈ U) : mapSign o G w = mapSign o G w' :=
  hp.induction₂ (fun a b => mapSign o G a = mapSign o G b)
    (fun _ ha => mem_nhdsWithin_of_mem_nhds
      ((eventually_mapSign_eq hU hc hi ha).mono fun _ h => h.symm))
    (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h => h.symm) hw hw'

/-- **A change of parameters** multiplies the sign by its own local sign. -/
theorem mapSign_comp (hU : IsOpen U) (hc : ContinuousOn G U) (hi : InjOn G U) {κ : ℂ → ℂ}
    {V : Set ℂ} (hV : IsOpen V) (hκ : ContinuousOn κ V) (hκi : InjOn κ V) {w : ℂ} (hw : w ∈ V)
    (hκw : κ w ∈ U) : mapSign o (G ∘ κ) w = mapSign o G (κ w) * Complex.localSign κ w := by
  obtain ⟨W, hW, hwW, -, -, hWc, hWi⟩ :=
    exists_isOpen_reading hU hc hi hκw (mem_source (I := I) (G (κ w)))
  have h := Complex.localSign_comp hV hκ hκi hW hWc hWi hw hwW
  show o.sign planeOrientation (G (κ w)) *
    Complex.localSign ((fun v => Manifold.planarChart I (G (κ w)) (G v)) ∘ κ) w = _
  rw [h, mapSign, mul_assoc]

end Checks.MapSign

end
