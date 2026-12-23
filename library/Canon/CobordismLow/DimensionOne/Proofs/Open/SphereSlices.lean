import Canon.CobordismLow.DimensionOne.Proofs.Open.SmoothArc
import Canon.CobordismLow.DimensionOne.Proofs.Open.SphereWindow

/-!
# The inverse of the parameter on the paths of one list

The open parts of the paths of one list over all boundary points form an open part of the sphere
in coordinates.  The parameter is injective on it over each point, and its inverse is smooth.

## Main definitions

* `CobordismLow.DimensionOne.IsListInverse`: an inverse of the parameter on the paths of a list.

## Main results

* `CobordismLow.DimensionOne.IsSphereShrinking.exists_isListInverse`: each list has an inverse.
-/

open CategoryTheory Simplicial Set Filter Topology Canon.Bordism

namespace CobordismLow.DimensionOne

variable {d : Index} {l : ℕ} {D D' : IntervalData (BoundaryPoints (l + 1)) (d.2.unop 0).len}
  {σw σs : (∂Δ[l + 1] : SSet.{0}) ⟶ openBord.obj d}
  {τ : (Δ[l + 1] : SSet.{0}) ⟶ nerve (Lists.Family d.1 (d.2.unop 0).len)} {N : ℕ}

/-- A list of a simplex over the sphere of small radius is not empty. -/
theorem length_pos_of_mem_lists (w : σs ≫ toListBord.app d = ∂Δ[l + 1].ι ≫ τ) {β : Fin d.1}
    {c : List (Lists.Pt (d.2.unop 0).len)} (hc : c ∈ ((simplexFunctor τ).obj 0).lists β) :
    0 < c.length :=
  List.length_pos_of_ne_nil fun e ↦
    ((mem_lists_crossingFamily (k := fun i ↦ (d.2.unop i).len) (hasNoCompactPiece_sphereFace σs 0)
      _ (stdSimplex.vertex 0)).1 (map_spherePt_mem_lists w 0 _ hc)).1.1 (by rw [e]; rfl)

/-- In coordinates a component of a member over the boundary is one of the member. -/
theorem mem_connectedComponentIn_sphereCoords_iff
    (hN : ∀ q ∈ sphereTotal σw, ∀ j, N ≤ j → q.1.1 j = 0) {f : Fin (l + 2)}
    {t : Canon.TopologicalSimplex l} {e₀ : Canon.Bordism.Ambient 1}
    (he₀ : e₀ ∈ memberAt (sphereFace σw f).family t) {y : (Fin N → ℝ) × (Fin 1 → ℝ)} :
    y ∈ connectedComponentIn {y | (y, facePoint f t) ∈ sphereCoords σw N} (projLinear 1 N e₀) ↔
      inclLinear 1 N y ∈ connectedComponentIn (memberAt (sphereFace σw f).family t) e₀ := by
  set M := memberAt (sphereFace σw f).family t
  set S := {y | (y, facePoint f t) ∈ sphereCoords σw N}
  have hN' : ∀ p ∈ (sphereFace σw f).family.total, ∀ j, N ≤ j → p.1.1 j = 0 := fun p hp j hj ↦
    hN _ (mem_sphereTotal_facePoint_iff.2 hp) j hj
  have hback : ∀ e ∈ M, inclLinear 1 N (projLinear 1 N e) = e := fun e he ↦
    inclLinear_projLinear_of_mem hN' (p := (e, t)) he
  have hSM : ∀ {y}, y ∈ S ↔ inclLinear 1 N y ∈ M := fun {y} ↦ mem_sphereTotal_facePoint_iff
  have he₀' : projLinear 1 N e₀ ∈ S := hSM.2 (by rwa [hback e₀ he₀])
  constructor
  · intro hy
    refine (isPreconnected_connectedComponentIn.image _ (inclLinear 1 N).continuous.continuousOn
      ).subset_connectedComponentIn ⟨_, mem_connectedComponentIn he₀', hback e₀ he₀⟩ ?_ ⟨y, hy, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hSM.1 (connectedComponentIn_subset _ _ hz)
  · intro hy
    refine (isPreconnected_connectedComponentIn.image _ (projLinear 1 N).continuous.continuousOn
      ).subset_connectedComponentIn ⟨e₀, mem_connectedComponentIn he₀, rfl⟩ ?_
      ⟨_, hy, projLinear_inclLinear y⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hSM.2 (by rw [hback z (connectedComponentIn_subset _ _ hz)]; exact
      connectedComponentIn_subset _ _ hz)

variable (D D' σw σs τ)

/-- An inverse, on an open set of values, of a parameter on the open paths of one list in the
window. -/
structure IsListInverse (h : ((Fin N → ℝ) × (Fin 1 → ℝ)) × BoundaryPoints (l + 1) → ℝ)
    (β : Fin d.1) (c : List (Lists.Pt (d.2.unop 0).len)) (O : Set (ℝ × BoundaryPoints (l + 1)))
    (Γ : ℝ × BoundaryPoints (l + 1) → (Fin N → ℝ) × (Fin 1 → ℝ)) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen O
  /-- The inverse is smooth along the fibres. -/
  smooth : IsSmoothAlongFibres Γ O
  /-- Its values are coordinates of points of the bordisms. -/
  coords : ∀ q ∈ O, (Γ q, q.2) ∈ sphereCoords σw N
  /-- Its values lie in the window. -/
  window : ∀ q ∈ O, (Γ q).2 0 ∈ Icc (windowStart D D' q.2) (windowEnd D D' q.2)
  /-- It is a right inverse of the function. -/
  apply_eq : ∀ q ∈ O, h (Γ q, q.2) = q.1
  /-- Its velocity is the field, normalised by the growth of the function. -/
  hasDerivAt : ∀ q ∈ O, HasDerivAt (fun u ↦ Γ (u, q.2))
    ((fibreDeriv h (Γ q, q.2) (sphereField σw N (Γ q, q.2)))⁻¹ • sphereField σw N (Γ q, q.2)) q.1
  /-- It is defined on the inner values of every path of the list and returns the path there. -/
  mem : ∀ {f t γ x₀ x₁ x}, IsListPath D D' σw σs τ h β c f t γ x₀ x₁ x → ∀ z ∈ Ioo x₀ x₁,
    (h (projLinear 1 N (γ z), facePoint f t), facePoint f t) ∈ O ∧
      Γ (h (projLinear 1 N (γ z), facePoint f t), facePoint f t) = projLinear 1 N (γ z)
  /-- Over the parameter of a path its domain has only values of the function on it. -/
  exists_eq : ∀ {f t γ x₀ x₁ x}, IsListPath D D' σw σs τ h β c f t γ x₀ x₁ x →
    ∀ {u}, (u, facePoint f t) ∈ O →
      ∃ z ∈ Ioo x₀ x₁, h (projLinear 1 N (γ z), facePoint f t) = u

variable {D D' σw σs τ} {h : ((Fin N → ℝ) × (Fin 1 → ℝ)) × BoundaryPoints (l + 1) → ℝ}
  {β : Fin d.1} {c : List (Lists.Pt (d.2.unop 0).len)} {f : Fin (l + 2)}
  {t : Canon.TopologicalSimplex l} {γ : ℝ → Canon.Bordism.Ambient 1} {x₀ x₁ : ℝ}
  {x : Fin c.length → ℝ}

namespace IsListPath

/-- The times of a path in the band of small radius form an interval with the crossings, and its
ends are outside the band. -/
theorem band (hx : IsListPath D D' σw σs τ h β c f t γ x₀ x₁ x)
    (H : IsSphereShrinking σw σs D D') :
    OrdConnected (Icc x₀ x₁ ∩ (fun z ↦ (γ z).2 0) ⁻¹' timeBand D' (facePoint f t)) ∧
      (∀ j, x j ∈ Icc x₀ x₁ ∩ (fun z ↦ (γ z).2 0) ⁻¹' timeBand D' (facePoint f t)) ∧
      (γ x₀).2 0 ∉ timeBand D' (facePoint f t) ∧ (γ x₁).2 0 ∉ timeBand D' (facePoint f t) := by
  have hr := H.radius_lt (facePoint f t)
  have hr' := D'.radius_pos (facePoint f t)
  obtain ⟨⟨-, hlo⟩, hhi, -⟩ := H.window_lt (facePoint f t)
  have hmono := fun j ↦ D'.monotone_centre (facePoint f t) (Fin.zero_le j)
  have hmono' := fun j ↦ D'.monotone_centre (facePoint f t) (Fin.le_last j)
  have hle : windowStart D D' (facePoint f t) ≤ windowEnd D D' (facePoint f t) :=
    H.windowStart_le _
  have hout : ∀ e, (e = windowStart D D' (facePoint f t) ∨ e = windowEnd D D' (facePoint f t)) →
      e ∉ timeBand D' (facePoint f t) := by
    rintro e he ⟨h₁, h₂⟩
    rw [H.centre_eq] at h₁ h₂
    rcases he with rfl | rfl <;> linarith
  refine ⟨ordConnected_time_preimage _ isPreconnected_Icc hx.isFramingPath ?_ ?_,
    fun j ↦ ⟨Ioo_subset_Icc_self (hx.mem_Ioo j), ?_⟩, hout _ hx.end₀, hout _ hx.end₁⟩
  · rw [H.intervals_wide, IntervalData.grid_hi, H.centre_eq]
    linarith
  · rw [H.intervals_wide, IntervalData.grid_lo, H.centre_eq]
    linarith
  · show (γ (x j)).2 0 ∈ timeBand D' _
    rw [hx.pos, H.time_carriedPos]
    exact ⟨by linarith [hmono c[j].1.1], by linarith [hmono' c[j].1.1]⟩

/-- The open path is the component of its first crossing in the open window, in coordinates. -/
theorem exists_projLinear_eq_iff (hx : IsListPath D D' σw σs τ h β c f t γ x₀ x₁ x)
    (hN : ∀ q ∈ sphereTotal σw, ∀ j, N ≤ j → q.1.1 j = 0) (hlen : 0 < c.length)
    {e : (Fin N → ℝ) × (Fin 1 → ℝ)} :
    (∃ z ∈ Ioo x₀ x₁, projLinear 1 N (γ z) = e) ↔
      e.2 0 ∈ Ioo (windowStart D D' (facePoint f t)) (windowEnd D D' (facePoint f t)) ∧
        (e, facePoint f t) ∈ sphereCoords σw N ∧ e ∈ connectedComponentIn
          {y | (y, facePoint f t) ∈ sphereCoords σw N}
          (projLinear 1 N (carriedPos σs τ f t c[(⟨0, hlen⟩ : Fin c.length)])) := by
  have hN' : ∀ p ∈ (sphereFace σw f).family.total, ∀ j, N ≤ j → p.1.1 j = 0 := fun p hp j hj ↦
    hN _ (mem_sphereTotal_facePoint_iff.2 hp) j hj
  have he₀ : carriedPos σs τ f t c[(⟨0, hlen⟩ : Fin c.length)] ∈
      memberAt (sphereFace σw f).family t :=
    hx.pos ⟨0, hlen⟩ ▸ hx.isFramingPath.mem (Ioo_subset_Icc_self (hx.mem_Ioo _))
  have himg := hx.image_eq _ (List.getElem_mem hlen)
  rw [mem_connectedComponentIn_sphereCoords_iff hN he₀]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' := Ioo_subset_Icc_self hz
    refine ⟨hx.inner z hz, (hasDerivWithinAt_projLinear hN hx.isFramingPath hz').1, ?_⟩
    rw [inclLinear_projLinear_of_mem hN' (hx.isFramingPath.mem hz')]
    exact (himg.subset (mem_image_of_mem γ hz')).1
  · rintro ⟨⟨hlo, hhi⟩, -, he⟩
    obtain ⟨z, hz, hze⟩ := himg.symm.subset ⟨he, show e.2 0 ∈ Icc _ _ from ⟨hlo.le, hhi.le⟩⟩
    have ht : (γ z).2 0 = e.2 0 := by rw [hze]; rfl
    refine ⟨z, ⟨hz.1.lt_of_ne ?_, hz.2.lt_of_ne ?_⟩, by rw [hze, projLinear_inclLinear]⟩
    · rintro rfl
      rcases hx.end₀ with h | h <;> rw [h] at ht
      exacts [hlo.ne ht, hhi.ne ht.symm]
    · rintro rfl
      rcases hx.end₁ with h | h <;> rw [h] at ht
      exacts [hlo.ne ht, hhi.ne ht.symm]

/-- The time of a point of the inverse on a path. -/
theorem time_inverse {O : Set (ℝ × BoundaryPoints (l + 1))}
    {Γ : ℝ × BoundaryPoints (l + 1) → (Fin N → ℝ) × (Fin 1 → ℝ)}
    (hx : IsListPath D D' σw σs τ h β c f t γ x₀ x₁ x)
    (I : IsListInverse D D' σw σs τ h β c O Γ) {z : ℝ} (hz : z ∈ Ioo x₀ x₁) :
    (Γ (h (projLinear 1 N (γ z), facePoint f t), facePoint f t)).2 0 = (γ z).2 0 := by
  rw [(I.mem hx z hz).2]
  rfl

end IsListPath

namespace IsSphereShrinking

variable (H : IsSphereShrinking σw σs D D') (w : σs ≫ toListBord.app d = ∂Δ[l + 1].ι ≫ τ)
  (hN : ∀ q ∈ sphereTotal σw, ∀ j, N ≤ j → q.1.1 j = 0)
  (hh : IsSmoothAlongFibres h univ)
  (hpos : ∀ q ∈ sphereCoords σw N,
    q.1.2 0 ∈ Icc (windowStart D D' q.2) (windowEnd D D' q.2) →
      0 < fibreDeriv h q (sphereField σw N q))
  (hc : c ∈ ((simplexFunctor τ).obj 0).lists β)

include H w hN hh hpos hc

/-- Each list has a path over each boundary point. -/
theorem exists_isListPath_boundary (s : BoundaryPoints (l + 1)) :
    ∃ f t γ x₀ x₁ x, facePoint f t = s ∧ IsListPath D D' σw σs τ h β c f t γ x₀ x₁ x := by
  obtain ⟨f, t, e⟩ := exists_facePoint_eq s
  obtain ⟨γ, x₀, x₁, x, hx⟩ := H.exists_isListPath w hN hh hpos hc f t
  exact ⟨f, t, γ, x₀, x₁, x, e, hx⟩

/-- Each list has an inverse of the parameter on its paths, for a crossing chosen continuously
in the boundary point. -/
theorem exists_isListInverse (hS : IsTangentField (sphereCoords σw N) (sphereField σw N))
    (hlen : 0 < c.length) (y : C(BoundaryPoints (l + 1), (Fin N → ℝ) × (Fin 1 → ℝ)))
    (hy : ∀ f t, y (facePoint f t) =
      projLinear 1 N (carriedPos σs τ f t c[(⟨0, hlen⟩ : Fin c.length)])) :
    ∃ O Γ, IsListInverse D D' σw σs τ h β c O Γ := by
  obtain ⟨U, hU, hUS⟩ := hS.exists_isOpen_connectedComponent y fun s ↦ by
    obtain ⟨f, t, γ, x₀, x₁, x, rfl, hx⟩ := H.exists_isListPath_boundary w hN hh hpos hc s
    rw [hy, ← hx.pos]
    exact (hasDerivWithinAt_projLinear hN hx.isFramingPath
      (Ioo_subset_Icc_self (hx.mem_Ioo _))).1
  set Wd : Set (((Fin N → ℝ) × (Fin 1 → ℝ)) × BoundaryPoints (l + 1)) :=
    {q | windowStart D D' q.2 < q.1.2 0 ∧ q.1.2 0 < windowEnd D D' q.2}
  have htimec : Continuous fun q : ((Fin N → ℝ) × (Fin 1 → ℝ)) × BoundaryPoints (l + 1) ↦
      q.1.2 0 := by fun_prop
  have hWd : IsOpen Wd :=
    (isOpen_lt ((windowStart D D').continuous.comp continuous_snd) htimec).inter
      (isOpen_lt htimec ((windowEnd D D').continuous.comp continuous_snd))
  set G := (U ∩ Wd) ∩ sphereCoords σw N with hGdef
  have hG : ∀ {f t γ x₀ x₁ x}, IsListPath D D' σw σs τ h β c f t γ x₀ x₁ x →
      ∀ {e}, (e, facePoint f t) ∈ G ↔ ∃ z ∈ Ioo x₀ x₁, projLinear 1 N (γ z) = e := by
    intro f t γ x₀ x₁ x hx e
    rw [hx.exists_projLinear_eq_iff hN hlen, ← hy, hGdef, inter_right_comm, hUS]
    exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ ↦ ⟨h₃, h₁, h₂⟩, fun ⟨h₃, h₁, h₂⟩ ↦ ⟨⟨h₁, h₂⟩, h₃⟩⟩
  obtain ⟨hO, Γ, hΓ, hΓh, hΓd⟩ := hS.exists_smooth_inverse (G := G) hh (hU.inter hWd) hGdef.symm
    (fun q hq ↦ hpos q hq.2 ⟨hq.1.2.1.le, hq.1.2.2.le⟩) (by
      rintro ⟨e, s⟩ he ⟨e', s'⟩ he' heq
      obtain ⟨h₁, rfl : s = s'⟩ := Prod.ext_iff.1 heq
      obtain ⟨f, t, γ, x₀, x₁, x, rfl, hx⟩ := H.exists_isListPath_boundary w hN hh hpos hc s
      obtain ⟨z, hz, rfl⟩ := (hG hx).1 he
      obtain ⟨z', hz', rfl⟩ := (hG hx).1 he'
      rw [hx.increasing.injOn (Ioo_subset_Icc_self hz) (Ioo_subset_Icc_self hz') h₁])
  refine ⟨_, Γ, hO, hΓ, ?_, ?_, ?_, ?_, fun {f t γ x₀ x₁ x} hx z hz ↦ ?_,
    fun {f t γ x₀ x₁ x} hx {u} hu ↦ ?_⟩
  · rintro _ ⟨⟨e, s⟩, he, rfl⟩
    show (Γ (h (e, s), s), s) ∈ _
    rw [hΓh (e, s) he]
    exact he.2
  · rintro _ ⟨⟨e, s⟩, he, rfl⟩
    show (Γ (h (e, s), s)).2 0 ∈ _
    rw [hΓh (e, s) he]
    exact ⟨he.1.2.1.le, he.1.2.2.le⟩
  · rintro _ ⟨⟨e, s⟩, he, rfl⟩
    show h (Γ (h (e, s), s), s) = h (e, s)
    rw [hΓh (e, s) he]
  · rintro _ ⟨⟨e, s⟩, he, rfl⟩
    dsimp only
    rw [hΓh (e, s) he]
    exact hΓd (e, s) he
  · have hm := (hG hx).2 ⟨z, hz, rfl⟩
    exact ⟨mem_image_of_mem (fun q ↦ (h q, q.2)) hm, hΓh _ hm⟩
  · obtain ⟨⟨e, s⟩, he, heq⟩ := hu
    obtain ⟨rfl, rfl : s = facePoint f t⟩ := Prod.ext_iff.1 heq
    obtain ⟨z, hz, rfl⟩ := (hG hx).1 he
    exact ⟨z, hz, rfl⟩

end IsSphereShrinking

/-- The values of the inverse over each point form an interval. -/
theorem IsListInverse.ordConnected {O : Set (ℝ × BoundaryPoints (l + 1))}
    {Γ : ℝ × BoundaryPoints (l + 1) → (Fin N → ℝ) × (Fin 1 → ℝ)}
    (I : IsListInverse D D' σw σs τ h β c O Γ)
    (hx : IsListPath D D' σw σs τ h β c f t γ x₀ x₁ x) :
    OrdConnected {u | (u, facePoint f t) ∈ O} := by
  refine ⟨fun u hu u' hu' v hv ↦ ?_⟩
  obtain ⟨z, hz, rfl⟩ := I.exists_eq hx hu
  obtain ⟨z', hz', rfl⟩ := I.exists_eq hx hu'
  obtain ⟨z'', hz'', rfl⟩ := intermediate_value_Icc
    ((hx.increasing.le_iff_le (Ioo_subset_Icc_self hz) (Ioo_subset_Icc_self hz')).1
      (hv.1.trans hv.2)) (hx.continuousOn.mono (Icc_subset_Icc hz.1.le hz'.2.le)) hv
  exact (I.mem hx z'' ⟨hz.1.trans_le hz''.1, hz''.2.trans_lt hz'.2⟩).1

end CobordismLow.DimensionOne
