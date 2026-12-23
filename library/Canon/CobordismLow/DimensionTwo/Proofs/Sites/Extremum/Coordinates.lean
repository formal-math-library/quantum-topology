import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Centre
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Critical
import Canon.Lemmas.CobordismLow.Sites.PlaneCoords

/-!
# Coordinates of the members about their centres

The coordinates of a point in the frame at the centre of its member, by orthogonal projection to
the plane of that frame, involve no choice.  A point of the plane has a point over it when the
coordinates have a section over the disc through it, starting at the centre, at whose points they
are immersive.  Such sections are unique, so the points over the plane form a map defined on an
open domain, smooth along fibres, and it depends on the member alone.

## Main definitions

* `CobordismLow.Sites.coordAt`, `CobordismLow.Sites.IsCoordSection`.
* `CobordismLow.Sites.coordDomain`, `CobordismLow.Sites.coordPoint`.

## Main results

* `CobordismLow.Sites.IsExtremum.exists_local_inverse`: near each point of the domain they are
  inverse to the coordinates of a form.
* `CobordismLow.Sites.IsExtremum.isOpen_coordDomain`, `isSmoothAlongFibres_coordPoint`.
* `CobordismLow.Sites.IsExtremum.coordPoint_piece`: the coordinates of a piece with the same
  members and centres are those of the family.
-/

open CategoryTheory Set Filter Function Metric Canon Canon.Bordism
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Opens (value)
open scoped Topology

noncomputable section

namespace CobordismLow.Sites

variable {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  (σ : StructuredFamily (fieldStructure labelType) m k a)

/-- A number of coordinates which the family uses at most. -/
def coordBound : ℕ := σ.family.isBordismFamily_total.exists_chart.choose

/-- The coordinates of the family vanish from that number on. -/
theorem apply_eq_zero_of_le {p : Point 2 a.len} (hp : p ∈ σ.family.total) {j : ℕ}
    (hj : coordBound σ ≤ j) : p.1.1 j = 0 :=
  σ.family.isBordismFamily_total.exists_chart.choose_spec.1 p hp j hj

/-- The frame and the label at the centre. -/
def centreValue (s : Canon.TopologicalSimplex a.len) : (Fin 2 → Ambient 2) × (ℝ × ℝ) :=
  open Classical in
  if h : (centre σ s, s) ∈ σ.family.total then value σ ⟨_, h⟩ else 0

/-- The coordinates in the frame at the centre of the projection to its plane. -/
def centreCoords (s : Canon.TopologicalSimplex a.len) :
    (Fin (coordBound σ) → ℝ) × (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  planeCoords fun i ↦ projLinear 2 (coordBound σ) ((centreValue σ s).1 i)

/-- The value at a centre in the family. -/
theorem centreValue_eq {s : Canon.TopologicalSimplex a.len}
    (h : (centre σ s, s) ∈ σ.family.total) : centreValue σ s = value σ ⟨_, h⟩ :=
  dif_pos h

/-- The coordinates of a point about the centre. -/
def coordAt (s : Canon.TopologicalSimplex a.len) (e : Ambient 2) : Fin 2 → ℝ :=
  centreCoords σ s (projLinear 2 (coordBound σ) e - projLinear 2 (coordBound σ) (centre σ s))

/-- A section of the coordinates over a disc, starting at the centre, through points where they
are immersive. -/
structure IsCoordSection (s : Canon.TopologicalSimplex a.len) (r : ℝ)
    (g : (Fin 2 → ℝ) → Ambient 2) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn g (closedBall 0 r)
  /-- It starts at the centre. -/
  apply_zero : g 0 = centre σ s
  /-- It lies in the member. -/
  mem : ∀ y ∈ closedBall (0 : Fin 2 → ℝ) r, (g y, s) ∈ σ.family.total
  /-- It is a section. -/
  coordAt_eq : ∀ y ∈ closedBall (0 : Fin 2 → ℝ) r, coordAt σ s (g y) = y
  /-- The coordinates are immersive at its points. -/
  immersive : ∀ y ∈ closedBall (0 : Fin 2 → ℝ) r, ∀ v ∈ verticalTangent σ.family.total (g y, s),
    centreCoords σ s (projLinear 2 (coordBound σ) v) = 0 → v = 0

/-- The points of the plane with a point over them. -/
def coordDomain : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) :=
  {q | ∃ g, IsCoordSection σ q.2 ‖q.1‖ g}

/-- The point over a point of the plane. -/
def coordPoint (q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) : Ambient 2 :=
  Classical.epsilon fun e ↦ ∃ g, IsCoordSection σ q.2 ‖q.1‖ g ∧ g q.1 = e

variable {σ} {ε : ℝ}

/-- A point of the family in its coordinates. -/
theorem inclLinear_projLinear_coordBound {e : Ambient 2} {s : Canon.TopologicalSimplex a.len}
    (h : (e, s) ∈ σ.family.total) :
    inclLinear 2 (coordBound σ) (projLinear 2 (coordBound σ) e) = e := by
  have := inclPoint_projLinear (p := ((e, s) : Point 2 a.len))
    fun j hj ↦ apply_eq_zero_of_le σ h hj
  rw [inclPoint_eq] at this
  exact congrArg Prod.fst this

/-- A tangent vector in the coordinates. -/
theorem inclLinear_projLinear_of_mem_tangent {e v : Ambient 2}
    {s : Canon.TopologicalSimplex a.len} (h : (e, s) ∈ σ.family.total)
    (hv : v ∈ verticalTangent σ.family.total (e, s)) :
    inclLinear 2 (coordBound σ) (projLinear 2 (coordBound σ) v) = v := by
  have he := inclPoint_projLinear (p := ((e, s) : Point 2 a.len))
    fun j hj ↦ apply_eq_zero_of_le σ h hj
  rw [← he, verticalTangent_inclPoint fun p hp j hj ↦ apply_eq_zero_of_le σ hp hj] at hv
  obtain ⟨w, -, rfl⟩ := hv
  exact congrArg (inclLinear 2 _) (projLinear_inclLinear w)

/-- A smaller disc has a section too. -/
theorem IsCoordSection.mono {s : Canon.TopologicalSimplex a.len} {r r' : ℝ}
    {g : (Fin 2 → ℝ) → Ambient 2} (h : IsCoordSection σ s r g) (hr : r' ≤ r) :
    IsCoordSection σ s r' g :=
  ⟨h.continuousOn.mono (closedBall_subset_closedBall hr), h.apply_zero,
    fun y hy ↦ h.mem y (closedBall_subset_closedBall hr hy),
    fun y hy ↦ h.coordAt_eq y (closedBall_subset_closedBall hr hy),
    fun y hy ↦ h.immersive y (closedBall_subset_closedBall hr hy)⟩

/-- The domain is star-shaped. -/
theorem smul_mem_coordDomain {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len}
    (h : q ∈ coordDomain σ) {r : ℝ} (hr : |r| ≤ 1) : (r • q.1, q.2) ∈ coordDomain σ := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, hg.mono ?_⟩
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) hr

/-- The frame at the centre is that of the family, independent in its coordinates. -/
theorem IsExtremum.centreValue_fst (hσ : IsExtremum σ ε) (s : Canon.TopologicalSimplex a.len) :
    LinearIndependent ℝ (fun i ↦ projLinear 2 (coordBound σ) ((centreValue σ s).1 i)) ∧
      Submodule.span ℝ (range (centreValue σ s).1) =
        verticalTangent σ.family.total (centre σ s, s) := by
  have hmem := (hσ.isCentre_centre s).1
  rw [centreValue_eq σ hmem]
  have hadm := (σ.str : TangentField labelType σ.family.total).isAdmissible ⟨_, hmem⟩
  refine ⟨?_, Slices.span_frame_eq σ ⟨_, hmem⟩⟩
  refine LinearIndependent.of_comp (inclLinear 2 (coordBound σ)).toLinearMap ?_
  have he : (inclLinear 2 (coordBound σ)).toLinearMap ∘ (fun i ↦ projLinear 2 (coordBound σ)
      ((value σ ⟨_, hmem⟩).1 i)) = (value σ ⟨_, hmem⟩).1 :=
    funext fun i ↦ inclLinear_projLinear_of_mem_tangent hmem (hadm.2 i)
  rw [he]
  exact hadm.1

/-- The coordinates in the frame at the centre move continuously. -/
theorem IsExtremum.continuous_centreCoords (hσ : IsExtremum σ ε) :
    Continuous (centreCoords σ) := by
  have hval : Continuous fun s ↦ (centreValue σ s).1 := by
    have hc : Continuous fun s ↦ value σ ⟨(centre σ s, s), (hσ.isCentre_centre s).1⟩ :=
      (σ.str : TangentField labelType σ.family.total).continuous_value.comp
        ((hσ.continuous_centre.prodMk continuous_id).subtype_mk _)
    exact (continuous_fst.comp hc).congr fun s ↦
      congrArg Prod.fst (centreValue_eq σ (hσ.isCentre_centre s).1).symm
  refine continuous_iff_continuousAt.2 fun s ↦ ?_
  exact (continuousAt_planeCoords (hσ.centreValue_fst s).1).comp
    (f := fun s i ↦ projLinear 2 (coordBound σ) ((centreValue σ s).1 i))
    (continuous_pi fun i ↦ (projLinear 2 _).continuous.comp
      ((continuous_apply i).comp hval)).continuousAt

/-- The origin has the centre over it. -/
theorem IsExtremum.isCoordSection_zero (hσ : IsExtremum σ ε)
    (s : Canon.TopologicalSimplex a.len) : IsCoordSection σ s 0 fun _ ↦ centre σ s where
  continuousOn := continuousOn_const
  apply_zero := rfl
  mem _ _ := (hσ.isCentre_centre s).1
  coordAt_eq y hy := by
    obtain rfl : y = 0 := by simpa using hy
    simp [coordAt]
  immersive _ _ v hv h0 := by
    rw [← (hσ.centreValue_fst s).2] at hv
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
    have h1 := planeCoords_combination (hσ.centreValue_fst s).1 c
    rw [← hc] at h0 ⊢
    simp only [centreCoords, map_sum, map_smul] at h0
    rw [map_sum] at h1
    simp only [map_smul] at h1
    rw [h0] at h1
    simp [← h1]

/-- The origin is in the domain. -/
theorem IsExtremum.zero_mem_coordDomain (hσ : IsExtremum σ ε)
    (s : Canon.TopologicalSimplex a.len) : ((0 : Fin 2 → ℝ), s) ∈ coordDomain σ :=
  ⟨_, by simpa using hσ.isCoordSection_zero s⟩

section Patch

variable {N : ℕ} {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
  {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)}

variable (σ φ) in
/-- A point of a patch in the coordinates about the centre. -/
def coordRead (q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) : Fin 2 → ℝ :=
  coordAt σ q.2 (inclLinear 2 N (φ q))

variable (hσ : IsExtremum σ ε) (h : IsPatchOf σ.family.total univ dom φ)
include hσ h

/-- The coordinates are smooth on a patch. -/
theorem IsExtremum.isSmoothAlongFibres_coordRead :
    IsSmoothAlongFibres (coordRead σ φ) dom := by
  let L : (Fin N → ℝ) × (Fin 2 → ℝ) →L[ℝ] (Fin (coordBound σ) → ℝ) × (Fin 2 → ℝ) :=
    (projLinear 2 (coordBound σ)).comp (inclLinear 2 N)
  have hg : IsSmoothAlongFibres
      (fun z : ((Fin (coordBound σ) → ℝ) × (Fin 2 → ℝ)) × Canon.TopologicalSimplex a.len ↦
        centreCoords σ z.2 (z.1 - projLinear 2 (coordBound σ) (centre σ z.2))) univ :=
    IsSmoothAlongFibres.of_contDiff_param
      (g := fun x : ((Fin (coordBound σ) → ℝ) × (Fin 2 → ℝ)) ×
        (((Fin (coordBound σ) → ℝ) × (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) ×
          ((Fin (coordBound σ) → ℝ) × (Fin 2 → ℝ))) ↦ x.2.1 (x.1 - x.2.2))
      (by fun_prop) (hσ.continuous_centreCoords.prodMk
        ((projLinear 2 _).continuous.comp hσ.continuous_centre)) univ
  exact hg.comp (h.smooth.comp_left L) h.isOpen isOpen_univ (mapsTo_univ _ _)

omit hσ in
/-- The derivative of the coordinates along a patch. -/
theorem fibreDeriv_coordRead {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len}
    (hq : q ∈ dom) (v : Fin 2 → ℝ) : fibreDeriv (coordRead σ φ) q v =
      centreCoords σ q.2
        (projLinear 2 (coordBound σ) (inclLinear 2 N (fibreDeriv φ q v))) := by
  let L : (Fin N → ℝ) × (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ :=
    (centreCoords σ q.2).comp ((projLinear 2 (coordBound σ)).comp (inclLinear 2 N))
  have hd : HasFDerivAt (fun x ↦ coordRead σ φ (x, q.2)) (L.comp (fibreDeriv φ q)) q.1 := by
    have h₁ := (L.hasFDerivAt.comp q.1 (h.smooth.hasFDerivAt hq)).sub_const
      (centreCoords σ q.2 (projLinear 2 (coordBound σ) (centre σ q.2)))
    refine h₁.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
    simp [coordRead, coordAt, L, map_sub]
  exact congrArg (fun A : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ ↦ A v) hd.fderiv

omit hσ in
/-- Over a section of the coordinates the coordinates of the patch are a local homeomorphism. -/
theorem injective_fibreDeriv_coordRead {s : Canon.TopologicalSimplex a.len} {r : ℝ}
    {g : (Fin 2 → ℝ) → Ambient 2} (hg : IsCoordSection σ s r g) {y x : Fin 2 → ℝ}
    (hy : y ∈ closedBall (0 : Fin 2 → ℝ) r) (hx : (x, s) ∈ dom)
    (he : inclLinear 2 N (φ (x, s)) = g y) :
    Injective (fibreDeriv (coordRead σ φ) (x, s)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  rw [fibreDeriv_coordRead h hx] at hv
  have hmem : inclLinear 2 N (fibreDeriv φ (x, s) v) ∈ verticalTangent σ.family.total (g y, s) := by
    rw [← he, ← inclPoint_eq (φ (x, s), s), h.verticalTangent_eq hx]
    exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ v)
  have h0 := hg.immersive y hy _ hmem hv
  refine (injective_iff_map_eq_zero _).1 (h.injective_fibreDeriv _ hx) v ?_
  rw [← projLinear_inclLinear (fibreDeriv φ (x, s) v), h0, map_zero]

omit hσ in
/-- A section of the coordinates is continuous in a patch. -/
theorem exists_section_param {s : Canon.TopologicalSimplex a.len} {r : ℝ}
    {g : (Fin 2 → ℝ) → Ambient 2} (hg : IsCoordSection σ s r g) :
    ∃ γ : (Fin 2 → ℝ) → Fin 2 → ℝ, ContinuousOn γ (closedBall 0 r) ∧
      ∀ y ∈ closedBall (0 : Fin 2 → ℝ) r, (γ y, s) ∈ dom ∧
        inclLinear 2 N (φ (γ y, s)) = g y := by
  classical
  have hex : ∀ y, ∃ x, y ∈ closedBall (0 : Fin 2 → ℝ) r →
      (x, s) ∈ dom ∧ inclLinear 2 N (φ (x, s)) = g y := fun y ↦ by
    by_cases hy : y ∈ closedBall (0 : Fin 2 → ℝ) r
    · obtain ⟨x, hx⟩ := exists_param h (hg.mem y hy)
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨0, fun h' ↦ absurd h' hy⟩
  choose γ hγ using hex
  refine ⟨γ, fun y hy ↦ tendsto_def.2 fun O hO ↦ ?_, hγ⟩
  obtain ⟨hd, he⟩ := hγ y hy
  have hO' : {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len | q.1 ∈ O} ∈ 𝓝 (γ y, s) :=
    continuous_fst.continuousAt.preimage_mem_nhds hO
  have hev := h.eventually_exists σ.family.isBordismFamily_total hd hO'
  rw [inclPoint_eq] at hev
  simp only [he] at hev
  have hcg : ContinuousWithinAt (fun z ↦ ((g z, s) : Point 2 a.len)) (closedBall 0 r) y :=
    (hg.continuousOn y hy).prodMk continuousWithinAt_const
  filter_upwards [hcg.eventually hev, self_mem_nhdsWithin] with z hz hzr
  obtain ⟨⟨x, s'⟩, ⟨hqO, hqd⟩, hq⟩ := hz (hg.mem z hzr)
  simp only [inclPoint_eq, Prod.mk.injEq] at hq
  obtain ⟨hq, rfl⟩ := hq
  have : (x, s') = (γ z, s') := h.injOn hqd (hγ z hzr).1 (Prod.ext
    (LeftInverse.injective projLinear_inclLinear (hq.trans (hγ z hzr).2.symm)) rfl)
  show γ z ∈ O
  rw [show γ z = x from (Prod.ext_iff.1 this).1.symm]
  exact hqO

end Patch

/-- Two sections agree on their common disc. -/
theorem IsExtremum.eqOn_coordSection (hσ : IsExtremum σ ε) {s : Canon.TopologicalSimplex a.len}
    {r : ℝ} {g g' : (Fin 2 → ℝ) → Ambient 2} (hg : IsCoordSection σ s r g)
    (hg' : IsCoordSection σ s r g') : EqOn g g' (closedBall 0 r) := by
  obtain ⟨N, dom, φ, F, h, -, -, -⟩ := hσ.form
  obtain ⟨γ, hγc, hγ⟩ := exists_section_param h hg
  obtain ⟨γ', hγc', hγ'⟩ := exists_section_param h hg'
  rcases lt_or_ge r 0 with hr | hr
  · intro y hy
    simp [closedBall_eq_empty.2 hr] at hy
  have : PreconnectedSpace (closedBall (0 : Fin 2 → ℝ) r) :=
    Subtype.preconnectedSpace (convex_closedBall 0 r).isPreconnected
  set A : Set (closedBall (0 : Fin 2 → ℝ) r) := {y | γ y.1 = γ' y.1}
  have hclosed : IsClosed A := isClosed_eq (hγc.domRestrict) (hγc'.domRestrict)
  have hopen : IsOpen A := isOpen_iff_mem_nhds.2 fun y (hy : γ y.1 = γ' y.1) ↦ by
    obtain ⟨hd, he⟩ := hγ y.1 y.2
    obtain ⟨G, hGs, hGU, hG, -⟩ :=
      (hσ.isSmoothAlongFibres_coordRead h).exists_openPartialHomeomorph h.isOpen hd
        (LinearEquiv.ofInjectiveEndo _
          (injective_fibreDeriv_coordRead h hg y.2 hd he)).toContinuousLinearEquiv
        (ContinuousLinearMap.ext fun v ↦ rfl)
    have h₁ : ∀ᶠ z : closedBall (0 : Fin 2 → ℝ) r in 𝓝 y, (γ z.1, s) ∈ G.source :=
      (hγc.domRestrict.prodMk continuous_const).continuousAt.eventually
        (G.open_source.mem_nhds hGs)
    have h₂ : ∀ᶠ z : closedBall (0 : Fin 2 → ℝ) r in 𝓝 y, (γ' z.1, s) ∈ G.source := by
      refine (hγc'.domRestrict.prodMk continuous_const).continuousAt.eventually
        (G.open_source.mem_nhds ?_)
      show (γ' y.1, s) ∈ G.source
      rwa [← hy]
    filter_upwards [h₁, h₂] with z hz hz'
    have e : G (γ z.1, s) = G (γ' z.1, s) := by
      rw [hG _ hz, hG _ hz']
      refine Prod.ext ?_ rfl
      show coordAt σ s _ = coordAt σ s _
      rw [(hγ z.1 z.2).2, (hγ' z.1 z.2).2, hg.coordAt_eq _ z.2, hg'.coordAt_eq _ z.2]
    exact (Prod.ext_iff.1 (G.injOn hz hz' e)).1
  have h0 : (⟨0, mem_closedBall_self hr⟩ : closedBall (0 : Fin 2 → ℝ) r) ∈ A := by
    have e : inclLinear 2 N (φ (γ 0, s)) = inclLinear 2 N (φ (γ' 0, s)) := by
      rw [(hγ 0 (mem_closedBall_self hr)).2, (hγ' 0 (mem_closedBall_self hr)).2, hg.apply_zero,
        hg'.apply_zero]
    exact (Prod.ext_iff.1 (h.injOn (hγ 0 (mem_closedBall_self hr)).1
      (hγ' 0 (mem_closedBall_self hr)).1
      (Prod.ext (LeftInverse.injective projLinear_inclLinear e) rfl))).1
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨_, h0⟩
  intro y hy
  have hy' : γ y = γ' y := (huniv ▸ trivial : (⟨y, hy⟩ : closedBall (0 : Fin 2 → ℝ) r) ∈ A)
  rw [← (hγ y hy).2, hy', (hγ' y hy).2]

/-- A section gives the points over the plane. -/
theorem IsExtremum.coordPoint_eq (hσ : IsExtremum σ ε) {s : Canon.TopologicalSimplex a.len}
    {r : ℝ} {g : (Fin 2 → ℝ) → Ambient 2} (hg : IsCoordSection σ s r g) {y : Fin 2 → ℝ}
    (hy : y ∈ closedBall (0 : Fin 2 → ℝ) r) :
    (y, s) ∈ coordDomain σ ∧ coordPoint σ (y, s) = g y := by
  have hle : ‖y‖ ≤ r := mem_closedBall_zero_iff.1 hy
  obtain ⟨g', hg', he⟩ := Classical.epsilon_spec
    (p := fun e ↦ ∃ g', IsCoordSection σ s ‖y‖ g' ∧ g' y = e) ⟨_, g, hg.mono hle, rfl⟩
  refine ⟨⟨g, hg.mono hle⟩, ?_⟩
  show Classical.epsilon _ = _
  rw [← he]
  exact hσ.eqOn_coordSection hg' (hg.mono hle) (mem_closedBall_zero_iff.2 le_rfl)

/-- The point over the origin is the centre. -/
theorem IsExtremum.coordPoint_zero (hσ : IsExtremum σ ε) (s : Canon.TopologicalSimplex a.len) :
    coordPoint σ (0, s) = centre σ s :=
  (hσ.coordPoint_eq (hσ.isCoordSection_zero s) (mem_closedBall_self le_rfl)).2

/-- The points over the plane lie in the members, over their coordinates, where these are
immersive. -/
theorem IsExtremum.coordPoint_spec (hσ : IsExtremum σ ε)
    {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len} (hq : q ∈ coordDomain σ) :
    (coordPoint σ q, q.2) ∈ σ.family.total ∧ coordAt σ q.2 (coordPoint σ q) = q.1 ∧
      ∀ v ∈ verticalTangent σ.family.total (coordPoint σ q, q.2),
        centreCoords σ q.2 (projLinear 2 (coordBound σ) v) = 0 → v = 0 := by
  obtain ⟨g, hg⟩ := hq
  have hy : q.1 ∈ closedBall (0 : Fin 2 → ℝ) ‖q.1‖ := mem_closedBall_zero_iff.2 le_rfl
  rw [(hσ.coordPoint_eq hg hy).2]
  exact ⟨hg.mem _ hy, hg.coordAt_eq _ hy, hg.immersive _ hy⟩

/-- The points where the coordinates of a patch are immersive form an open set. -/
theorem IsExtremum.isOpen_invertible_coordRead (hσ : IsExtremum σ ε) {N : ℕ}
    {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
    {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)}
    (h : IsPatchOf σ.family.total univ dom φ) :
    IsOpen {q | q ∈ dom ∧ fibreDeriv (coordRead σ φ) q ∈
      range ((↑) : ((Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) → (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ)} :=
  (((hσ.isSmoothAlongFibres_coordRead h).fibreDeriv h.isOpen).continuousOn).isOpen_inter_preimage
    h.isOpen ContinuousLinearEquiv.isOpen

/-- Near a section the coordinates of a patch are invertible, with a smooth inverse. -/
theorem IsExtremum.exists_inverse_near (hσ : IsExtremum σ ε) {N : ℕ}
    {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
    {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)}
    (h : IsPatchOf σ.family.total univ dom φ) {s : Canon.TopologicalSimplex a.len} {r : ℝ}
    {g : (Fin 2 → ℝ) → Ambient 2} (hg : IsCoordSection σ s r g) :
    ∃ G : OpenPartialHomeomorph ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)
        ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len),
      (∀ q, G q = (coordRead σ φ q, q.2)) ∧
      (∀ q ∈ G.source, q ∈ dom ∧ fibreDeriv (coordRead σ φ) q ∈
        range ((↑) : ((Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) → (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ)) ∧
      IsSmoothAlongFibres (fun q ↦ (G.symm q).1) G.target ∧
      ∀ y ∈ closedBall (0 : Fin 2 → ℝ) r, ∃ x, (x, s) ∈ G.source ∧
        inclLinear 2 N (φ (x, s)) = g y := by
  obtain ⟨γ, hγc, hγ⟩ := exists_section_param h hg
  have hu := hσ.isSmoothAlongFibres_coordRead h
  set K : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) :=
    (fun y ↦ (γ y, s)) '' closedBall 0 r
  have hKO : ∀ q ∈ K, q ∈ dom ∧ fibreDeriv (coordRead σ φ) q ∈
      range ((↑) : ((Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) → (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(hγ y hy).1, (LinearEquiv.ofInjectiveEndo _ (injective_fibreDeriv_coordRead h hg hy
      (hγ y hy).1 (hγ y hy).2)).toContinuousLinearEquiv, ContinuousLinearMap.ext fun v ↦ rfl⟩
  have hKinj : InjOn (fun q ↦ (coordRead σ φ q, q.2)) K := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ e
    have e' : coordAt σ s (inclLinear 2 N (φ (γ y, s))) =
        coordAt σ s (inclLinear 2 N (φ (γ y', s))) := congrArg Prod.fst e
    rw [(hγ y hy).2, (hγ y' hy').2, hg.coordAt_eq y hy, hg.coordAt_eq y' hy'] at e'
    rw [e']
  obtain ⟨T, hT, hKT, hTinj⟩ := hKinj.exists_isOpen_superset
    ((isCompact_closedBall _ _).image_of_continuousOn (hγc.prodMk continuousOn_const))
    (fun q hq ↦ (hu.continuousOn.continuousAt (h.isOpen.mem_nhds (hKO q hq).1)).prodMk
      continuousAt_snd)
    fun q hq ↦ by
      obtain ⟨hd, A, hA⟩ := hKO q hq
      obtain ⟨G, hGs, -, hG, -⟩ := hu.exists_openPartialHomeomorph h.isOpen hd A hA
      exact ⟨G.source, G.open_source.mem_nhds hGs, fun x hx x' hx' e ↦
        G.injOn hx hx' (by rw [hG x hx, hG x' hx']; exact e)⟩
  have : Nonempty ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) := ⟨(0, s)⟩
  set O := {q | q ∈ dom ∧ fibreDeriv (coordRead σ φ) q ∈
      range ((↑) : ((Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) → (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ)}
  obtain ⟨G, hGs, hG, hGsm⟩ := (hu.mono fun q (hq : q ∈ O ∩ T) ↦ hq.1.1)
    |>.exists_openPartialHomeomorph_of_injOn ((hσ.isOpen_invertible_coordRead h).inter hT)
      (fun q hq ↦ hq.1.2) (hTinj.mono inter_subset_right)
  refine ⟨G, fun q ↦ by rw [hG], fun q hq ↦ (hGs ▸ hq : q ∈ O ∩ T).1, hGsm, fun y hy ↦
    ⟨γ y, hGs ▸ ⟨hKO _ ⟨y, hy, rfl⟩, hKT ⟨y, hy, rfl⟩⟩, (hγ y hy).2⟩⟩

/-- An inverse of the coordinates of a patch which reaches the centre gives sections. -/
theorem isCoordSection_symm {N : ℕ}
    {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
    {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)}
    (h : IsPatchOf σ.family.total univ dom φ)
    {G : OpenPartialHomeomorph ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)
      ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
    (hG : ∀ q, G q = (coordRead σ φ q, q.2))
    (hGO : ∀ q ∈ G.source, q ∈ dom ∧ fibreDeriv (coordRead σ φ) q ∈
      range ((↑) : ((Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) → (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ))
    {s : Canon.TopologicalSimplex a.len} {r : ℝ}
    (htar : ∀ z ∈ closedBall (0 : Fin 2 → ℝ) r, (z, s) ∈ G.target)
    {x : Fin 2 → ℝ} (hx : (x, s) ∈ G.source) (hxc : inclLinear 2 N (φ (x, s)) = centre σ s)
    (hr : 0 ≤ r) :
    IsCoordSection σ s r fun z ↦ inclLinear 2 N (φ ((G.symm (z, s)).1, s)) := by
  have hinv : ∀ z ∈ closedBall (0 : Fin 2 → ℝ) r, ((G.symm (z, s)).1, s) ∈ G.source ∧
      coordRead σ φ ((G.symm (z, s)).1, s) = z := fun z hz ↦ by
    have e := G.right_inv (htar z hz)
    rw [hG] at e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    rw [show ((G.symm (z, s)).1, s) = G.symm (z, s) from Prod.ext rfl e₂.symm]
    exact ⟨G.map_target (htar z hz), e₁⟩
  refine ⟨?_, ?_, fun z hz ↦ ?_, fun z hz ↦ (hinv z hz).2, fun z hz v hv hv0 ↦ ?_⟩
  · exact (inclLinear 2 N).continuous.comp_continuousOn (h.smooth.continuousOn.comp
      ((continuous_fst.comp_continuousOn (G.continuousOn_symm.comp
        (continuousOn_id.prodMk continuousOn_const) fun z hz ↦ htar z hz)).prodMk
          continuousOn_const) fun z hz ↦ (hGO _ (hinv z hz).1).1)
  · have h0 := mem_closedBall_self (x := (0 : Fin 2 → ℝ)) hr
    have hG0 : G.symm (0, s) = (x, s) := by
      refine G.injOn (G.map_target (htar 0 h0)) hx ?_
      rw [G.right_inv (htar 0 h0), hG]
      refine Prod.ext ?_ rfl
      show (0 : Fin 2 → ℝ) = coordAt σ s _
      rw [hxc]
      simp [coordAt]
    show inclLinear 2 N (φ ((G.symm (0, s)).1, s)) = centre σ s
    rw [hG0, hxc]
  · have := (h.mem_inter (hGO _ (hinv z hz).1).1).2
    rwa [inclPoint_eq] at this
  · obtain ⟨hd, A, hA⟩ := hGO _ (hinv z hz).1
    rw [← inclPoint_eq (φ ((G.symm (z, s)).1, s), s), h.verticalTangent_eq hd] at hv
    obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := hv
    have hw : A w = 0 := by
      rw [← ContinuousLinearEquiv.coe_coe, hA, fibreDeriv_coordRead h hd]
      exact hv0
    rw [A.map_eq_zero_iff.1 hw]
    simp

/-- Near each parameter the centres are in the source of such an inverse. -/
theorem IsExtremum.eventually_exists_centre_param (hσ : IsExtremum σ ε) {N : ℕ}
    {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
    {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)}
    (h : IsPatchOf σ.family.total univ dom φ)
    {W : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)} (hW : IsOpen W)
    {s : Canon.TopologicalSimplex a.len} {x : Fin 2 → ℝ} (hxW : (x, s) ∈ W) (hx : (x, s) ∈ dom)
    (hxc : inclLinear 2 N (φ (x, s)) = centre σ s) :
    ∀ᶠ s' in 𝓝 s, ∃ x', (x', s') ∈ W ∧ inclLinear 2 N (φ (x', s')) = centre σ s' := by
  have hev := h.eventually_exists σ.family.isBordismFamily_total hx (hW.mem_nhds hxW)
  rw [inclPoint_eq] at hev
  simp only [hxc] at hev
  have hc : ContinuousAt (fun s ↦ ((centre σ s, s) : Point 2 a.len)) s :=
    (hσ.continuous_centre.prodMk continuous_id).continuousAt
  filter_upwards [hc.eventually hev] with s' hs'
  obtain ⟨⟨x', t⟩, ⟨hq, -⟩, hqe⟩ := hs' (hσ.isCentre_centre s').1
  simp only [inclPoint_eq, Prod.mk.injEq] at hqe
  obtain ⟨hqe, rfl⟩ := hqe
  exact ⟨x', hq, hqe⟩

/-- Near a point of the domain the points over the plane are given, in the coordinates of a form,
by an inverse of the coordinates, smooth along fibres. -/
theorem IsExtremum.exists_local_inverse (hσ : IsExtremum σ ε) {N : ℕ}
    {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
    {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)}
    (h : IsPatchOf σ.family.total univ dom φ)
    {q₀ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len} (hq₀ : q₀ ∈ coordDomain σ) :
    ∃ (V : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len))
      (θ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → Fin 2 → ℝ),
      IsOpen V ∧ q₀ ∈ V ∧ IsSmoothAlongFibres θ V ∧ ∀ q ∈ V, q ∈ coordDomain σ ∧
        (θ q, q.2) ∈ dom ∧ inclLinear 2 N (φ (θ q, q.2)) = coordPoint σ q ∧
          Injective (fibreDeriv θ q) := by
  obtain ⟨y₀, s₀⟩ := q₀
  obtain ⟨g, hg⟩ := hq₀
  obtain ⟨G, hG, hGO, hGsm, hgG⟩ := hσ.exists_inverse_near h hg
  have hK : ∀ y ∈ closedBall (0 : Fin 2 → ℝ) ‖y₀‖, (y, s₀) ∈ G.target := fun y hy ↦ by
    obtain ⟨x, hx, hxe⟩ := hgG y hy
    have e : G (x, s₀) = (y, s₀) := by
      rw [hG]
      refine Prod.ext ?_ rfl
      show coordAt σ s₀ _ = y
      rw [hxe, hg.coordAt_eq y hy]
    exact e ▸ G.map_source hx
  obtain ⟨U₁, U₂, hU₁, hU₂, hball, hs₀, hU₁₂⟩ :=
    generalized_tube_lemma (isCompact_closedBall (0 : Fin 2 → ℝ) ‖y₀‖)
      (isCompact_singleton (x := s₀)) G.open_target
      (by rintro ⟨y, s⟩ ⟨hy, rfl : s = s₀⟩; exact hK y hy)
  obtain ⟨δ, hδ, hδU⟩ :=
    (isCompact_closedBall (0 : Fin 2 → ℝ) ‖y₀‖).exists_cthickening_subset_open hU₁ hball
  rw [cthickening_closedBall hδ.le (norm_nonneg y₀)] at hδU
  obtain ⟨x₀, hx₀, hx₀e⟩ := hgG 0 (mem_closedBall_self (norm_nonneg _))
  rw [hg.apply_zero] at hx₀e
  obtain ⟨Z, hZ, hZo, hs₀Z⟩ := _root_.eventually_nhds_iff.1
    (hσ.eventually_exists_centre_param h G.open_source hx₀ (hGO _ hx₀).1 hx₀e)
  refine ⟨ball 0 (δ + ‖y₀‖) ×ˢ (U₂ ∩ Z), fun q ↦ (G.symm q).1,
    isOpen_ball.prod (hU₂.inter hZo), ⟨?_, hs₀ rfl, hs₀Z⟩, ?_, ?_⟩
  · show y₀ ∈ ball 0 (δ + ‖y₀‖)
    rw [mem_ball_zero_iff]
    exact lt_add_of_pos_left _ hδ
  · exact hGsm.mono fun q hq ↦ hU₁₂ ⟨hδU (ball_subset_closedBall hq.1), hq.2.1⟩
  rintro ⟨y, s⟩ ⟨hy, hs, hsZ⟩
  have htar : ∀ z ∈ closedBall (0 : Fin 2 → ℝ) ‖y‖, (z, s) ∈ G.target := fun z hz ↦
    hU₁₂ ⟨hδU (closedBall_subset_closedBall (le_of_lt (mem_ball_zero_iff.1 hy)) hz), hs⟩
  obtain ⟨x, hx, hxc⟩ := hZ s hsZ
  obtain ⟨hdom, hpt⟩ := hσ.coordPoint_eq
    (isCoordSection_symm h hG hGO htar hx hxc (norm_nonneg y))
    (mem_closedBall_zero_iff.2 (le_refl ‖y‖))
  have hyT : (y, s) ∈ G.target := htar y (mem_closedBall_zero_iff.2 le_rfl)
  have hsnd : ∀ z, (z, s) ∈ G.target → ((G.symm (z, s)).1, s) = G.symm (z, s) ∧
      coordRead σ φ (G.symm (z, s)) = z := fun z hz ↦ by
    have e := G.right_inv hz
    rw [hG] at e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact ⟨Prod.ext rfl e₂.symm, e₁⟩
  have hqd : ((G.symm (y, s)).1, s) ∈ dom :=
    (hsnd y hyT).1 ▸ (hGO _ (G.map_target hyT)).1
  refine ⟨hdom, hqd, hpt.symm, ?_⟩
  have hd₁ : HasFDerivAt (fun z ↦ (G.symm (z, s)).1)
      (fibreDeriv (fun q ↦ (G.symm q).1) (y, s)) y :=
    hGsm.hasFDerivAt (q := (y, s)) hyT
  have hd₂ : HasFDerivAt (fun x ↦ coordRead σ φ (x, s))
      (fibreDeriv (coordRead σ φ) ((G.symm (y, s)).1, s)) (G.symm (y, s)).1 :=
    (hσ.isSmoothAlongFibres_coordRead h).hasFDerivAt (q := ((G.symm (y, s)).1, s)) hqd
  have hid : HasFDerivAt (fun z ↦ coordRead σ φ ((G.symm (z, s)).1, s))
      (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) y := by
    refine (hasFDerivAt_id y).congr_of_eventuallyEq ?_
    filter_upwards [(G.open_target.preimage (Continuous.prodMk_left s)).mem_nhds hyT] with z hz
    rw [(hsnd z hz).1]
    exact (hsnd z hz).2
  have e := hid.unique (hd₂.comp (g := fun x ↦ coordRead σ φ (x, s)) y hd₁)
  intro v w hvw
  have hv := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ ↦ L v) e
  have hw := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ ↦ L w) e
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv hw
  rw [hv, hw, hvw]

/-- The domain is open. -/
theorem IsExtremum.isOpen_coordDomain (hσ : IsExtremum σ ε) : IsOpen (coordDomain σ) := by
  obtain ⟨N, dom, φ, F, h, -, -, -⟩ := hσ.form
  refine isOpen_iff_mem_nhds.2 fun q hq ↦ ?_
  obtain ⟨V, θ, hV, hqV, -, hall⟩ := hσ.exists_local_inverse h hq
  exact mem_of_superset (hV.mem_nhds hqV) fun q' hq' ↦ (hall q' hq').1

/-- The points over the plane are smooth along fibres. -/
theorem IsExtremum.isSmoothAlongFibres_coordPoint (hσ : IsExtremum σ ε) :
    IsSmoothAlongFibres (fun q ↦ projLinear 2 (coordBound σ) (coordPoint σ q))
      (coordDomain σ) := by
  obtain ⟨N, dom, φ, F, h, -, -, -⟩ := hσ.form
  refine IsSmoothAlongFibres.of_local fun q hq ↦ ?_
  obtain ⟨V, θ, hV, hqV, hθ, hall⟩ := hσ.exists_local_inverse h hq
  refine ⟨V, hV, hqV, ?_⟩
  refine ((h.smooth.comp hθ hV h.isOpen fun q hq ↦ (hall q hq).2.1).comp_left
    ((projLinear 2 (coordBound σ)).comp (inclLinear 2 N))).congr hV fun q hq ↦ ?_
  show projLinear 2 _ (coordPoint σ q) = _
  rw [← (hall q hq).2.2.1]
  rfl

/-- The inner product with a vector which uses few coordinates is that in those coordinates. -/
theorem dotMap_projLinear {n N : ℕ} {v : Ambient n} (hv : ∀ j, N ≤ j → v.1 j = 0) {K : ℕ}
    (hK : ∀ j, K ≤ j → v.1 j = 0) (e : Ambient n) :
    dotMap (projLinear n N v) (projLinear n N e) =
      dotMap (projLinear n K v) (projLinear n K e) := by
  simp only [dotMap_apply]
  refine congrArg (· + ∑ r, v.2 r * e.2 r) ?_
  show ∑ j : Fin N, v.1 j * e.1 j = ∑ j : Fin K, v.1 j * e.1 j
  rw [Fin.sum_univ_eq_sum_range fun j ↦ v.1 j * e.1 j,
    Fin.sum_univ_eq_sum_range fun j ↦ v.1 j * e.1 j]
  rcases le_total N K with hle | hle
  · refine Finset.sum_subset (Finset.range_mono hle) fun j _ hj ↦ ?_
    rw [hv j (not_lt.1 fun h ↦ hj (Finset.mem_range.2 h)), zero_mul]
  · refine (Finset.sum_subset (Finset.range_mono hle) fun j _ hj ↦ ?_).symm
    rw [hK j (not_lt.1 fun h ↦ hj (Finset.mem_range.2 h)), zero_mul]

/-- The coordinates on the plane of two vectors which use few coordinates involve these alone. -/
theorem planeCoords_projLinear {n N K : ℕ} {v : Fin 2 → Ambient n}
    (hv : ∀ i j, N ≤ j → (v i).1 j = 0) (hK : ∀ i j, K ≤ j → (v i).1 j = 0) (e : Ambient n) :
    planeCoords (fun i ↦ projLinear n N (v i)) (projLinear n N e) =
      planeCoords (fun i ↦ projLinear n K (v i)) (projLinear n K e) := by
  have h := fun i (x : Ambient n) ↦ dotMap_projLinear (hv i) (hK i) x
  funext j
  fin_cases j <;> simp [planeCoords, gramDet, h]

section Piece

variable {m' : ℕ} {k' : Fin 2 → ℕ} {b : SimplexCategory}
  {τ : StructuredFamily (fieldStructure labelType) m' k' b} {i : ℕ}
  {u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
  (hτ : Stage.IsPiece i σ τ u) {s : Canon.TopologicalSimplex b.len}
  (hσ : IsExtremum σ ε) (hτe : IsExtremum τ ε) (hc : centre τ s = centre σ (u s))
include hτ hσ hτe hc

/-- A piece has the coordinates of the family about a common centre. -/
theorem IsExtremum.centreCoords_piece (e : Ambient 2) :
    centreCoords τ s (projLinear 2 (coordBound τ) e) =
      centreCoords σ (u s) (projLinear 2 (coordBound σ) e) := by
  have hmem := (hτe.isCentre_centre s).1
  have hv : centreValue τ s = centreValue σ (u s) := by
    rw [centreValue_eq τ hmem, hτ.value_eq _ hmem,
      centreValue_eq σ (hσ.isCentre_centre (u s)).1]
    exact congrArg (value σ) (Subtype.ext (Prod.ext hc rfl))
  have hspan : ∀ i, (centreValue τ s).1 i ∈ verticalTangent τ.family.total (centre τ s, s) :=
    fun i ↦ by
      rw [← (hτe.centreValue_fst s).2]
      exact Submodule.subset_span (mem_range_self i)
  have hspan' : ∀ i, (centreValue σ (u s)).1 i ∈
      verticalTangent σ.family.total (centre σ (u s), u s) := fun i ↦ by
    rw [← (hσ.centreValue_fst (u s)).2]
    exact Submodule.subset_span (mem_range_self i)
  have hzero : ∀ {M : ℕ} {w : Ambient 2}, inclLinear 2 M (projLinear 2 M w) = w →
      ∀ j, M ≤ j → w.1 j = 0 := fun hw j hj ↦ by
    rw [← hw]
    simp [inclLinear, not_lt.2 hj]
  show planeCoords _ _ = planeCoords _ _
  rw [hv]
  refine planeCoords_projLinear (fun i ↦ hzero ?_) (fun i ↦ hzero ?_) e
  · rw [← hv]
    exact inclLinear_projLinear_of_mem_tangent hmem (hspan i)
  · exact inclLinear_projLinear_of_mem_tangent (hσ.isCentre_centre (u s)).1 (hspan' i)

/-- A piece has the coordinates of the family. -/
theorem IsExtremum.coordAt_piece (e : Ambient 2) : coordAt τ s e = coordAt σ (u s) e := by
  simp only [coordAt, map_sub, hσ.centreCoords_piece hτ hτe hc, hc]

variable (hall : ∀ e, (e, u s) ∈ σ.family.total → (e, s) ∈ τ.family.total)
include hall

/-- A piece with the members of the family has its sections of the coordinates. -/
theorem IsExtremum.isCoordSection_piece_iff (r : ℝ) (g : (Fin 2 → ℝ) → Ambient 2) :
    IsCoordSection τ s r g ↔ IsCoordSection σ (u s) r g := by
  refine ⟨fun h ↦ ⟨h.continuousOn, h.apply_zero.trans hc,
    fun y hy ↦ hτ.mem_total _ (h.mem y hy), fun y hy ↦ ?_, fun y hy v hv hv0 ↦ ?_⟩,
    fun h ↦ ⟨h.continuousOn, h.apply_zero.trans hc.symm, fun y hy ↦ hall _ (h.mem y hy),
      fun y hy ↦ ?_, fun y hy v hv hv0 ↦ ?_⟩⟩
  · rw [← hσ.coordAt_piece hτ hτe hc]
    exact h.coordAt_eq y hy
  · rw [← hσ.centreCoords_piece hτ hτe hc] at hv0
    exact h.immersive y hy v ((hτ.verticalTangent_eq (h.mem y hy)).symm ▸ hv) hv0
  · rw [hσ.coordAt_piece hτ hτe hc]
    exact h.coordAt_eq y hy
  · rw [hσ.centreCoords_piece hτ hτe hc] at hv0
    exact h.immersive y hy v (hτ.verticalTangent_eq (hall _ (h.mem y hy)) ▸ hv) hv0

/-- A piece with the members of the family has its domain of coordinates. -/
theorem IsExtremum.mem_coordDomain_piece_iff (y : Fin 2 → ℝ) :
    (y, s) ∈ coordDomain τ ↔ (y, u s) ∈ coordDomain σ :=
  exists_congr fun g ↦ hσ.isCoordSection_piece_iff hτ hτe hc hall ‖y‖ g

/-- A piece with the members of the family has its points over the plane. -/
theorem IsExtremum.coordPoint_piece (y : Fin 2 → ℝ) :
    coordPoint τ (y, s) = coordPoint σ (y, u s) :=
  congrArg Classical.epsilon <| funext fun _ ↦ propext <| exists_congr fun g ↦
    and_congr_left' (hσ.isCoordSection_piece_iff hτ hτe hc hall ‖y‖ g)

end Piece

end CobordismLow.Sites
