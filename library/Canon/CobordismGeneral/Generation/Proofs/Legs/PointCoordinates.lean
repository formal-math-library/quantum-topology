import Canon.CobordismGeneral.Generation.Proofs.Classes.FrameChart
import Canon.CobordismGeneral.Sites.Proofs.Patches.Basic
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Coordinates
import Canon.Lemmas.CobordismGeneral.Sites.FrameCoords

/-!
# Coordinates of the members about chosen points

Let a family be one patch and let a point be chosen in each member, continuously.  The coordinates
of a point of a member in the frame at the chosen one, by orthogonal projection to the span of that
frame, involve no choice.  A vector has a point over it when the coordinates have a section over
the ball through it, starting at the chosen point, at whose points they are immersive.  Such
sections are unique, so the points over vectors form a map defined on an open star-shaped domain,
smooth along fibres, and it depends on the members and the chosen points alone.

## Main definitions

* `CobordismGeneral.Generation.IsPatchedAround`: one patch and a point in each member.
* `CobordismGeneral.Generation.coordAt`, `coordDomain`, `coordPoint`, `pointMap`.

## Main results

* `CobordismGeneral.Generation.IsPatchedAround.exists_local_inverse`: near each point of the
  domain they are inverse to the coordinates of a patch.
* `CobordismGeneral.Generation.IsPatchedAround.isOpen_coordDomain`,
  `isSmoothAlongFibres_coordPoint`.
* `CobordismGeneral.Generation.IsPatchedAround.exists_isPatchOf_pointMap`: a patch.
* `CobordismGeneral.Generation.IsPatchedAround.coordPoint_piece`: naturality.
-/

open CategoryTheory Set Filter Function Metric Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (value)
open CobordismLow.Sites (dotMap_projLinear)
open CobordismGeneral.Sites (IsPatchOf frameCoords frameCoords_combination frameCoords_congr
  continuousAt_frameCoords)
open scoped Topology

noncomputable section

namespace CobordismGeneral.Generation

/-- Each point of a family which is one patch is a point of the patch. -/
theorem _root_.CobordismGeneral.Sites.IsPatchOf.exists_param {n l N : ℕ} {M : Set (Point n l)}
    {dom : Set (Coord n × Canon.TopologicalSimplex l)}
    {φ : Coord n × Canon.TopologicalSimplex l → (Fin N → ℝ) × Coord n}
    (h : IsPatchOf M univ dom φ) {e : Ambient n} {s : Canon.TopologicalSimplex l}
    (he : (e, s) ∈ M) : ∃ x, (x, s) ∈ dom ∧ inclLinear n N (φ (x, s)) = e := by
  obtain ⟨⟨x, s'⟩, hq, hqe⟩ : (e, s) ∈ (fun q ↦ inclPoint N (φ q, q.2)) '' dom := by
    rw [h.image_eq]
    exact ⟨trivial, he⟩
  simp only [inclPoint_eq, Prod.mk.injEq] at hqe
  obtain ⟨he', rfl⟩ := hqe
  exact ⟨x, hq, he'⟩

variable {n : ℕ}

variable {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
  (σ : StructuredFamily (fieldStructure (labelType n)) m k a)

/-- A family which is one patch, with a point chosen in each member, continuously. -/
structure IsPatchedAround (c : Canon.TopologicalSimplex a.len → Ambient n) : Prop where
  /-- The choice is continuous. -/
  continuous : Continuous c
  /-- The chosen points lie in the members. -/
  mem : ∀ s, (c s, s) ∈ σ.family.total
  /-- The family is one patch. -/
  exists_patch : ∃ (N : ℕ) (dom : Set (Coord n × Canon.TopologicalSimplex a.len))
    (φ : Coord n × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord n),
      IsPatchOf σ.family.total univ dom φ

/-- A number of coordinates which the family uses at most. -/
def pointBound : ℕ := σ.family.isBordismFamily_total.exists_chart.choose

/-- The coordinates of the family vanish from that number on. -/
theorem apply_eq_zero_of_le {p : Point n a.len} (hp : p ∈ σ.family.total) {j : ℕ}
    (hj : pointBound σ ≤ j) : p.1.1 j = 0 :=
  σ.family.isBordismFamily_total.exists_chart.choose_spec.1 p hp j hj

variable (c : Canon.TopologicalSimplex a.len → Ambient n)

/-- The frame and the label at the chosen point. -/
def pointValue (s : Canon.TopologicalSimplex a.len) : (Fin n → Ambient n) × (Fin n → Coord n) :=
  open Classical in
  if h : (c s, s) ∈ σ.family.total then value σ ⟨_, h⟩ else 0

/-- The coordinates in the frame at the chosen point of the projection to its span. -/
def pointCoords (s : Canon.TopologicalSimplex a.len) :
    (Fin (pointBound σ) → ℝ) × Coord n →L[ℝ] Coord n :=
  frameCoords fun i ↦ projLinear n (pointBound σ) ((pointValue σ c s).1 i)

/-- The value at a chosen point. -/
theorem pointValue_eq {s : Canon.TopologicalSimplex a.len}
    (h : (c s, s) ∈ σ.family.total) : pointValue σ c s = value σ ⟨_, h⟩ :=
  dif_pos h

/-- The coordinates of a point about the chosen one. -/
def coordAt (s : Canon.TopologicalSimplex a.len) (e : Ambient n) : Coord n :=
  pointCoords σ c s (projLinear n (pointBound σ) e - projLinear n (pointBound σ) (c s))

/-- A section of the coordinates over a ball, starting at the chosen point, through points where
they are immersive. -/
structure IsCoordSection (s : Canon.TopologicalSimplex a.len) (r : ℝ)
    (g : Coord n → Ambient n) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn g (closedBall 0 r)
  /-- It starts at the chosen point. -/
  apply_zero : g 0 = c s
  /-- It lies in the member. -/
  mem : ∀ y ∈ closedBall (0 : Coord n) r, (g y, s) ∈ σ.family.total
  /-- It is a section. -/
  coordAt_eq : ∀ y ∈ closedBall (0 : Coord n) r, coordAt σ c s (g y) = y
  /-- The coordinates are immersive at its points. -/
  immersive : ∀ y ∈ closedBall (0 : Coord n) r, ∀ v ∈ verticalTangent σ.family.total (g y, s),
    pointCoords σ c s (projLinear n (pointBound σ) v) = 0 → v = 0

/-- The vectors with a point over them. -/
def coordDomain : Set (Coord n × Canon.TopologicalSimplex a.len) :=
  {q | ∃ g, IsCoordSection σ c q.2 ‖q.1‖ g}

/-- The point over a vector. -/
def coordPoint (q : Coord n × Canon.TopologicalSimplex a.len) : Ambient n :=
  Classical.epsilon fun e ↦ ∃ g, IsCoordSection σ c q.2 ‖q.1‖ g ∧ g q.1 = e

variable {σ} {c}

/-- A point of the family in its coordinates. -/
theorem inclLinear_projLinear_pointBound {e : Ambient n} {s : Canon.TopologicalSimplex a.len}
    (h : (e, s) ∈ σ.family.total) :
    inclLinear n (pointBound σ) (projLinear n (pointBound σ) e) = e := by
  have := inclPoint_projLinear (p := ((e, s) : Point n a.len))
    fun j hj ↦ apply_eq_zero_of_le σ h hj
  rw [inclPoint_eq] at this
  exact congrArg Prod.fst this

/-- A tangent vector in the coordinates. -/
theorem inclLinear_projLinear_of_mem_tangent {e v : Ambient n}
    {s : Canon.TopologicalSimplex a.len} (h : (e, s) ∈ σ.family.total)
    (hv : v ∈ verticalTangent σ.family.total (e, s)) :
    inclLinear n (pointBound σ) (projLinear n (pointBound σ) v) = v := by
  have he := inclPoint_projLinear (p := ((e, s) : Point n a.len))
    fun j hj ↦ apply_eq_zero_of_le σ h hj
  rw [← he, verticalTangent_inclPoint fun p hp j hj ↦ apply_eq_zero_of_le σ hp hj] at hv
  obtain ⟨w, -, rfl⟩ := hv
  exact congrArg (inclLinear n _) (projLinear_inclLinear w)

/-- A smaller ball has a section too. -/
theorem IsCoordSection.mono {s : Canon.TopologicalSimplex a.len} {r r' : ℝ}
    {g : Coord n → Ambient n} (h : IsCoordSection σ c s r g) (hr : r' ≤ r) :
    IsCoordSection σ c s r' g :=
  ⟨h.continuousOn.mono (closedBall_subset_closedBall hr), h.apply_zero,
    fun y hy ↦ h.mem y (closedBall_subset_closedBall hr hy),
    fun y hy ↦ h.coordAt_eq y (closedBall_subset_closedBall hr hy),
    fun y hy ↦ h.immersive y (closedBall_subset_closedBall hr hy)⟩

/-- The domain is star-shaped. -/
theorem smul_mem_coordDomain {q : Coord n × Canon.TopologicalSimplex a.len}
    (h : q ∈ coordDomain σ c) {r : ℝ} (hr : |r| ≤ 1) : (r • q.1, q.2) ∈ coordDomain σ c := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, hg.mono ?_⟩
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) hr

/-- The frame at the chosen point is that of the family, independent in its coordinates. -/
theorem IsPatchedAround.pointValue_fst (hσ : IsPatchedAround σ c)
    (s : Canon.TopologicalSimplex a.len) :
    LinearIndependent ℝ (fun i ↦ projLinear n (pointBound σ) ((pointValue σ c s).1 i)) ∧
      Submodule.span ℝ (range (pointValue σ c s).1) =
        verticalTangent σ.family.total (c s, s) := by
  have hmem := (hσ.mem s)
  rw [pointValue_eq σ c hmem]
  have hadm := (σ.str : TangentField (labelType n) σ.family.total).isAdmissible ⟨_, hmem⟩
  refine ⟨?_, span_frame_eq σ ⟨_, hmem⟩⟩
  refine LinearIndependent.of_comp (inclLinear n (pointBound σ)).toLinearMap ?_
  have he : (inclLinear n (pointBound σ)).toLinearMap ∘ (fun i ↦ projLinear n (pointBound σ)
      ((value σ ⟨_, hmem⟩).1 i)) = (value σ ⟨_, hmem⟩).1 :=
    funext fun i ↦ inclLinear_projLinear_of_mem_tangent hmem (hadm.2 i)
  rw [he]
  exact hadm.1

/-- The coordinates in the frame at the chosen point move continuously. -/
theorem IsPatchedAround.continuous_pointCoords (hσ : IsPatchedAround σ c) :
    Continuous (pointCoords σ c) := by
  have hval : Continuous fun s ↦ (pointValue σ c s).1 := by
    have hc : Continuous fun s ↦ value σ ⟨(c s, s), (hσ.mem s)⟩ :=
      (σ.str : TangentField (labelType n) σ.family.total).continuous_value.comp
        ((hσ.continuous.prodMk continuous_id).subtype_mk _)
    exact (continuous_fst.comp hc).congr fun s ↦
      congrArg Prod.fst (pointValue_eq σ c (hσ.mem s)).symm
  refine continuous_iff_continuousAt.2 fun s ↦ ?_
  exact (continuousAt_frameCoords (hσ.pointValue_fst s).1).comp
    (f := fun s i ↦ projLinear n (pointBound σ) ((pointValue σ c s).1 i))
    (continuous_pi fun i ↦ (projLinear n _).continuous.comp
      ((continuous_apply i).comp hval)).continuousAt

/-- The origin has the chosen point over it. -/
theorem IsPatchedAround.isCoordSection_zero (hσ : IsPatchedAround σ c)
    (s : Canon.TopologicalSimplex a.len) : IsCoordSection σ c s 0 fun _ ↦ c s where
  continuousOn := continuousOn_const
  apply_zero := rfl
  mem _ _ := (hσ.mem s)
  coordAt_eq y hy := by
    obtain rfl : y = 0 := by simpa using hy
    simp [coordAt]
  immersive _ _ v hv h0 := by
    rw [← (hσ.pointValue_fst s).2] at hv
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
    have h1 := frameCoords_combination (hσ.pointValue_fst s).1 c
    rw [← hc] at h0 ⊢
    simp only [pointCoords, map_sum, map_smul] at h0
    rw [map_sum] at h1
    simp only [map_smul] at h1
    rw [h0] at h1
    simp [← h1]

/-- The origin is in the domain. -/
theorem IsPatchedAround.zero_mem_coordDomain (hσ : IsPatchedAround σ c)
    (s : Canon.TopologicalSimplex a.len) : ((0 : Coord n), s) ∈ coordDomain σ c :=
  ⟨_, by simpa using hσ.isCoordSection_zero s⟩

section Patch

variable {N : ℕ} {dom : Set (Coord n × Canon.TopologicalSimplex a.len)}
  {φ : Coord n × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord n}

variable (σ c φ) in
/-- A point of a patch in the coordinates about the chosen one. -/
def coordRead (q : Coord n × Canon.TopologicalSimplex a.len) : Coord n :=
  coordAt σ c q.2 (inclLinear n N (φ q))

variable (hσ : IsPatchedAround σ c) (h : IsPatchOf σ.family.total univ dom φ)
include hσ h

/-- The coordinates are smooth on a patch. -/
theorem IsPatchedAround.isSmoothAlongFibres_coordRead :
    IsSmoothAlongFibres (coordRead σ c φ) dom := by
  let L : (Fin N → ℝ) × Coord n →L[ℝ] (Fin (pointBound σ) → ℝ) × Coord n :=
    (projLinear n (pointBound σ)).comp (inclLinear n N)
  have hg : IsSmoothAlongFibres
      (fun z : ((Fin (pointBound σ) → ℝ) × Coord n) × Canon.TopologicalSimplex a.len ↦
        pointCoords σ c z.2 (z.1 - projLinear n (pointBound σ) (c z.2))) univ :=
    IsSmoothAlongFibres.of_contDiff_param
      (g := fun x : ((Fin (pointBound σ) → ℝ) × Coord n) ×
        (((Fin (pointBound σ) → ℝ) × Coord n →L[ℝ] Coord n) ×
          ((Fin (pointBound σ) → ℝ) × Coord n)) ↦ x.2.1 (x.1 - x.2.2))
      (by fun_prop) (hσ.continuous_pointCoords.prodMk
        ((projLinear n _).continuous.comp hσ.continuous)) univ
  exact hg.comp (h.smooth.comp_left L) h.isOpen isOpen_univ (mapsTo_univ _ _)

omit hσ in
/-- The derivative of the coordinates along a patch. -/
theorem fibreDeriv_coordRead {q : Coord n × Canon.TopologicalSimplex a.len}
    (hq : q ∈ dom) (v : Coord n) : fibreDeriv (coordRead σ c φ) q v =
      pointCoords σ c q.2
        (projLinear n (pointBound σ) (inclLinear n N (fibreDeriv φ q v))) := by
  let L : (Fin N → ℝ) × Coord n →L[ℝ] Coord n :=
    (pointCoords σ c q.2).comp ((projLinear n (pointBound σ)).comp (inclLinear n N))
  have hd : HasFDerivAt (fun x ↦ coordRead σ c φ (x, q.2)) (L.comp (fibreDeriv φ q)) q.1 := by
    have h₁ := (L.hasFDerivAt.comp q.1 (h.smooth.hasFDerivAt hq)).sub_const
      (pointCoords σ c q.2 (projLinear n (pointBound σ) (c q.2)))
    refine h₁.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
    simp [coordRead, coordAt, L, map_sub]
  exact congrArg (fun A : Coord n →L[ℝ] Coord n ↦ A v) hd.fderiv

omit hσ in
/-- Over a section of the coordinates the coordinates of the patch are a local homeomorphism. -/
theorem injective_fibreDeriv_coordRead {s : Canon.TopologicalSimplex a.len} {r : ℝ}
    {g : Coord n → Ambient n} (hg : IsCoordSection σ c s r g) {y x : Coord n}
    (hy : y ∈ closedBall (0 : Coord n) r) (hx : (x, s) ∈ dom)
    (he : inclLinear n N (φ (x, s)) = g y) :
    Injective (fibreDeriv (coordRead σ c φ) (x, s)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  rw [fibreDeriv_coordRead h hx] at hv
  have hmem : inclLinear n N (fibreDeriv φ (x, s) v) ∈ verticalTangent σ.family.total (g y, s) := by
    rw [← he, ← inclPoint_eq (φ (x, s), s), h.verticalTangent_eq hx]
    exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ v)
  have h0 := hg.immersive y hy _ hmem hv
  refine (injective_iff_map_eq_zero _).1 (h.injective_fibreDeriv _ hx) v ?_
  rw [← projLinear_inclLinear (fibreDeriv φ (x, s) v), h0, map_zero]

omit hσ in
/-- A section of the coordinates is continuous in a patch. -/
theorem exists_section_param {s : Canon.TopologicalSimplex a.len} {r : ℝ}
    {g : Coord n → Ambient n} (hg : IsCoordSection σ c s r g) :
    ∃ γ : Coord n → Coord n, ContinuousOn γ (closedBall 0 r) ∧
      ∀ y ∈ closedBall (0 : Coord n) r, (γ y, s) ∈ dom ∧
        inclLinear n N (φ (γ y, s)) = g y := by
  classical
  have hex : ∀ y, ∃ x, y ∈ closedBall (0 : Coord n) r →
      (x, s) ∈ dom ∧ inclLinear n N (φ (x, s)) = g y := fun y ↦ by
    by_cases hy : y ∈ closedBall (0 : Coord n) r
    · obtain ⟨x, hx⟩ := h.exists_param (hg.mem y hy)
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨0, fun h' ↦ absurd h' hy⟩
  choose γ hγ using hex
  refine ⟨γ, fun y hy ↦ tendsto_def.2 fun O hO ↦ ?_, hγ⟩
  obtain ⟨hd, he⟩ := hγ y hy
  have hO' : {q : Coord n × Canon.TopologicalSimplex a.len | q.1 ∈ O} ∈ 𝓝 (γ y, s) :=
    continuous_fst.continuousAt.preimage_mem_nhds hO
  have hev := h.eventually_exists σ.family.isBordismFamily_total hd hO'
  rw [inclPoint_eq] at hev
  simp only [he] at hev
  have hcg : ContinuousWithinAt (fun z ↦ ((g z, s) : Point n a.len)) (closedBall 0 r) y :=
    (hg.continuousOn y hy).prodMk continuousWithinAt_const
  filter_upwards [hcg.eventually hev, self_mem_nhdsWithin] with z hz hzr
  obtain ⟨⟨x, s'⟩, ⟨hqO, hqd⟩, hq⟩ := hz (hg.mem z hzr)
  simp only [inclPoint_eq, Prod.mk.injEq] at hq
  obtain ⟨hq, rfl⟩ := hq
  have : (x, s') = (γ z, s') := h.injOn hqd (hγ z hzr).1 (Prod.ext
    (LeftInverse.injective projLinear_inclLinear (hq.trans (hγ z hzr).2.symm)) rfl)
  change γ z ∈ O
  rw [show γ z = x from (Prod.ext_iff.1 this).1.symm]
  exact hqO

end Patch

/-- Two sections agree on their common ball. -/
theorem IsPatchedAround.eqOn_coordSection
    (hσ : IsPatchedAround σ c) {s : Canon.TopologicalSimplex a.len}
    {r : ℝ} {g g' : Coord n → Ambient n} (hg : IsCoordSection σ c s r g)
    (hg' : IsCoordSection σ c s r g') : EqOn g g' (closedBall 0 r) := by
  obtain ⟨N, dom, φ, h⟩ := hσ.exists_patch
  obtain ⟨γ, hγc, hγ⟩ := exists_section_param h hg
  obtain ⟨γ', hγc', hγ'⟩ := exists_section_param h hg'
  rcases lt_or_ge r 0 with hr | hr
  · intro y hy
    simp [closedBall_eq_empty.2 hr] at hy
  have : PreconnectedSpace (closedBall (0 : Coord n) r) :=
    Subtype.preconnectedSpace (convex_closedBall 0 r).isPreconnected
  set A : Set (closedBall (0 : Coord n) r) := {y | γ y.1 = γ' y.1}
  have hclosed : IsClosed A := isClosed_eq (hγc.domRestrict) (hγc'.domRestrict)
  have hopen : IsOpen A := isOpen_iff_mem_nhds.2 fun y (hy : γ y.1 = γ' y.1) ↦ by
    obtain ⟨hd, he⟩ := hγ y.1 y.2
    obtain ⟨G, hGs, hGU, hG, -⟩ :=
      (hσ.isSmoothAlongFibres_coordRead h).exists_openPartialHomeomorph h.isOpen hd
        (LinearEquiv.ofInjectiveEndo _
          (injective_fibreDeriv_coordRead h hg y.2 hd he)).toContinuousLinearEquiv
        (ContinuousLinearMap.ext fun v ↦ rfl)
    have h₁ : ∀ᶠ z : closedBall (0 : Coord n) r in 𝓝 y, (γ z.1, s) ∈ G.source :=
      (hγc.domRestrict.prodMk continuous_const).continuousAt.eventually
        (G.open_source.mem_nhds hGs)
    have h₂ : ∀ᶠ z : closedBall (0 : Coord n) r in 𝓝 y, (γ' z.1, s) ∈ G.source := by
      refine (hγc'.domRestrict.prodMk continuous_const).continuousAt.eventually
        (G.open_source.mem_nhds ?_)
      change (γ' y.1, s) ∈ G.source
      rwa [← hy]
    filter_upwards [h₁, h₂] with z hz hz'
    have e : G (γ z.1, s) = G (γ' z.1, s) := by
      rw [hG _ hz, hG _ hz']
      refine Prod.ext ?_ rfl
      change coordAt σ c s _ = coordAt σ c s _
      rw [(hγ z.1 z.2).2, (hγ' z.1 z.2).2, hg.coordAt_eq _ z.2, hg'.coordAt_eq _ z.2]
    exact (Prod.ext_iff.1 (G.injOn hz hz' e)).1
  have h0 : (⟨0, mem_closedBall_self hr⟩ : closedBall (0 : Coord n) r) ∈ A := by
    have e : inclLinear n N (φ (γ 0, s)) = inclLinear n N (φ (γ' 0, s)) := by
      rw [(hγ 0 (mem_closedBall_self hr)).2, (hγ' 0 (mem_closedBall_self hr)).2, hg.apply_zero,
        hg'.apply_zero]
    exact (Prod.ext_iff.1 (h.injOn (hγ 0 (mem_closedBall_self hr)).1
      (hγ' 0 (mem_closedBall_self hr)).1
      (Prod.ext (LeftInverse.injective projLinear_inclLinear e) rfl))).1
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨_, h0⟩
  intro y hy
  have hy' : γ y = γ' y := (huniv ▸ trivial : (⟨y, hy⟩ : closedBall (0 : Coord n) r) ∈ A)
  rw [← (hγ y hy).2, hy', (hγ' y hy).2]

/-- A section gives the points over vectors. -/
theorem IsPatchedAround.coordPoint_eq
    (hσ : IsPatchedAround σ c) {s : Canon.TopologicalSimplex a.len}
    {r : ℝ} {g : Coord n → Ambient n} (hg : IsCoordSection σ c s r g) {y : Coord n}
    (hy : y ∈ closedBall (0 : Coord n) r) :
    (y, s) ∈ coordDomain σ c ∧ coordPoint σ c (y, s) = g y := by
  have hle : ‖y‖ ≤ r := mem_closedBall_zero_iff.1 hy
  obtain ⟨g', hg', he⟩ := Classical.epsilon_spec
    (p := fun e ↦ ∃ g', IsCoordSection σ c s ‖y‖ g' ∧ g' y = e) ⟨_, g, hg.mono hle, rfl⟩
  refine ⟨⟨g, hg.mono hle⟩, ?_⟩
  change Classical.epsilon _ = _
  rw [← he]
  exact hσ.eqOn_coordSection hg' (hg.mono hle) (mem_closedBall_zero_iff.2 le_rfl)

/-- The point over the origin is the chosen one. -/
theorem IsPatchedAround.coordPoint_zero (hσ : IsPatchedAround σ c)
    (s : Canon.TopologicalSimplex a.len) :
    coordPoint σ c (0, s) = c s :=
  (hσ.coordPoint_eq (hσ.isCoordSection_zero s) (mem_closedBall_self le_rfl)).2

/-- The points over vectors lie in the members, over their coordinates, where these are
immersive. -/
theorem IsPatchedAround.coordPoint_spec (hσ : IsPatchedAround σ c)
    {q : Coord n × Canon.TopologicalSimplex a.len} (hq : q ∈ coordDomain σ c) :
    (coordPoint σ c q, q.2) ∈ σ.family.total ∧ coordAt σ c q.2 (coordPoint σ c q) = q.1 ∧
      ∀ v ∈ verticalTangent σ.family.total (coordPoint σ c q, q.2),
        pointCoords σ c q.2 (projLinear n (pointBound σ) v) = 0 → v = 0 := by
  obtain ⟨g, hg⟩ := hq
  have hy : q.1 ∈ closedBall (0 : Coord n) ‖q.1‖ := mem_closedBall_zero_iff.2 le_rfl
  rw [(hσ.coordPoint_eq hg hy).2]
  exact ⟨hg.mem _ hy, hg.coordAt_eq _ hy, hg.immersive _ hy⟩

/-- The points where the coordinates of a patch are immersive form an open set. -/
theorem IsPatchedAround.isOpen_invertible_coordRead (hσ : IsPatchedAround σ c) {N : ℕ}
    {dom : Set (Coord n × Canon.TopologicalSimplex a.len)}
    {φ : Coord n × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord n}
    (h : IsPatchOf σ.family.total univ dom φ) :
    IsOpen {q | q ∈ dom ∧ fibreDeriv (coordRead σ c φ) q ∈
      range ((↑) : (Coord n ≃L[ℝ] Coord n) → Coord n →L[ℝ] Coord n)} :=
  (((hσ.isSmoothAlongFibres_coordRead h).fibreDeriv h.isOpen).continuousOn).isOpen_inter_preimage
    h.isOpen ContinuousLinearEquiv.isOpen

/-- Near a section the coordinates of a patch are invertible, with a smooth inverse. -/
theorem IsPatchedAround.exists_inverse_near (hσ : IsPatchedAround σ c) {N : ℕ}
    {dom : Set (Coord n × Canon.TopologicalSimplex a.len)}
    {φ : Coord n × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord n}
    (h : IsPatchOf σ.family.total univ dom φ) {s : Canon.TopologicalSimplex a.len} {r : ℝ}
    {g : Coord n → Ambient n} (hg : IsCoordSection σ c s r g) :
    ∃ G : OpenPartialHomeomorph (Coord n × Canon.TopologicalSimplex a.len)
        (Coord n × Canon.TopologicalSimplex a.len),
      (∀ q, G q = (coordRead σ c φ q, q.2)) ∧
      (∀ q ∈ G.source, q ∈ dom ∧ fibreDeriv (coordRead σ c φ) q ∈
        range ((↑) : (Coord n ≃L[ℝ] Coord n) → Coord n →L[ℝ] Coord n)) ∧
      IsSmoothAlongFibres (fun q ↦ (G.symm q).1) G.target ∧
      ∀ y ∈ closedBall (0 : Coord n) r, ∃ x, (x, s) ∈ G.source ∧
        inclLinear n N (φ (x, s)) = g y := by
  obtain ⟨γ, hγc, hγ⟩ := exists_section_param h hg
  have hu := hσ.isSmoothAlongFibres_coordRead h
  set K : Set (Coord n × Canon.TopologicalSimplex a.len) :=
    (fun y ↦ (γ y, s)) '' closedBall 0 r
  have hKO : ∀ q ∈ K, q ∈ dom ∧ fibreDeriv (coordRead σ c φ) q ∈
      range ((↑) : (Coord n ≃L[ℝ] Coord n) → Coord n →L[ℝ] Coord n) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(hγ y hy).1, (LinearEquiv.ofInjectiveEndo _ (injective_fibreDeriv_coordRead h hg hy
      (hγ y hy).1 (hγ y hy).2)).toContinuousLinearEquiv, ContinuousLinearMap.ext fun v ↦ rfl⟩
  have hKinj : InjOn (fun q ↦ (coordRead σ c φ q, q.2)) K := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ e
    have e' : coordAt σ c s (inclLinear n N (φ (γ y, s))) =
        coordAt σ c s (inclLinear n N (φ (γ y', s))) := congrArg Prod.fst e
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
  have : Nonempty (Coord n × Canon.TopologicalSimplex a.len) := ⟨(0, s)⟩
  set O := {q | q ∈ dom ∧ fibreDeriv (coordRead σ c φ) q ∈
      range ((↑) : (Coord n ≃L[ℝ] Coord n) → Coord n →L[ℝ] Coord n)}
  obtain ⟨G, hGs, hG, hGsm⟩ := (hu.mono fun q (hq : q ∈ O ∩ T) ↦ hq.1.1)
    |>.exists_openPartialHomeomorph_of_injOn ((hσ.isOpen_invertible_coordRead h).inter hT)
      (fun q hq ↦ hq.1.2) (hTinj.mono inter_subset_right)
  refine ⟨G, fun q ↦ by rw [hG], fun q hq ↦ (hGs ▸ hq : q ∈ O ∩ T).1, hGsm, fun y hy ↦
    ⟨γ y, hGs ▸ ⟨hKO _ ⟨y, hy, rfl⟩, hKT ⟨y, hy, rfl⟩⟩, (hγ y hy).2⟩⟩

/-- An inverse of the coordinates of a patch which reaches the chosen point gives sections. -/
theorem isCoordSection_symm {N : ℕ}
    {dom : Set (Coord n × Canon.TopologicalSimplex a.len)}
    {φ : Coord n × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord n}
    (h : IsPatchOf σ.family.total univ dom φ)
    {G : OpenPartialHomeomorph (Coord n × Canon.TopologicalSimplex a.len)
      (Coord n × Canon.TopologicalSimplex a.len)}
    (hG : ∀ q, G q = (coordRead σ c φ q, q.2))
    (hGO : ∀ q ∈ G.source, q ∈ dom ∧ fibreDeriv (coordRead σ c φ) q ∈
      range ((↑) : (Coord n ≃L[ℝ] Coord n) → Coord n →L[ℝ] Coord n))
    {s : Canon.TopologicalSimplex a.len} {r : ℝ}
    (htar : ∀ z ∈ closedBall (0 : Coord n) r, (z, s) ∈ G.target)
    {x : Coord n} (hx : (x, s) ∈ G.source) (hxc : inclLinear n N (φ (x, s)) = c s)
    (hr : 0 ≤ r) :
    IsCoordSection σ c s r fun z ↦ inclLinear n N (φ ((G.symm (z, s)).1, s)) := by
  have hinv : ∀ z ∈ closedBall (0 : Coord n) r, ((G.symm (z, s)).1, s) ∈ G.source ∧
      coordRead σ c φ ((G.symm (z, s)).1, s) = z := fun z hz ↦ by
    have e := G.right_inv (htar z hz)
    rw [hG] at e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    rw [show ((G.symm (z, s)).1, s) = G.symm (z, s) from Prod.ext rfl e₂.symm]
    exact ⟨G.map_target (htar z hz), e₁⟩
  refine ⟨?_, ?_, fun z hz ↦ ?_, fun z hz ↦ (hinv z hz).2, fun z hz v hv hv0 ↦ ?_⟩
  · exact (inclLinear n N).continuous.comp_continuousOn (h.smooth.continuousOn.comp
      ((continuous_fst.comp_continuousOn (G.continuousOn_symm.comp
        (continuousOn_id.prodMk continuousOn_const) fun z hz ↦ htar z hz)).prodMk
          continuousOn_const) fun z hz ↦ (hGO _ (hinv z hz).1).1)
  · have h0 := mem_closedBall_self (x := (0 : Coord n)) hr
    have hG0 : G.symm (0, s) = (x, s) := by
      refine G.injOn (G.map_target (htar 0 h0)) hx ?_
      rw [G.right_inv (htar 0 h0), hG]
      refine Prod.ext ?_ rfl
      change (0 : Coord n) = coordAt σ c s _
      rw [hxc]
      simp [coordAt]
    change inclLinear n N (φ ((G.symm (0, s)).1, s)) = c s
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

/-- Near each parameter the chosen points are in the source of such an inverse. -/
theorem IsPatchedAround.eventually_exists_point_param (hσ : IsPatchedAround σ c) {N : ℕ}
    {dom : Set (Coord n × Canon.TopologicalSimplex a.len)}
    {φ : Coord n × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord n}
    (h : IsPatchOf σ.family.total univ dom φ)
    {W : Set (Coord n × Canon.TopologicalSimplex a.len)} (hW : IsOpen W)
    {s : Canon.TopologicalSimplex a.len} {x : Coord n} (hxW : (x, s) ∈ W) (hx : (x, s) ∈ dom)
    (hxc : inclLinear n N (φ (x, s)) = c s) :
    ∀ᶠ s' in 𝓝 s, ∃ x', (x', s') ∈ W ∧ inclLinear n N (φ (x', s')) = c s' := by
  have hev := h.eventually_exists σ.family.isBordismFamily_total hx (hW.mem_nhds hxW)
  rw [inclPoint_eq] at hev
  simp only [hxc] at hev
  have hc : ContinuousAt (fun s ↦ ((c s, s) : Point n a.len)) s :=
    (hσ.continuous.prodMk continuous_id).continuousAt
  filter_upwards [hc.eventually hev] with s' hs'
  obtain ⟨⟨x', t⟩, ⟨hq, -⟩, hqe⟩ := hs' (hσ.mem s')
  simp only [inclPoint_eq, Prod.mk.injEq] at hqe
  obtain ⟨hqe, rfl⟩ := hqe
  exact ⟨x', hq, hqe⟩

/-- Near a point of the domain the points over the span are given, in the coordinates of a form,
by an inverse of the coordinates, smooth along fibres. -/
theorem IsPatchedAround.exists_local_inverse (hσ : IsPatchedAround σ c) {N : ℕ}
    {dom : Set (Coord n × Canon.TopologicalSimplex a.len)}
    {φ : Coord n × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord n}
    (h : IsPatchOf σ.family.total univ dom φ)
    {q₀ : Coord n × Canon.TopologicalSimplex a.len} (hq₀ : q₀ ∈ coordDomain σ c) :
    ∃ (V : Set (Coord n × Canon.TopologicalSimplex a.len))
      (θ : Coord n × Canon.TopologicalSimplex a.len → Coord n),
      IsOpen V ∧ q₀ ∈ V ∧ IsSmoothAlongFibres θ V ∧ ∀ q ∈ V, q ∈ coordDomain σ c ∧
        (θ q, q.2) ∈ dom ∧ inclLinear n N (φ (θ q, q.2)) = coordPoint σ c q ∧
          Injective (fibreDeriv θ q) := by
  obtain ⟨y₀, s₀⟩ := q₀
  obtain ⟨g, hg⟩ := hq₀
  obtain ⟨G, hG, hGO, hGsm, hgG⟩ := hσ.exists_inverse_near h hg
  have hK : ∀ y ∈ closedBall (0 : Coord n) ‖y₀‖, (y, s₀) ∈ G.target := fun y hy ↦ by
    obtain ⟨x, hx, hxe⟩ := hgG y hy
    have e : G (x, s₀) = (y, s₀) := by
      rw [hG]
      refine Prod.ext ?_ rfl
      change coordAt σ c s₀ _ = y
      rw [hxe, hg.coordAt_eq y hy]
    exact e ▸ G.map_source hx
  obtain ⟨U₁, U₂, hU₁, hU₂, hball, hs₀, hU₁₂⟩ :=
    generalized_tube_lemma (isCompact_closedBall (0 : Coord n) ‖y₀‖)
      (isCompact_singleton (x := s₀)) G.open_target
      (by rintro ⟨y, s⟩ ⟨hy, rfl : s = s₀⟩; exact hK y hy)
  obtain ⟨δ, hδ, hδU⟩ :=
    (isCompact_closedBall (0 : Coord n) ‖y₀‖).exists_cthickening_subset_open hU₁ hball
  rw [cthickening_closedBall hδ.le (norm_nonneg y₀)] at hδU
  obtain ⟨x₀, hx₀, hx₀e⟩ := hgG 0 (mem_closedBall_self (norm_nonneg _))
  rw [hg.apply_zero] at hx₀e
  obtain ⟨Z, hZ, hZo, hs₀Z⟩ := _root_.eventually_nhds_iff.1
    (hσ.eventually_exists_point_param h G.open_source hx₀ (hGO _ hx₀).1 hx₀e)
  refine ⟨ball 0 (δ + ‖y₀‖) ×ˢ (U₂ ∩ Z), fun q ↦ (G.symm q).1,
    isOpen_ball.prod (hU₂.inter hZo), ⟨?_, hs₀ rfl, hs₀Z⟩, ?_, ?_⟩
  · change y₀ ∈ ball 0 (δ + ‖y₀‖)
    rw [mem_ball_zero_iff]
    exact lt_add_of_pos_left _ hδ
  · exact hGsm.mono fun q hq ↦ hU₁₂ ⟨hδU (ball_subset_closedBall hq.1), hq.2.1⟩
  rintro ⟨y, s⟩ ⟨hy, hs, hsZ⟩
  have htar : ∀ z ∈ closedBall (0 : Coord n) ‖y‖, (z, s) ∈ G.target := fun z hz ↦
    hU₁₂ ⟨hδU (closedBall_subset_closedBall (le_of_lt (mem_ball_zero_iff.1 hy)) hz), hs⟩
  obtain ⟨x, hx, hxc⟩ := hZ s hsZ
  obtain ⟨hdom, hpt⟩ := hσ.coordPoint_eq
    (isCoordSection_symm h hG hGO htar hx hxc (norm_nonneg y))
    (mem_closedBall_zero_iff.2 (le_refl ‖y‖))
  have hyT : (y, s) ∈ G.target := htar y (mem_closedBall_zero_iff.2 le_rfl)
  have hsnd : ∀ z, (z, s) ∈ G.target → ((G.symm (z, s)).1, s) = G.symm (z, s) ∧
      coordRead σ c φ (G.symm (z, s)) = z := fun z hz ↦ by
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
  have hd₂ : HasFDerivAt (fun x ↦ coordRead σ c φ (x, s))
      (fibreDeriv (coordRead σ c φ) ((G.symm (y, s)).1, s)) (G.symm (y, s)).1 :=
    (hσ.isSmoothAlongFibres_coordRead h).hasFDerivAt (q := ((G.symm (y, s)).1, s)) hqd
  have hid : HasFDerivAt (fun z ↦ coordRead σ c φ ((G.symm (z, s)).1, s))
      (ContinuousLinearMap.id ℝ (Coord n)) y := by
    refine (hasFDerivAt_id y).congr_of_eventuallyEq ?_
    filter_upwards [(G.open_target.preimage (Continuous.prodMk_left s)).mem_nhds hyT] with z hz
    rw [(hsnd z hz).1]
    exact (hsnd z hz).2
  have e := hid.unique (hd₂.comp (g := fun x ↦ coordRead σ c φ (x, s)) y hd₁)
  intro v w hvw
  have hv := congrArg (fun L : Coord n →L[ℝ] Coord n ↦ L v) e
  have hw := congrArg (fun L : Coord n →L[ℝ] Coord n ↦ L w) e
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv hw
  rw [hv, hw, hvw]

/-- The domain is open. -/
theorem IsPatchedAround.isOpen_coordDomain (hσ : IsPatchedAround σ c) : IsOpen
    (coordDomain σ c) := by
  obtain ⟨N, dom, φ, h⟩ := hσ.exists_patch
  refine isOpen_iff_mem_nhds.2 fun q hq ↦ ?_
  obtain ⟨V, θ, hV, hqV, -, hall⟩ := hσ.exists_local_inverse h hq
  exact mem_of_superset (hV.mem_nhds hqV) fun q' hq' ↦ (hall q' hq').1

/-- The points over vectors are smooth along fibres. -/
theorem IsPatchedAround.isSmoothAlongFibres_coordPoint (hσ : IsPatchedAround σ c) :
    IsSmoothAlongFibres (fun q ↦ projLinear n (pointBound σ) (coordPoint σ c q))
      (coordDomain σ c) := by
  obtain ⟨N, dom, φ, h⟩ := hσ.exists_patch
  refine IsSmoothAlongFibres.of_local fun q hq ↦ ?_
  obtain ⟨V, θ, hV, hqV, hθ, hall⟩ := hσ.exists_local_inverse h hq
  refine ⟨V, hV, hqV, ?_⟩
  refine ((h.smooth.comp hθ hV h.isOpen fun q hq ↦ (hall q hq).2.1).comp_left
    ((projLinear n (pointBound σ)).comp (inclLinear n N))).congr hV fun q hq ↦ ?_
  show projLinear n _ (coordPoint σ c q) = _
  rw [← (hall q hq).2.2.1]
  rfl

variable (σ c) in
/-- The points over vectors in finitely many coordinates. -/
def pointMap (q : Coord n × Canon.TopologicalSimplex a.len) :
    (Fin (pointBound σ) → ℝ) × Coord n :=
  projLinear n (pointBound σ) (coordPoint σ c q)

/-- The points over vectors are a patch of an open part. -/
theorem IsPatchedAround.exists_isPatchOf_pointMap (hσ : IsPatchedAround σ c) :
    ∃ W, IsPatchOf σ.family.total W (coordDomain σ c) (pointMap σ c) := by
  have hfam : IsFibrewiseSubmanifold n (inclPoint (pointBound σ) ⁻¹' σ.family.total) :=
    σ.family.isBordismFamily_total.exists_chart.choose_spec.2
  have hback : ∀ q ∈ coordDomain σ c,
      inclLinear n (pointBound σ) (pointMap σ c q) = coordPoint σ c q := fun q hq ↦
    inclLinear_projLinear_pointBound (hσ.coordPoint_spec hq).1
  have hread : ∀ q ∈ coordDomain σ c,
      pointCoords σ c q.2 (pointMap σ c q - projLinear n (pointBound σ) (c q.2)) = q.1 :=
    fun q hq ↦ (hσ.coordPoint_spec hq).2.1
  obtain ⟨W, -, hW⟩ := Sites.exists_isPatchOf_of_immersion
    (fun _ hp _ hj ↦ apply_eq_zero_of_le σ hp hj) hfam hσ.isOpen_coordDomain
    hσ.isSmoothAlongFibres_coordPoint
    (fun q hq q' hq' e ↦ by
      obtain ⟨e₁, e₂⟩ : pointMap σ c q = pointMap σ c q' ∧ q.2 = q'.2 := Prod.ext_iff.1 e
      refine Prod.ext ?_ e₂
      rw [← hread q hq, ← hread q' hq', e₁, e₂])
    (fun q hq ↦ (injective_iff_map_eq_zero _).2 fun v hv ↦ by
      have hd : HasFDerivAt (fun y ↦ pointCoords σ c q.2
          (pointMap σ c (y, q.2) - projLinear n (pointBound σ) (c q.2)))
          ((pointCoords σ c q.2).comp (fibreDeriv (pointMap σ c) q)) q.1 :=
        (pointCoords σ c q.2).hasFDerivAt.comp q.1
          ((hσ.isSmoothAlongFibres_coordPoint.hasFDerivAt hq).sub_const _)
      have hid : HasFDerivAt (fun y ↦ pointCoords σ c q.2
          (pointMap σ c (y, q.2) - projLinear n (pointBound σ) (c q.2)))
          (ContinuousLinearMap.id ℝ (Coord n)) q.1 := by
        refine (hasFDerivAt_id q.1).congr_of_eventuallyEq ?_
        filter_upwards [(hσ.isOpen_coordDomain.preimage (Continuous.prodMk_left q.2)).mem_nhds
          (show (q.1, q.2) ∈ coordDomain σ c from hq)] with y hy
        exact hread (y, q.2) hy
      have e := DFunLike.congr_fun (hid.unique hd) v
      rw [ContinuousLinearMap.comp_apply,
        show fibreDeriv (pointMap σ c) q v = 0 from hv, map_zero] at e
      exact e)
    fun q hq ↦ by
      change inclPoint _ (pointMap σ c q, q.2) ∈ _
      rw [inclPoint_eq]
      exact (hback q hq).symm ▸ (hσ.coordPoint_spec hq).1
  exact ⟨W, hW⟩

section Piece

variable {m' : ℕ} {k' : Fin n → ℕ} {b : SimplexCategory}
  {τ : StructuredFamily (fieldStructure (labelType n)) m' k' b} {i : ℕ}
  {u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
  (hτ : Stage.IsPiece i σ τ u) {s : Canon.TopologicalSimplex b.len}
  {c' : Canon.TopologicalSimplex b.len → Ambient n} (hσ : IsPatchedAround σ c)
  (hτe : IsPatchedAround τ c') (hc : c' s = c (u s))
include hτ hσ hτe hc

/-- A piece has the coordinates of the family about a common point. -/
theorem IsPatchedAround.pointCoords_piece (e : Ambient n) :
    pointCoords τ c' s (projLinear n (pointBound τ) e) =
      pointCoords σ c (u s) (projLinear n (pointBound σ) e) := by
  have hmem := hτe.mem s
  have hv : pointValue τ c' s = pointValue σ c (u s) := by
    rw [pointValue_eq τ c' hmem, hτ.value_eq _ hmem,
      pointValue_eq σ c (hσ.mem (u s))]
    exact congrArg (value σ) (Subtype.ext (Prod.ext hc rfl))
  have hspan : ∀ i, (pointValue τ c' s).1 i ∈ verticalTangent τ.family.total (c' s, s) :=
    fun i ↦ by
      rw [← (hτe.pointValue_fst s).2]
      exact Submodule.subset_span (mem_range_self i)
  have hspan' : ∀ i, (pointValue σ c (u s)).1 i ∈
      verticalTangent σ.family.total (c (u s), u s) := fun i ↦ by
    rw [← (hσ.pointValue_fst (u s)).2]
    exact Submodule.subset_span (mem_range_self i)
  have hzero : ∀ {M : ℕ} {w : Ambient n}, inclLinear n M (projLinear n M w) = w →
      ∀ j, M ≤ j → w.1 j = 0 := fun hw j hj ↦ by
    rw [← hw]
    simp [inclLinear, not_lt.2 hj]
  have hK : ∀ i j, pointBound σ ≤ j → ((pointValue σ c (u s)).1 i).1 j = 0 := fun i ↦
    hzero (inclLinear_projLinear_of_mem_tangent (hσ.mem (u s)) (hspan' i))
  have hN : ∀ i j, pointBound τ ≤ j → ((pointValue σ c (u s)).1 i).1 j = 0 := fun i ↦ by
    rw [← hv]
    exact hzero (inclLinear_projLinear_of_mem_tangent hmem (hspan i))
  change frameCoords _ _ = frameCoords _ _
  rw [hv]
  exact frameCoords_congr (fun i j ↦ dotMap_projLinear (hN i) (hK i) _)
    fun i ↦ dotMap_projLinear (hN i) (hK i) e

/-- A piece has the coordinates of the family. -/
theorem IsPatchedAround.coordAt_piece (e : Ambient n) : coordAt τ c' s e = coordAt σ c (u s) e := by
  simp only [coordAt, map_sub, hσ.pointCoords_piece hτ hτe hc, hc]

variable (hall : ∀ e, (e, u s) ∈ σ.family.total → (e, s) ∈ τ.family.total)
include hall

/-- A piece with the members of the family has its sections of the coordinates. -/
theorem IsPatchedAround.isCoordSection_piece_iff (r : ℝ) (g : Coord n → Ambient n) :
    IsCoordSection τ c' s r g ↔ IsCoordSection σ c (u s) r g := by
  refine ⟨fun h ↦ ⟨h.continuousOn, h.apply_zero.trans hc,
    fun y hy ↦ hτ.mem_total _ (h.mem y hy), fun y hy ↦ ?_, fun y hy v hv hv0 ↦ ?_⟩,
    fun h ↦ ⟨h.continuousOn, h.apply_zero.trans hc.symm, fun y hy ↦ hall _ (h.mem y hy),
      fun y hy ↦ ?_, fun y hy v hv hv0 ↦ ?_⟩⟩
  · rw [← hσ.coordAt_piece hτ hτe hc]
    exact h.coordAt_eq y hy
  · rw [← hσ.pointCoords_piece hτ hτe hc] at hv0
    exact h.immersive y hy v ((hτ.verticalTangent_eq (h.mem y hy)).symm ▸ hv) hv0
  · rw [hσ.coordAt_piece hτ hτe hc]
    exact h.coordAt_eq y hy
  · rw [hσ.pointCoords_piece hτ hτe hc] at hv0
    exact h.immersive y hy v (hτ.verticalTangent_eq (hall _ (h.mem y hy)) ▸ hv) hv0

/-- A piece with the members of the family has its domain of coordinates. -/
theorem IsPatchedAround.mem_coordDomain_piece_iff (y : Coord n) :
    (y, s) ∈ coordDomain τ c' ↔ (y, u s) ∈ coordDomain σ c :=
  exists_congr fun g ↦ hσ.isCoordSection_piece_iff hτ hτe hc hall ‖y‖ g

/-- A piece with the members of the family has its points over vectors. -/
theorem IsPatchedAround.coordPoint_piece (y : Coord n) :
    coordPoint τ c' (y, s) = coordPoint σ c (y, u s) :=
  congrArg Classical.epsilon <| funext fun _ ↦ propext <| exists_congr fun g ↦
    and_congr_left' (hσ.isCoordSection_piece_iff hτ hτe hc hall ‖y‖ g)

end Piece

end CobordismGeneral.Generation
