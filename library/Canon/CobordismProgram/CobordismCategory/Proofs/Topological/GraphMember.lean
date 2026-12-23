import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Basic
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Embeddings

/-!
# Members given by graphs

A string of embedded bordisms is recorded by its graph in `ℝ^∞`, with points of `FrameSpace θ` as
structure.  The part in `ℝ^N` is a member of the kind of `θ`-structures, and a point of
`FrameSpace θ` is admissible for a tangent space exactly when its plane is this tangent space.

## Main definitions

* `CobordismProgram.Topological.truncate N`: the first `N` coordinates.
* `CobordismProgram.Topological.frameValue θ N`: the value of a point of `FrameSpace θ`.
* `CobordismProgram.Topological.graphMember θ N Gr`: the member of a graph.

## Main results

* `CobordismProgram.Topological.isThetaValue_frameValue_iff`
-/

open Set CobordismProgram.Submanifolds CobordismProgram.Stages CobordismProgram.Theta

noncomputable section

namespace CobordismProgram.Topological

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d)) (N : ℕ)

/-- The first `N` coordinates of a sequence. -/
def truncate : (ℕ → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
  (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap ∘ₗ LinearMap.funLeft ℝ ℝ Fin.val

variable {N}

/-- A truncated sequence, evaluated. -/
theorem truncate_apply (p : ℕ → ℝ) (i : Fin N) : truncate N p i = p i :=
  rfl

/-- Truncation is continuous. -/
theorem continuous_truncate : Continuous (truncate N) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i : Fin N ↦ continuous_apply (i : ℕ))

/-- Truncation undoes the inclusion of `ℝ^N`. -/
theorem truncate_finiteCoordinates (e : EuclideanSpace ℝ (Fin N)) :
    truncate N (TopCat.finiteCoordinates N e) = e := by
  ext i
  simp [truncate_apply, TopCat.finiteCoordinates_apply]

/-- Vectors of `ℝ^N` are determined by their truncation. -/
theorem finiteCoordinates_truncate {p : ℕ →₀ ℝ}
    (hp : p ∈ LinearMap.range (TopCat.finiteCoordinates N)) :
    TopCat.finiteCoordinates N (truncate N p) = p := by
  obtain ⟨e, rfl⟩ := hp
  rw [truncate_finiteCoordinates]

/-- A vector of a plane is the combination of the projected unit vectors. -/
theorem linearCombination_projColumn (W : TopCat.infiniteGrassmannian d) {w : ℕ →₀ ℝ}
    (hw : w ∈ W.1) : Finsupp.linearCombination ℝ (projColumn W) w = w := by
  refine eq_of_dot_eq (Submodule.sum_mem _ fun m _ ↦ W.1.smul_mem _ (projColumn_spec W m).1) hw
    fun u hu ↦ ?_
  change Finsupp.linearCombination ℝ (⇑u) (Finsupp.linearCombination ℝ (projColumn W) w) =
    Finsupp.linearCombination ℝ (⇑u) w
  rw [LinearMap.map_finsupp_linearCombination]
  exact congrArg (fun g ↦ Finsupp.linearCombination ℝ g w)
    (funext fun m ↦ (projColumn_spec W m).2 u hu)

variable (N) in
/-- The value that a point of the space of frames gives in `ℝ^N`. -/
def frameValue (y : FrameSpace θ) : (kind θ N).Value :=
  (y.1.1, fun m ↦ truncate N (y.1.2.2 m))

/-- The value depends continuously on the point. -/
theorem continuous_frameValue : Continuous (frameValue θ N) :=
  (continuous_fst.comp continuous_subtype_val).prodMk (continuous_pi fun m ↦
    continuous_truncate.comp ((continuous_apply m).comp
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))

/-- A point of the space of frames is admissible for its own plane only. -/
theorem isThetaValue_frameValue_iff {y : FrameSpace θ}
    (hy : y.1.2.1.1 ≤ LinearMap.range (TopCat.finiteCoordinates N))
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))} :
    (kind θ N).IsAdmissible V (frameValue θ N y) ↔
      y.1.2.1.1 = V.map (TopCat.finiteCoordinates N) := by
  obtain ⟨L, hL⟩ := y.2
  let T : (θ y.1.1).1 →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    truncate N ∘ₗ Finsupp.lcoeFun ∘ₗ y.1.2.1.1.subtype ∘ₗ L.toLinearMap
  have hc : ∀ w (hw : w ∈ (θ y.1.1).1), columnsMap (frameValue θ N y).2 w = T ⟨w, hw⟩ :=
    fun w hw ↦ by
    let c : ℕ → (θ y.1.1).1 := fun m ↦ ⟨projColumn (θ y.1.1) m, (projColumn_spec _ m).1⟩
    have h₁ : (frameValue θ N y).2 = T ∘ c := funext fun m ↦ congrArg (truncate N) (hL m)
    have h₂ : (⟨w, hw⟩ : (θ y.1.1).1) = Finsupp.linearCombination ℝ c w := Subtype.ext (by
      rw [← Submodule.subtype_apply, ← Submodule.subtype_apply,
        LinearMap.map_finsupp_linearCombination]
      exact (linearCombination_projColumn _ hw).symm)
    rw [h₁, h₂, LinearMap.map_finsupp_linearCombination]
    rfl
  let tr : (ℕ →₀ ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) := truncate N ∘ₗ Finsupp.lcoeFun
  have htr : ∀ p ∈ y.1.2.1.1, TopCat.finiteCoordinates N (tr p) = p := fun p hp ↦
    finiteCoordinates_truncate (hy hp)
  have hmap : (θ y.1.1).1.map (columnsMap (frameValue θ N y).2) = y.1.2.1.1.map tr := by
    ext v
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, (L ⟨w, hw⟩).2, (hc w hw).symm⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨_, (L.symm ⟨p, hp⟩).2, (hc _ (L.symm ⟨p, hp⟩).2).trans ?_⟩
      exact congrArg (fun q : y.1.2.1.1 ↦ tr q) (L.apply_symm_apply ⟨p, hp⟩)
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun m ↦ ?_, hmap.trans ?_, fun w hw h0 ↦ ?_⟩⟩
  · rw [← h.2.1]
    change _ = Submodule.map _ ((θ y.1.1).1.map (columnsMap (frameValue θ N y).2))
    rw [hmap, ← Submodule.map_comp]
    ext p
    exact ⟨fun hp ↦ ⟨p, hp, htr p hp⟩, fun ⟨q, hq, hqp⟩ ↦ hqp ▸ (htr q hq).symm ▸ hq⟩
  · exact (hc _ (projColumn_spec _ m).1).trans (congrArg (truncate N) (hL m).symm)
  · rw [h, ← Submodule.map_comp]
    convert Submodule.map_id V
    ext e : 1
    exact truncate_finiteCoordinates e
  · have h₁ : (L ⟨w, hw⟩ : ℕ →₀ ℝ) = 0 := by
      rw [← htr _ (L ⟨w, hw⟩).2, show tr (L ⟨w, hw⟩) = 0 from (hc w hw).symm.trans h0, map_zero]
    exact congrArg Subtype.val ((map_eq_zero_iff L L.injective).1 (Subtype.ext h₁))

variable (N) in
open Classical in
/-- The part of a graph in `ℝ^N`, as a member. -/
def graphMember (Gr : Set ((ℕ →₀ ℝ) × FrameSpace θ)) : Member (kind θ N) := fun e ↦
  if h : ∃ y, (TopCat.finiteCoordinates N e, y) ∈ Gr then some (frameValue θ N h.choose) else none

open Classical in
variable {θ} in
/-- The value of the member of a graph depends only on the points of the graph above. -/
theorem graphMember_congr {Gr Gr' : Set ((ℕ →₀ ℝ) × FrameSpace θ)} {e e' : EuclideanSpace ℝ (Fin N)}
    (h : ∀ y, (TopCat.finiteCoordinates N e, y) ∈ Gr ↔ (TopCat.finiteCoordinates N e', y) ∈ Gr') :
    graphMember θ N Gr e = graphMember θ N Gr' e' :=
  congrArg (fun S : FrameSpace θ → Prop ↦ if h : ∃ y, S y then some (frameValue θ N h.choose)
    else none) (funext fun y ↦ propext (h y))

/-- The value of the member of a graph at a point where the graph has one value. -/
theorem graphMember_apply {Gr : Set ((ℕ →₀ ℝ) × FrameSpace θ)} {e : EuclideanSpace ℝ (Fin N)}
    {y : FrameSpace θ} (h : (TopCat.finiteCoordinates N e, y) ∈ Gr)
    (hy : ∀ y', (TopCat.finiteCoordinates N e, y') ∈ Gr → y' = y) :
    graphMember θ N Gr e = some (frameValue θ N y) := by
  have he : ∃ y, (TopCat.finiteCoordinates N e, y) ∈ Gr := ⟨y, h⟩
  rw [graphMember, dif_pos he, hy _ he.choose_spec]

/-- The points of the member of a graph. -/
theorem mem_carrier_graphMember {Gr : Set ((ℕ →₀ ℝ) × FrameSpace θ)}
    {e : EuclideanSpace ℝ (Fin N)} :
    e ∈ carrier (graphMember θ N Gr) ↔ ∃ y, (TopCat.finiteCoordinates N e, y) ∈ Gr := by
  show (graphMember θ N Gr e).isSome = true ↔ _
  rw [graphMember]
  split_ifs with h <;> simp [h]

end CobordismProgram.Topological
