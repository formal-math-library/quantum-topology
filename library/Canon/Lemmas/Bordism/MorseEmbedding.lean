/-
The embedding theorem for elementary Morse data on two-dimensional bordisms.
-/
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.FlowCollar
import Canon.Lemmas.Bordism.MorseCross

/-!
# The embedding theorem for elementary Morse data

Let `E` and `W` be two-dimensional bordisms with the same incoming end, each with an adapted
Morse function, a gradient-like field and a Morse chart around a critical point which is the only
critical point at or below a level `t`.  If the two data have the same lowest value, the same
critical value, charts of the same radius and signs, and if the slabs of the two charts are
attached to the incoming end in the same way, then the flows identify the parts of `E` and `W`
at or below the level `t`.

The identification is the correspondence `BordismB.Matches`: the two critical points correspond,
and two other points correspond when they are reached in the same time along the two flows,
either from the same point of the incoming end or from points of the two slabs with the same
coordinates.  The hypotheses are collected in `BordismB.IsMatched`, which is symmetric in the two
data (`BordismB.IsMatched.symm`); this gives at once that the correspondence is a partial
function and that it is injective, that it is defined everywhere below the level and that it is
onto.

## Main results

* `BordismB.IsMatched.matches_unique`, `BordismB.IsMatched.exists_matches`: the correspondence is
  a function on the part of the first bordism at or below the level.
* `BordismB.IsMatched.exists_flowsTo_of_matches`: the correspondence carries flow lines to flow
  lines.
* `BordismB.FlowsTo.isLocalDiffeomorphAt_of_flowsTo`, `BordismB.FlowsTo.preservesAt_of_flowsTo`:
  a map which carries flow lines to flow lines stays an orientation-preserving local
  diffeomorphism along a flow line.
* `BordismB.IsElementary.exists_embedding`: the embedding theorem, for a model `E` whose highest
  value is the level `t`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

namespace BordismB

section Single

variable {M N M' N' : ClosedOrientedManifold 1} {W : BordismB M N} {f : W.carrier → ℝ}
  {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x} {χ : OpenPartialHomeomorph W.carrier ℂ}
  {p : W.carrier} {a b r ε₁ ε₂ t η ζ : ℝ}

/-- The duration of a flow line is not negative. -/
theorem FlowsTo.nonneg {τ : ℝ} {x x' : W.carrier} (h : FlowsTo W f X τ x x') : 0 ≤ τ :=
  h.1

/-- An adapted Morse function takes its highest value at the foot of every line of the
out-collar. -/
theorem IsMorseOn.apply_outCollar_zero (h : IsMorseOn W f a b) (y : N.carrier) :
    f (W.outCollar (halfLineMk 0, y)) = b :=
  h.apply_outCollar_of_eq_zero ((halfLine_coord_eq_zero_iff _).2 rfl)

/-- In an elementary Morse datum a point at or below the level, other than the distinguished
critical point, is not critical. -/
theorem IsElementary.notMem_criticalSet (h : IsElementary W f X χ p a b r ε₁ ε₂ t)
    {x : W.carrier} (hx : f x ≤ t) (hne : x ≠ p) : x ∉ criticalSet W f :=
  fun hc => hne (h.eq_of_le x hc hx)

/-- In an elementary Morse datum a point above the critical level flows for any time that
keeps it at or below the level. -/
theorem IsElementary.exists_flowsTo_of_lt (h : IsElementary W f X χ p a b r ε₁ ε₂ t)
    {x : W.carrier} {σ : ℝ} (hx : x ∉ criticalSet W f) (hpx : f p < f x) (hσ : 0 ≤ σ)
    (hxσ : f x + σ ≤ t) : ∃ x', FlowsTo W f X σ x x' := by
  have hcont : Continuous f := h.isMorseOn.contMDiff.continuous
  have hU : IsOpen ({x' | f x' < f x} ∪ {x' | t < f x'}) :=
    (isOpen_lt hcont continuous_const).union (isOpen_lt continuous_const hcont)
  have hcU : criticalSet W f ⊆ {x' | f x' < f x} ∪ {x' | t < f x'} := by
    intro x' hx'
    by_cases hle : f x' ≤ t
    · left
      rw [h.eq_of_le x' hx' hle]
      exact hpx
    · right
      exact not_le.1 hle
  rcases h.isGradientLike.exists_flowsTo_of_isOpen' h.isMorseOn hU hcU hx with
    ⟨y, hy⟩ | ⟨τ, x₁, hx₁, hfl⟩
  · obtain ⟨x', hx', -⟩ := hy.exists_split (σ := σ) ⟨hσ, by linarith [h.le]⟩
    exact ⟨x', hx'⟩
  · have e := hfl.apply_eq h.isGradientLike
    have hτ := hfl.nonneg
    rcases hx₁ with hx₁ | hx₁
    · exfalso
      have : f x₁ < f x := hx₁
      linarith
    · have : t < f x₁ := hx₁
      obtain ⟨x', hx', -⟩ := hfl.exists_split (σ := σ) ⟨hσ, by linarith⟩
      exact ⟨x', hx'⟩

/-- A Morse chart has an open neighbourhood of its centre inside the slab on which the function
stays strictly within `η` of the critical value. -/
theorem IsMorseChart.exists_isOpen_subset_chartSlab (hχ : IsMorseChart W f X χ p r ε₁ ε₂)
    (hf : Continuous f) (hη : 0 < η) (hζ : 0 < ζ) :
    ∃ U : Set W.carrier, IsOpen U ∧ p ∈ U ∧ U ⊆ chartSlab f χ p η ζ ∧
      ∀ x ∈ U, |f x - f p| < η := by
  have hA : IsOpen (χ.source ∩ χ ⁻¹' {w : ℂ | |w.re * w.im| < ζ}) := by
    refine χ.continuousOn.isOpen_inter_preimage χ.open_source ?_
    exact isOpen_lt (by fun_prop) continuous_const
  have hB : IsOpen {x : W.carrier | |f x - f p| < η} :=
    isOpen_lt (by fun_prop) continuous_const
  refine ⟨(χ.source ∩ χ ⁻¹' {w : ℂ | |w.re * w.im| < ζ}) ∩ {x | |f x - f p| < η}, hA.inter hB,
    ⟨⟨hχ.mem_source, ?_⟩, ?_⟩, ?_, fun x hx => hx.2⟩
  · change |(χ p).re * (χ p).im| < ζ
    rw [hχ.apply_eq]
    simpa using hζ
  · change |f p - f p| < η
    simpa using hη
  · intro x hx
    exact ⟨hx.1.1, le_of_lt hx.2, hx.1.2⟩

/-- Two Morse charts of the same radius and signs: the second chart composed with the first
carries the slab of the first to the slab of the second, with the same height over the critical
value, and is inverted by the composite in the other order. -/
theorem IsMorseChart.symm_apply_mem_chartSlab {W' : BordismB M' N'} {f' : W'.carrier → ℝ}
    {X' : (x : W'.carrier) → TangentSpace (𝓡∂ 2) x} {χ' : OpenPartialHomeomorph W'.carrier ℂ}
    {p' : W'.carrier} (hχ : IsMorseChart W f X χ p r ε₁ ε₂)
    (hχ' : IsMorseChart W' f' X' χ' p' r ε₁ ε₂) {z : W.carrier}
    (hz : z ∈ chartSlab f χ p η ζ) :
    χ'.symm (χ z) ∈ chartSlab f' χ' p' η ζ ∧ f' (χ'.symm (χ z)) - f' p' = f z - f p ∧
      χ.symm (χ' (χ'.symm (χ z))) = z := by
  have hw : χ z ∈ χ.target := χ.map_source hz.1
  have hw' : χ z ∈ χ'.target := by
    rw [hχ'.target_eq, ← hχ.target_eq]
    exact hw
  have h1 : χ' (χ'.symm (χ z)) = χ z := χ'.right_inv hw'
  have h2 : f' (χ'.symm (χ z)) - f' p' = f z - f p := by
    have e1 := hχ'.apply_symm _ hw'
    have e2 := hχ.apply_symm _ hw
    rw [χ.left_inv hz.1] at e2
    rw [e1, e2]
    ring
  refine ⟨⟨χ'.map_target hw', ?_, ?_⟩, h2, ?_⟩
  · rw [h2]
    exact hz.2.1
  · rw [h1]
    exact hz.2.2
  · rw [h1]
    exact χ.left_inv hz.1

end Single

section Pair

variable {M N₁ N₂ : ClosedOrientedManifold 1} {W₁ : BordismB M N₁} {f₁ : W₁.carrier → ℝ}
  {X₁ : (x : W₁.carrier) → TangentSpace (𝓡∂ 2) x} {χ₁ : OpenPartialHomeomorph W₁.carrier ℂ}
  {p₁ : W₁.carrier} {W₂ : BordismB M N₂} {f₂ : W₂.carrier → ℝ}
  {X₂ : (x : W₂.carrier) → TangentSpace (𝓡∂ 2) x} {χ₂ : OpenPartialHomeomorph W₂.carrier ℂ}
  {p₂ : W₂.carrier} {a b₁ b₂ r ε₁ ε₂ t η ζ : ℝ}

/-- Two elementary Morse data below the same level `t` on bordisms with the same incoming end
are matched: they have the same lowest value `a`, the same critical value, Morse charts of the
same radius and signs, a slab of the charts given by `η` and `ζ` which lies between the lowest
value and the level, and the slab of the first is attached to the incoming end as the slab of
the second is: a flow line of the first datum from the incoming end to the bottom of the slab
gives a flow line of the second datum from the same point of the incoming end to the
corresponding point of its slab. -/
structure IsMatched (W₁ : BordismB M N₁) (f₁ : W₁.carrier → ℝ)
    (X₁ : (x : W₁.carrier) → TangentSpace (𝓡∂ 2) x) (χ₁ : OpenPartialHomeomorph W₁.carrier ℂ)
    (p₁ : W₁.carrier) (W₂ : BordismB M N₂) (f₂ : W₂.carrier → ℝ)
    (X₂ : (x : W₂.carrier) → TangentSpace (𝓡∂ 2) x) (χ₂ : OpenPartialHomeomorph W₂.carrier ℂ)
    (p₂ : W₂.carrier) (a b₁ b₂ r ε₁ ε₂ t η ζ : ℝ) : Prop where
  /-- The first datum is elementary. -/
  left : IsElementary W₁ f₁ X₁ χ₁ p₁ a b₁ r ε₁ ε₂ t
  /-- The second datum is elementary. -/
  right : IsElementary W₂ f₂ X₂ χ₂ p₂ a b₂ r ε₁ ε₂ t
  /-- The critical values agree. -/
  apply_eq : f₁ p₁ = f₂ p₂
  /-- The height of the slab is positive. -/
  pos : 0 < η
  /-- The width of the slab is positive. -/
  pos' : 0 < ζ
  /-- The slab lies above the lowest value. -/
  lt_sub : a < f₁ p₁ - η
  /-- The slab lies below the level. -/
  add_lt : f₁ p₁ + η < t
  /-- The closed slab lies in the disc of the charts. -/
  norm_lt : ∀ z : ℂ, |ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2| ≤ η → |z.re * z.im| ≤ ζ → ‖z‖ < r
  /-- At an extremum the slab is the whole part of the disc between the two levels. -/
  lt_of_eq : ε₁ = ε₂ → η < 2 * ζ
  /-- The slabs are attached to the incoming end in the same way. -/
  flowsTo : ∀ (y : M.carrier) (z : W₁.carrier), z ∈ chartSlab f₁ χ₁ p₁ η ζ →
    f₁ z = f₁ p₁ - η → FlowsTo W₁ f₁ X₁ (f₁ p₁ - η - a) (W₁.inCollar (halfLineMk 0, y)) z →
    FlowsTo W₂ f₂ X₂ (f₂ p₂ - η - a) (W₂.inCollar (halfLineMk 0, y)) (χ₂.symm (χ₁ z))

namespace IsMatched

/-- The converse of the attaching condition of matched data: a flow line of the second datum
from the incoming end to the bottom of its slab gives a flow line of the first datum. -/
theorem flowsTo_symm (h : IsMatched W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ a b₁ b₂ r ε₁ ε₂ t η ζ)
    (y : M.carrier) (x : W₂.carrier) (hx : x ∈ chartSlab f₂ χ₂ p₂ η ζ) (hfx : f₂ x = f₂ p₂ - η)
    (hfl : FlowsTo W₂ f₂ X₂ (f₂ p₂ - η - a) (W₂.inCollar (halfLineMk 0, y)) x) :
    FlowsTo W₁ f₁ X₁ (f₁ p₁ - η - a) (W₁.inCollar (halfLineMk 0, y)) (χ₁.symm (χ₂ x)) := by
  obtain ⟨hzS, hlev, hback⟩ :=
    h.right.isMorseChart.symm_apply_mem_chartSlab h.left.isMorseChart hx
  have hη := h.pos
  have hfz : f₁ (χ₁.symm (χ₂ x)) = f₁ p₁ - η := by linarith
  have hcrit : χ₁.symm (χ₂ x) ∉ criticalSet W₁ f₁ :=
    h.left.notMem_criticalSet (by rw [hfz]; linarith [h.add_lt])
      (fun he => by rw [he] at hfz; linarith)
  have hU : IsOpen {z' : W₁.carrier | f₁ p₁ - η < f₁ z'} :=
    isOpen_lt continuous_const h.left.isMorseOn.contMDiff.continuous
  have hcU : criticalSet W₁ f₁ ⊆ {z' | f₁ p₁ - η < f₁ z'} := by
    intro z' hz'
    by_cases hle : f₁ z' ≤ t
    · rw [h.left.eq_of_le z' hz' hle]
      change f₁ p₁ - η < f₁ p₁
      linarith
    · change f₁ p₁ - η < f₁ z'
      linarith [h.add_lt]
  rcases h.left.isGradientLike.exists_flowsTo_of_isOpen h.left.isMorseOn hU hcU hcrit with
    ⟨y', hy'⟩ | ⟨τ, z', hz', hfl'⟩
  · rw [hfz] at hy'
    have h2 := h.flowsTo y' _ hzS hfz hy'
    rw [hback] at h2
    have hyy : W₂.inCollar (halfLineMk 0, y') = W₂.inCollar (halfLineMk 0, y) :=
      h2.unique_left h.right.isMorseOn h.right.isGradientLike hfl
    have hy : y' = y := (Prod.mk.inj (W₂.injective_inCollar hyy)).2
    rw [← hy]
    exact hy'
  · exfalso
    have e := hfl'.apply_eq h.left.isGradientLike
    have hτ := hfl'.nonneg
    have hz'' : f₁ p₁ - η < f₁ z' := hz'
    linarith

/-- Matched data are matched in the other order. -/
theorem symm (h : IsMatched W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ a b₁ b₂ r ε₁ ε₂ t η ζ) :
    IsMatched W₂ f₂ X₂ χ₂ p₂ W₁ f₁ X₁ χ₁ p₁ a b₂ b₁ r ε₁ ε₂ t η ζ where
  left := h.right
  right := h.left
  apply_eq := h.apply_eq.symm
  pos := h.pos
  pos' := h.pos'
  lt_sub := h.apply_eq ▸ h.lt_sub
  add_lt := h.apply_eq ▸ h.add_lt
  norm_lt := h.norm_lt
  lt_of_eq := h.lt_of_eq
  flowsTo := h.flowsTo_symm

/-- In matched data a flow line of the first datum that starts in the slab stays in it up to
the top level of the slab. -/
theorem mem_chartSlab_of_flowsTo
    (h : IsMatched W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ a b₁ b₂ r ε₁ ε₂ t η ζ) {τ : ℝ}
    {z z' : W₁.carrier} (hf : FlowsTo W₁ f₁ X₁ τ z z') (hz : z ∈ chartSlab f₁ χ₁ p₁ η ζ)
    (hz' : f₁ z' ≤ f₁ p₁ + η) : z' ∈ chartSlab f₁ χ₁ p₁ η ζ :=
  h.left.isMorseChart.mem_chartSlab_of_flowsTo h.left.isGradientLike h.norm_lt h.lt_of_eq hf hz
    hz'

/-- In matched data a flow line of the first datum that ends in the slab has been in it from
the bottom level of the slab on. -/
theorem mem_chartSlab_of_flowsTo'
    (h : IsMatched W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ a b₁ b₂ r ε₁ ε₂ t η ζ) {τ : ℝ}
    {z z' : W₁.carrier} (hf : FlowsTo W₁ f₁ X₁ τ z z') (hz' : z' ∈ chartSlab f₁ χ₁ p₁ η ζ)
    (hz : f₁ p₁ - η ≤ f₁ z) : z ∈ chartSlab f₁ χ₁ p₁ η ζ :=
  h.left.isMorseChart.mem_chartSlab_of_flowsTo' h.left.isGradientLike h.norm_lt h.lt_of_eq hf hz'
    hz

/-- In matched data the charts carry a flow line in the slab of the first datum to a flow line
of the second datum. -/
theorem flowsTo_symm_comp (h : IsMatched W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ a b₁ b₂ r ε₁ ε₂ t η ζ)
    {τ : ℝ} {z z' : W₁.carrier} (hf : FlowsTo W₁ f₁ X₁ τ z z')
    (hz : z ∈ chartSlab f₁ χ₁ p₁ η ζ) (hz' : z' ∈ chartSlab f₁ χ₁ p₁ η ζ) :
    FlowsTo W₂ f₂ X₂ τ (χ₂.symm (χ₁ z)) (χ₂.symm (χ₁ z')) :=
  h.left.isMorseChart.flowsTo_symm_comp h.left.isGradientLike h.right.isMorseChart h.norm_lt
    h.lt_of_eq hf hz hz'

/-- In matched data the point of the second slab that corresponds to a point of the first slab
lies at the same height. -/
theorem apply_symm_apply (h : IsMatched W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ a b₁ b₂ r ε₁ ε₂ t η ζ)
    {z : W₁.carrier} (hz : z ∈ chartSlab f₁ χ₁ p₁ η ζ) : f₂ (χ₂.symm (χ₁ z)) = f₁ z := by
  obtain ⟨-, hlev, -⟩ := h.left.isMorseChart.symm_apply_mem_chartSlab h.right.isMorseChart hz
  linarith [h.apply_eq]

/-- In matched data a flow line of the first datum from the slab, ending at or below the
level, has a counterpart of the same duration in the second datum, from the corresponding point
of the second slab. -/
theorem exists_flowsTo_of_mem_chartSlab
    (h : IsMatched W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ a b₁ b₂ r ε₁ ε₂ t η ζ) {z₀ z : W₁.carrier}
    {τ : ℝ} (hz₀ : z₀ ∈ chartSlab f₁ χ₁ p₁ η ζ) (hfl : FlowsTo W₁ f₁ X₁ τ z₀ z)
    (hz : f₁ z ≤ t) : ∃ x, FlowsTo W₂ f₂ X₂ τ (χ₂.symm (χ₁ z₀)) x := by
  have hτ := hfl.apply_eq h.left.isGradientLike
  by_cases hle : f₁ z ≤ f₁ p₁ + η
  · exact ⟨_, h.flowsTo_symm_comp hfl hz₀ (h.mem_chartSlab_of_flowsTo hfl hz₀ hle)⟩
  · have hlt : f₁ p₁ + η < f₁ z := not_le.1 hle
    have h0 : f₁ z₀ ≤ f₁ p₁ + η := by
      have := abs_le.1 hz₀.2.1
      linarith
    obtain ⟨zt, hA, hB⟩ := hfl.exists_split (σ := f₁ p₁ + η - f₁ z₀)
      ⟨by linarith, by linarith⟩
    have hzt : f₁ zt = f₁ p₁ + η := by
      rw [hA.apply_eq h.left.isGradientLike]
      ring
    have hztS := h.mem_chartSlab_of_flowsTo hA hz₀ hzt.le
    have hA' := h.flowsTo_symm_comp hA hz₀ hztS
    have hlev := h.apply_symm_apply hztS
    obtain ⟨x, hx⟩ := h.right.exists_flowsTo_of_lt hA'.notMem_criticalSet_right
      (σ := τ - (f₁ p₁ + η - f₁ z₀)) (by rw [hlev, hzt, ← h.apply_eq]; linarith [h.pos])
      (by linarith) (by rw [hlev, hzt]; linarith)
    exact ⟨x, (hA'.trans hx).congr_time (by ring)⟩

/-- In matched data a flow line of the first datum from the incoming end into the slab has a
counterpart of the same duration in the second datum, from the same point of the incoming end
to the corresponding point of the second slab. -/
theorem flowsTo_inCollar_of_mem_chartSlab
    (h : IsMatched W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ a b₁ b₂ r ε₁ ε₂ t η ζ) {y : M.carrier}
    {z₀ : W₁.carrier} {σ : ℝ} (hz₀ : z₀ ∈ chartSlab f₁ χ₁ p₁ η ζ)
    (hfl : FlowsTo W₁ f₁ X₁ σ (W₁.inCollar (halfLineMk 0, y)) z₀) :
    FlowsTo W₂ f₂ X₂ σ (W₂.inCollar (halfLineMk 0, y)) (χ₂.symm (χ₁ z₀)) := by
  have e := hfl.apply_eq h.left.isGradientLike
  rw [h.left.isMorseOn.apply_inCollar_zero] at e
  have h0 : f₁ p₁ - η ≤ f₁ z₀ := by
    have := abs_le.1 hz₀.2.1
    linarith
  obtain ⟨zb, hA, hB⟩ := hfl.exists_split (σ := f₁ p₁ - η - a)
    ⟨by linarith [h.lt_sub], by linarith⟩
  have hzb : f₁ zb = f₁ p₁ - η := by
    rw [hA.apply_eq h.left.isGradientLike, h.left.isMorseOn.apply_inCollar_zero]
    ring
  have hzbS := h.mem_chartSlab_of_flowsTo' hB hz₀ hzb.ge
  have h1 := h.flowsTo y zb hzbS hzb hA
  have h2 := h.flowsTo_symm_comp hB hzbS hz₀
  exact (h1.trans h2).congr_time (by rw [h.apply_eq]; ring)

/-- In matched data a flow line of the first datum from the incoming end, ending at or below
the level, has a counterpart of the same duration in the second datum, from the same point of
the incoming end. -/
theorem exists_flowsTo_inCollar
    (h : IsMatched W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ a b₁ b₂ r ε₁ ε₂ t η ζ) {y : M.carrier}
    {z : W₁.carrier} {τ : ℝ} (hfl : FlowsTo W₁ f₁ X₁ τ (W₁.inCollar (halfLineMk 0, y)) z)
    (hz : f₁ z ≤ t) : ∃ x, FlowsTo W₂ f₂ X₂ τ (W₂.inCollar (halfLineMk 0, y)) x := by
  have e := hfl.apply_eq h.left.isGradientLike
  rw [h.left.isMorseOn.apply_inCollar_zero] at e
  have hτ := hfl.nonneg
  have ha := h.right.isMorseOn.apply_inCollar_zero y
  have hcrit : W₂.inCollar (halfLineMk 0, y) ∉ criticalSet W₂ f₂ :=
    h.right.notMem_criticalSet (by rw [ha]; linarith)
      (fun he => by rw [he] at ha; linarith [h.lt_sub, h.pos, h.apply_eq])
  have hcont : Continuous f₂ := h.right.isMorseOn.contMDiff.continuous
  obtain ⟨U, hUo, hpU, hUS, -⟩ :=
    h.right.isMorseChart.exists_isOpen_subset_chartSlab hcont h.pos h.pos'
  have hU' : IsOpen (U ∪ {x' | t < f₂ x'}) := hUo.union (isOpen_lt continuous_const hcont)
  have hcU : criticalSet W₂ f₂ ⊆ U ∪ {x' | t < f₂ x'} := by
    intro x' hx'
    by_cases hle : f₂ x' ≤ t
    · left
      rw [h.right.eq_of_le x' hx' hle]
      exact hpU
    · right
      exact not_le.1 hle
  rcases h.right.isGradientLike.exists_flowsTo_of_isOpen' h.right.isMorseOn hU' hcU hcrit with
    ⟨y', hy'⟩ | ⟨τ₁, x₁, hx₁, hfl₁⟩
  · rw [ha] at hy'
    obtain ⟨x, hx, -⟩ := hy'.exists_split (σ := τ) ⟨hτ, by linarith [h.right.le]⟩
    exact ⟨x, hx⟩
  · by_cases hττ : τ ≤ τ₁
    · obtain ⟨x, hx, -⟩ := hfl₁.exists_split (σ := τ) ⟨hτ, hττ⟩
      exact ⟨x, hx⟩
    · have hlt : τ₁ < τ := not_le.1 hττ
      have e₁ := hfl₁.apply_eq h.right.isGradientLike
      rw [ha] at e₁
      have hx₁S : x₁ ∈ chartSlab f₂ χ₂ p₂ η ζ := by
        rcases hx₁ with hx₁ | hx₁
        · exact hUS hx₁
        · exfalso
          have : t < f₂ x₁ := hx₁
          linarith
      obtain ⟨hz₁S, -, hback⟩ :=
        h.right.isMorseChart.symm_apply_mem_chartSlab h.left.isMorseChart hx₁S
      have h3 := h.symm.flowsTo_inCollar_of_mem_chartSlab hx₁S hfl₁
      obtain ⟨z₁, hA, hB⟩ := hfl.exists_split (σ := τ₁) ⟨hfl₁.nonneg, hlt.le⟩
      have hz₁ : z₁ = χ₁.symm (χ₂ x₁) :=
        hA.unique_right h.left.isMorseOn h.left.isGradientLike h3
      rw [hz₁] at hB
      obtain ⟨x, hx⟩ := h.exists_flowsTo_of_mem_chartSlab hz₁S hB hz
      rw [hback] at hx
      exact ⟨x, (hfl₁.trans hx).congr_time (by ring)⟩

end IsMatched

/-- The correspondence between the points of two elementary Morse data on bordisms with the
same incoming end: the distinguished critical points correspond, and two points which are not
critical correspond when they are reached in the same time along the flows, either from the
same point of the incoming end, or from a point of the slab of the first chart and the point of
the second slab with the same coordinates. -/
def Matches (W₁ : BordismB M N₁) (f₁ : W₁.carrier → ℝ)
    (X₁ : (x : W₁.carrier) → TangentSpace (𝓡∂ 2) x) (χ₁ : OpenPartialHomeomorph W₁.carrier ℂ)
    (p₁ : W₁.carrier) (W₂ : BordismB M N₂) (f₂ : W₂.carrier → ℝ)
    (X₂ : (x : W₂.carrier) → TangentSpace (𝓡∂ 2) x) (χ₂ : OpenPartialHomeomorph W₂.carrier ℂ)
    (p₂ : W₂.carrier) (η ζ : ℝ) (z : W₁.carrier) (x : W₂.carrier) : Prop :=
  (z = p₁ ∧ x = p₂) ∨
    (∃ (y : M.carrier) (τ : ℝ), FlowsTo W₁ f₁ X₁ τ (W₁.inCollar (halfLineMk 0, y)) z ∧
      FlowsTo W₂ f₂ X₂ τ (W₂.inCollar (halfLineMk 0, y)) x) ∨
    ∃ (z₀ : W₁.carrier) (τ : ℝ), z₀ ∈ chartSlab f₁ χ₁ p₁ η ζ ∧ FlowsTo W₁ f₁ X₁ τ z₀ z ∧
      FlowsTo W₂ f₂ X₂ τ (χ₂.symm (χ₁ z₀)) x

namespace IsMatched

/-- The correspondence of matched data is symmetric. -/
theorem matches_symm (h : IsMatched W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ a b₁ b₂ r ε₁ ε₂ t η ζ)
    {z : W₁.carrier} {x : W₂.carrier} (hm : Matches W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ η ζ z x) :
    Matches W₂ f₂ X₂ χ₂ p₂ W₁ f₁ X₁ χ₁ p₁ η ζ x z := by
  rcases hm with ⟨hz, hx⟩ | ⟨y, τ, h1, h2⟩ | ⟨z₀, τ, hz₀, h1, h2⟩
  · exact Or.inl ⟨hx, hz⟩
  · exact Or.inr (Or.inl ⟨y, τ, h2, h1⟩)
  · obtain ⟨hS, -, hback⟩ :=
      h.left.isMorseChart.symm_apply_mem_chartSlab h.right.isMorseChart hz₀
    exact Or.inr (Or.inr ⟨_, τ, hS, h2, by rw [hback]; exact h1⟩)

/-- Two flow lines of the first datum from the slab to the same point have counterparts in the
second datum with the same end point. -/
theorem eq_of_flowsTo_of_mem_chartSlab
    (h : IsMatched W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ a b₁ b₂ r ε₁ ε₂ t η ζ) {z₀ z₀' z : W₁.carrier}
    {x x' : W₂.carrier} {τ τ' : ℝ} (hz₀ : z₀ ∈ chartSlab f₁ χ₁ p₁ η ζ)
    (hz₀' : z₀' ∈ chartSlab f₁ χ₁ p₁ η ζ) (h1 : FlowsTo W₁ f₁ X₁ τ z₀ z)
    (h2 : FlowsTo W₂ f₂ X₂ τ (χ₂.symm (χ₁ z₀)) x) (h1' : FlowsTo W₁ f₁ X₁ τ' z₀' z)
    (h2' : FlowsTo W₂ f₂ X₂ τ' (χ₂.symm (χ₁ z₀')) x') : x = x' := by
  wlog hle : τ' ≤ τ generalizing z₀ z₀' x x' τ τ'
  · exact (this hz₀' hz₀ h1' h2' h1 h2 (le_of_not_ge hle)).symm
  obtain ⟨z₁, hA, hB⟩ := h1.exists_split (σ := τ - τ') ⟨by linarith, by linarith [h1'.nonneg]⟩
  have hz₁ : z₁ = z₀' :=
    (hB.congr_time (by ring)).unique_left h.left.isMorseOn h.left.isGradientLike h1'
  rw [hz₁] at hA
  have hC := h.flowsTo_symm_comp hA hz₀ hz₀'
  exact h2.unique_right h.right.isMorseOn h.right.isGradientLike
    ((hC.trans h2').congr_time (by ring))

/-- Two flow lines of the first datum from the incoming end to the same point have
counterparts in the second datum with the same end point. -/
theorem eq_of_flowsTo_inCollar
    (h : IsMatched W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ a b₁ b₂ r ε₁ ε₂ t η ζ) {y y' : M.carrier}
    {z : W₁.carrier} {x x' : W₂.carrier} {τ τ' : ℝ}
    (h1 : FlowsTo W₁ f₁ X₁ τ (W₁.inCollar (halfLineMk 0, y)) z)
    (h2 : FlowsTo W₂ f₂ X₂ τ (W₂.inCollar (halfLineMk 0, y)) x)
    (h1' : FlowsTo W₁ f₁ X₁ τ' (W₁.inCollar (halfLineMk 0, y')) z)
    (h2' : FlowsTo W₂ f₂ X₂ τ' (W₂.inCollar (halfLineMk 0, y')) x') : x = x' := by
  have e1 := h1.apply_eq h.left.isGradientLike
  have e2 := h1'.apply_eq h.left.isGradientLike
  rw [h.left.isMorseOn.apply_inCollar_zero] at e1 e2
  have hτ : τ' = τ := by linarith
  rw [hτ] at h1' h2'
  have hyy := h1.unique_left h.left.isMorseOn h.left.isGradientLike h1'
  have hy : y = y' := (Prod.mk.inj (W₁.injective_inCollar hyy)).2
  rw [← hy] at h2'
  exact h2.unique_right h.right.isMorseOn h.right.isGradientLike h2'

/-- A flow line of the first datum from the incoming end and one from the slab to the same
point have counterparts in the second datum with the same end point. -/
theorem eq_of_flowsTo_inCollar_of_mem_chartSlab
    (h : IsMatched W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ a b₁ b₂ r ε₁ ε₂ t η ζ) {y : M.carrier}
    {z₀ z : W₁.carrier} {x x' : W₂.carrier} {τ τ' : ℝ}
    (h1 : FlowsTo W₁ f₁ X₁ τ (W₁.inCollar (halfLineMk 0, y)) z)
    (h2 : FlowsTo W₂ f₂ X₂ τ (W₂.inCollar (halfLineMk 0, y)) x)
    (hz₀ : z₀ ∈ chartSlab f₁ χ₁ p₁ η ζ) (h1' : FlowsTo W₁ f₁ X₁ τ' z₀ z)
    (h2' : FlowsTo W₂ f₂ X₂ τ' (χ₂.symm (χ₁ z₀)) x') : x = x' := by
  have e1 := h1.apply_eq h.left.isGradientLike
  have e2 := h1'.apply_eq h.left.isGradientLike
  rw [h.left.isMorseOn.apply_inCollar_zero] at e1
  have h0 : f₁ p₁ - η ≤ f₁ z₀ := by
    have := abs_le.1 hz₀.2.1
    linarith
  obtain ⟨z₁, hA, hB⟩ := h1.exists_split (σ := τ - τ')
    ⟨by linarith [h.lt_sub], by linarith [h1'.nonneg]⟩
  have hz₁ : z₁ = z₀ :=
    (hB.congr_time (by ring)).unique_left h.left.isMorseOn h.left.isGradientLike h1'
  rw [hz₁] at hA
  have hC := h.flowsTo_inCollar_of_mem_chartSlab hz₀ hA
  exact h2.unique_right h.right.isMorseOn h.right.isGradientLike
    ((hC.trans h2').congr_time (by ring))

/-- The correspondence of matched data is a partial function. -/
theorem matches_unique (h : IsMatched W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ a b₁ b₂ r ε₁ ε₂ t η ζ)
    {z : W₁.carrier} {x x' : W₂.carrier}
    (hm : Matches W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ η ζ z x)
    (hm' : Matches W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ η ζ z x') : x = x' := by
  have hp := h.left.mem_criticalSet
  rcases hm with ⟨hz, hx⟩ | ⟨y, τ, h1, h2⟩ | ⟨z₀, τ, hz₀, h1, h2⟩
  · rcases hm' with ⟨-, hx'⟩ | ⟨y', τ', h1', -⟩ | ⟨z₀', τ', -, h1', -⟩
    · rw [hx, hx']
    · exact absurd (hz ▸ hp) h1'.notMem_criticalSet_right
    · exact absurd (hz ▸ hp) h1'.notMem_criticalSet_right
  · rcases hm' with ⟨hz', -⟩ | ⟨y', τ', h1', h2'⟩ | ⟨z₀', τ', hz₀', h1', h2'⟩
    · exact absurd (hz' ▸ hp) h1.notMem_criticalSet_right
    · exact h.eq_of_flowsTo_inCollar h1 h2 h1' h2'
    · exact h.eq_of_flowsTo_inCollar_of_mem_chartSlab h1 h2 hz₀' h1' h2'
  · rcases hm' with ⟨hz', -⟩ | ⟨y', τ', h1', h2'⟩ | ⟨z₀', τ', hz₀', h1', h2'⟩
    · exact absurd (hz' ▸ hp) h1.notMem_criticalSet_right
    · exact (h.eq_of_flowsTo_inCollar_of_mem_chartSlab h1' h2' hz₀ h1 h2).symm
    · exact h.eq_of_flowsTo_of_mem_chartSlab hz₀ hz₀' h1 h2 h1' h2'

/-- In matched data every point of the first datum at or below the level has a corresponding
point. -/
theorem exists_matches (h : IsMatched W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ a b₁ b₂ r ε₁ ε₂ t η ζ)
    {z : W₁.carrier} (hz : f₁ z ≤ t) :
    ∃ x, Matches W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ η ζ z x := by
  by_cases hzp : z = p₁
  · exact ⟨p₂, Or.inl ⟨hzp, rfl⟩⟩
  have hcrit := h.left.notMem_criticalSet hz hzp
  have hcont : Continuous f₁ := h.left.isMorseOn.contMDiff.continuous
  obtain ⟨U, hUo, hpU, hUS, -⟩ :=
    h.left.isMorseChart.exists_isOpen_subset_chartSlab hcont h.pos h.pos'
  have hU' : IsOpen (U ∪ {z' | t < f₁ z'}) := hUo.union (isOpen_lt continuous_const hcont)
  have hcU : criticalSet W₁ f₁ ⊆ U ∪ {z' | t < f₁ z'} := by
    intro z' hz'
    by_cases hle : f₁ z' ≤ t
    · left
      rw [h.left.eq_of_le z' hz' hle]
      exact hpU
    · right
      exact not_le.1 hle
  rcases h.left.isGradientLike.exists_flowsTo_of_isOpen h.left.isMorseOn hU' hcU hcrit with
    ⟨y, hy⟩ | ⟨τ, z₀, hz₀, hfl⟩
  · obtain ⟨x, hx⟩ := h.exists_flowsTo_inCollar hy hz
    exact ⟨x, Or.inr (Or.inl ⟨y, _, hy, hx⟩)⟩
  · have hz₀S : z₀ ∈ chartSlab f₁ χ₁ p₁ η ζ := by
      rcases hz₀ with hz₀ | hz₀
      · exact hUS hz₀
      · exfalso
        have e := hfl.apply_eq h.left.isGradientLike
        have hτ := hfl.nonneg
        have : t < f₁ z₀ := hz₀
        linarith
    obtain ⟨x, hx⟩ := h.exists_flowsTo_of_mem_chartSlab hz₀S hfl hz
    exact ⟨x, Or.inr (Or.inr ⟨z₀, τ, hz₀S, hfl, hx⟩)⟩

/-- Corresponding points of matched data lie at the same height. -/
theorem apply_eq_of_matches (h : IsMatched W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ a b₁ b₂ r ε₁ ε₂ t η ζ)
    {z : W₁.carrier} {x : W₂.carrier} (hm : Matches W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ η ζ z x) :
    f₂ x = f₁ z := by
  rcases hm with ⟨hz, hx⟩ | ⟨y, τ, h1, h2⟩ | ⟨z₀, τ, hz₀, h1, h2⟩
  · rw [hz, hx]
    exact h.apply_eq.symm
  · rw [h1.apply_eq h.left.isGradientLike, h2.apply_eq h.right.isGradientLike,
      h.left.isMorseOn.apply_inCollar_zero, h.right.isMorseOn.apply_inCollar_zero]
  · rw [h1.apply_eq h.left.isGradientLike, h2.apply_eq h.right.isGradientLike,
      h.apply_symm_apply hz₀]

/-- The correspondence of matched data carries flow lines to flow lines: if `z` corresponds to
`x` and `z` flows to `z'` at or below the level, then `x` flows in the same time to a point
corresponding to `z'`. -/
theorem exists_flowsTo_of_matches
    (h : IsMatched W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ a b₁ b₂ r ε₁ ε₂ t η ζ) {z z' : W₁.carrier}
    {x : W₂.carrier} {σ : ℝ} (hm : Matches W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ η ζ z x)
    (hfl : FlowsTo W₁ f₁ X₁ σ z z') (hz' : f₁ z' ≤ t) :
    ∃ x', FlowsTo W₂ f₂ X₂ σ x x' ∧ Matches W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ η ζ z' x' := by
  rcases hm with ⟨hz, -⟩ | ⟨y, τ, h1, h2⟩ | ⟨z₀, τ, hz₀, h1, h2⟩
  · exact absurd (hz ▸ h.left.mem_criticalSet) hfl.notMem_criticalSet_left
  · have h3 := h1.trans hfl
    obtain ⟨x', hx'⟩ := h.exists_flowsTo_inCollar h3 hz'
    obtain ⟨x₁, hA, hB⟩ := hx'.exists_split (σ := τ) ⟨h1.nonneg, by linarith [hfl.nonneg]⟩
    have hx₁ : x₁ = x := hA.unique_right h.right.isMorseOn h.right.isGradientLike h2
    rw [hx₁] at hB
    exact ⟨x', hB.congr_time (by ring), Or.inr (Or.inl ⟨y, _, h3, hx'⟩)⟩
  · have h3 := h1.trans hfl
    obtain ⟨x', hx'⟩ := h.exists_flowsTo_of_mem_chartSlab hz₀ h3 hz'
    obtain ⟨x₁, hA, hB⟩ := hx'.exists_split (σ := τ) ⟨h1.nonneg, by linarith [hfl.nonneg]⟩
    have hx₁ : x₁ = x := hA.unique_right h.right.isMorseOn h.right.isGradientLike h2
    rw [hx₁] at hB
    exact ⟨x', hB.congr_time (by ring), Or.inr (Or.inr ⟨z₀, _, hz₀, h3, hx'⟩)⟩

/-- In matched data the points of the two in-collars with the same coordinates correspond,
near the incoming end. -/
theorem exists_matches_inCollar
    (h : IsMatched W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ a b₁ b₂ r ε₁ ε₂ t η ζ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < ε →
      Matches W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ η ζ (W₁.inCollar q) (W₂.inCollar q) := by
  obtain ⟨δ₁, hδ₁, hfl₁⟩ := h.left.isGradientLike.exists_flowsTo_inCollar h.left.isMorseOn
  obtain ⟨δ₂, hδ₂, hfl₂⟩ := h.right.isGradientLike.exists_flowsTo_inCollar h.right.isMorseOn
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq => ?_⟩
  have hq0 : 0 ≤ halfLineCoord q.1 := halfLineCoord_nonneg q.1
  have hq' : halfLineCoord q.1 < min δ₁ δ₂ := hq
  have e1 := hfl₁ 0 (halfLineCoord q.1) q.2 le_rfl hq0 (lt_of_lt_of_le hq' (min_le_left _ _))
  have e2 := hfl₂ 0 (halfLineCoord q.1) q.2 le_rfl hq0 (lt_of_lt_of_le hq' (min_le_right _ _))
  rw [halfLineMk_coord] at e1 e2
  exact Or.inr (Or.inl ⟨q.2, _, e1, e2⟩)

/-- In matched data a point of the slab of the first datum corresponds to the point of the
second slab with the same coordinates. -/
theorem matches_of_mem_chartSlab
    (h : IsMatched W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ a b₁ b₂ r ε₁ ε₂ t η ζ) {z : W₁.carrier}
    (hz : z ∈ chartSlab f₁ χ₁ p₁ η ζ) :
    Matches W₁ f₁ X₁ χ₁ p₁ W₂ f₂ X₂ χ₂ p₂ η ζ z (χ₂.symm (χ₁ z)) := by
  by_cases hzp : z = p₁
  · refine Or.inl ⟨hzp, ?_⟩
    rw [hzp, h.left.isMorseChart.apply_eq, ← h.right.isMorseChart.apply_eq]
    exact χ₂.left_inv h.right.isMorseChart.mem_source
  · have hle : f₁ z ≤ t := by
      have := abs_le.1 hz.2.1
      linarith [h.add_lt]
    have h1 : FlowsTo W₁ f₁ X₁ 0 z z := FlowsTo.refl (h.left.notMem_criticalSet hle hzp)
    exact Or.inr (Or.inr ⟨z, 0, hz, h1, h.flowsTo_symm_comp h1 hz hz⟩)

end IsMatched

end Pair

section Regularity

variable {M₁ N₁ M₂ N₂ : ClosedOrientedManifold 1} {W₁ : BordismB M₁ N₁} {f₁ : W₁.carrier → ℝ}
  {X₁ : (x : W₁.carrier) → TangentSpace (𝓡∂ 2) x} {W₂ : BordismB M₂ N₂} {f₂ : W₂.carrier → ℝ}
  {X₂ : (x : W₂.carrier) → TangentSpace (𝓡∂ 2) x} {a₁ b₁ a₂ b₂ : ℝ}

/-- A map between bordisms which carries flow lines to flow lines and is a local
diffeomorphism at the starting point of a flow line between interior points, with interior
images, is a local diffeomorphism at its end point. -/
theorem FlowsTo.isLocalDiffeomorphAt_of_flowsTo (h₁ : IsMorseOn W₁ f₁ a₁ b₁)
    (hX₁ : IsGradientLike W₁ f₁ X₁) (h₂ : IsMorseOn W₂ f₂ a₂ b₂) (hX₂ : IsGradientLike W₂ f₂ X₂)
    {j : W₁.carrier → W₂.carrier}
    (hj : ∀ (σ : ℝ) (z z' : W₁.carrier), FlowsTo W₁ f₁ X₁ σ z z' →
      FlowsTo W₂ f₂ X₂ σ (j z) (j z'))
    {τ : ℝ} {z₀ w : W₁.carrier} (hfl : FlowsTo W₁ f₁ X₁ τ z₀ w)
    (hz₀ : z₀ ∉ (𝓡∂ 2).boundary W₁.carrier) (hw : w ∉ (𝓡∂ 2).boundary W₁.carrier)
    (hjz₀ : j z₀ ∉ (𝓡∂ 2).boundary W₂.carrier) (hjw : j w ∉ (𝓡∂ 2).boundary W₂.carrier)
    (hloc : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ j z₀) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ j w := by
  obtain ⟨Θ₁, U₁, δ₁, hΘ₁, h0₁, hadd₁, hU₁, hzU₁, hδ₁, hfl₁⟩ := hfl.exists_flow h₁ hX₁ hz₀ hw
  obtain ⟨Θ₂, U₂, δ₂, hΘ₂, h0₂, hadd₂, hU₂, hzU₂, hδ₂, hfl₂⟩ :=
    (hj τ z₀ w hfl).exists_flow h₂ hX₂ hjz₀ hjw
  have hτ := hfl.nonneg
  have hw' : Θ₁ τ z₀ = w := (hfl₁ z₀ hzU₁ τ hτ (by linarith)).unique_right h₁ hX₁ hfl
  have hev : ∀ᶠ z in 𝓝 z₀, j (Θ₁ τ z) = (Θ₂ τ ∘ j) z := by
    have hjc : ContinuousAt j z₀ := hloc.contMDiffAt.continuousAt
    filter_upwards [hU₁.mem_nhds hzU₁, hjc.preimage_mem_nhds (hU₂.mem_nhds hzU₂)] with z hz1 hz2
    exact (hj τ z _ (hfl₁ z hz1 τ hτ (by linarith))).unique_right h₂ hX₂
      (hfl₂ (j z) hz2 τ hτ (by linarith))
  have hd₁ : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (Θ₁ τ) z₀ :=
    isLocalDiffeomorph_of_flow hΘ₁ h0₁ hadd₁ τ z₀
  have hd₂ : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (Θ₂ τ ∘ j) z₀ :=
    hloc.comp (𝓡∂ 2) W₂.carrier (isLocalDiffeomorph_of_flow hΘ₂ h0₂ hadd₂ τ (j z₀))
  rw [← hw']
  exact isLocalDiffeomorphAt_of_eventually_comp_eq hd₁ hd₂ hev

/-- A map between bordisms which carries flow lines to flow lines, is a local diffeomorphism
at the starting point of a flow line between interior points, with interior images, and
preserves orientation there, preserves orientation at its end point. -/
theorem FlowsTo.preservesAt_of_flowsTo (h₁ : IsMorseOn W₁ f₁ a₁ b₁)
    (hX₁ : IsGradientLike W₁ f₁ X₁) (h₂ : IsMorseOn W₂ f₂ a₂ b₂) (hX₂ : IsGradientLike W₂ f₂ X₂)
    {j : W₁.carrier → W₂.carrier}
    (hj : ∀ (σ : ℝ) (z z' : W₁.carrier), FlowsTo W₁ f₁ X₁ σ z z' →
      FlowsTo W₂ f₂ X₂ σ (j z) (j z'))
    {τ : ℝ} {z₀ w : W₁.carrier} (hfl : FlowsTo W₁ f₁ X₁ τ z₀ w)
    (hz₀ : z₀ ∉ (𝓡∂ 2).boundary W₁.carrier) (hw : w ∉ (𝓡∂ 2).boundary W₁.carrier)
    (hjz₀ : j z₀ ∉ (𝓡∂ 2).boundary W₂.carrier) (hjw : j w ∉ (𝓡∂ 2).boundary W₂.carrier)
    (hloc : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ j z₀)
    (hor : W₁.orientation.PreservesAt W₂.orientation j z₀) :
    W₁.orientation.PreservesAt W₂.orientation j w := by
  obtain ⟨Θ₁, U₁, δ₁, hΘ₁, h0₁, hadd₁, hU₁, hzU₁, hδ₁, hfl₁⟩ := hfl.exists_flow h₁ hX₁ hz₀ hw
  have hτ := hfl.nonneg
  have hw' : Θ₁ τ z₀ = w := (hfl₁ z₀ hzU₁ τ hτ (by linarith)).unique_right h₁ hX₁ hfl
  have hcont : Continuous fun σ : ℝ => Θ₁ σ z₀ :=
    hΘ₁.continuous.comp (continuous_id.prodMk continuous_const)
  have hS : IsPreconnected ((fun σ : ℝ => Θ₁ σ z₀) '' Icc 0 τ) :=
    isPreconnected_Icc.image _ hcont.continuousOn
  refine hor.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hS ?_
    ⟨0, ⟨le_rfl, hτ⟩, h0₁ z₀⟩ ⟨τ, ⟨hτ, le_rfl⟩, hw'⟩
  rintro _ ⟨σ, hσ, rfl⟩
  have hflσ := hfl₁ z₀ hzU₁ σ hσ.1 (by linarith [hσ.2])
  have e0 := hfl.apply_eq hX₁
  have eσ := hflσ.apply_eq hX₁
  have e0' := (hj τ z₀ w hfl).apply_eq hX₂
  have eσ' := (hj σ z₀ _ hflσ).apply_eq hX₂
  have hI := h₁.mem_Ioo z₀ hz₀
  have hI' := h₁.mem_Ioo w hw
  have hJ := h₂.mem_Ioo (j z₀) hjz₀
  have hJ' := h₂.mem_Ioo (j w) hjw
  exact hflσ.isLocalDiffeomorphAt_of_flowsTo h₁ hX₁ h₂ hX₂ hj hz₀
    (h₁.notMem_boundary_of_mem_Ioo ⟨by linarith [hI.1, hσ.1], by linarith [hI'.2, hσ.2]⟩) hjz₀
    (h₂.notMem_boundary_of_mem_Ioo ⟨by linarith [hJ.1, hσ.1], by linarith [hJ'.2, hσ.2]⟩) hloc

/-- A map between bordisms with the same incoming end which carries the in-collar to the
in-collar near the incoming end is a local diffeomorphism there and preserves orientation. -/
theorem isLocalDiffeomorphAt_of_inCollar {W : BordismB M₁ N₁} {W' : BordismB M₁ N₂}
    {j : W.carrier → W'.carrier} {ε : ℝ}
    (hj : ∀ q : EuclideanHalfSpace 1 × M₁.carrier, q.1.1 0 < ε →
      j (W.inCollar q) = W'.inCollar q)
    {q : EuclideanHalfSpace 1 × M₁.carrier} (hq : q.1.1 0 < ε) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ j (W.inCollar q) ∧
      W.orientation.PreservesAt W'.orientation j (W.inCollar q) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hopen : IsOpen {u : EuclideanHalfSpace 1 × M₁.carrier | u.1.1 0 < ε} :=
    isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
  have hev : ∀ᶠ u in 𝓝 q, j (W.inCollar u) = W'.inCollar u := by
    filter_upwards [hopen.mem_nhds hq] with u hu using hj u hu
  have d := isLocalDiffeomorphAt_of_eventually_comp_eq (W.isLocalDiffeomorph_inCollar q)
    (W'.isLocalDiffeomorph_inCollar q) hev
  refine ⟨d, ?_⟩
  have P : (BordismB.halfLine.prod M₁.orientation).PreservesAt W'.orientation
      (j ∘ W.inCollar) q :=
    (W'.preserves_inCollar q).congr_of_eventuallyEq
      (by filter_upwards [hev] with u hu using hu.symm)
  exact (W.preserves_inCollar q).of_comp_right P (d.mdifferentiableAt hn)
    ((W.isLocalDiffeomorph_inCollar q).mdifferentiableAt hn)

/-- The change of coordinates between two Morse charts of the same radius is a local
diffeomorphism which preserves orientation. -/
theorem IsMorseChart.isLocalDiffeomorphAt_symm_comp {χ₁ : OpenPartialHomeomorph W₁.carrier ℂ}
    {p₁ : W₁.carrier} {χ₂ : OpenPartialHomeomorph W₂.carrier ℂ} {p₂ : W₂.carrier}
    {r ε₁ ε₂ ε₁' ε₂' : ℝ} (hχ₁ : IsMorseChart W₁ f₁ X₁ χ₁ p₁ r ε₁ ε₂)
    (hχ₂ : IsMorseChart W₂ f₂ X₂ χ₂ p₂ r ε₁' ε₂') {z : W₁.carrier} (hz : z ∈ χ₁.source) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (χ₂.symm ∘ χ₁) z ∧
      W₁.orientation.PreservesAt W₂.orientation (χ₂.symm ∘ χ₁) z := by
  have hw : χ₁ z ∈ χ₁.target := χ₁.map_source hz
  have hw' : χ₁ z ∈ χ₂.target := by
    rw [hχ₂.target_eq, ← hχ₁.target_eq]
    exact hw
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have e := χ₂.right_inv hw'
  have d1 : IsLocalDiffeomorphAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ χ₁ z :=
    isLocalDiffeomorphAt_of_contMDiffOn hχ₁.contMDiffOn hχ₁.contMDiffOn_symm hz
  have d2' : IsLocalDiffeomorphAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ χ₂ (χ₂.symm (χ₁ z)) :=
    isLocalDiffeomorphAt_of_contMDiffOn hχ₂.contMDiffOn hχ₂.contMDiffOn_symm
      (χ₂.map_target hw')
  have d2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ χ₂.symm (χ₁ z) :=
    isLocalDiffeomorphAt_of_contMDiffOn (χ := χ₂.symm) hχ₂.contMDiffOn_symm hχ₂.contMDiffOn hw'
  refine ⟨d1.comp (𝓡∂ 2) W₂.carrier d2, ?_⟩
  have P1 := hχ₁.preservesAt z hz
  have P2 := hχ₂.preservesAt _ (χ₂.map_target hw')
  have hid : W₂.orientation.PreservesAt W₂.orientation (χ₂.symm ∘ χ₂) (χ₂.symm (χ₁ z)) := by
    refine (W₂.orientation.preservesAt_id _).congr_of_eventuallyEq ?_
    filter_upwards [χ₂.open_source.mem_nhds (χ₂.map_target hw')] with x hx
    exact (χ₂.left_inv hx).symm
  have P3 := P2.of_comp_right hid (by rw [e]; exact d2.mdifferentiableAt hn)
    (d2'.mdifferentiableAt hn)
  rw [e] at P3
  exact P3.comp P1 (d2.mdifferentiableAt hn) (d1.mdifferentiableAt hn)

/-- A map from a bordism `E` with highest value `t` to a bordism `W` with a higher highest
value, which carries flow lines to flow lines, preserves the height and is continuous off the
outgoing end of `E`, is continuous at the points of the outgoing end of `E`. -/
theorem continuousAt_outCollar_of_flowsTo {t : ℝ} (h₁ : IsMorseOn W₁ f₁ a₁ t)
    (hX₁ : IsGradientLike W₁ f₁ X₁) (h₂ : IsMorseOn W₂ f₂ a₁ b₂) (hX₂ : IsGradientLike W₂ f₂ X₂)
    (htb : t < b₂) {j : W₁.carrier → W₂.carrier} (hlev : ∀ z, f₂ (j z) = f₁ z)
    (hj : ∀ (σ : ℝ) (z z' : W₁.carrier), FlowsTo W₁ f₁ X₁ σ z z' →
      FlowsTo W₂ f₂ X₂ σ (j z) (j z'))
    (hjc : ∀ w, w ∉ W₁.outCollar '' {q | q.1.1 0 = 0} → ContinuousAt j w)
    (q₀ : EuclideanHalfSpace 1 × N₁.carrier) (hq₀ : q₀.1.1 0 = 0) :
    ContinuousAt j (W₁.outCollar q₀) := by
  obtain ⟨εo, hεo, hout⟩ := hX₁.exists_flowsTo_outCollar h₁
  have hq₀' : q₀ = (halfLineMk 0, q₀.2) :=
    Prod.ext ((halfLine_coord_eq_zero_iff q₀.1).1 hq₀) rfl
  have hs₀ : 0 < εo / 2 := by positivity
  have hfl0 : FlowsTo W₁ f₁ X₁ (εo / 2) (W₁.outCollar (halfLineMk (εo / 2), q₀.2))
      (W₁.outCollar q₀) := by
    have := hout (εo / 2) 0 q₀.2 le_rfl hs₀.le (by linarith)
    rw [sub_zero] at this
    rw [hq₀']
    exact this
  have htop : f₁ (W₁.outCollar q₀) = t := by
    rw [hq₀']
    exact h₁.apply_outCollar_zero _
  have hlev' := hfl0.apply_eq hX₁
  have hz'top : W₁.outCollar (halfLineMk (εo / 2), q₀.2) ∉ W₁.outCollar '' {q | q.1.1 0 = 0} := by
    rintro ⟨q, hq, hqe⟩
    have hq' : q = (halfLineMk 0, q.2) := Prod.ext ((halfLine_coord_eq_zero_iff q.1).1 hq) rfl
    have := h₁.apply_outCollar_zero (W := W₁) q.2
    rw [← hq', hqe] at this
    linarith
  have hz'int : W₁.outCollar (halfLineMk (εo / 2), q₀.2) ∉ (𝓡∂ 2).boundary W₁.carrier := by
    rw [W₁.boundary_eq]
    rintro (hin | hout')
    · exact W₁.outCollar_notMem_image_inCollar _ _ hin
    · exact hz'top hout'
  have hI := h₁.mem_Ioo _ hz'int
  have hjz' : j (W₁.outCollar (halfLineMk (εo / 2), q₀.2)) ∉ (𝓡∂ 2).boundary W₂.carrier :=
    h₂.notMem_boundary_of_mem_Ioo ⟨by rw [hlev]; exact hI.1, by rw [hlev]; linarith [hI.2]⟩
  have hjz : j (W₁.outCollar q₀) ∉ (𝓡∂ 2).boundary W₂.carrier :=
    h₂.notMem_boundary_of_mem_Ioo ⟨by rw [hlev, htop]; exact h₁.lt, by rw [hlev, htop]; exact htb⟩
  obtain ⟨Θ, U, δ, hΘ, h0, hadd, hU, hzU, hδ, hflΘ⟩ :=
    (hj _ _ _ hfl0).exists_flow h₂ hX₂ hjz' hjz
  have c0 : ContinuousAt j (W₁.outCollar (halfLineMk (εo / 2), q₀.2)) := hjc _ hz'top
  have c1 : ContinuousAt
      (fun q : EuclideanHalfSpace 1 × N₁.carrier => j (W₁.outCollar (halfLineMk (εo / 2), q.2)))
      q₀ :=
    ContinuousAt.comp (g := j)
      (f := fun q : EuclideanHalfSpace 1 × N₁.carrier => W₁.outCollar (halfLineMk (εo / 2), q.2))
      c0 (W₁.continuous_outCollar.comp (continuous_const.prodMk continuous_snd)).continuousAt
  have hcoord : Continuous fun q : EuclideanHalfSpace 1 × N₁.carrier => q.1.1 0 :=
    continuous_halfLineCoord.comp continuous_fst
  have c2 : ContinuousAt (fun q : EuclideanHalfSpace 1 × N₁.carrier =>
      (εo / 2 - q.1.1 0, j (W₁.outCollar (halfLineMk (εo / 2), q.2)))) q₀ :=
    (continuous_const.sub hcoord).continuousAt.prodMk c1
  have c3 : ContinuousAt (fun q : EuclideanHalfSpace 1 × N₁.carrier =>
      Θ (εo / 2 - q.1.1 0) (j (W₁.outCollar (halfLineMk (εo / 2), q.2)))) q₀ :=
    ContinuousAt.comp (g := fun u : ℝ × W₂.carrier => Θ u.1 u.2) hΘ.continuous.continuousAt c2
  have hev : ∀ᶠ q in 𝓝 q₀, Θ (εo / 2 - q.1.1 0) (j (W₁.outCollar (halfLineMk (εo / 2), q.2))) =
      (j ∘ W₁.outCollar) q := by
    have hA : {q : EuclideanHalfSpace 1 × N₁.carrier | q.1.1 0 < εo / 2} ∈ 𝓝 q₀ :=
      (isOpen_lt hcoord continuous_const).mem_nhds (by rw [mem_ofPred_eq, hq₀]; exact hs₀)
    filter_upwards [hA, c1.preimage_mem_nhds (hU.mem_nhds hzU)] with q hq1 hq2
    have hq1' : q.1.1 0 < εo / 2 := hq1
    have hs : 0 ≤ q.1.1 0 := halfLineCoord_nonneg q.1
    have hfl := hout (εo / 2) (q.1.1 0) q.2 hs hq1'.le (by linarith)
    have hq : (halfLineMk (q.1.1 0), q.2) = q := Prod.ext (halfLineMk_coord q.1) rfl
    rw [hq] at hfl
    exact (hflΘ _ hq2 _ (by linarith) (by linarith)).unique_right h₂ hX₂ (hj _ _ _ hfl)
  exact W₁.isOpenEmbedding_outCollar.continuousAt_iff.1 (c3.congr hev)

end Regularity

variable {M N L : ClosedOrientedManifold 1}

/-- The embedding theorem: an elementary Morse datum `E` with highest value `t`, matched with
an elementary Morse datum on `W` below the level `t`, embeds onto the part of `W` at or below
the level `t`, by a map which preserves the heights, carries the in-collar to the in-collar near
the incoming end, is an orientation-preserving local diffeomorphism off the outgoing end of `E`
and carries the lines of the out-collar of `E` to flow lines of `W`. -/
theorem IsElementary.exists_embedding {E : BordismB M L} {F : E.carrier → ℝ}
    {XE : (x : E.carrier) → TangentSpace (𝓡∂ 2) x} {χE : OpenPartialHomeomorph E.carrier ℂ}
    {pE : E.carrier} {W : BordismB M N} {f : W.carrier → ℝ}
    {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x} {χ : OpenPartialHomeomorph W.carrier ℂ}
    {p : W.carrier} {a t b r ε₁ ε₂ η ζ : ℝ}
    (hE : IsElementary E F XE χE pE a t r ε₁ ε₂ t) (hW : IsElementary W f X χ p a b r ε₁ ε₂ t)
    (htb : t < b) (hc : F pE = f p) (hη : 0 < η) (hζ : 0 < ζ) (haη : a < f p - η)
    (hηt : f p + η < t)
    (hH : ∀ z : ℂ, |ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2| ≤ η → |z.re * z.im| ≤ ζ → ‖z‖ < r)
    (hdef : ε₁ = ε₂ → η < 2 * ζ)
    (hatt : ∀ (y : M.carrier) (z : E.carrier), z ∈ chartSlab F χE pE η ζ → F z = F pE - η →
      FlowsTo E F XE (F pE - η - a) (E.inCollar (halfLineMk 0, y)) z →
      FlowsTo W f X (f p - η - a) (W.inCollar (halfLineMk 0, y)) (χ.symm (χE z))) :
    ∃ j : E.carrier → W.carrier, Continuous j ∧ Function.Injective j ∧
      range j = {x | f x ≤ t} ∧ (∀ z, f (j z) = F z) ∧
      (∀ w, w ∉ E.outCollar '' {q | q.1.1 0 = 0} →
        IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ j w ∧
          E.orientation.PreservesAt W.orientation j w) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < ε →
        j (E.inCollar q) = W.inCollar q) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ (s : ℝ) (y : L.carrier), 0 ≤ s → s < ε →
        FlowsTo W f X s (j (E.outCollar (halfLineMk s, y)))
          (j (E.outCollar (halfLineMk 0, y))) := by
  have h : IsMatched E F XE χE pE W f X χ p a t b r ε₁ ε₂ t η ζ :=
    ⟨hE, hW, hc, hη, hζ, hc ▸ haη, hc ▸ hηt, hH, hdef, hatt⟩
  have hEM := hE.isMorseOn
  have hEX := hE.isGradientLike
  have hWM := hW.isMorseOn
  have hWX := hW.isGradientLike
  have hFt : ∀ z, F z ≤ t := fun z => (hEM.mem_Icc z).2
  have hFa : ∀ z, a ≤ F z := fun z => (hEM.mem_Icc z).1
  choose j hj using fun z => h.exists_matches (hFt z)
  have hjeq : ∀ {z : E.carrier} {x : W.carrier},
      Matches E F XE χE pE W f X χ p η ζ z x → j z = x := fun hm => h.matches_unique (hj _) hm
  have hlev : ∀ z, f (j z) = F z := fun z => h.apply_eq_of_matches (hj z)
  have hequiv : ∀ (σ : ℝ) (z z' : E.carrier), FlowsTo E F XE σ z z' →
      FlowsTo W f X σ (j z) (j z') := by
    intro σ z z' hfl
    obtain ⟨x', hx', hm⟩ := h.exists_flowsTo_of_matches (hj z) hfl (hFt z')
    rw [hjeq hm]
    exact hx'
  have hinj : Function.Injective j := by
    intro z z' hzz
    have h1 := h.matches_symm (hj z)
    have h2 := h.matches_symm (hj z')
    rw [← hzz] at h2
    exact h.symm.matches_unique h1 h2
  have hrange : range j = {x | f x ≤ t} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      change f (j z) ≤ t
      rw [hlev]
      exact hFt z
    · intro hx
      obtain ⟨z, hz⟩ := h.symm.exists_matches (z := x) hx
      exact ⟨z, hjeq (h.symm.matches_symm hz)⟩
  obtain ⟨εin, hεin, hin⟩ := h.exists_matches_inCollar
  have hjin : ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < εin →
      j (E.inCollar q) = W.inCollar q := fun q hq => hjeq (hin q hq)
  obtain ⟨U, hUo, hpU, hUS, -⟩ :=
    hE.isMorseChart.exists_isOpen_subset_chartSlab hEM.contMDiff.continuous hη hζ
  have hbaseU : ∀ z ∈ U, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ j z ∧
      E.orientation.PreservesAt W.orientation j z := by
    intro z hz
    have hev : (χ.symm ∘ χE) =ᶠ[𝓝 z] j := by
      filter_upwards [hUo.mem_nhds hz] with z' hz'
      exact (hjeq (h.matches_of_mem_chartSlab (hUS hz'))).symm
    obtain ⟨d, o⟩ := hE.isMorseChart.isLocalDiffeomorphAt_symm_comp hW.isMorseChart (hUS hz).1
    exact ⟨isLocalDiffeomorphAt_congr_of_eventuallyEq d hev, o.congr_of_eventuallyEq hev⟩
  have hint : ∀ z, a < F z → F z < t → z ∉ (𝓡∂ 2).boundary E.carrier := fun z h1 h2 =>
    hEM.notMem_boundary_of_mem_Ioo ⟨h1, h2⟩
  have hjint : ∀ z, a < F z → j z ∉ (𝓡∂ 2).boundary W.carrier := fun z h1 =>
    hWM.notMem_boundary_of_mem_Ioo ⟨by rw [hlev]; exact h1, by rw [hlev]; linarith [hFt z]⟩
  have hint' : ∀ w, w ∉ E.outCollar '' {q | q.1.1 0 = 0} → a < F w →
      w ∉ (𝓡∂ 2).boundary E.carrier := by
    intro w hw haw
    rw [E.boundary_eq]
    rintro (⟨q, hq, rfl⟩ | hout)
    · have hq' : q = (halfLineMk 0, q.2) := Prod.ext ((halfLine_coord_eq_zero_iff q.1).1 hq) rfl
      rw [hq', hEM.apply_inCollar_zero] at haw
      exact lt_irrefl _ haw
    · exact hw hout
  have hcU : criticalSet E F ⊆ U := fun z' hz' => by
    rw [hE.eq_of_le z' hz' (hFt z')]
    exact hpU
  obtain ⟨δ, hδ, hflin⟩ := hEX.exists_flowsTo_inCollar hEM
  have hloc : ∀ w, w ∉ E.outCollar '' {q | q.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ j w ∧ E.orientation.PreservesAt W.orientation j w := by
    intro w hw
    by_cases hwp : w = pE
    · rw [hwp]
      exact hbaseU pE hpU
    have hcrit := hE.notMem_criticalSet (hFt w) hwp
    rcases hEX.exists_flowsTo_of_isOpen hEM hUo hcU hcrit with ⟨y, hy⟩ | ⟨τ, z₀, hz₀, hfl⟩
    · by_cases hsmall : F w - a < min εin δ
      · have h1 := hflin 0 (F w - a) y le_rfl (by linarith [hFa w])
          (lt_of_lt_of_le hsmall (min_le_right _ _))
        rw [sub_zero] at h1
        have hw' : E.inCollar (halfLineMk (F w - a), y) = w := h1.unique_right hEM hEX hy
        rw [← hw']
        refine isLocalDiffeomorphAt_of_inCollar hjin ?_
        change halfLineCoord (halfLineMk (F w - a)) < εin
        rw [halfLineCoord_mk_of_nonneg (by linarith [hFa w])]
        exact lt_of_lt_of_le hsmall (min_le_left _ _)
      · have hge : min εin δ ≤ F w - a := not_lt.1 hsmall
        have hpos : 0 < min εin δ := lt_min hεin hδ
        have hhalf : min εin δ / 2 < min εin δ := by linarith
        have h1 := hflin 0 (min εin δ / 2) y le_rfl (by linarith)
          (lt_of_lt_of_le hhalf (min_le_right _ _))
        rw [sub_zero] at h1
        obtain ⟨z₁, hA, hB⟩ := hy.exists_split (σ := min εin δ / 2) ⟨by linarith, by linarith⟩
        have hz₁ : z₁ = E.inCollar (halfLineMk (min εin δ / 2), y) := hA.unique_right hEM hEX h1
        rw [hz₁] at hB
        have e1 := h1.apply_eq hEX
        rw [hEM.apply_inCollar_zero] at e1
        have hcoord : (halfLineMk (min εin δ / 2), y).1.1 0 < εin := by
          change halfLineCoord (halfLineMk (min εin δ / 2)) < εin
          rw [halfLineCoord_mk_of_nonneg (by linarith)]
          exact lt_of_lt_of_le hhalf (min_le_left _ _)
        obtain ⟨d, o⟩ := isLocalDiffeomorphAt_of_inCollar hjin hcoord
        have i1 := hint _ (by rw [e1]; linarith) (by rw [e1]; linarith [hFt w])
        have i2 := hint' w hw (by linarith)
        have i3 := hjint _ (by rw [e1]; linarith)
        have i4 := hjint w (by linarith)
        exact ⟨hB.isLocalDiffeomorphAt_of_flowsTo hEM hEX hWM hWX hequiv i1 i2 i3 i4 d,
          hB.preservesAt_of_flowsTo hEM hEX hWM hWX hequiv i1 i2 i3 i4 d o⟩
    · obtain ⟨d, o⟩ := hbaseU z₀ hz₀
      have e1 := hfl.apply_eq hEX
      have hτ := hfl.nonneg
      have hz₀S := abs_le.1 (hUS hz₀).2.1
      have i1 := hint z₀ (by linarith [h.lt_sub]) (by linarith [h.add_lt])
      have i2 := hint' w hw (by linarith [h.lt_sub])
      have i3 := hjint z₀ (by linarith [h.lt_sub])
      have i4 := hjint w (by linarith [h.lt_sub])
      exact ⟨hfl.isLocalDiffeomorphAt_of_flowsTo hEM hEX hWM hWX hequiv i1 i2 i3 i4 d,
        hfl.preservesAt_of_flowsTo hEM hEX hWM hWX hequiv i1 i2 i3 i4 d o⟩
  have hcont : Continuous j := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : w ∈ E.outCollar '' {q | q.1.1 0 = 0}
    · obtain ⟨q₀, hq₀, rfl⟩ := hw
      exact continuousAt_outCollar_of_flowsTo hEM hEX hWM hWX htb hlev hequiv
        (fun w hw => (hloc w hw).1.contMDiffAt.continuousAt) q₀ hq₀
    · exact (hloc w hw).1.contMDiffAt.continuousAt
  refine ⟨j, hcont, hinj, hrange, hlev, hloc, ⟨εin, hεin, hjin⟩, ?_⟩
  obtain ⟨εo, hεo, hout⟩ := hEX.exists_flowsTo_outCollar hEM
  refine ⟨εo, hεo, fun s y hs hsε => ?_⟩
  have := hequiv _ _ _ (hout s 0 y le_rfl hs hsε)
  rwa [sub_zero] at this

end BordismB
