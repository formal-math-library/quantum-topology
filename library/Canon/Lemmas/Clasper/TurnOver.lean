/-
Turning star charts of a graph clasper over: the atlas and the framed link.
-/
import Canon.Clasper.Graph
import Canon.Lemmas.Clasper.StdTube
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Turning star charts over

The half turn `Clasper.turnOver`, `(h, ζ) ↦ (-h, conj ζ)`, of the standard model `ℝ × ℂ` about
the real axis of the plane preserves the orientation of `ℝ × ℂ` and maps the standard disc, the
standard annulus and the domains of the star charts to themselves, while it exchanges the two
sides of the standard surface, the slots `1` and `2`, and the two symmetries of the band.  The
standard solid torus `Clasper.stdTube` is carried to itself, with both of its coordinates
reversed.

## Main results

* `Clasper.IsAtlas.turn`: if the star charts of any set of constituents of an atlas are composed
  with the half turn, the slots at the nodes among them are renumbered by `k ↦ -k`, and the twist
  of every edge with exactly one end at these constituents is changed, the result is an atlas of
  the same decomposed surface.
* `Clasper.IsAtlas.isSurgeryTube_turn`: the solid tori of the new atlas are those of the old one,
  with both coordinates reversed at the ends at the constituents that were turned over.  So the
  framed link of a graph clasper does not depend on the sides of the surface that the charts
  call the upper ones.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-! ### The half turn of the standard model -/

/-- The half turn `(h, ζ) ↦ (-h, conj ζ)` of `ℝ × ℂ` about the real axis of the plane: it turns
the standard surface over. -/
def turnOver (p : ℝ × ℂ) : ℝ × ℂ := (-p.1, (starRingEnd ℂ) p.2)

/-- The half turn `turnOver` if `b` is true, the identity otherwise. -/
def turn (b : Bool) (p : ℝ × ℂ) : ℝ × ℂ := if b then turnOver p else p

/-- Turning over twice is the identity. -/
theorem turn_turn (b : Bool) (p : ℝ × ℂ) : turn b (turn b p) = p := by
  cases b
  · rfl
  · simp [turn, turnOver]

/-- The half turn is injective. -/
theorem turn_injective (b : Bool) : Function.Injective (turn b) :=
  Function.LeftInverse.injective (turn_turn b)

/-- A set which the half turn maps into itself is mapped onto itself. -/
theorem turn_image {X : Set (ℝ × ℂ)} (h : ∀ p ∈ X, turnOver p ∈ X) (b : Bool) :
    turn b '' X = X := by
  cases b
  · exact image_id _
  · refine Subset.antisymm (image_subset_iff.2 h) fun p hp => ⟨turnOver p, h p hp, ?_⟩
    exact turn_turn true p

/-- The half turn does not change the norm of the second coordinate. -/
theorem norm_turn_snd (b : Bool) (p : ℝ × ℂ) : ‖(turn b p).2‖ = ‖p.2‖ := by
  cases b
  · rfl
  · simp [turn, turnOver]

/-- The conjugate of the direction of a slot is the direction of the opposite slot. -/
theorem conj_slotDir (k : Fin 3) : (starRingEnd ℂ) (slotDir k) = slotDir (-k) := by
  have h1 : (-(1 : Fin 3)) = 2 := rfl
  have h2 : (-(2 : Fin 3)) = 1 := rfl
  fin_cases k
  · show (starRingEnd ℂ) (slotDir 0) = slotDir (-0)
    rw [neg_zero, slotDir_eq_cases]
    simp
  · show (starRingEnd ℂ) (slotDir 1) = slotDir (-1)
    rw [h1, slotDir_eq_cases, slotDir_eq_cases]
    refine Complex.ext ?_ ?_ <;> simp
  · show (starRingEnd ℂ) (slotDir 2) = slotDir (-2)
    rw [h2, slotDir_eq_cases, slotDir_eq_cases]
    refine Complex.ext ?_ ?_ <;> simp

/-- The half turn carries the slot `k` to the slot `-k`. -/
theorem turn_slotRot (b : Bool) (k : Fin 3) (p : ℝ × ℂ) :
    turn b (slotRot k p) = slotRot (if b then -k else k) (turn b p) := by
  cases b
  · rfl
  · simp only [turn, turnOver, slotRot, if_true, map_mul, conj_slotDir]

/-- The half turn exchanges the two symmetries of the band: for all `a`, `b` and `t`, turning
over by `b` after the symmetry `t` is the symmetry `t`, changed once for `a` and once for `b`,
after turning over by `a`. -/
theorem turn_stdFlip (a b t : Bool) (q : ℝ × ℂ) :
    turn b (stdFlip t q) = stdFlip (xor t (xor a b)) (turn a q) := by
  have hc : (starRingEnd ℂ) (26 / 5 : ℂ) = 26 / 5 := by
    rw [map_div₀, Complex.conj_ofNat, Complex.conj_ofNat]
  cases a <;> cases b <;> cases t <;>
    simp [turn, turnOver, stdFlip, hc]

/-- The half turn maps the standard disc into itself. -/
theorem turnOver_mem_stdDisc {p : ℝ × ℂ} (hp : p ∈ stdDisc) : turnOver p ∈ stdDisc := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨by simp [turnOver, h1], by simpa [turnOver] using h2, fun k => ?_⟩
  have h := h3 (-k)
  rw [conj_slotDir, neg_neg] at h
  have e : (starRingEnd ℂ) (slotDir k) * (turnOver p).2 = (starRingEnd ℂ) (slotDir k * p.2) := by
    simp [turnOver]
  rw [e, Complex.conj_re]
  exact h

/-- The half turn maps the standard disc onto itself. -/
theorem turn_image_stdDisc (b : Bool) : turn b '' stdDisc = stdDisc :=
  turn_image (fun _ hp => turnOver_mem_stdDisc hp) b

/-- The half turn maps the standard annulus into itself. -/
theorem turnOver_mem_stdAnnulus {p : ℝ × ℂ} (hp : p ∈ stdAnnulus) : turnOver p ∈ stdAnnulus :=
  ⟨turnOver_mem_stdDisc hp.1, by simpa [turnOver] using hp.2⟩

/-- The half turn maps the standard annulus onto itself. -/
theorem turn_image_stdAnnulus (b : Bool) : turn b '' stdAnnulus = stdAnnulus :=
  turn_image (fun _ hp => turnOver_mem_stdAnnulus hp) b

/-- The half turn maps the standard band into itself. -/
theorem turnOver_mem_stdBand {p : ℝ × ℂ} (hp : p ∈ stdBand) : turnOver p ∈ stdBand := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  exact ⟨by simp [turnOver, h1], by simpa [turnOver] using h2, by simpa [turnOver] using h3,
    by simpa [turnOver] using h4⟩

/-- The half turn maps the standard band onto itself. -/
theorem turn_image_stdBand (b : Bool) : turn b '' stdBand = stdBand :=
  turn_image (fun _ hp => turnOver_mem_stdBand hp) b

/-- The half turn carries the band at the slot `k` to the band at the slot `-k`. -/
theorem turn_image_slotRot_stdBand (b : Bool) (k : Fin 3) :
    turn b '' (slotRot k '' stdBand) = slotRot (if b then -k else k) '' stdBand := by
  ext p
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    refine ⟨turn b q, ?_, (turn_slotRot b k q).symm⟩
    rw [← turn_image_stdBand b]
    exact mem_image_of_mem _ hq
  · rintro ⟨q, hq, rfl⟩
    refine ⟨slotRot k (turn b q), ⟨turn b q, ?_, rfl⟩, ?_⟩
    · rw [← turn_image_stdBand b]
      exact mem_image_of_mem _ hq
    · rw [turn_slotRot, turn_turn]

/-- The half turn maps the box around the standard band into itself. -/
theorem turnOver_mem_stdStrip {p : ℝ × ℂ} (hp : p ∈ stdStrip) : turnOver p ∈ stdStrip := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  exact ⟨by simpa [turnOver] using h1, by simpa [turnOver] using h2, by simpa [turnOver] using h3,
    by simpa [turnOver] using h4⟩

/-- The half turn maps the box on which the charts at the two ends of an edge overlap into
itself. -/
theorem turnOver_mem_stdOverlap {p : ℝ × ℂ} (hp : p ∈ stdOverlap) : turnOver p ∈ stdOverlap := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  exact ⟨by simpa [turnOver] using h1, by simpa [turnOver] using h2, by simpa [turnOver] using h3,
    by simpa [turnOver] using h4⟩

/-- The half turn, or the identity, maps the box on which the charts overlap into itself. -/
theorem turn_mem_stdOverlap (b : Bool) {p : ℝ × ℂ} (hp : p ∈ stdOverlap) :
    turn b p ∈ stdOverlap := by
  cases b
  · exact hp
  · exact turnOver_mem_stdOverlap hp

/-- The half turn maps the domain of the star chart of a disk-leaf into itself. -/
theorem turnOver_mem_diskLeafDomain {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    turnOver p ∈ diskLeafDomain := by
  rcases hp with ⟨h1, h2⟩ | hp
  · exact Or.inl ⟨by simpa [turnOver] using h1, by simpa [turnOver] using h2⟩
  · exact Or.inr (turnOver_mem_stdStrip hp)

/-- The half turn maps the domain of the star chart of a leaf into itself. -/
theorem turnOver_mem_leafDomain {p : ℝ × ℂ} (hp : p ∈ leafDomain) : turnOver p ∈ leafDomain :=
  ⟨turnOver_mem_diskLeafDomain hp.1, by simpa [turnOver] using hp.2⟩

/-- The half turn maps the domain of the star chart of a node into itself. -/
theorem turnOver_mem_nodeDomain {p : ℝ × ℂ} (hp : p ∈ nodeDomain) : turnOver p ∈ nodeDomain := by
  rcases hp with ⟨h1, h2⟩ | hp
  · exact Or.inl ⟨by simpa [turnOver] using h1, by simpa [turnOver] using h2⟩
  · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hp
    refine Or.inr (mem_iUnion.2 ⟨-k, turnOver q, turnOver_mem_stdStrip hq, ?_⟩)
    exact (turn_slotRot true k q).symm

/-- The half turn maps the domain of every star chart into itself. -/
theorem turn_mem_chartDomain {nl nd nn : ℕ} (b : Bool) {c : Fin nl ⊕ Fin nd ⊕ Fin nn}
    {p : ℝ × ℂ} (hp : p ∈ chartDomain c) : turn b p ∈ chartDomain c := by
  cases b
  · exact hp
  · rcases c with l | d | v
    · exact turnOver_mem_leafDomain hp
    · exact turnOver_mem_diskLeafDomain hp
    · exact turnOver_mem_nodeDomain hp

/-- The half turn maps the domain of every star chart onto itself. -/
theorem turn_image_chartDomain {nl nd nn : ℕ} (b : Bool) (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    turn b '' chartDomain c = chartDomain c :=
  turn_image (fun _ hp => turn_mem_chartDomain true hp) b

/-- The half turn is smooth. -/
theorem contDiff_turn (b : Bool) : ContDiff ℝ ∞ (turn b) := by
  cases b
  · exact contDiff_id
  · exact contDiff_fst.neg.prodMk (Complex.conjCLE.contDiff.comp contDiff_snd)

/-- The half turn preserves the standard orientation of `ℝ × ℂ`: it reverses the height and
reflects the plane. -/
theorem preservesAt_turn (b : Bool) (z : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (turn b) z := by
  cases b
  · exact Manifold.Orientation.preservesAt_id _ z
  · have h2 : turn true = fun p : ℝ × ℂ => (-p.1, Complex.conjCLE p.2) := rfl
    have hd : HasFDerivAt (fun p : ℝ × ℂ => (-p.1, Complex.conjCLE p.2))
        ((-ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) z :=
      hasFDerivAt_fst.neg.prodMk
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hasFDerivAt_snd)
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [h2, hd.fderiv]
    have h3 : (((-ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) :
        ℝ × ℂ →L[ℝ] ℝ × ℂ) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) =
        LinearMap.prodMap ((-1 : ℝ) • LinearMap.id) Complex.conjAe.toLinearEquiv.toLinearMap := by
      ext p <;> simp
    rw [ContinuousLinearMap.det, h3, LinearMap.det_prodMap, LinearMap.det_smul,
      LinearMap.det_id, Complex.det_conjAe]
    norm_num

/-- The standard solid torus is symmetric under the half turn, which reverses both of its
coordinates: the height `-sin (3t) / 4 - Im w / 20` is an odd function of `(t, w)`. -/
theorem turn_stdTube (b : Bool) (x : ℝ × ℂ) : turn b (stdTube x) = stdTube (turn b x) := by
  cases b
  · rfl
  · refine Prod.ext ?_ ?_
    · simp [turn, turnOver, stdTube, mul_neg, Real.sin_neg]
      ring
    · simp only [turn, turnOver, stdTube, if_true, map_add, map_one, map_mul, Complex.conj_ofReal]
      rw [← Complex.exp_conj]
      simp

/-! ### The places and the twists -/

/-- The places for ends of edges, with the slots at the nodes marked by `S` renumbered by
`k ↦ -k`. -/
def turnPlace {nl nd nn : ℕ} (S : Fin nl ⊕ Fin nd ⊕ Fin nn → Bool) :
    Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 where
  toFun := Sum.map id
    (Sum.map id fun vk => (vk.1, if S (Sum.inr (Sum.inr vk.1)) then -vk.2 else vk.2))
  invFun := Sum.map id
    (Sum.map id fun vk => (vk.1, if S (Sum.inr (Sum.inr vk.1)) then -vk.2 else vk.2))
  left_inv := by
    rintro (l | d | ⟨v, k⟩)
    · rfl
    · rfl
    · by_cases h : S (Sum.inr (Sum.inr v)) <;> simp [h]
  right_inv := by
    rintro (l | d | ⟨v, k⟩)
    · rfl
    · rfl
    · by_cases h : S (Sum.inr (Sum.inr v)) <;> simp [h]

/-- Renumbering the slots twice gives the places back. -/
theorem turnPlace_turnPlace {nl nd nn : ℕ} (S : Fin nl ⊕ Fin nd ⊕ Fin nn → Bool)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) : turnPlace S (turnPlace S x) = x :=
  (turnPlace S).left_inv x

/-- The renumbering of the slots keeps every place at its constituent. -/
theorem endConstituent_turnPlace {nl nd nn : ℕ} (S : Fin nl ⊕ Fin nd ⊕ Fin nn → Bool)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    endConstituent (turnPlace S x) = endConstituent x := by
  rcases x with l | d | ⟨v, k⟩ <;> rfl

/-- The slot of a renumbered place: the opposite slot at a marked constituent. -/
theorem endSlot_turnPlace {nl nd nn : ℕ} (S : Fin nl ⊕ Fin nd ⊕ Fin nn → Bool)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    endSlot (turnPlace S x) = if S (endConstituent x) then -endSlot x else endSlot x := by
  rcases x with l | d | ⟨v, k⟩
  · show (0 : Fin 3) = if S (Sum.inl l) then -0 else 0
    simp
  · show (0 : Fin 3) = if S (Sum.inr (Sum.inl d)) then -0 else 0
    simp
  · rfl

/-- The twists after turning over the star charts of the constituents marked by `S`: the twist
of an edge changes once for each of its two ends that lies at a marked constituent. -/
def turnTwist {nl nd nn ne : ℕ} (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)
    (twist : Fin ne → Bool) (S : Fin nl ⊕ Fin nd ⊕ Fin nn → Bool) (e : Fin ne) : Bool :=
  xor (twist e) (xor (S (endConstituent (ends.symm (e, false))))
    (S (endConstituent (ends.symm (e, true)))))

/-- The new twist of the edge with the ends at the places `x` and `y`. -/
theorem turnTwist_eq {nl nd nn ne : ℕ} (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)
    (twist : Fin ne → Bool) (S : Fin nl ⊕ Fin nd ⊕ Fin nn → Bool)
    {x y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (hxy : x ≠ y) (he : (ends x).1 = (ends y).1) :
    turnTwist ends twist S (ends x).1 =
      xor (twist (ends x).1) (xor (S (endConstituent x)) (S (endConstituent y))) := by
  have hne : (ends x).2 ≠ (ends y).2 := fun h => hxy (ends.injective (Prod.ext he h))
  have hx : ends.symm ((ends x).1, (ends x).2) = x := ends.symm_apply_apply x
  have hy : ends.symm ((ends x).1, (ends y).2) = y := by
    rw [he]
    exact ends.symm_apply_apply y
  unfold turnTwist
  cases hbx : (ends x).2 <;> cases hby : (ends y).2
  · exact absurd (hbx.trans hby.symm) hne
  · rw [hbx] at hx
    rw [hby] at hy
    rw [hx, hy]
  · rw [hbx] at hx
    rw [hby] at hy
    rw [hx, hy, Bool.xor_comm (S (endConstituent y))]
  · exact absurd (hbx.trans hby.symm) hne

/-! ### The atlas with star charts turned over -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- **Turning star charts over.**  Let the star charts of the constituents marked by `S` be
composed with the half turn `(h, ζ) ↦ (-h, conj ζ)`, which exchanges the two sides of the
standard surface.  With the slots at the marked nodes renumbered by `k ↦ -k`, and the twist of
each edge changed once for each of its ends at a marked constituent, the new charts form an
atlas of the same decomposed surface. -/
theorem IsAtlas.turn {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
    {node : Fin nn → Set M} {edge : Fin ne → Set M}
    {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
    {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
    (hA : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (S : Fin nl ⊕ Fin nd ⊕ Fin nn → Bool) :
    IsAtlas o γ leaf diskLeaf node edge ((turnPlace S).trans ends) (turnTwist ends twist S)
      (fun c => χ c ∘ Clasper.turn (S c)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hA
  have hxor : ∀ t a b : Bool, xor (xor t (xor a b)) (xor a b) = t := by decide
  refine ⟨fun c => ?_, fun c p hp => ?_, fun l => ?_, fun d => ?_, fun v => ?_, fun x => ?_,
    fun c c' p p' hp hp' => ?_, fun l p hp => ?_, fun v p hp => ?_, fun d => ?_⟩
  · exact (h1 c).comp (contDiff_turn (S c)).contMDiff.contMDiffOn
      fun p hp => turn_mem_chartDomain (S c) hp
  · have hq := turn_mem_chartDomain (S c) hp
    refine ⟨(h2 c _ hq).1, ?_⟩
    exact Manifold.Orientation.PreservesAt.comp (h2 c _ hq).2 (preservesAt_turn (S c) p)
      (((h1 c).contMDiffAt ((isOpen_chartDomain c).mem_nhds hq)).mdifferentiableAt (by simp))
      ((contDiff_turn (S c)).contMDiff.mdifferentiableAt (by simp))
  · rw [image_comp, turn_image_stdAnnulus]
    exact h3 l
  · rw [image_comp, turn_image_stdDisc]
    exact h4 d
  · rw [image_comp, turn_image_stdDisc]
    exact h5 v
  · have h := h6 (turnPlace S x)
    rw [endConstituent_turnPlace, endSlot_turnPlace] at h
    rw [image_comp, turn_image_slotRot_stdBand, Equiv.trans_apply]
    exact h
  · show χ c (Clasper.turn (S c) p) = χ c' (Clasper.turn (S c') p') ↔ _
    rw [h7 c c' _ _ (turn_mem_chartDomain _ hp) (turn_mem_chartDomain _ hp')]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨x, y, hxy, he, rfl, rfl, q, hq, hpq, hpq'⟩)
      · exact Or.inl ⟨rfl, turn_injective _ h⟩
      · refine Or.inr ⟨turnPlace S x, turnPlace S y, fun h => hxy ((turnPlace S).injective h), ?_,
          endConstituent_turnPlace S x, endConstituent_turnPlace S y,
          Clasper.turn (S (endConstituent x)) q, turn_mem_stdOverlap _ hq, ?_, ?_⟩
        · simp only [Equiv.trans_apply, turnPlace_turnPlace]
          exact he
        · rw [endSlot_turnPlace, ← turn_slotRot, ← hpq, turn_turn]
        · have hx : (((turnPlace S).trans ends) (turnPlace S x)).1 = (ends x).1 := by
            simp only [Equiv.trans_apply, turnPlace_turnPlace]
          rw [hx, turnTwist_eq ends twist S hxy he, endSlot_turnPlace,
            ← turn_stdFlip (S (endConstituent x)) (S (endConstituent y)), ← turn_slotRot, ← hpq',
            turn_turn]
    · rintro (⟨rfl, rfl⟩ | ⟨x, y, hxy, he, rfl, rfl, q, hq, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · simp only [Equiv.trans_apply] at he ⊢
        have hxy' : turnPlace S x ≠ turnPlace S y := fun h => hxy ((turnPlace S).injective h)
        refine Or.inr ⟨turnPlace S x, turnPlace S y, hxy', he,
          endConstituent_turnPlace S x, endConstituent_turnPlace S y,
          Clasper.turn (S (endConstituent x)) q, turn_mem_stdOverlap _ hq, ?_, ?_⟩
        · rw [turn_slotRot, endSlot_turnPlace]
        · rw [turn_slotRot, endSlot_turnPlace, turnTwist_eq ends twist S hxy' he,
            endConstituent_turnPlace, endConstituent_turnPlace,
            turn_stdFlip (S (endConstituent x)) (S (endConstituent y)), hxor]
  · exact h8 l _ (turn_mem_chartDomain (c := (Sum.inl l : Fin nl ⊕ Fin nd ⊕ Fin nn))
      (S (Sum.inl l)) hp)
  · exact h9 v _ (turn_mem_chartDomain (c := (Sum.inr (Sum.inr v) : Fin nl ⊕ Fin nd ⊕ Fin nn))
      (S (Sum.inr (Sum.inr v))) hp)
  · obtain ⟨F, hF, hγ⟩ := h10 d
    refine ⟨F.image fun ζ => (Clasper.turn (S (Sum.inr (Sum.inl d))) (0, ζ)).2, fun ζ hζ => ?_,
      fun p hp => ?_⟩
    · obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.1 hζ
      rw [norm_turn_snd]
      exact hF ξ hξ
    · have hq : Clasper.turn (S (Sum.inr (Sum.inl d))) p ∈ diskLeafDomain :=
        turn_mem_chartDomain (c := (Sum.inr (Sum.inl d) : Fin nl ⊕ Fin nd ⊕ Fin nn)) _ hp
      show χ (Sum.inr (Sum.inl d)) (Clasper.turn (S (Sum.inr (Sum.inl d))) p) ∈ γ ↔ _
      rw [hγ _ hq, Finset.mem_image]
      constructor
      · intro h
        refine ⟨_, h, ?_⟩
        cases S (Sum.inr (Sum.inl d)) <;> simp [Clasper.turn, turnOver]
      · rintro ⟨ξ, hξ, h⟩
        have : (Clasper.turn (S (Sum.inr (Sum.inl d))) p).2 = ξ := by
          revert h
          cases S (Sum.inr (Sum.inl d))
          · exact fun h => h.symm
          · intro h
            have h' : (starRingEnd ℂ) ξ = p.2 := h
            show (starRingEnd ℂ) p.2 = ξ
            rw [← h', Complex.conj_conj]
        rw [this]
        exact hξ

/-- **The framed link does not depend on the sides of the surface.**  Let `κ` be the solid tori
of an atlas of star charts of the graph clasper `G`.  For every marking `S` of constituents, the
solid tori of the atlas in which the star charts of the marked constituents are turned over are
those of `κ`, with both coordinates reversed at the ends at the marked constituents: the same
solid tori in the same neighbourhood, with the same parallels. -/
theorem IsAtlas.isSurgeryTube_turn (G : GraphClasper o γ)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (hA : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    (S : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → Bool)
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M}
    (hκ : ∀ x t w, ‖w‖ ≤ 1 →
      κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))) :
    G.IsSurgeryTube (⋃ c, χ c '' chartDomain c)
      (fun z p => κ z (Clasper.turn (S (endConstituent (ends.symm z))) p)) := by
  refine ⟨(turnPlace S).trans ends, turnTwist ends twist S, fun c => χ c ∘ Clasper.turn (S c),
    hA.turn S, iUnion_congr fun c => ?_, fun x t w hw => ?_⟩
  · rw [image_comp, turn_image_chartDomain]
  · show κ (ends (turnPlace S x))
        (Clasper.turn (S (endConstituent (ends.symm (ends (turnPlace S x))))) (t, w)) =
      χ (endConstituent x)
        (Clasper.turn (S (endConstituent x)) (slotRot (endSlot x) (stdTube (t, w))))
    rw [Equiv.symm_apply_apply, endConstituent_turnPlace, turn_slotRot, turn_stdTube]
    have hw' : ‖(Clasper.turn (S (endConstituent x)) (t, w)).2‖ ≤ 1 := by
      rw [norm_turn_snd]
      exact hw
    have h := hκ (turnPlace S x) (Clasper.turn (S (endConstituent x)) (t, w)).1 _ hw'
    rw [endConstituent_turnPlace, endSlot_turnPlace] at h
    exact h

end Clasper
