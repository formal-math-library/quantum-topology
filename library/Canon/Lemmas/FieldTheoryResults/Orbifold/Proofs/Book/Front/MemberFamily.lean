/-
Operators on the slots of a member as combinations of graphs in it.
-/
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.SlotDiagram
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.MemberGraph
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LoopCoupon.Placement

/-!
# The graphs of a member

The cube of the screen of `g` slots at the seam lies over the slot coordinates of a member, its
heights running against the time.  Where a member contains, for short times, a rectangle without
boxes about the slots, every family of operators on the slots is a combination of values of
diagrams whose figures beside the slot lines are graphs in the member.

## Main definitions

* `FieldTheoryResults.Orbifold.memberPlace g δ`: the cube in slot coordinates, for times within `δ`.

## Main results

* `FieldTheoryResults.Orbifold.memberPlace_seamPlace`: the slot lines are over the slots.
* `FieldTheoryResults.Orbifold.exists_memberFamily`: the graphs.
-/

open CategoryTheory MonoidalCategory TensorCat Set Function RibbonGraphB RibbonDiagramB DGGPR
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (seamPlace straightScale straightScale_pos)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (mid)
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The linear part of the place of the cube in slot coordinates. -/
def memberLinear (g : ℕ) (δ : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  ((3 / (4 * straightScale g)) •
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
    (((-(2 * δ)) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((-(straightScale g)⁻¹) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))

/-- **The cube in slot coordinates**: the places of the screen at the seam over the page of `g`
slots, the heights over the times from `δ` down to `-δ`. -/
def memberPlace (g : ℕ) (δ : ℝ) (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Skein.ofCoords3 (memberLinear g δ p +
    (mid g - 3 / (4 * straightScale g) / 2, δ, (straightScale g)⁻¹ / 2))

variable {g : ℕ} {δ : ℝ}

/-- The coordinates of a place. -/
theorem memberPlace_apply (p : ℝ × ℝ × ℝ) :
    memberPlace g δ p 0 = mid g + 3 / (4 * straightScale g) * (p.2.1 - 1 / 2) ∧
      memberPlace g δ p 1 = δ * (1 - 2 * p.2.2) ∧
      memberPlace g δ p 2 = (straightScale g)⁻¹ * (1 / 2 - p.1) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [memberPlace, memberLinear, Skein.ofCoords3_apply] <;> ring

/-- **The lines at the slots are over the slots.** -/
theorem memberPlace_seamPlace (j : Fin g) (h : ℝ) :
    memberPlace g δ ((seamPlace g (.inr j)).1, (seamPlace g (.inr j)).2, h) =
      !₂[((j : ℕ) : ℝ), δ * (1 - 2 * h), 0] := by
  have hs := straightScale_pos g
  ext i
  fin_cases i
  · refine (memberPlace_apply _).1.trans ?_
    simp [seamPlace_slot, pagePlace]
    field_simp
    ring
  · refine (memberPlace_apply _).2.1.trans ?_
    simp
  · refine (memberPlace_apply _).2.2.trans ?_
    simp [seamPlace_slot, pagePlace]

/-- The place is smooth. -/
theorem contDiff_memberPlace : ContDiff ℝ ∞ (memberPlace g δ) :=
  Skein.ofCoords3.contDiff.comp ((memberLinear g δ).contDiff.add contDiff_const)

/-- The place is injective. -/
theorem injective_memberPlace (hδ : δ ≠ 0) : Injective (memberPlace g δ) := fun p q h => by
  have hs := (straightScale_pos g).ne'
  obtain ⟨p0, p1, p2⟩ := memberPlace_apply (g := g) (δ := δ) p
  obtain ⟨q0, q1, q2⟩ := memberPlace_apply (g := g) (δ := δ) q
  rw [h] at p0 p1 p2
  have e0 : p.2.1 = q.2.1 := by
    have := mul_left_cancel₀ (by simp [hs]) (add_left_cancel (p0.symm.trans q0))
    linarith
  have e1 : p.2.2 = q.2.2 := by
    have := mul_left_cancel₀ hδ (p1.symm.trans q1)
    linarith
  have e2 : p.1 = q.1 := by
    have := mul_left_cancel₀ (inv_ne_zero hs) (p2.symm.trans q2)
    linarith
  exact Prod.ext e2 (Prod.ext e0 e1)

/-- The place preserves the orientation. -/
theorem preserves_memberPlace (hδ : 0 < δ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      (Manifold.Orientation.euclidean 3) (memberPlace g δ) := by
  intro p
  let f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => memberLinear g δ q +
    (mid g - 3 / (4 * straightScale g) / 2, δ, (straightScale g)⁻¹ / 2)
  have hf : HasFDerivAt f (memberLinear g δ) p := (memberLinear g δ).hasFDerivAt.add_const _
  refine (preserves_ofCoords3 (f p)).comp (preservesAt_space_of_det3_pos ?_)
    ((Skein.ofCoords3.contMDiff (n := ∞)).mdifferentiableAt (by simp))
    hf.differentiableAt.mdifferentiableAt
  rw [hf.fderiv]
  simp only [det3, memberLinear, ContinuousLinearMap.prod_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  have := mul_pos (mul_pos (div_pos three_pos (mul_pos four_pos (straightScale_pos g)))
    (inv_pos.2 (straightScale_pos g))) (mul_pos two_pos hδ)
  linarith

/-- The bounds on the screen of a rectangle without boxes about the slots of a member. -/
theorem memberScreen_bounds {X₀ X₁ Y₀ Y₁ r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁ ∧ Y₀ < -r₁ ∧ r₁ < Y₁)
    (hr₂ : 0 ≤ r₂ ∧ r₂ < 1 / 2) (hX₀₁ : -1 ≤ X₀ ∧ X₀ < X₁ ∧ X₁ ≤ g) (hY₀₁ : -1 ≤ Y₀ ∧ Y₁ ≤ 1)
    (hslot : ∀ j : Fin g, X₀ < j - r₂ ∧ (j : ℝ) + r₂ < X₁) :
    let s := straightScale g
    let y := fun x : ℝ => 4 / 3 * (s * (x - mid g)) + 1 / 2
    (0 ≤ 1 / 2 - s * Y₁ ∧ 1 / 2 - s * Y₀ ≤ 1) ∧ (0 ≤ y X₀ ∧ y X₁ ≤ 1) ∧ y X₀ < y X₁ ∧
    (0 ≤ s * r₁ ∧ 1 / 2 - s * Y₁ < 1 / 2 - s * r₁ ∧ 1 / 2 + s * r₁ < 1 / 2 - s * Y₀) ∧
    (∀ j : Fin g, 0 ≤ 4 / 3 * (s * r₂) ∧ y X₀ < y (j : ℕ) - 4 / 3 * (s * r₂) ∧
      y (j : ℕ) + 4 / 3 * (s * r₂) < y X₁) ∧
    ∀ i j : Fin g, i < j → y (i : ℕ) + 4 / 3 * (s * r₂) < y (j : ℕ) - 4 / 3 * (s * r₂) := by
  intro s y
  have hs : 0 < s := straightScale_pos g
  have hsg : s * ((g : ℝ) + 1) = 1 / 8000 := by
    simp only [s, straightScale, DefectTQFT.SurgeryHQFT.OpenBook.Model.peak]
    field_simp
    ring
  have hmid : mid g = ((g : ℝ) - 1) / 2 := rfl
  have hs8 : s ≤ 1 / 8000 := by
    have := mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) g)
    linarith
  have h₁ := mul_le_mul_of_nonneg_left hY₀₁.1 hs.le
  have h₂ := mul_le_mul_of_nonneg_left hY₀₁.2 hs.le
  have h₃ := mul_le_mul_of_nonneg_left hX₀₁.1 hs.le
  have h₄ := mul_le_mul_of_nonneg_left hX₀₁.2.2 hs.le
  have h₅ := mul_lt_mul_of_pos_left hX₀₁.2.1 hs
  have h₆ := mul_lt_mul_of_pos_left hr₁.2.1 hs
  have h₇ := mul_lt_mul_of_pos_left hr₁.2.2 hs
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_, ⟨mul_nonneg hs.le hr₁.1, by linarith, by linarith⟩,
    fun j => ?_, fun i j hij => ?_⟩
  · simp only [y, hmid]
    constructor <;> linarith
  · simp only [y]
    linarith
  · have h₈ := mul_lt_mul_of_pos_left (hslot j).1 hs
    have h₉ := mul_lt_mul_of_pos_left (hslot j).2 hs
    refine ⟨by have := mul_nonneg hs.le hr₂.1; linarith, ?_, ?_⟩ <;> simp only [y] <;> linarith
  · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
    have := mul_lt_mul_of_pos_left (show 2 * r₂ < (j : ℕ) - ((i : ℕ) : ℝ) by linarith [hr₂.2]) hs
    simp only [y]
    linarith

/-- A place of the screen over the rectangle without the boxes is carried into it. -/
theorem memberPlace_mem_of_screen (hδ : 0 < δ) {X₀ X₁ Y₀ Y₁ r₁ r₂ : ℝ}
    {O : Set (EuclideanSpace ℝ (Fin 3))}
    (hbox : ∀ x : EuclideanSpace ℝ (Fin 3), x 1 ∈ Ioo (-δ) δ → x 0 ∈ Ioo X₀ X₁ → x 2 ∈ Ioo Y₀ Y₁ →
      (∀ j : Fin g, r₁ < |x 2| ∨ r₂ < |x 0 - j|) → x ∈ O) {p : ℝ × ℝ × ℝ}
    (hx : p.1 ∈ Ioo (1 / 2 - straightScale g * Y₁) (1 / 2 - straightScale g * Y₀))
    (hy : p.2.1 ∈ Ioo (4 / 3 * (straightScale g * (X₀ - mid g)) + 1 / 2)
      (4 / 3 * (straightScale g * (X₁ - mid g)) + 1 / 2))
    (hboxes : ∀ j : Fin g, straightScale g * r₁ < |p.1 - 1 / 2| ∨
      4 / 3 * (straightScale g * r₂) <
        |p.2.1 - (4 / 3 * (straightScale g * ((j : ℕ) - mid g)) + 1 / 2)|)
    (ht : p.2.2 ∈ Ioo (0 : ℝ) 1) : memberPlace g δ p ∈ O := by
  obtain ⟨h0, h1, h2⟩ := memberPlace_apply (g := g) (δ := δ) p
  have hs : 0 < straightScale g := straightScale_pos g
  have e0 : straightScale g * memberPlace g δ p 0 =
      straightScale g * mid g + 3 / 4 * (p.2.1 - 1 / 2) := by
    rw [h0]
    field_simp
  have e2 : straightScale g * memberPlace g δ p 2 = 1 / 2 - p.1 := by
    rw [h2]
    field_simp
  obtain ⟨hx₀, hx₁⟩ := hx
  obtain ⟨hy₀, hy₁⟩ := hy
  refine hbox _ ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ fun j => (hboxes j).imp (fun h => ?_) fun h => ?_
  · rw [h1]
    have h₁ := mul_pos hδ ht.1
    have h₂ := mul_pos hδ (sub_pos.2 ht.2)
    constructor <;> linarith
  · exact lt_of_mul_lt_mul_left (by linarith) hs.le
  · exact lt_of_mul_lt_mul_left (by linarith) hs.le
  · exact lt_of_mul_lt_mul_left (by linarith) hs.le
  · exact lt_of_mul_lt_mul_left (by linarith) hs.le
  · rw [show p.1 - 1 / 2 = -(straightScale g * memberPlace g δ p 2) by linarith, abs_neg, abs_mul,
      abs_of_pos hs] at h
    exact lt_of_mul_lt_mul_left h hs.le
  · rw [show p.2.1 - (4 / 3 * (straightScale g * ((j : ℕ) - mid g)) + 1 / 2) =
        4 / 3 * (straightScale g * (memberPlace g δ p 0 - (j : ℕ))) by linarith, abs_mul, abs_mul,
      abs_of_pos hs, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)] at h
    exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left h (by norm_num)) hs.le

/-- A place of the screen between two straight points is carried between them. -/
theorem memberPlace_mem_Ioo_of_screen {X₀ X₁ : ℝ} {p : ℝ × ℝ × ℝ}
    (hy : p.2.1 ∈ Ioo (4 / 3 * (straightScale g * (X₀ - mid g)) + 1 / 2)
      (4 / 3 * (straightScale g * (X₁ - mid g)) + 1 / 2)) :
    memberPlace g δ p 0 ∈ Ioo X₀ X₁ := by
  have hs : 0 < straightScale g := straightScale_pos g
  have e0 : straightScale g * memberPlace g δ p 0 =
      straightScale g * mid g + 3 / 4 * (p.2.1 - 1 / 2) := by
    rw [(memberPlace_apply p).1]
    field_simp
  obtain ⟨hy₀, hy₁⟩ := hy
  constructor <;> exact lt_of_mul_lt_mul_left (by linarith) hs.le

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C] [IsAlgClosed k]
  [Fintype (TensorCat.SimpleClass C)] {S₁ S₂ : DecoratedSurface C}
  {W : BordismB S₁.surface S₂.surface}

/-- **Every family of operators on the slots of a member is a combination of graphs in it.**
Let `ι` read the bordism `W` in slot coordinates, an oriented local diffeomorphism over the open
set `O`, which contains for times within `δ` a rectangle without boxes about the slots.  Then
operators on the slots are combinations of values of diagrams of slot lines and further figures,
and these figures are graphs in `W`, carried along by every extension to space of a map of it. -/
theorem exists_memberFamily (hθ : IsModular k θ) {κ : Type*} [Fintype κ] (X : κ → C)
    [∀ i, Simple (signedObj (X i, false))]
    (hX : ∀ i j, i ≠ j → IsEmpty (signedObj (X i, false) ≅ signedObj (X j, false)))
    (hS₁ : S₁.marks = ∅) (hS₂ : S₂.marks = ∅) [Nonempty W.carrier]
    {ι : W.carrier → EuclideanSpace ℝ (Fin 3)} (hι : Injective ι)
        {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O) (hOι : O ⊆ range ι)
    (hloc : ∀ z, ι z ∈ O → IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡 3) ∞ ι z ∧
      W.orientation.PreservesAt (Manifold.Orientation.euclidean 3) ι z)
    (hδ : 0 < δ) {X₀ X₁ Y₀ Y₁ r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁ ∧ Y₀ < -r₁ ∧ r₁ < Y₁)
    (hr₂ : 0 ≤ r₂ ∧ r₂ < 1 / 2) (hX₀₁ : -1 ≤ X₀ ∧ X₀ < X₁ ∧ X₁ ≤ g)
    (hY₀₁ : -1 ≤ Y₀ ∧ Y₁ ≤ 1) (hslot : ∀ j : Fin g, X₀ < j - r₂ ∧ (j : ℝ) + r₂ < X₁)
    (hbox : ∀ x : EuclideanSpace ℝ (Fin 3), x 1 ∈ Ioo (-δ) δ → x 0 ∈ Ioo X₀ X₁ → x 2 ∈ Ioo Y₀ Y₁ →
      (∀ j : Fin g, r₁ < |x 2| ∨ r₂ < |x 0 - j|) → x ∈ O)
    (F : ∀ col : Fin g → κ, (slotBoundary fun j => X (col j)).evalObj ⟶
      (slotBoundary fun j => X (col j)).evalObj) :
    ∃ (N : ℕ) (c : Fin N → k) (T : Fin N → Figure C)
      (G : Fin N → CobordismGraph (S := S₁) (S' := S₂) W)
      (E : Fin N → ∀ col : Fin g → κ,
        Diagram (slotBoundary fun j => X (col j)) (slotBoundary fun j => X (col j))),
      (∀ i, ∃ K, IsCompact K ∧ K ⊆ openCube ∧ LiesIn (T i) K ∧ ∀ p ∈ K,
        memberPlace g δ p ∈ O ∧ memberPlace g δ p 0 ∈ Ioo X₀ X₁ ∧
          (p.1, p.2.1) ∉ range fun j : Fin g => seamPlace g (.inr j)) ∧
      (∀ i, (G i).figure = Figure.image (𝓡∂ (2 + 1)) (invFun ι ∘ memberPlace g δ) (T i) ∧
        (∀ hn, ∀ p ∈ (G i).nhd, ι ((G i).chart hn p) ∈ O) ∧
        ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
          (j : W.carrier → M) (e : EuclideanSpace ℝ (Fin 3) → M), MDifferentiable (𝓡∂ (2 + 1))
              (𝓡∂ (2 + 1)) j →
            e ∘ ι = j →
              (G i).figure.map j = Figure.image (𝓡∂ (2 + 1)) (e ∘ memberPlace g δ) (T i)) ∧
      (∀ i col, (E i col).figure = T i ⊔ (slotBoundary fun j => X (col j)).cylinder) ∧
      ∀ col, F col = ∑ i, c i • (E i col).presentedVal hθ.1.2 (slotBoundary_isCentred _)
        (slotBoundary_isCentred _) := by
  obtain ⟨hx, hy, hy', hs₁, hs₂, hsep⟩ := memberScreen_bounds hr₁ hr₂ hX₀₁ hY₀₁ hslot
  let a : Fin g → ℝ × ℝ := fun j => seamPlace g (.inr j)
  have ha : ∀ j, a j = (1 / 2, 4 / 3 * (straightScale g * ((j : ℕ) - mid g)) + 1 / 2) := fun j => by
    simp [a, seamPlace_slot, pagePlace]
  -- the rectangle without the boxes on the screen
  let U : Set (ℝ × ℝ) :=
    {q | q.1 ∈ Ioo (1 / 2 - straightScale g * Y₁) (1 / 2 - straightScale g * Y₀) ∧
      q.2 ∈ Ioo (4 / 3 * (straightScale g * (X₀ - mid g)) + 1 / 2)
        (4 / 3 * (straightScale g * (X₁ - mid g)) + 1 / 2) ∧
      ∀ j, straightScale g * r₁ < |q.1 - 1 / 2| ∨
        4 / 3 * (straightScale g * r₂) < |q.2 - (a j).2|}
  obtain ⟨N, c, T, E, hK, hE, hval⟩ := exists_blockDiagrams hθ X false hX a
    (fun i j hij => by simpa only [a, seamPlace_slot] using strictMono_snd_pagePlace hij)
    (B := fun col => slotBoundary fun j => X (col j))
    (fun col => slotBoundary_isCentred _) (fun col => rfl) (U := U)
    (fun _ => 4 / 3 * (straightScale g * r₂)) hx hy hy' hs₁
    (fun j => by rw [ha]; exact hs₂ j) (fun i j hij => by rw [ha, ha]; exact hsep i j hij)
    (fun q h₁ h₂ h₃ => ⟨h₁, h₂, h₃⟩) F
  have hK' : ∀ i, ∃ K, IsCompact K ∧ K ⊆ openCube ∧ LiesIn (T i) K ∧ ∀ p ∈ K,
      memberPlace g δ p ∈ O ∧ memberPlace g δ p 0 ∈ Ioo X₀ X₁ ∧ (p.1, p.2.1) ∉ range a :=
    fun i => by
    obtain ⟨K, hKc, hT, hKU⟩ := hK i
    refine ⟨K, hKc, fun p hp => ?_, hT, fun p hp => ?_⟩
    · obtain ⟨⟨h₁, h₂, -⟩, ht⟩ := hKU p hp
      exact ⟨⟨⟨hx.1.trans_lt h₁.1, h₁.2.trans_le hx.2⟩, hy.1.trans_lt h₂.1,
        h₂.2.trans_le hy.2⟩, ht⟩
    · obtain ⟨⟨h₁, h₂, h₃⟩, ht⟩ := hKU p hp
      refine ⟨memberPlace_mem_of_screen hδ hbox h₁ h₂ (fun j => by simpa only [ha] using h₃ j) ht,
        memberPlace_mem_Ioo_of_screen h₂, fun ⟨j, hj⟩ => (h₃ j).elim (fun h => ?_) fun h => ?_⟩
      · rw [show p.1 = (a j).1 from (congrArg Prod.fst hj).symm, ha] at h
        simp at h
        exact absurd h hs₁.1.not_gt
      · rw [show p.2.1 = (a j).2 from (congrArg Prod.snd hj).symm] at h
        simp only [sub_self, abs_zero] at h
        exact absurd h (hs₂ j).1.not_gt
  rcases isEmpty_or_nonempty (Fin g → κ) with he | ⟨⟨col₀⟩⟩
  · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun col => he.elim col⟩
  have hcyl : ∀ col : Fin g → κ, (slotBoundary fun j => X (col j)).cylinder =
      ⨆ j, lineFigure (fun _ => a j) (outward false) (X (col j)) := fun col => by
    rw [Boundary.cylinder_eq_iSup_curveFigure]
    exact iSup_range
  choose K hKc hKo hT hKp using hK'
  have hG := fun i => exists_slotMemberGraph (W := W) hS₁ hS₂ hι hO hOι hloc (hE i col₀)
    (hKc i) (hKo i) (fun p hp => (hKp i p hp).2.2) (hT i)
    (U := memberPlace g δ ⁻¹' O) (hO.preimage contDiff_memberPlace.continuous)
    (fun p hp => (hKp i p hp).1) contDiff_memberPlace.contMDiff.contMDiffOn
    (injective_memberPlace hδ.ne').injOn (fun p hp => hp) fun p _ => preserves_memberPlace hδ p
  choose G hGU hfig hmap using hG
  refine ⟨N, c, T, G, E, fun i => ⟨K i, hKc i, hKo i, hT i, hKp i⟩,
    fun i => ⟨hfig i, fun hn p hp => ?_, @hmap i⟩,
    fun i col => (hE i col).trans (by rw [hcyl]), hval⟩
  obtain ⟨q, hq, e⟩ := hGU i hn p hp
  rwa [← e]

end FieldTheoryResults.Orbifold

end
