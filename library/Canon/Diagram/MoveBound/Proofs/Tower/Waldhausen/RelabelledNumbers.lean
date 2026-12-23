/-
Numbers of discs when the corners of the tetrahedra are named anew.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetCrossings
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapsedCells

/-!
# Naming the corners anew

A coherent order of the corners of listed tetrahedra differs from the order of their labels by a
permutation in each tetrahedron.  The numbers of discs go along with the corners, a square keeping
its pair of separated edges, and the flat surface and its symmetric bands stay.

## Main definitions

* `LowDimensionalTopology.Tower.imageType`: the type of disc at the images of the corners of a type.
* `LowDimensionalTopology.Tower.relabelNumbers`: the numbers at the images of the types.

## Main results

* `LowDimensionalTopology.Tower.relabelNumbers_spec`: the numbers after naming anew.
-/

open Set Function Equiv NormalSurface NormalSurfaces NormalSurfaces.Retriangulate

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The type of disc that separates the images of two corners when the type `k` separates them. -/
def imageType (ρ : Perm (Fin 4)) (k : Fin 7) : Fin 7 :=
  ((List.finRange 7).find? fun k' => decide (∀ a b : Fin 4,
    (ρ a ∈ separatedCorners k' ↔ ρ b ∈ separatedCorners k') ↔
      (a ∈ separatedCorners k ↔ b ∈ separatedCorners k))).getD 0

/-- What the image of a type separates. -/
theorem mem_separatedCorners_imageType : ∀ (ρ : Perm (Fin 4)) (k : Fin 7) (a b : Fin 4),
    (ρ a ∈ separatedCorners (imageType ρ k) ↔ ρ b ∈ separatedCorners (imageType ρ k)) ↔
      (a ∈ separatedCorners k ↔ b ∈ separatedCorners k) := by
  decide +kernel

/-- The image of the type of a corner is that of its image. -/
theorem imageType_corner : ∀ (ρ : Perm (Fin 4)) (a : Fin 4),
    imageType ρ (a.castLE (by norm_num)) = (ρ a).castLE (by norm_num) := by
  decide +kernel

/-- The image of a square is a square, seen from the same side or from the other one. -/
theorem imageType_square : ∀ (ρ : Perm (Fin 4)) (l : Fin 3), ∃ l' : Fin 3,
    imageType ρ ⟨l.val + 4, by omega⟩ = ⟨l'.val + 4, by omega⟩ ∧
      ((∀ b, IsNearSide l b ↔ IsNearSide l' (ρ b)) ∨
        ∀ b, IsNearSide l b ↔ ¬ IsNearSide l' (ρ b)) := by
  decide +kernel

/-- Different types have different images. -/
theorem imageType_injective : ∀ (ρ : Perm (Fin 4)), Injective (imageType ρ) := by
  decide +kernel

variable {τ : Type} (ρ : τ → Perm (Fin 4)) (x : τ × Fin 10 → ℕ)

/-- The numbers at the images of the types, octagons left out. -/
def relabelNumbers : τ × Fin 10 → ℕ := fun p =>
  if h : p.2.val < 7 then x (p.1, (imageType (ρ p.1) ⟨p.2.val, h⟩).castLE (by norm_num)) else 0

/-- The new number of a type is the old number of its image. -/
theorem relabelNumbers_disc (t : τ) (k : Fin 7) :
    relabelNumbers ρ x (t, k.castLE (by norm_num)) =
      x (t, (imageType (ρ t) k).castLE (by norm_num)) :=
  dif_pos (show ((k.castLE (by norm_num) : Fin 10) : ℕ) < 7 from k.isLt)

/-- The new numbers have no octagons. -/
theorem relabelNumbers_eq_zero (t : τ) (k : Fin 10) (hk : 7 ≤ k.val) :
    relabelNumbers ρ x (t, k) = 0 :=
  dif_neg (show ¬ k.val < 7 by omega)

/-- The new numbers are of triangles and squares. -/
theorem isDiscNumbers_relabelNumbers {x : τ × Fin 10 → ℕ} (hx : IsDiscNumbers x) :
    IsDiscNumbers (relabelNumbers ρ x) := by
  refine ⟨fun t k l hk hl hkl => ?_, relabelNumbers_eq_zero ρ x⟩
  by_cases hk7 : k.val < 7
  · by_cases hl7 : l.val < 7
    · obtain ⟨k₁, rfl⟩ : ∃ k₁ : Fin 7, k₁.castLE (by norm_num) = k := ⟨⟨k.val, hk7⟩, rfl⟩
      obtain ⟨l₁, rfl⟩ : ∃ l₁ : Fin 7, l₁.castLE (by norm_num) = l := ⟨⟨l.val, hl7⟩, rfl⟩
      obtain ⟨k₂, rfl⟩ : ∃ k₂ : Fin 3, (⟨k₂.val + 4, Nat.add_lt_add_right k₂.isLt 4⟩ : Fin 7) =
          k₁ :=
        ⟨⟨k₁.val - 4, by omega⟩, Fin.ext (show k₁.val - 4 + 4 = k₁.val by
          simp [IsMiddleType] at hk; omega)⟩
      obtain ⟨l₂, rfl⟩ : ∃ l₂ : Fin 3, (⟨l₂.val + 4, Nat.add_lt_add_right l₂.isLt 4⟩ : Fin 7) =
          l₁ :=
        ⟨⟨l₁.val - 4, by omega⟩, Fin.ext (show l₁.val - 4 + 4 = l₁.val by
          simp [IsMiddleType] at hl; omega)⟩
      obtain ⟨k', hk', -⟩ := imageType_square (ρ t) k₂
      obtain ⟨l', hl', -⟩ := imageType_square (ρ t) l₂
      rw [relabelNumbers_disc, relabelNumbers_disc, hk', hl']
      refine hx.compatible t _ _ (Nat.le_add_left 4 _) (Nat.le_add_left 4 _) fun e => hkl ?_
      rw [imageType_injective (ρ t) (hk'.trans ((Fin.castLE_injective _ e).trans hl'.symm))]
    · exact Or.inr (relabelNumbers_eq_zero ρ x t l (by omega))
  · exact Or.inl (relabelNumbers_eq_zero ρ x t k (by omega))

/-- The images of an edge carry as many points. -/
theorem edgeGaps_relabelNumbers {x : τ × Fin 10 → ℕ} (hx : IsDiscNumbers x) (t : τ)
    (a b : Fin 4) :
    edgeGaps (relabelNumbers ρ x) t a b = edgeGaps x t (ρ t a) (ρ t b) := by
  rcases eq_or_ne a b with rfl | hab
  · simp [edgeGaps]
  rw [edgeGaps_eq_sum_separating (isDiscNumbers_relabelNumbers ρ hx) hab,
    edgeGaps_eq_sum_separating hx ((ρ t).injective.ne hab)]
  congr 1
  refine Fintype.sum_bijective _ ((Fintype.bijective_iff_injective_and_card _).2
    ⟨imageType_injective (ρ t), rfl⟩) _ _ fun k => ?_
  rw [relabelNumbers_disc]
  have e := mem_separatedCorners_imageType (ρ t) k a b
  refine if_congr ?_ rfl rfl
  have key : ∀ A B C D : Prop, ((C ↔ D) ↔ (A ↔ B)) → ((A ↔ ¬B) ↔ (C ↔ ¬D)) := by
    intro A B C D h
    by_cases A <;> by_cases B <;> by_cases C <;> by_cases D <;> simp_all
  exact key _ _ _ _ e

/-- The new level of a disc is the old one, or counts from the other side. -/
theorem discLevel_relabelNumbers {x : τ × Fin 10 → ℕ} (hx : IsDiscNumbers x) (t : τ) (k : Fin 7)
    (y : stdSimplex ℝ (Fin 4)) :
    let y' : Fin 4 → ℝ := fun a => (y : Fin 4 → ℝ) ((ρ t).symm a)
    discLevel x t (imageType (ρ t) k) y' = discLevel (relabelNumbers ρ x) t k y ∨
      discLevel x t (imageType (ρ t) k) y' =
        relabelNumbers ρ x (t, k.castLE (by norm_num)) + 1 -
          discLevel (relabelNumbers ρ x) t k y := by
  intro y'
  have hsum : discLevel x t (imageType (ρ t) k) y' =
      ∑ b, (y : Fin 4 → ℝ) b * discWeight x t (imageType (ρ t) k) (ρ t b) := by
    rw [discLevel_eq_sum, ← Equiv.sum_comp (ρ t)]
    simp [y']
  rw [hsum, discLevel_eq_sum]
  by_cases hk : k.val < 4
  · obtain ⟨a, rfl⟩ : ∃ a : Fin 4, a.castLE (by norm_num) = k := ⟨⟨k.val, hk⟩, rfl⟩
    refine Or.inl (Finset.sum_congr rfl fun b _ => ?_)
    rw [imageType_corner]
    simp [discWeight, edgeGaps_relabelNumbers ρ hx]
  obtain ⟨l, rfl⟩ : ∃ l : Fin 3, (⟨l.val + 4, Nat.add_lt_add_right l.isLt 4⟩ : Fin 7) = k :=
    ⟨⟨k.val - 4, by omega⟩, Fin.ext (show k.val - 4 + 4 = k.val by omega)⟩
  obtain ⟨l', hl', hside⟩ := imageType_square (ρ t) l
  have htri : ∀ b : Fin 4, triangles (relabelNumbers ρ x) t b = triangles x t (ρ t b) := fun b => by
    have e := relabelNumbers_disc ρ x t (b.castLE (by norm_num))
    rw [imageType_corner] at e
    exact e
  have hsq : squares (relabelNumbers ρ x) t l = squares x t l' := by
    have e := relabelNumbers_disc ρ x t ⟨l.val + 4, by omega⟩
    rw [hl'] at e
    exact e
  have hw : ∀ (z : τ × Fin 10 → ℕ) (i : Fin 3) (b : Fin 4),
      discWeight z t ⟨i.val + 4, by omega⟩ b = if IsNearSide i b then -(triangles z t b : ℝ)
        else triangles z t b + squares z t i + 1 := fun z i b => by
    have ei : (⟨i.val + 4 - 4, by omega⟩ : Fin 3) = i := Fin.ext (by simp)
    simp only [discWeight, show ¬ i.val + 4 < 4 by omega, dif_neg, not_false_iff, ei]
  rcases hside with hside | hside
  · refine Or.inl (Finset.sum_congr rfl fun b _ => ?_)
    rw [hl', hw, hw, htri, hsq]
    simp only [hside b]
  · right
    rw [show relabelNumbers ρ x (t, (⟨l.val + 4, by omega⟩ : Fin 7).castLE (by norm_num)) =
        squares x t l' from
      hsq]
    calc ∑ b, (y : Fin 4 → ℝ) b * discWeight x t (imageType (ρ t) ⟨l.val + 4, by omega⟩) (ρ t b)
        = ∑ b, ((y : Fin 4 → ℝ) b * ((squares x t l' : ℝ) + 1) -
            (y : Fin 4 → ℝ) b * discWeight (relabelNumbers ρ x) t ⟨l.val + 4, by omega⟩ b) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hl', hw, hw, htri, hsq, ← mul_sub]
          by_cases hb : IsNearSide l b
          · rw [if_pos hb, if_neg ((hside b).1 hb)]
            ring
          · rw [if_neg hb, if_pos (not_not.1 fun h => hb ((hside b).2 h))]
            ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
        show (∑ i, (y : Fin 4 → ℝ) i) = 1 from y.2.2, one_mul]

/-- **The numbers after the corners are named anew.** -/
theorem relabelNumbers_spec {N : ℕ} {V V' : τ → Fin 4 → Fin N}
    {x : τ × Fin 10 → ℕ} (hx : IsLabelledNumbers V x)
    (hV : ∀ t a, V' t a = V t (ρ t a)) :
    IsLabelledNumbers V' (relabelNumbers ρ x) ∧
      (∀ t a b, edgeGaps (relabelNumbers ρ x) t a b = edgeGaps x t (ρ t a) (ρ t b)) ∧
      (∀ t, ∑ k, relabelNumbers ρ x (t, k) = ∑ k, x (t, k)) ∧
      (∀ R : Set ℝ, (∀ r ∈ R, -r ∈ R) →
        placedBand V' (relabelNumbers ρ x) R = placedBand V x R) ∧
      cutComplement V' (relabelNumbers ρ x) = cutComplement V x := by
  have hnum := isDiscNumbers_relabelNumbers ρ hx.numbers
  have hdisc := relabelNumbers_disc ρ x
  have hgaps := edgeGaps_relabelNumbers ρ hx.numbers
  have hlevel := discLevel_relabelNumbers ρ hx.numbers
  have hbij : ∀ t, Bijective (imageType (ρ t)) := fun t =>
    (Fintype.bijective_iff_injective_and_card _).2 ⟨imageType_injective _, rfl⟩
  refine ⟨⟨hnum,
    fun t a b e => (ρ t).injective (hx.label_injective t (by rwa [← hV, ← hV])),
    fun t u e => hx.eq_of_range_eq t u ?_, fun t u b c b' c' hb hc => ?_⟩, hgaps, fun t => ?_, ?_⟩
  · have hr : ∀ t, range (V' t) = range (V t) := fun t => by
      rw [show V' t = V t ∘ ρ t from funext (hV t), (ρ t).surjective.range_comp]
    rwa [← hr, ← hr]
  · rw [hgaps, hgaps]
    exact hx.edgeGaps_eq t u _ _ _ _ (by rwa [← hV, ← hV]) (by rwa [← hV, ← hV])
  · rw [Fin.sum_univ_add (a := 7) (b := 3), Fin.sum_univ_add (a := 7) (b := 3),
      Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin 3))) fun i _ =>
        hnum.octagon t _ (by simp),
      Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin 3))) fun i _ =>
        hx.numbers.octagon t _ (by simp)]
    simp only [add_zero]
    exact Fintype.sum_bijective _ (hbij t) _ _ fun k => hdisc t k
  have hplace : ∀ t (y : stdSimplex ℝ (Fin 4)),
      placeMap V t (fun a => (y : Fin 4 → ℝ) ((ρ t).symm a)) = placeMap V' t y := fun t y => by
    simp only [placeMap, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
    refine (Equiv.sum_comp (ρ t) _).symm.trans (Finset.sum_congr rfl fun b _ => ?_)
    simp [hV]
  let Φ : ∀ _ : τ, stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) := fun t y =>
    ⟨fun a => (y : Fin 4 → ℝ) ((ρ t).symm a), fun a => y.2.1 _,
      (Equiv.sum_comp (ρ t).symm _).trans y.2.2⟩
  have hband : ∀ R : Set ℝ, (∀ r ∈ R, -r ∈ R) → ∀ t y,
      y ∈ flatBand (relabelNumbers ρ x) t R ↔ Φ t y ∈ flatBand x t R := by
    intro R hR t y
    constructor
    · rintro ⟨k, j, hj, hlev⟩
      have hjk : j < x (t, (imageType (ρ t) k).castLE (by norm_num)) := hdisc t k ▸ hj
      rcases hlevel t k y with h | h
      · exact ⟨imageType (ρ t) k, j, hjk,
          by rwa [show discLevel x t _ (Φ t y : Fin 4 → ℝ) = _ from h]⟩
      · refine ⟨imageType (ρ t) k, relabelNumbers ρ x (t, k.castLE (by norm_num)) - 1 - j,
          by rw [← hdisc t k]; omega, ?_⟩
        rw [show discLevel x t _ (Φ t y : Fin 4 → ℝ) = _ from h, Nat.cast_sub (by omega),
          Nat.cast_sub (by omega)]
        convert hR _ hlev using 1
        push_cast
        ring
    · rintro ⟨k, j, hj, hlev⟩
      obtain ⟨k, rfl⟩ := (hbij t).2 k
      rw [← hdisc] at hj
      rcases hlevel t k y with h | h <;>
        rw [show discLevel x t _ (Φ t y : Fin 4 → ℝ) = _ from h] at hlev
      · exact ⟨k, j, hj, hlev⟩
      · refine ⟨k, relabelNumbers ρ x (t, k.castLE (by norm_num)) - 1 - j, by omega, ?_⟩
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        convert hR _ hlev using 1
        push_cast
        ring
  have hsurj : ∀ t, Surjective (Φ t) := fun t y =>
    ⟨⟨fun a => (y : Fin 4 → ℝ) (ρ t a), fun a => y.2.1 _, (Equiv.sum_comp (ρ t) _).trans y.2.2⟩,
      Subtype.ext (funext fun a => congrArg (y : Fin 4 → ℝ) ((ρ t).apply_symm_apply a))⟩
  have himage : ∀ t (A B : Set (stdSimplex ℝ (Fin 4))), (∀ y, y ∈ A ↔ Φ t y ∈ B) →
      (fun y : stdSimplex ℝ (Fin 4) => placeMap V' t y) '' A =
        (fun y : stdSimplex ℝ (Fin 4) => placeMap V t y) '' B := fun t A B hAB => by
    rw [← image_preimage_eq B (hsurj t), ← image_comp, show Φ t ⁻¹' B = A from
      Set.ext fun y => (hAB y).symm]
    exact image_congr fun y _ => (hplace t y).symm
  refine ⟨fun R hR => iUnion_congr fun t => himage t _ _ (hband R hR t),
    iUnion_congr fun t => himage t _ _ fun y => not_congr (hband _ (fun r hr => ?_) t y)⟩
  simpa using hr

end LowDimensionalTopology.Tower
