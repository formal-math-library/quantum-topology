/-
Braids that do not move the curve of a pairwise measurement.
-/
import Canon.Lemmas.Anyon.MeasurementOnly.BraidMor

/-!
# Different braids giving one curve

A pairwise measurement is given by a braid and an index. The generators of the stabiliser of the
small curve around two neighbouring points do not change its projection, and moving that curve
one place along the line changes the index alone.

## Main results

* `Anyon.curveProj_mul_σ_self`, `Anyon.curveProj_mul_σ_far`: the exchange of the two points, and
  of two points away from them.
* `Anyon.curveProj_mul_moveRight`, `Anyon.curveProj_mul_moveLeft`: the curve moved by one place.
* `Anyon.curveProj_mul_doubleCrossRight`, `Anyon.curveProj_mul_doubleCrossLeft`: a neighbour going
  round the two points.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

open Braid (BraidGroup)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The charge projections are natural in isomorphisms. -/
theorem chargeProj_comp_iso (c : SimpleClass C) {X Y : C} (e : X ≅ Y) :
    chargeProj c X ≫ e.hom = e.hom ≫ chargeProj c Y := by
  have h : e.inv ≫ chargeProj c X ≫ e.hom = chargeProj c Y :=
    chargeProj_unique c _
      (fun f => by
        simp only [← Category.assoc]
        rw [comp_chargeProj, Category.assoc, e.inv_hom_id, Category.comp_id])
      (fun d hd f => by
        simp only [← Category.assoc]
        rw [comp_chargeProj_of_ne hd, Limits.zero_comp])
  rw [← h, Iso.hom_inv_id_assoc]

variable [BraidedCategory C]

/-- The measurement of a pair commutes with the exchange of the pair. -/
theorem adjacentProj_crossAt_self (z : SimpleClass C) : ∀ (i : ℕ) (l : List C),
    adjacentProj z i l ≫ (crossAt i l).hom = (crossAt i l).hom ≫ adjacentProj z i (swapAt i l)
  | 0, a :: b :: l => by
    change ((α_ a b _).inv ≫ chargeProj z (a ⊗ b) ▷ chargeTensor l ≫ (α_ a b _).hom) ≫
        ((α_ a b _).inv ≫ (β_ a b).hom ▷ chargeTensor l ≫ (α_ b a _).hom) =
      ((α_ a b _).inv ≫ (β_ a b).hom ▷ chargeTensor l ≫ (α_ b a _).hom) ≫
        ((α_ b a _).inv ≫ chargeProj z (b ⊗ a) ▷ chargeTensor l ≫ (α_ b a _).hom)
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, chargeProj_comp_iso z (β_ a b), comp_whiskerRight_assoc]
  | 0, [] => by simp [adjacentProj, crossAt, swapAt]
  | 0, [_] => by simp [adjacentProj, crossAt, swapAt]
  | i + 1, a :: l => by
    change a ◁ adjacentProj z i l ≫ a ◁ (crossAt i l).hom =
      a ◁ (crossAt i l).hom ≫ a ◁ adjacentProj z i (swapAt i l)
    rw [← whiskerLeft_comp, adjacentProj_crossAt_self z i l, whiskerLeft_comp]
  | _ + 1, [] => by simp [adjacentProj, crossAt, swapAt]

/-- The measurement of a pair commutes with exchanges to the right of it. -/
theorem adjacentProj_crossAt_right (z : SimpleClass C) : ∀ (j i : ℕ) (_ : j + 2 ≤ i) (l : List C),
    adjacentProj z j l ≫ (crossAt i l).hom = (crossAt i l).hom ≫ adjacentProj z j (swapAt i l)
  | 0, i + 2, _, a :: b :: l => by
    change ((α_ a b _).inv ≫ chargeProj z (a ⊗ b) ▷ chargeTensor l ≫ (α_ a b _).hom) ≫
        a ◁ b ◁ (crossAt i l).hom =
      a ◁ b ◁ (crossAt i l).hom ≫
        ((α_ a b _).inv ≫ chargeProj z (a ⊗ b) ▷ chargeTensor (swapAt i l) ≫ (α_ a b _).hom)
    simp only [Category.assoc]
    rw [← associator_naturality_right, ← whisker_exchange_assoc,
      associator_inv_naturality_right_assoc]
  | 0, i + 2, _, [] => by simp [adjacentProj, crossAt, swapAt]
  | 0, i + 2, _, [_] => by
    simp [adjacentProj, crossAt, swapAt]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | j + 1, i + 1, h, a :: l => by
    change a ◁ adjacentProj z j l ≫ a ◁ (crossAt i l).hom =
      a ◁ (crossAt i l).hom ≫ a ◁ adjacentProj z j (swapAt i l)
    rw [← whiskerLeft_comp, adjacentProj_crossAt_right z j i (by omega) l, whiskerLeft_comp]
  | j + 1, i + 1, _, [] => by simp [adjacentProj, crossAt, swapAt]

/-- The measurement of a pair commutes with exchanges to the left of it. -/
theorem adjacentProj_crossAt_left (z : SimpleClass C) : ∀ (i j : ℕ) (_ : i + 2 ≤ j) (l : List C),
    adjacentProj z j l ≫ (crossAt i l).hom = (crossAt i l).hom ≫ adjacentProj z j (swapAt i l)
  | 0, j + 2, _, a :: b :: l => by
    change a ◁ b ◁ adjacentProj z j l ≫
        ((α_ a b _).inv ≫ (β_ a b).hom ▷ chargeTensor l ≫ (α_ b a _).hom) =
      ((α_ a b _).inv ≫ (β_ a b).hom ▷ chargeTensor l ≫ (α_ b a _).hom) ≫
        b ◁ a ◁ adjacentProj z j l
    simp only [Category.assoc]
    rw [← associator_naturality_right, ← whisker_exchange_assoc,
      associator_inv_naturality_right_assoc]
  | 0, j + 2, _, [] => by simp [adjacentProj, crossAt, swapAt]
  | 0, j + 2, _, [_] => (Category.comp_id _).trans (Category.id_comp _).symm
  | i + 1, j + 1, h, a :: l => by
    change a ◁ adjacentProj z j l ≫ a ◁ (crossAt i l).hom =
      a ◁ (crossAt i l).hom ≫ a ◁ adjacentProj z j (swapAt i l)
    rw [← whiskerLeft_comp, adjacentProj_crossAt_left z i j (by omega) l, whiskerLeft_comp]
  | i + 1, j + 1, _, [] => by simp [adjacentProj, crossAt, swapAt]

/-- A pair that moves past its right neighbour carries its measurement along. -/
theorem adjacentProj_moveRight (z : SimpleClass C) : ∀ (i : ℕ) (l : List C), i + 2 < l.length →
    adjacentProj z i l ≫ (crossAt (i + 1) l).hom ≫ (crossAt i (swapAt (i + 1) l)).hom =
      ((crossAt (i + 1) l).hom ≫ (crossAt i (swapAt (i + 1) l)).hom) ≫
        adjacentProj z (i + 1) (swapAt i (swapAt (i + 1) l))
  | 0, a :: b :: c :: l, _ => by
    change ((α_ a b (c ⊗ chargeTensor l)).inv ≫ chargeProj z (a ⊗ b) ▷ (c ⊗ chargeTensor l) ≫
          (α_ a b _).hom) ≫
        a ◁ ((α_ b c _).inv ≫ (β_ b c).hom ▷ chargeTensor l ≫ (α_ c b _).hom) ≫
        ((α_ a c (b ⊗ chargeTensor l)).inv ≫ (β_ a c).hom ▷ (b ⊗ chargeTensor l) ≫
          (α_ c a _).hom) =
      (a ◁ ((α_ b c _).inv ≫ (β_ b c).hom ▷ chargeTensor l ≫ (α_ c b _).hom) ≫
        ((α_ a c (b ⊗ chargeTensor l)).inv ≫ (β_ a c).hom ▷ (b ⊗ chargeTensor l) ≫
          (α_ c a _).hom)) ≫
        c ◁ ((α_ a b _).inv ≫ chargeProj z (a ⊗ b) ▷ chargeTensor l ≫ (α_ a b _).hom)
    calc _ = 𝟙 _ ⊗≫ (chargeProj z (a ⊗ b) ▷ c ≫ (β_ (a ⊗ b) c).hom) ▷ chargeTensor l ⊗≫
          𝟙 _ := by rw [BraidedCategory.braiding_tensor_left_hom]; monoidal
      _ = 𝟙 _ ⊗≫ ((β_ (a ⊗ b) c).hom ≫ c ◁ chargeProj z (a ⊗ b)) ▷ chargeTensor l ⊗≫
          𝟙 _ := by rw [BraidedCategory.braiding_naturality_left]
      _ = _ := by rw [BraidedCategory.braiding_tensor_left_hom]; monoidal
  | 0, [_, _], h => absurd h (by simp)
  | 0, [_], h => absurd h (by simp)
  | 0, [], h => absurd h (by simp)
  | _ + 1, [], h => absurd h (by simp)
  | i + 1, a :: l, h => by
    have ih := congrArg (fun f => a ◁ f) (adjacentProj_moveRight z i l (by simp at h; omega))
    simp only [whiskerLeft_comp] at ih
    exact ih

/-- A pair that moves past its left neighbour carries its measurement along. -/
theorem adjacentProj_moveLeft (z : SimpleClass C) : ∀ (i : ℕ) (l : List C), i + 2 < l.length →
    adjacentProj z (i + 1) l ≫ (crossAt i l).hom ≫ (crossAt (i + 1) (swapAt i l)).hom =
      ((crossAt i l).hom ≫ (crossAt (i + 1) (swapAt i l)).hom) ≫
        adjacentProj z i (swapAt (i + 1) (swapAt i l))
  | 0, a :: b :: c :: l, _ => by
    change a ◁ ((α_ b c _).inv ≫ chargeProj z (b ⊗ c) ▷ chargeTensor l ≫ (α_ b c _).hom) ≫
        ((α_ a b (c ⊗ chargeTensor l)).inv ≫ (β_ a b).hom ▷ (c ⊗ chargeTensor l) ≫
          (α_ b a _).hom) ≫
        b ◁ ((α_ a c _).inv ≫ (β_ a c).hom ▷ chargeTensor l ≫ (α_ c a _).hom) =
      (((α_ a b (c ⊗ chargeTensor l)).inv ≫ (β_ a b).hom ▷ (c ⊗ chargeTensor l) ≫
          (α_ b a _).hom) ≫
        b ◁ ((α_ a c _).inv ≫ (β_ a c).hom ▷ chargeTensor l ≫ (α_ c a _).hom)) ≫
        ((α_ b c (a ⊗ chargeTensor l)).inv ≫ chargeProj z (b ⊗ c) ▷ (a ⊗ chargeTensor l) ≫
          (α_ b c _).hom)
    calc _ = 𝟙 _ ⊗≫ (a ◁ chargeProj z (b ⊗ c) ≫ (β_ a (b ⊗ c)).hom) ▷ chargeTensor l ⊗≫
          𝟙 _ := by rw [BraidedCategory.braiding_tensor_right_hom]; monoidal
      _ = 𝟙 _ ⊗≫ ((β_ a (b ⊗ c)).hom ≫ chargeProj z (b ⊗ c) ▷ a) ▷ chargeTensor l ⊗≫
          𝟙 _ := by rw [BraidedCategory.braiding_naturality_right]
      _ = _ := by rw [BraidedCategory.braiding_tensor_right_hom]; monoidal
  | 0, [_, _], h => absurd h (by simp)
  | 0, [_], h => absurd h (by simp)
  | 0, [], h => absurd h (by simp)
  | _ + 1, [], h => absurd h (by simp)
  | i + 1, a :: l, h => by
    have ih := congrArg (fun f => a ◁ f) (adjacentProj_moveLeft z i l (by simp at h; omega))
    simp only [whiskerLeft_comp] at ih
    exact ih

/-- A braid which carries the measurement at `j` to that at `j'` on every list changes the index
of a curve from `j` to `j'`. -/
theorem curveProj_mul {N : ℕ} (z : SimpleClass C) {h : BraidGroup N} {j j' : Fin (N - 1)}
    (hh : ∀ l : {l : List C // l.length = N}, ∃ (m : {l : List C // l.length = N})
      (f : chargeTensor l.1 ⟶ chargeTensor m.1), Acts h l m f ∧
        adjacentProj z j.val l.1 ≫ f = f ≫ adjacentProj z j'.val m.1)
    (g : BraidGroup N) (x : Fin N → C) :
    curveProj z (g * h, j) x = curveProj z (g, j') x := by
  have hb : ∀ (a b : Fin N → C) (hp : ∀ i, b (Braid.BraidGroup.toPerm N h i) = a i),
      adjacentProj z j.val (List.ofFn a) ≫ braidMor h a b hp =
        braidMor h a b hp ≫ adjacentProj z j'.val (List.ofFn b) := by
    intro a b hp
    obtain ⟨m, f, hA, hf⟩ := hh ⟨List.ofFn a, List.length_ofFn⟩
    have h1 := (hA _ (𝟙 _)).symm.trans (lineAction_mk h a b hp (𝟙 _))
    obtain rfl : m = ⟨List.ofFn b, List.length_ofFn⟩ := congrArg Sigma.fst h1
    obtain rfl : f = braidMor h a b hp := by simpa using LineHom.hom_eq h1
    exact hf
  have hy : ∀ i, x (Braid.BraidGroup.toPerm N g (Braid.BraidGroup.toPerm N h i)) =
      x (Braid.BraidGroup.toPerm N (g * h) i) := fun i => by rw [map_mul]; rfl
  simp only [curveProj]
  rw [braidMor_mul g h (fun i => x (Braid.BraidGroup.toPerm N (g * h) i))
      (fun i => x (Braid.BraidGroup.toPerm N g i)) x hy (fun _ => rfl),
    ← Category.assoc (adjacentProj z j.val _), hb, Category.assoc, ← Category.assoc,
    ← braidMor_mul h (g * h)⁻¹ x _ _ (fun i => by simp [map_inv]) hy
      (fun i => by simp [map_inv]),
    braidMor_congr (show h * (g * h)⁻¹ = g⁻¹ by group)]

variable {N : ℕ} (z : SimpleClass C) (g : BraidGroup N) (x : Fin N → C)

/-- The exchange of the two points does not change their curve. -/
theorem curveProj_mul_σ_self (j : Fin (N - 1)) :
    curveProj z (g * Braid.BraidGroup.σ j, j) x = curveProj z (g, j) x :=
  curveProj_mul z (fun l => ⟨_, _, acts_σ j l, adjacentProj_crossAt_self z j.val l.1⟩) g x

/-- An exchange of points away from the two does not change their curve. -/
theorem curveProj_mul_σ_far (i j : Fin (N - 1)) (h : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    curveProj z (g * Braid.BraidGroup.σ i, j) x = curveProj z (g, j) x :=
  curveProj_mul z (fun l => ⟨_, _, acts_σ i l, h.elim
    (fun h => adjacentProj_crossAt_left z i.val j.val h l.1)
    (fun h => adjacentProj_crossAt_right z j.val i.val h l.1)⟩) g x

/-- The braid that moves the curve around the places `j`, `j + 1` one place to the right. -/
theorem curveProj_mul_moveRight (j j' : Fin (N - 1)) (h : j'.val = j.val + 1) :
    curveProj z (g * (Braid.BraidGroup.σ j * Braid.BraidGroup.σ j'), j) x =
      curveProj z (g, j') x :=
  curveProj_mul z (fun l => ⟨_, _, (acts_σ j' l).mul (acts_σ j _), by
    have hl : j.val + 2 < l.1.length := by have := j'.isLt; have := l.2; omega
    rw [h]
    exact adjacentProj_moveRight z j.val l.1 hl⟩) g x

/-- The braid that moves the curve around the places `j + 1`, `j + 2` one place to the left. -/
theorem curveProj_mul_moveLeft (j j' : Fin (N - 1)) (h : j'.val = j.val + 1) :
    curveProj z (g * (Braid.BraidGroup.σ j' * Braid.BraidGroup.σ j), j') x =
      curveProj z (g, j) x :=
  curveProj_mul z (fun l => ⟨_, _, (acts_σ j l).mul (acts_σ j' _), by
    have hl : j.val + 2 < l.1.length := by have := j'.isLt; have := l.2; omega
    rw [h]
    exact adjacentProj_moveLeft z j.val l.1 hl⟩) g x

/-- The right neighbour going round the two points does not change their curve. -/
theorem curveProj_mul_doubleCrossRight (j j' : Fin (N - 1)) (h : j'.val = j.val + 1) :
    curveProj z (g * (Braid.BraidGroup.σ j' * Braid.BraidGroup.σ j *
        (Braid.BraidGroup.σ j * Braid.BraidGroup.σ j')), j) x = curveProj z (g, j) x := by
  rw [← mul_assoc g, curveProj_mul_moveRight z _ x j j' h, curveProj_mul_moveLeft z g x j j' h]

/-- The left neighbour going round the two points does not change their curve. -/
theorem curveProj_mul_doubleCrossLeft (j j' : Fin (N - 1)) (h : j'.val = j.val + 1) :
    curveProj z (g * (Braid.BraidGroup.σ j * Braid.BraidGroup.σ j' *
        (Braid.BraidGroup.σ j' * Braid.BraidGroup.σ j)), j') x = curveProj z (g, j') x := by
  rw [← mul_assoc g, curveProj_mul_moveLeft z _ x j j' h, curveProj_mul_moveRight z g x j j' h]

end Anyon
