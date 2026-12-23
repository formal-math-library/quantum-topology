import Canon.CobordismSingularities.Structured.Proofs.Excision.OfShape
import Canon.CobordismSingularities.Structured.Proofs.Excision.PushValue

/-!
# The walls of representatives and changes of representatives

The walls over a point are linear along the link, and everything that the products with the links
are made of commutes with the rotation of representatives: of the representative of the deeper
point, read by the link through the rotated frame, and of those of the points of the link.  So the
products and cones depend on values alone.

## Main results

* `CobordismSingularities.Structured.Excision.IsWalls.smul`: rotated walls are walls.
* `CobordismSingularities.Structured.Excision.IsOver.smul_base`, `IsOver.smul`: values over points
  of the link, for rotated representatives.
* `CobordismSingularities.Structured.Excision.productSet_subset`, `productSet_smul`: products
  depend on values alone.
-/

open Set Canon Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n c : ℕ}

/-! ### Combinations of box vectors -/

/-- Combinations in a rotated frame of rotated components are combinations. -/
theorem boxComb_padSMul_rotBox (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ)
    (v : Fin n → Ambient n) (a : Fin n → ℝ) :
    boxComb c (padSMul g v) (rotBox g a) = boxComb c v a := by
  rw [boxComb_padSMul, ← rotBox_mul, inv_mul_cancel, rotBox_one]

/-- The combination of box vectors as a linear map. -/
def boxCombₗ (c : ℕ) (v : Fin n → Ambient n) : (Fin n → ℝ) →ₗ[ℝ] Ambient n where
  toFun := boxComb c v
  map_add' a b := by simp only [boxComb, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' t a := by
    simp only [boxComb, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- The rotation of the components in a box as a linear map. -/
def rotBoxₗ (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ) : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ where
  toFun := rotBox g
  map_add' a b := by
    funext d
    simp only [Pi.add_apply, rotBox]
    split_ifs
    · simp [frameSMul, mul_add, Finset.sum_add_distrib]
    · rfl
  map_smul' t a := by
    funext d
    simp only [Pi.smul_apply, rotBox, RingHom.id_apply]
    split_ifs
    · simp [frameSMul, Finset.mul_sum, mul_left_comm]
    · rfl

/-- A vector with its components in the box rotated. -/
def rotAmbient (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ) : Ambient n →ₗ[ℝ] Ambient n :=
  LinearMap.prodMap LinearMap.id (rotBoxₗ g)

/-- Two rotations of vectors compose. -/
theorem rotAmbient_mul (g h : Matrix.orthogonalGroup (Fin (n - c)) ℝ) (U : Ambient n) :
    rotAmbient (g * h) U = rotAmbient g (rotAmbient h U) :=
  Prod.ext rfl (rotBox_mul g h U.2)

/-- The identity rotates no vector. -/
theorem rotAmbient_one (U : Ambient n) :
    rotAmbient (1 : Matrix.orthogonalGroup (Fin (n - c)) ℝ) U = U :=
  Prod.ext rfl (rotBox_one U.2)

/-! ### Rotations of representatives -/

variable {P Q : Type} {j : ℕ}

/-- A representative of a point of a link read through a frame rotated by `g`. -/
def Rep.rotDirections (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ) (r : Rep Q n j) :
    Rep Q n j :=
  ⟨r.frame, fun d ↦ ((r.vec d).1, rotBox g (r.vec d).2), r.walls⟩

/-- The radial vector is not rotated. -/
theorem withRadial_padSMul (k : ℕ) (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ)
    (v : Fin n → Ambient n) : withRadial k c (padSMul g v) = padSMul g (withRadial k c v) := by
  funext d
  unfold withRadial padSMul
  by_cases hd : (d : ℕ) < n - c
  · rw [if_neg hd.ne, dif_pos hd, dif_pos hd]
    exact congrArg (fun f ↦ frameSMul g f ⟨d, hd⟩) (funext fun q ↦
      (if_neg (show ((q.castLE (Nat.sub_le n c)) : ℕ) ≠ n - c from q.isLt.ne)).symm)
  · rw [dif_neg hd, dif_neg hd]

variable [MulAction (Matrix.orthogonalGroup (Fin (n - c)) ℝ) P]

/-- A rotated representative has rotated walls. -/
theorem Rep.mem_smul_walls (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ) (β : Rep P n c) {j' : ℕ}
    {e : ℕ → ℝ} {U : Ambient n} {o : (ℕ → ℝ) × (ℕ → ℝ)} :
    ((e, U), o) ∈ (g • β).walls j' ↔ ((e, rotAmbient g⁻¹ U), o) ∈ β.walls j' :=
  Iff.rfl

/-- Rotated vectors are on the rotated walls exactly where the vectors are on the walls. -/
theorem Rep.mem_smul_walls_rotAmbient (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ) (β : Rep P n c)
    {j' : ℕ} {e : ℕ → ℝ} {U : Ambient n} {o : (ℕ → ℝ) × (ℕ → ℝ)} :
    ((e, rotAmbient g U), o) ∈ (g • β).walls j' ↔ ((e, U), o) ∈ β.walls j' := by
  rw [Rep.mem_smul_walls, ← rotAmbient_mul, inv_mul_cancel, rotAmbient_one]

/-- The radial vector put in commutes with rotations. -/
theorem Rep.addRadial_smul (k : ℕ) (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ) (β : Rep P n c) :
    (g • β).addRadial k = g • β.addRadial k :=
  Rep.ext rfl (withRadial_padSMul k g β.vec) rfl

/-- The walls over a point of the link do not depend on the representative of the deeper point. -/
theorem compWalls_smul_base (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ) (β : Rep P n c)
    (e : ℕ → ℝ) (r : Rep Q n j) :
    compWalls (g • β).walls e (r.rotDirections g) = compWalls β.walls e r := by
  funext j'
  ext w
  have h : ∀ a, boxComb j (r.rotDirections g).vec a = rotAmbient g (boxComb j r.vec a) :=
    fun a ↦ map_boxComb (rotAmbient g) r.vec a
  have h' : ∀ u a, ((u, 0) : Ambient n) + boxComb j (r.rotDirections g).vec a =
      rotAmbient g ((u, 0) + boxComb j r.vec a) := fun u a ↦ by
    rw [h, map_add]
    exact congrArg (· + _) (Prod.ext rfl (rotBoxₗ g).map_zero.symm)
  show (∃ p u pt₀ V₀ pt₁ V₁, (w.1, (p, u)) ∈ r.walls j' ∧ _ ∧ _ ∧ _) ↔
    ∃ p u pt₀ V₀ pt₁ V₁, (w.1, (p, u)) ∈ r.walls j' ∧ _ ∧ _ ∧ _
  simp only [h']
  simp only [h, Rep.mem_smul_walls_rotAmbient]

/-- **Values over points of a link do not depend on the representative of the deeper point.** -/
theorem IsOver.smul_base {β : Rep P n c} {e pt : ℕ → ℝ} {r r' : Rep Q n j}
    (h : IsOver β e r pt r') (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ) :
    IsOver (g • β) e (r.rotDirections g) pt r' where
  offset := by
    rw [Rep.mem_smul_walls, map_zero]
    exact h.offset
  frame := h.frame
  vec d := by
    obtain ⟨V, hV, he⟩ := h.vec d
    exact ⟨V, (Rep.mem_smul_walls_rotAmbient g β).2 hV,
      he.trans (congrArg (((V, 0) : Ambient n) + ·) (boxComb_padSMul_rotBox g β.vec _).symm)⟩
  walls := h.walls.trans (compWalls_smul_base g β e r).symm

omit [MulAction (Matrix.orthogonalGroup (Fin (n - c)) ℝ) P]

/-- The walls over a point of the link for a rotated representative of that point are rotated. -/
theorem compWalls_smul [MulAction (Matrix.orthogonalGroup (Fin (n - j)) ℝ) Q] (o : Walls n)
    (g : Matrix.orthogonalGroup (Fin (n - j)) ℝ) (e : ℕ → ℝ) (r : Rep Q n j) :
    compWalls o e (g • r) = rotWalls g (compWalls o e r) := by
  funext j'
  ext w
  show (∃ p u pt₀ V₀ pt₁ V₁, (w.1, (p, u)) ∈ rotWalls g r.walls j' ∧
      ((e, boxComb j (padSMul g r.vec) w.1.2.2), (pt₀, V₀)) ∈ o j ∧
      ((e + p, (u, 0) + boxComb j (padSMul g r.vec) w.1.2.2), (pt₁, V₁)) ∈ o j' ∧
      w.2 = (pt₁ - pt₀, V₁ - V₀)) ↔ _
  simp only [boxComb_padSMul]
  rfl

/-! ### Walls are linear along the link -/

variable {k : ℕ} {X : ConfigShape n k} {i : Fin k} {β : StratumRep X i.succ}

/-- The vectors at a point of a link with their images in the combinations over the point are
closed under combinations. -/
theorem IsWalls.exists_sum (hβ : IsWalls i β) {j : ℕ} {e pt : ℕ → ℝ}
    (h0 : ((e, 0), (pt, 0)) ∈ β.walls j) {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    {U E : ι → Ambient n}
    (h : ∀ q ∈ s, ∃ V, ((e, U q), (pt, V)) ∈ β.walls j ∧
      E q = (V, 0) + boxComb i.succ β.vec (U q).2) :
    ∃ V, ((e, ∑ q ∈ s, b q • U q), (pt, V)) ∈ β.walls j ∧
      ∑ q ∈ s, b q • E q = (V, 0) + boxComb i.succ β.vec (∑ q ∈ s, b q • U q).2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, by simpa using h0, ?_⟩
    simp only [Finset.sum_empty]
    show (0 : Ambient n) = 0 + boxCombₗ i.succ β.vec 0
    rw [map_zero, add_zero]
  | insert q s hq ih =>
    obtain ⟨V, hV, hE⟩ := ih fun q' hq' ↦ h q' (Finset.mem_insert_of_mem hq')
    obtain ⟨V', hV', hE'⟩ := h q (Finset.mem_insert_self _ _)
    refine ⟨b q • V' + V, ?_, ?_⟩
    · rw [Finset.sum_insert hq]
      exact hβ.add_mem j e _ _ pt _ _ (hβ.smul_mem j e _ pt _ (b q) hV') hV
    · rw [Finset.sum_insert hq, Finset.sum_insert hq, hE, hE']
      show b q • ((V', 0) + boxCombₗ i.succ β.vec (U q).2) +
          ((V, 0) + boxCombₗ i.succ β.vec (∑ q' ∈ s, b q' • U q').2) =
        (b q • V' + V, 0) + boxCombₗ i.succ β.vec (b q • (U q).2 + (∑ q' ∈ s, b q' • U q').2)
      rw [map_add, map_smul, smul_add,
        show ((b q • V' + V, 0) : Ambient n) = b q • (V', 0) + (V, 0) from
          Prod.ext rfl (by simp)]
      abel

/-- **Rotated representatives of a point of the link give rotated values.** -/
theorem IsOver.smul (hβ : IsWalls i β) {j : ℕ}
    [MulAction (Matrix.orthogonalGroup (Fin (n - j)) ℝ) Q]
    {e pt : ℕ → ℝ} {r r' : Rep Q n j} (h : IsOver β e r pt r')
    (g : Matrix.orthogonalGroup (Fin (n - j)) ℝ) : IsOver β e (g • r) pt (g • r') where
  offset := h.offset
  frame := congrArg (g • ·) h.frame
  vec d := by
    simp only [Rep.smul_vec]
    unfold padSMul
    split_ifs with hd
    · exact hβ.exists_sum h.offset Finset.univ _ fun q _ ↦ h.vec _
    · exact h.vec d
  walls := by
    show rotWalls g r'.walls = _
    rw [h.walls, compWalls_smul]

/-- A point of a link read through a rotated frame is one of the link at the rotated frame. -/
theorem rotDirections_mem_link {f : X.Frame i.succ} {j : Fin ((i : ℕ) + 1)} {e : ℕ → ℝ}
    {r : Rep (X.Frame (j.castLE (Nat.succ_le_succ i.isLt.le))) n j} (hr : (e, r) ∈ X.link i f j)
    (g : Matrix.orthogonalGroup (Fin (n - i.succ)) ℝ) :
    (e, r.rotDirections g) ∈ X.link i (g • f) j :=
  X.mem_link_smul i f j g e r hr

/-- The vectors of the link at a rotated frame span the rotated vectors. -/
theorem mem_span_smul_iff (g : Matrix.orthogonalGroup (Fin (n - i.succ)) ℝ) (f : X.Frame i.succ)
    (j : Fin ((i : ℕ) + 1)) (e : ℕ → ℝ) (U : Ambient n) :
    (∃ r, (e, r) ∈ X.link i (g • f) j ∧ U ∈ Submodule.span ℝ (range r.vec)) ↔
      ∃ r, (e, r) ∈ X.link i f j ∧ rotAmbient g⁻¹ U ∈ Submodule.span ℝ (range r.vec) := by
  have key : ∀ (g : Matrix.orthogonalGroup (Fin (n - i.succ)) ℝ) (f : X.Frame i.succ)
      (U : Ambient n),
      (∃ r, (e, r) ∈ X.link i f j ∧ U ∈ Submodule.span ℝ (range r.vec)) →
        ∃ r, (e, r) ∈ X.link i (g • f) j ∧ rotAmbient g U ∈ Submodule.span ℝ (range r.vec) := by
    rintro g f U ⟨r, hr, hU⟩
    refine ⟨r.rotDirections g, rotDirections_mem_link hr g, ?_⟩
    have := Submodule.mem_map_of_mem (f := rotAmbient g) hU
    rwa [Submodule.map_span, ← Set.range_comp] at this
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := key g⁻¹ _ _ h
    rwa [inv_smul_smul] at this
  · have := key g _ _ h
    rwa [← rotAmbient_mul, mul_inv_cancel, rotAmbient_one] at this

/-- **Rotated walls are walls.** -/
theorem IsWalls.smul (hβ : IsWalls i β) (g : Matrix.orthogonalGroup (Fin (n - i.succ)) ℝ) :
    IsWalls i (g • β) where
  unique j w hw w' hw' h := hβ.unique j ((w.1.1, rotAmbient g⁻¹ w.1.2), w.2) hw
    ((w'.1.1, rotAmbient g⁻¹ w'.1.2), w'.2) hw' (by rw [h])
  injective j w hw w' hw' h h' := by
    have he := hβ.injective j ((w.1.1, rotAmbient g⁻¹ w.1.2), w.2) hw
      ((w'.1.1, rotAmbient g⁻¹ w'.1.2), w'.2) hw' h (congrArg (rotBox g⁻¹) h')
    exact Prod.ext (congrArg Prod.fst he :)
      (Prod.ext (congrArg (fun x ↦ x.2.1) he :) h')
  domain j e U := by
    rw [Rep.smul_frame, mem_span_smul_iff, ← hβ.domain j e (rotAmbient g⁻¹ U)]
    rfl
  empty j hj := by
    ext w
    show ((w.1.1, rotAmbient g⁻¹ w.1.2), w.2) ∈ β.walls j ↔ _
    rw [hβ.empty j hj]
    rfl
  add_mem j e U U' pt V V' h h' := by
    rw [Rep.mem_smul_walls] at h h' ⊢
    rw [map_add]
    exact hβ.add_mem j e _ _ pt V V' h h'
  smul_mem j e U pt V b h := by
    rw [Rep.mem_smul_walls] at h ⊢
    rw [map_smul]
    exact hβ.smul_mem j e _ pt V b h
  point_eq j e U U' pt pt' V V' h h' := hβ.point_eq j e _ _ pt pt' V V' h h'
  support j w hw := hβ.support j ((w.1.1, rotAmbient g⁻¹ w.1.2), w.2) hw

/-! ### Products depend on values alone -/

variable {l : ℕ}

/-- **A product depends only on the values of the deeper points.** -/
theorem productSet_subset {W W' : Set (Point n l × StratumRep X i.succ)}
    (h : ∀ w ∈ W, ∃ w' ∈ W', w'.1 = w.1 ∧
      ∃ g : Matrix.orthogonalGroup (Fin (n - i.succ)) ℝ, w'.2 = g • w.2) :
    productSet i W ⊆ productSet i W' := by
  rintro z ⟨w, hw, j, e, r, hr, pt, r', hover, h₁, h₂⟩
  obtain ⟨w', hw', hp, g, hg⟩ := h w hw
  refine ⟨w', hw', j, e, r.rotDirections g, ?_, pt, r', ?_, ?_, h₂⟩
  · rw [hg]
    exact rotDirections_mem_link hr g
  · rw [hg]
    exact hover.smul_base g
  · rw [hp]
    exact h₁

/-- The product over a point with a rotated representative is the product. -/
@[simp]
theorem productSet_smul (w : Point n l) (g : Matrix.orthogonalGroup (Fin (n - i.succ)) ℝ)
    (β : StratumRep X i.succ) : productSet i {(w, g • β)} = productSet i {(w, β)} := by
  refine subset_antisymm (productSet_subset ?_) (productSet_subset ?_)
  · rintro _ rfl
    exact ⟨_, rfl, rfl, g⁻¹, (inv_smul_smul g β).symm⟩
  · rintro _ rfl
    exact ⟨_, rfl, rfl, g, rfl⟩

/-- The products at representatives of one value are equal. -/
theorem productSet_eq_of_mkValue_eq (w : Point n l) {β β' : StratumRep X i.succ}
    (h : mkValue i.succ β = mkValue i.succ β') :
    productSet i {(w, β)} = productSet i {(w, β')} := by
  obtain ⟨g, rfl⟩ := mkValue_eq_iff.1 h
  exact productSet_smul w g β'

end CobordismSingularities.Structured.Excision
