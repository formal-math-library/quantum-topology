import Canon.Lemmas.AdditionalLemmas.AdjunctionSimplices
import Canon.Lemmas.AdditionalLemmas.Planar.Hills
import Mathlib.Data.Fin.Tuple.Reflection

/-!
# The adjunction of planar functions

The hills, cut around the two tops, the valley and the two sides, present an adjunction between a
falling and a rising planar function, in every pinned space to which planar functions are mapped.

## Main results

* `AdditionalLemmas.exists_planar_adjunction`: the adjunction.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat
open FurtherTheory.FusionLoops FurtherTheory.FusionLoops.HigherCat
  FurtherTheory.FusionLoops.HigherCat.Bridge
open scoped ContDiff

namespace AdditionalLemmas

namespace PlanarSimplex

variable {a b : ℕ}

/-- The hills with the higher one on the left. -/
noncomputable def leftHills (f : Fin (a + 1) →o Fin 5) (g : Fin (b + 1) →o Fin 3)
    (h : ∀ i, (g (Fin.last b) : ℕ) < (![0, 3, 1, 2, 0] : Fin 5 → ℕ) (f i) ∨
      (![0, 3, 1, 3, 0] : Fin 5 → ℕ) (f i) ≤ g 0) : PlanarSimplex a b 0 :=
  point (hillsCut ∘ f) (hillsRow ∘ g) (hills 1) (contDiff_hills 1) (isPlanar_hills_one h)

/-- The hills with the higher one on the right. -/
noncomputable def rightHills (f : Fin (a + 1) →o Fin 5) (g : Fin (b + 1) →o Fin 3)
    (h : ∀ i, (g (Fin.last b) : ℕ) < (![0, 0, 1, 3, 0] : Fin 5 → ℕ) (f i) ∨
      (![0, 3, 1, 3, 0] : Fin 5 → ℕ) (f i) ≤ g 0) : PlanarSimplex a b 0 :=
  point (hillsCut ∘ f) (hillsRow ∘ g) (hills (-1)) (contDiff_hills (-1)) (isPlanar_hills_neg_one h)

/-- The straight path from the hills with the higher one on the right to those with the higher one
on the left. -/
noncomputable def hillsPath (f : Fin (a + 1) →o Fin 5) (g : Fin (b + 1) →o Fin 3)
    (h : ∀ i, (g (Fin.last b) : ℕ) < 2 ∧
      ((g (Fin.last b) : ℕ) < (![0, 0, 1, 2, 0] : Fin 5 → ℕ) (f i) ∨
        (![0, 3, 1, 3, 0] : Fin 5 → ℕ) (f i) ≤ g 0)) : PlanarSimplex a b 1 :=
  line (hillsCut ∘ f) (hillsCut ∘ f) (hillsRow ∘ g) (hillsRow ∘ g) (hills (-1)) (hills 1)
    (contDiff_hills (-1)) (contDiff_hills 1) fun t h₀ h₁ => by
      have hc : |2 * t - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      convert isPlanar_hills_of_abs_le hc h using 1
      · funext i
        ring
      · funext i
        ring
      · funext z
        simp only [hills]
        ring

/-- Planar functions with the same intervals, listed one by one, are equal. -/
theorem ext_of_values {l : ℕ} {p q : PlanarSimplex a b l} (h : p.φ = q.φ)
    (h₁ : FinVec.etaExpand p.I.a = FinVec.etaExpand q.I.a)
    (h₂ : FinVec.etaExpand p.I.b = FinVec.etaExpand q.I.b)
    (h₃ : FinVec.etaExpand p.J.a = FinVec.etaExpand q.J.a)
    (h₄ : FinVec.etaExpand p.J.b = FinVec.etaExpand q.J.b) : p = q := by
  simp only [FinVec.etaExpand_eq] at h₁ h₂ h₃ h₄
  exact PlanarSimplex.ext (IntSimplex.ext h₁ h₂) (IntSimplex.ext h₃ h₄) h

/-- A cell of planar functions without a critical value between its rows is idle. -/
theorem isIdleCell_point {x y : Fin 2 → ℝ} {φ : ℝ → ℝ} {hφ : ContDiff ℝ ∞ φ} (h : IsPlanar x y φ)
    (hd : ∀ z, x 0 - 1 / 10 < z → z < x 1 + 1 / 10 → deriv φ z = 0 →
      y 1 + 1 / 10 ≤ φ z ∨ φ z + 1 ≤ y 0 - 1 / 10) :
    IsIdleCell planarCells (point x y φ hφ h) := by
  have hy : y 0 ≤ y 1 := h.monotone_right (Fin.zero_le 1)
  have key : ∀ {b' : ℕ} {y' : Fin (b' + 1) → ℝ}, Monotone y' → y 0 ≤ y' 0 →
      y' (Fin.last b') ≤ y 1 → IsPlanar x y' φ := fun hy h₀ h₁ => h.of_between hd hy h₀ h₁
  refine ⟨point x (fun _ => y 0) φ hφ (key monotone_const le_rfl hy),
    mk_eq_of_move (fun t h₀ h₁ => ?_) h (key monotone_const le_rfl hy)⟩
  convert key (y' := fun j => (1 - t) * y j + t * y 0) (fun i j hij => ?_) ?_ ?_ using 1
  · funext i
    ring
  · linarith [mul_le_mul_of_nonneg_left (h.monotone_right hij) (sub_nonneg.2 h₁)]
  · linarith
  · change (1 - t) * y 1 + t * y 0 ≤ y 1
    linarith [mul_le_mul_of_nonneg_left hy h₀]

theorem isIdleCell_leftHills (f : Fin 2 →o Fin 5) (g : Fin 2 →o Fin 3) (h)
    (hd : ∀ z v : ℝ, hillsCut (f 0) - 1 / 10 < z → z < hillsCut (f 1) + 1 / 10 →
      (z = 0 ∧ v = -2) ∨ (z = 1 ∧ v = 3) ∨ (z = -2 ∧ v = 30) →
      hillsRow (g 1) + 1 / 10 ≤ v ∨ v + 1 ≤ hillsRow (g 0) - 1 / 10) :
    IsIdleCell planarCells (leftHills f g h) :=
  isIdleCell_point (isPlanar_hills_one h) fun z h₁ h₂ hz =>
    hd z _ h₁ h₂ (hills_one_of_deriv_eq_zero hz)

theorem isIdleCell_rightHills (f : Fin 2 →o Fin 5) (g : Fin 2 →o Fin 3) (h)
    (hd : ∀ z v : ℝ, hillsCut (f 0) - 1 / 10 < z → z < hillsCut (f 1) + 1 / 10 →
      (z = 0 ∧ v = -2) ∨ (z = -1 ∧ v = 3) ∨ (z = 2 ∧ v = 30) →
      hillsRow (g 1) + 1 / 10 ≤ v ∨ v + 1 ≤ hillsRow (g 0) - 1 / 10) :
    IsIdleCell planarCells (rightHills f g h) :=
  isIdleCell_point (isPlanar_hills_neg_one h) fun z h₁ h₂ hz =>
    hd z _ h₁ h₂ (hills_neg_one_of_deriv_eq_zero hz)

/-- A cell that can be changed to one without critical points is idle. -/
theorem isIdleCell_of_change {x y : Fin 2 → ℝ} {φ ψ : ℝ → ℝ} {hφ : ContDiff ℝ ∞ φ}
    (hψ : ContDiff ℝ ∞ ψ) (hd : ∀ z, deriv ψ z ≠ 0) (h₀ : IsPlanar x y φ)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsPlanar x y fun z => (1 - t) * φ z + t * ψ z) :
    IsIdleCell planarCells (point x y φ hφ h₀) := by
  have h₁ : IsPlanar x y ψ := by simpa using h 1 zero_le_one le_rfl
  obtain ⟨v, hv⟩ := isIdleCell_point (hφ := hψ) h₁ fun z _ _ hz => absurd hz (hd z)
  exact ⟨v, (mk_eq_of_change h h₀ h₁).trans hv⟩

end PlanarSimplex

/-- The places selected by a list of indices. -/
def pick {n k : ℕ} (v : Fin (k + 1) → Fin (n + 1)) (h : ∀ i : Fin k, v i.castSucc ≤ v i.succ) :
    Fin (k + 1) →o Fin (n + 1) :=
  ⟨v, Fin.monotone_iff_le_succ.2 h⟩

open PlanarSimplex in
theorem isAdjunctionCell_hills {W : SimplicialObject (SimplicialObject SSet.{0})} (hW : IsPinned W)
    (Ψ : planarCells ⟶ W) : AdmitsAdjoints.IsAdjunctionCell W
      (((Ψ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (leftHills OrderHom.id (pick ![1] (by decide)) (by decide))) := by
  refine isAdjunctionCell_of_simplices hW Ψ
    (α := leftHills (pick ![1, 3, 4] (by decide)) (pick ![0, 1] (by decide)) (by decide))
    (β := leftHills (pick ![1, 2, 4] (by decide)) (pick ![1, 2] (by decide)) (by decide))
    (γ := leftHills (pick ![0, 1, 3] (by decide)) (pick ![0, 1] (by decide)) (by decide))
    (δ := rightHills (pick ![0, 2, 3] (by decide)) (pick ![1, 2] (by decide)) (by decide))
    (τ := leftHills (pick ![1, 4] (by decide)) OrderHom.id (by decide))
    (τ' := rightHills (pick ![0, 3] (by decide)) OrderHom.id (by decide))
    (p := hillsPath (pick ![0, 2, 3] (by decide)) (pick ![1] (by decide)) (by decide))
    (u := hillsPath (pick ![0, 3] (by decide)) (pick ![0, 1] (by decide)) (by decide))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ext_of_values (a := 2) (b := 0) (l := 0) rfl rfl rfl rfl rfl
  · exact ext_of_values (a := 2) (b := 0) (l := 0) rfl rfl rfl rfl rfl
  · exact ext_of_values (a := 2) (b := 0) (l := 0) rfl rfl rfl rfl rfl
  · exact ext_of_values (a := 1) (b := 1) (l := 0) rfl rfl rfl rfl rfl
  · refine isIdleCell_leftHills ((pick ![1, 3, 4] (by decide)).comp
      (SimplexCategory.δ (0 : Fin 3)).toOrderHom) _ (by decide) fun z v h₁ h₂ h => ?_
    change 1 - 1 / 10 < z at h₁
    change z < 4 + 1 / 10 at h₂
    change 0 + 1 / 10 ≤ v ∨ v + 1 ≤ -4 - 1 / 10
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact Or.inl (by linarith)
  · refine isIdleCell_leftHills ((pick ![1, 2, 4] (by decide)).comp
      (SimplexCategory.δ (2 : Fin 3)).toOrderHom) _ (by decide) fun z v h₁ h₂ h => ?_
    change -2 - 1 / 10 < z at h₁
    change z < 0 + 1 / 10 at h₂
    change 5 + 1 / 10 ≤ v ∨ v + 1 ≤ 0 - 1 / 10
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | (left; linarith) | (right; linarith)
  · refine isIdleCell_leftHills ((pick ![0, 1, 3] (by decide)).comp
      (SimplexCategory.δ (2 : Fin 3)).toOrderHom) _ (by decide) fun z v h₁ h₂ h => ?_
    change -4 - 1 / 10 < z at h₁
    change z < -2 + 1 / 10 at h₂
    change 0 + 1 / 10 ≤ v ∨ v + 1 ≤ -4 - 1 / 10
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact Or.inl (by linarith)
  · refine isIdleCell_rightHills ((pick ![0, 2, 3] (by decide)).comp
      (SimplexCategory.δ (0 : Fin 3)).toOrderHom) _ (by decide) fun z v h₁ h₂ h => ?_
    change 0 - 1 / 10 < z at h₁
    change z < 1 + 1 / 10 at h₂
    change 5 + 1 / 10 ≤ v ∨ v + 1 ≤ 0 - 1 / 10
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | (left; linarith) | (right; linarith)
  · exact ext_of_values (a := 1) (b := 1) (l := 0) rfl rfl rfl rfl rfl
  · exact ext_of_values (a := 1) (b := 1) (l := 0) rfl rfl rfl rfl rfl
  · have hd : ∀ z, deriv (fun z : ℝ => 3 - 5 * z) z ≠ 0 := fun z => by
      rw [deriv_const_sub, deriv_const_mul_field, deriv_id'']
      norm_num
    refine isIdleCell_of_change (hφ := contDiff_hills 1) (by fun_prop) hd
      (x := hillsCut ∘ pick ![1, 4] (by decide))
      (y := hillsRow ∘ (SimplexCategory.δ (1 : Fin 3)).toOrderHom)
      (isPlanar_hills_one (g := (SimplexCategory.δ (1 : Fin 3)).toOrderHom) (by decide))
      fun t ht ht' => ?_
    convert isPlanar_slope (le_refl (-2)) (by norm_num) ht ht' using 1
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> rfl
  · exact ext_of_values (a := 1) (b := 1) (l := 0) rfl rfl rfl rfl rfl
  · have hd : ∀ z, deriv (fun z : ℝ => 3 - 5 * -z) z ≠ 0 := fun z => by
      rw [deriv_const_sub, deriv_const_mul_field, deriv_neg]
      norm_num
    refine isIdleCell_of_change (hφ := contDiff_hills (-1)) (by fun_prop) hd
      (x := hillsCut ∘ pick ![0, 3] (by decide))
      (y := hillsRow ∘ (SimplexCategory.δ (1 : Fin 3)).toOrderHom)
      (isPlanar_hills_neg_one (g := (SimplexCategory.δ (1 : Fin 3)).toOrderHom) (by decide))
      fun t ht ht' => ?_
    convert (isPlanar_slope (by norm_num) (le_refl (-1)) ht ht').neg using 1
    · funext i
      fin_cases i
      · rfl
      · exact (neg_neg (1 : ℝ)).symm
    · funext i
      fin_cases i <;> rfl
    · funext z
      rw [hills_neg]
  · refine (spatial_line_zero _ (isPlanar_hills_neg_one (by decide))).trans ?_
    exact ext_of_values (a := 2) (b := 0) (l := 0) rfl rfl rfl rfl rfl
  · refine (spatial_line_one _ (isPlanar_hills_one (by decide))).trans ?_
    exact ext_of_values (a := 2) (b := 0) (l := 0) rfl rfl rfl rfl rfl
  · refine (spatial_line_zero _ (isPlanar_hills_neg_one (by decide))).trans ?_
    exact ext_of_values (a := 1) (b := 1) (l := 0) rfl rfl rfl rfl rfl
  · refine (spatial_line_one _ (isPlanar_hills_one (by decide))).trans ?_
    exact ext_of_values (a := 1) (b := 1) (l := 0) rfl rfl rfl rfl rfl
  · exact ext_of_values (a := 1) (b := 0) (l := 1) rfl rfl rfl rfl rfl
  · refine mk_eq_of_above (hφ := contDiff_hills 1) (hφ' := contDiff_hills 1)
      (h₀ := isPlanar_hills_one (f := (pick ![1, 3, 4] (by decide)).comp
        (SimplexCategory.δ (2 : Fin 3)).toOrderHom) (g := (pick ![0, 1] (by decide)).comp
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom) (by decide))
      (h₁ := isPlanar_hills_one
        (f := (SimplexCategory.mkOfLe (n := 4) 1 (1 ⊔ 1) le_sup_left).toOrderHom)
        (g := pick ![1] (by decide)) (by decide)) (fun z h₁ h₂ => ?_) fun z h₁ h₂ => ?_
    · change -2 - 1 / 10 ≤ z at h₁
      change z ≤ 1 + 1 / 10 at h₂
      change -4 + 1 / 10 ≤ _
      linarith [neg_two_le_hills_one (x := z) (by linarith) (by linarith)]
    · change -2 - 1 / 10 ≤ z at h₁
      change z ≤ -2 + 1 / 10 at h₂
      change 0 + 1 / 10 ≤ _
      linarith [le_hills_one (x := z) (by linarith) (by linarith)]
  · refine mk_eq_of_below (hφ := contDiff_hills (-1)) (hφ' := contDiff_hills 1)
      (h₀ := isPlanar_hills_neg_one (f := (pick ![0, 2, 3] (by decide)).comp
        (SimplexCategory.δ (2 : Fin 3)).toOrderHom) (g := (pick ![1, 2] (by decide)).comp
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom) (by decide))
      (h₁ := isPlanar_hills_one
        (f := (SimplexCategory.mkOfLe (n := 4) 2 (2 ⊔ 2) le_sup_left).toOrderHom)
        (g := pick ![1] (by decide)) (by decide)) (fun z h₁ h₂ => ?_) fun z h₁ h₂ => ?_
    · change -4 - 1 / 10 ≤ z at h₁
      change z ≤ 0 + 1 / 10 at h₂
      change _ ≤ 5 - 1 / 10
      rw [hills_neg]
      linarith [hills_one_le (x := -z) (by linarith)]
    · change 0 - 1 / 10 ≤ z at h₁
      change z ≤ 0 + 1 / 10 at h₂
      change _ ≤ 0 - 1 / 10
      linarith [(hills_mem_of_abs_le (c := 1) (x := z) (by norm_num)
        (abs_le.2 ⟨by linarith, by linarith⟩)).2]
  · refine mk_eq_of_below (hφ := contDiff_hills 1) (hφ' := contDiff_hills 1)
      (h₀ := isPlanar_hills_one (f := (pick ![1, 2, 4] (by decide)).comp
        (SimplexCategory.δ (0 : Fin 3)).toOrderHom) (g := (pick ![1, 2] (by decide)).comp
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom) (by decide))
      (h₁ := isPlanar_hills_one
        (f := (SimplexCategory.mkOfLe (n := 4) 2 (2 ⊔ 2) le_sup_left).toOrderHom)
        (g := pick ![1] (by decide)) (by decide)) (fun z h₁ h₂ => ?_) fun z h₁ h₂ => ?_
    · change 0 - 1 / 10 ≤ z at h₁
      change z ≤ 4 + 1 / 10 at h₂
      change _ ≤ 5 - 1 / 10
      linarith [hills_one_le (x := z) (by linarith)]
    · change 0 - 1 / 10 ≤ z at h₁
      change z ≤ 0 + 1 / 10 at h₂
      change _ ≤ 0 - 1 / 10
      linarith [(hills_mem_of_abs_le (c := 1) (x := z) (by norm_num)
        (abs_le.2 ⟨by linarith, by linarith⟩)).2]

open PlanarSimplex in
/-- **The adjunction of planar functions.** Some 4-simplex of planar functions, whose second edge is
joined to a falling function and whose third edge is joined to a rising one, presents an adjunction
in every pinned space. -/
theorem exists_planar_adjunction : ∃ (v : levelPoint planarCells 4) (D A : PlanarSimplex 1 0 0),
    D.IsFall ∧ A.IsRise ∧
      SSet.π₀.mk (edgeOf planarCells v 1 2) = SSet.π₀.mk (X := (planarCells _⦋1⦌) _⦋0⦌) D ∧
      SSet.π₀.mk (edgeOf planarCells v 2 3) = SSet.π₀.mk (X := (planarCells _⦋1⦌) _⦋0⦌) A ∧
      ∀ {W : SimplicialObject (SimplicialObject SSet.{0})} (_ : IsPinned W) (Ψ : planarCells ⟶ W),
        AdmitsAdjoints.IsAdjunctionCell W (((Ψ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) v) := by
  have hD : IsPlanar ![-19 / 10, -1 / 10] ![0] (hills 1) :=
    isPlanar_fall ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ rfl
  have hA : IsPlanar ![1 / 10, 9 / 10] ![0] (hills 1) :=
    isPlanar_rise ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ rfl
  refine ⟨leftHills OrderHom.id (pick ![1] (by decide)) (by decide),
    point _ _ _ (contDiff_hills 1) hD, point _ _ _ (contDiff_hills 1) hA, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ?_, ?_, isAdjunctionCell_hills⟩
  · intro s z hz h
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hz
    change -19 / 10 - 1 / 10 < z.1 at h₁
    change z.1 ≤ -19 / 10 + 1 / 10 at h
    change z.2 < 0 + 1 / 10 at h₄
    change z.2 ≤ hills 1 z.1
    linarith [le_hills_one (x := z.1) (by linarith) (by linarith)]
  · intro s z hz h
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hz
    change z.1 < -1 / 10 + 1 / 10 at h₂
    change -1 / 10 - 1 / 10 ≤ z.1 at h
    change 0 - 1 / 10 < z.2 at h₃
    change hills 1 z.1 + 1 ≤ z.2
    linarith [(hills_mem_of_abs_le (c := 1) (x := z.1) (by norm_num)
      (abs_le.2 ⟨by linarith, by linarith⟩)).2]
  · intro s z hz
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hz
    change -19 / 10 - 1 / 10 < z.1 at h₁
    change z.1 < -1 / 10 + 1 / 10 at h₂
    change deriv (hills 1) z.1 ≤ 0
    rw [(hasDerivAt_hills 1 z.1).deriv]
    have := mul_pos_of_neg_of_neg (show z.1 < 0 by linarith) (mul_neg_of_neg_of_pos
      (show z.1 - 1 < 0 by linarith) (show 0 < z.1 + 2 by linarith))
    linarith
  · intro s z hz h
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hz
    change 1 / 10 - 1 / 10 < z.1 at h₁
    change z.1 ≤ 1 / 10 + 1 / 10 at h
    change 0 - 1 / 10 < z.2 at h₃
    change hills 1 z.1 + 1 ≤ z.2
    linarith [(hills_mem_of_abs_le (c := 1) (x := z.1) (by norm_num)
      (abs_le.2 ⟨by linarith, by linarith⟩)).2]
  · intro s z hz h
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hz
    change z.1 < 9 / 10 + 1 / 10 at h₂
    change 9 / 10 - 1 / 10 ≤ z.1 at h
    change z.2 < 0 + 1 / 10 at h₄
    change z.2 ≤ hills 1 z.1
    linarith [le_hills (c := 1) (x := z.1) (by norm_num) (by linarith) (by linarith)]
  · intro s z hz
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hz
    change 1 / 10 - 1 / 10 < z.1 at h₁
    change z.1 < 9 / 10 + 1 / 10 at h₂
    change 0 ≤ deriv (hills 1) z.1
    rw [(hasDerivAt_hills 1 z.1).deriv]
    have := mul_neg_of_pos_of_neg (show 0 < z.1 by linarith) (mul_neg_of_neg_of_pos
      (show z.1 - 1 < 0 by linarith) (show 0 < z.1 + 2 by linarith))
    linarith
  · refine mk_eq_of_move (hφ := contDiff_hills 1)
      (fun t ht ht' => isPlanar_fall ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_)
      (isPlanar_hills_one (f := (SimplexCategory.mkOfLe (n := 4) 1 (1 ⊔ 2) le_sup_left).toOrderHom)
        (g := pick ![1] (by decide)) (by decide)) hD
    · change -2 ≤ (1 - t) * -2 + t * (-19 / 10)
      linarith
    · change (1 - t) * -2 + t * (-19 / 10) ≤ -19 / 10
      linarith
    · change -1 / 10 ≤ (1 - t) * 0 + t * (-1 / 10)
      linarith
    · change (1 - t) * 0 + t * (-1 / 10) ≤ 0
      linarith
    · change (1 - t) * 0 + t * 0 = 0
      ring
  · refine mk_eq_of_move (hφ := contDiff_hills 1)
      (fun t ht ht' => isPlanar_rise ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_)
      (isPlanar_hills_one (f := (SimplexCategory.mkOfLe (n := 4) 2 (2 ⊔ 3) le_sup_left).toOrderHom)
        (g := pick ![1] (by decide)) (by decide)) hA
    · change 0 ≤ (1 - t) * 0 + t * (1 / 10)
      linarith
    · change (1 - t) * 0 + t * (1 / 10) ≤ 1 / 10
      linarith
    · change 9 / 10 ≤ (1 - t) * 1 + t * (9 / 10)
      linarith
    · change (1 - t) * 1 + t * (9 / 10) ≤ 1
      linarith
    · change (1 - t) * 0 + t * 0 = 0
      ring

end AdditionalLemmas
