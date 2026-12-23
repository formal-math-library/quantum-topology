/-
The half-turn of two half-planes through open boxes.
-/
import Canon.FactorizationHomology.Coefficient
import Canon.Lemmas.FactorizationHomology.DiskRecognition.SquarePaths
import Canon.Lemmas.FactorizationHomology.PlaneIncreasing
import Canon.Published2.DiscEmbeddings.Rotation

/-!
# The half-turn through boxes

The half-turn exchanges two half-planes by rotations.  It is homotopic to a path on which the two
planes are open boxes with sides parallel to the axes all the time: the first one starts on the
left, passes below the second one and ends on the right.

* `Disk2Op.exists_boxes_braid`: this path.
-/

universe u

open scoped ContDiff
open CategoryTheory unitInterval
open Published2.DiscEmbeddings (rotate)

noncomputable section

namespace FactorizationHomology.Disk2Op

open IncreasingMap

/-- An embedding of planes by products of increasing maps, as a morphism. -/
theorem toHom_eq_prodHom {m n : ℕ} (f : PlanesEmbedding m n) {α : Fin m → Fin n}
    {a b : Fin m → IncreasingMap} (h) (hα : f.index = α)
    (hf : ∀ i p, f.map i p = PlaneMap.prod (a i) (b i) p) : f.toHom.{u} = prodHom α a b h :=
  InfinityCat.OperadicNerve.Fam.Hom.ofCopies_congr hα
    (funext fun i => Surface.planeHom_congr (funext (hf i)) _ _ _ _ _ _) _ _ _ _

private theorem isIncreasing_rotate_mulMap (θ : ℝ) (i : Fin 2) :
    PlaneMap.IsIncreasing ((rotate θ mulMap).map i) :=
  (PlaneMap.isIncreasing_prod (![negExp, exp] i) .id).conj θ

/-- The half-planes turned by `θ` are kept apart from two products of increasing maps by the
direction of the angle `θ`. -/
private def Separates (θ : ℝ) (a b : Fin 2 → IncreasingMap) : Prop :=
  (∀ x y, Real.cos θ * a 0 x + Real.sin θ * b 0 y < 0) ∧
    ∀ x y, 0 < Real.cos θ * a 1 x + Real.sin θ * b 1 y

/-- The coordinate of a vector in the direction of the angle `θ`. -/
private def along (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.cos θ * v 0 + Real.sin θ * v 1

private theorem along_cone (θ : ℝ) (a b : IncreasingMap) (i : Fin 2) (s : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    along θ ((1 - s) • (rotate θ mulMap).map i p + s • PlaneMap.prod a b p) =
      (1 - s) * ![negExp, exp] i (PlaneMap.rot (-θ) p 0) +
        s * (Real.cos θ * a (p 0) + Real.sin θ * b (p 1)) := by
  change along θ ((1 - s) • PlaneMap.rot θ (PlaneMap.prod (![negExp, exp] i) IncreasingMap.id
    (PlaneMap.rot (-θ) p)) + s • PlaneMap.prod a b p) = _
  generalize PlaneMap.rot (-θ) p = q
  simp only [along, PlaneMap.rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PlaneMap.prod_apply_zero, PlaneMap.prod_apply_one]
  simp
  linear_combination (1 - s) * ![negExp, exp] i (q 0) * Real.cos_sq_add_sin_sq θ

private theorem combination_pos {s x y : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    0 < (1 - s) * x + s * y := by
  rcases h₀.eq_or_lt with rfl | h
  · simpa using hx
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h₁) hx.le) (mul_pos h hy)

/-- The straight path from the half-planes turned by `θ` to two boxes. -/
private def cone (θ : ℝ) (a b : Fin 2 → IncreasingMap) (h : Separates θ a b) (s : I) :
    PlanesEmbedding 2 1 where
  index _ := 0
  map i p := (1 - (s : ℝ)) • (rotate θ mulMap).map i p + (s : ℝ) • PlaneMap.prod (a i) (b i) p
  smooth i := ((isIncreasing_rotate_mulMap θ i).mix (PlaneMap.isIncreasing_prod (a i) (b i))
    s.2.1 s.2.2).contDiff
  injective i := ((isIncreasing_rotate_mulMap θ i).mix (PlaneMap.isIncreasing_prod (a i) (b i))
    s.2.1 s.2.2).injective
  positive i := ((isIncreasing_rotate_mulMap θ i).mix (PlaneMap.isIncreasing_prod (a i) (b i))
    s.2.1 s.2.2).det_pos
  apart i i' hii' _ p q e := by
    obtain ⟨rfl, rfl⟩ := fin_two_lt hii'
    have e' := congrArg (along θ) e
    rw [along_cone, along_cone] at e'
    have h₀ := combination_pos s.2.1 s.2.2 (neg_pos.2 (negExp_neg (PlaneMap.rot (-θ) p 0)))
      (neg_pos.2 (h.1 (p 0) (p 1)))
    have h₁ := combination_pos s.2.1 s.2.2 (exp_pos (PlaneMap.rot (-θ) q 0)) (h.2 (q 0) (q 1))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e'
    linarith

private theorem continuous_cone {θ : I → ℝ} (hθ : Continuous θ) (a b : Fin 2 → IncreasingMap)
    (h : ∀ t, Separates (θ t) a b) :
    Continuous fun q : I × I => (cone (θ q.1) a b (h q.1) q.2).toHom.{u} := by
  refine PlanesEmbedding.continuous_toHom (fun q : I × I => cone (θ q.1) a b (h q.1) q.2)
    (fun _ => 0) (fun _ => rfl) fun i => ?_
  have h₁ : Continuous fun q : (I × I) × EuclideanSpace ℝ (Fin 2) =>
      (rotate (θ q.1.1) mulMap).map i q.2 :=
    continuous_rot_comp (by fun_prop) ((mulMap.smooth i).continuous.comp
      (continuous_rot_comp (by fun_prop) continuous_snd))
  have h₂ : Continuous fun q : (I × I) × EuclideanSpace ℝ (Fin 2) =>
      PlaneMap.prod (a i) (b i) q.2 :=
    (PlaneMap.contDiff_prod (n := ∞) (a i).contDiff (b i).contDiff).continuous.comp continuous_snd
  have h₃ : Continuous fun q : (I × I) × EuclideanSpace ℝ (Fin 2) => (q.1.2 : ℝ) := by fun_prop
  exact ((continuous_const.sub h₃).smul h₁).add (h₃.smul h₂)

/-- Two planes embedded as boxes that lie side by side, or the first one below the second. -/
private def IsApartBoxes (f : planes.{u} 2 ⟶ planes 1) : Prop :=
  ∃ (a b : Fin 2 → IncreasingMap) (h : _), f = prodHom (fun _ => 0) a b h ∧
    ((∀ x y, a 0 x < a 1 y) ∨ (∀ x y, a 1 x < a 0 y) ∨ ∀ x y, b 0 x < b 1 y)

private theorem isApartBoxes_toHom (f : PlanesEmbedding 2 1) (a b : Fin 2 → IncreasingMap)
    (hf : ∀ i p, f.map i p = PlaneMap.prod (a i) (b i) p)
    (h : (∀ x y, a 0 x < a 1 y) ∨ (∀ x y, a 1 x < a 0 y) ∨ ∀ x y, b 0 x < b 1 y) :
    IsApartBoxes f.toHom.{u} := by
  refine ⟨a, b, fun i i' hii' _ => ?_,
    toHom_eq_prodHom f _ (funext fun _ => Subsingleton.elim _ _) hf, h⟩
  obtain ⟨rfl, rfl⟩ := fin_two_lt hii'
  rcases h with h | h | h
  exacts [Or.inl fun x y => (h x y).ne, Or.inl fun x y => (h y x).ne', Or.inr fun x y => (h x y).ne]

/-- The path from the half-planes turned by an angle to two boxes consists of boxes when the turned
half-planes are boxes. -/
private theorem isApartBoxes_cone {θ : ℝ} {a b : Fin 2 → IncreasingMap} (h : Separates θ a b)
    (c d : Fin 2 → IncreasingMap)
    (hcd : ∀ i p, (rotate θ mulMap).map i p = PlaneMap.prod (c i) (d i) p)
    (h' : ((∀ x, a 0 x < 0 ∧ c 0 x < 0) ∧ ∀ x, 0 < a 1 x ∧ 0 < c 1 x) ∨
      ((∀ x, a 1 x < 0 ∧ c 1 x < 0) ∧ ∀ x, 0 < a 0 x ∧ 0 < c 0 x) ∨
      ((∀ x, b 0 x < 0 ∧ d 0 x < 0) ∧ ∀ x, 0 < b 1 x ∧ 0 < d 1 x)) (s : I) :
    IsApartBoxes (cone θ a b h s).toHom.{u} := by
  have key : ∀ a b c d : IncreasingMap, (∀ x, a x < 0 ∧ c x < 0) → (∀ x, 0 < b x ∧ 0 < d x) →
      ∀ x y, mix s c a x < mix s d b y := fun a b c d h₀ h₁ x y =>
    (mix_lt (h₀ x).2 (h₀ x).1).trans (lt_mix (h₁ y).2 (h₁ y).1)
  refine isApartBoxes_toHom _ (fun i => mix s (c i) (a i)) (fun i => mix s (d i) (b i))
    (fun i p => ?_) ?_
  · change (1 - (s : ℝ)) • (rotate θ mulMap).map i p + (s : ℝ) • PlaneMap.prod (a i) (b i) p = _
    rw [hcd]
    refine PiLp.ext fun j => ?_
    fin_cases j <;> simp
  · rcases h' with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    exacts [Or.inl (key _ _ _ _ h₀ h₁), Or.inr (Or.inl (key _ _ _ _ h₀ h₁)),
      Or.inr (Or.inr (key _ _ _ _ h₀ h₁))]

private theorem exists_quarter {f g : planes.{u} 2 ⟶ planes 1} (γ : Path f g) {θ : I → ℝ}
    (hθ : Continuous θ) (hγ : ∀ t, γ t = (rotate (θ t) mulMap).toHom) (a b : Fin 2 → IncreasingMap)
    (h : ∀ t, Separates (θ t) a b) (h₀ : ∀ s, IsApartBoxes (cone (θ 0) a b (h 0) s).toHom.{u})
    (h₁ : ∀ s, IsApartBoxes (cone (θ 1) a b (h 1) s).toHom.{u})
    (hb : ∀ x y, b 0 x < b 1 y) :
    ∃ δ : Path f g, γ.Homotopic δ ∧ ∀ t, IsApartBoxes (δ t) := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_sides γ (continuous_cone hθ a b h) fun t => (hγ t).trans
    (congrArg PlanesEmbedding.toHom (PlanesEmbedding.ext' (funext fun _ => Subsingleton.elim _ _)
      (funext fun i => funext fun p => by simp [cone])))
  refine ⟨δ, hδ, fun t => ?_⟩
  obtain ⟨⟨t', s⟩, hq, e⟩ := hδ' t
  rw [e]
  rcases hq with hq | hq | hq
  · obtain rfl : t' = 0 := hq
    exact h₀ s
  · obtain rfl : t' = 1 := hq
    exact h₁ s
  · obtain rfl : s = 1 := hq
    exact isApartBoxes_toHom _ a b (fun i p => by simp [cone]) (Or.inr (Or.inr hb))

private theorem combination_trig_pos {θ x y : ℝ} (hc : 0 ≤ Real.cos θ) (hs : 0 ≤ Real.sin θ)
    (hx : 0 < x) (hy : 0 < y) : 0 < Real.cos θ * x + Real.sin θ * y := by
  rcases hc.eq_or_lt with h | h
  · have h' := Real.cos_sq_add_sin_sq θ
    rw [← h] at h' ⊢
    have : 0 < Real.sin θ := lt_of_le_of_ne hs fun h'' => by simp [← h''] at h'
    simpa using mul_pos this hy
  · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hs hy.le)

private theorem separates_first {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ Real.pi / 2) :
    Separates θ ![negExp, exp] ![negExp, exp] := by
  have hπ := Real.pi_pos
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h₁
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h₀ (by linarith)
  refine ⟨fun x y => ?_, fun x y => combination_trig_pos hc hs (exp_pos x) (exp_pos y)⟩
  have h := combination_trig_pos hc hs (neg_pos.2 (negExp_neg x)) (neg_pos.2 (negExp_neg y))
  change Real.cos θ * negExp x + Real.sin θ * negExp y < 0
  linarith

private theorem separates_second {θ : ℝ} (h₀ : Real.pi / 2 ≤ θ) (h₁ : θ ≤ Real.pi) :
    Separates θ ![exp, negExp] ![negExp, exp] := by
  have hπ := Real.pi_pos
  have hc : 0 ≤ Real.cos (Real.pi - θ) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have hs : 0 ≤ Real.sin (Real.pi - θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · have h := combination_trig_pos hc hs (exp_pos x) (neg_pos.2 (negExp_neg y))
    rw [Real.cos_pi_sub, Real.sin_pi_sub] at h
    change Real.cos θ * exp x + Real.sin θ * negExp y < 0
    linarith
  · have h := combination_trig_pos hc hs (neg_pos.2 (negExp_neg x)) (exp_pos y)
    rw [Real.cos_pi_sub, Real.sin_pi_sub] at h
    change 0 < Real.cos θ * negExp x + Real.sin θ * exp y
    linarith

private theorem rotate_mulMap_map (θ : ℝ) (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    (rotate θ mulMap).map i p = PlaneMap.rot θ
      (PlaneMap.prod (![negExp, exp] i) IncreasingMap.id (PlaneMap.rot (-θ) p)) :=
  rfl

private theorem rotate_mulMap_zero (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    (rotate 0 mulMap).map i p = PlaneMap.prod (![negExp, exp] i) IncreasingMap.id p := by
  rw [rotate_mulMap_map, neg_zero, PlaneMap.rot_zero, id, id]

private theorem rotate_mulMap_pi_div_two (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    (rotate (Real.pi / 2) mulMap).map i p =
      PlaneMap.prod IncreasingMap.id (![negExp, exp] i) p := by
  rw [rotate_mulMap_map]
  refine PiLp.ext fun j => ?_
  fin_cases j <;> simp [PlaneMap.rot]

private theorem rotate_mulMap_pi (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    (rotate Real.pi mulMap).map i p = PlaneMap.prod (![exp, negExp] i) IncreasingMap.id p := by
  rw [rotate_mulMap_map]
  refine PiLp.ext fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [PlaneMap.rot]

private theorem continuous_rotate_mulMap {θ : I → ℝ} (hθ : Continuous θ) :
    Continuous fun t => (rotate (θ t) mulMap).toHom.{u} :=
  PlanesEmbedding.continuous_toHom (fun t => rotate (θ t) mulMap) (fun _ => 0)
    (fun _ => funext fun _ => Subsingleton.elim _ _) fun i =>
      continuous_rot_comp (by fun_prop) ((mulMap.smooth i).continuous.comp
        (continuous_rot_comp (by fun_prop) continuous_snd))

/-- **The half-turn through boxes**: the half-turn of two half-planes is homotopic to a path on
which both are open boxes, side by side or the first one below the second. -/
theorem exists_boxes_braid (β : Path mulMap.toHom.{u} (swapMap.toHom ≫ mulMap.toHom))
    (hβ : ∀ t, β t = (braidIsotopy t).toHom) :
    ∃ δ : Path mulMap.toHom.{u} (swapMap.toHom ≫ mulMap.toHom), β.Homotopic δ ∧
      ∀ t, ∃ (a b : Fin 2 → IncreasingMap) (h : _), δ t = prodHom (fun _ => 0) a b h ∧
        ((∀ x y, a 0 x < a 1 y) ∨ (∀ x y, a 1 x < a 0 y) ∨ ∀ x y, b 0 x < b 1 y) := by
  have hβ' : ∀ t, β t = (rotate (Real.pi * t) mulMap).toHom := hβ
  have hπ := Real.pi_pos
  let β₁ : Path mulMap.toHom.{u} (rotate (Real.pi / 2) mulMap).toHom :=
    { toFun t := (rotate (Real.pi / 2 * t) mulMap).toHom
      continuous_toFun := continuous_rotate_mulMap (by fun_prop)
      source' := by
        rw [← β.source, hβ']
        simp
      target' := by simp }
  let β₂ : Path (rotate (Real.pi / 2) mulMap).toHom.{u} (swapMap.toHom ≫ mulMap.toHom) :=
    { toFun t := (rotate (Real.pi / 2 + Real.pi / 2 * t) mulMap).toHom
      continuous_toFun := continuous_rotate_mulMap (by fun_prop)
      source' := by simp
      target' := by
        rw [← β.target, hβ']
        simp }
  have e : β = β₁.trans β₂ := by
    refine Path.ext (funext fun t => ?_)
    rw [hβ', Path.trans_apply]
    split_ifs
    · exact congrArg (fun θ => (rotate θ mulMap).toHom) (by simp; ring)
    · exact congrArg (fun θ => (rotate θ mulMap).toHom) (by simp; ring)
  have hn : ∀ x, negExp x < 0 ∧ negExp x < 0 := fun x => ⟨negExp_neg x, negExp_neg x⟩
  have hp : ∀ x, 0 < exp x ∧ 0 < exp x := fun x => ⟨exp_pos x, exp_pos x⟩
  have hb : ∀ x y, negExp x < exp y := fun x y => (negExp_neg x).trans (exp_pos y)
  have ht : ∀ t : I, 0 ≤ Real.pi / 2 * (t : ℝ) ∧ Real.pi / 2 * (t : ℝ) ≤ Real.pi / 2 := fun t =>
    ⟨mul_nonneg (by positivity) t.2.1, mul_le_of_le_one_right (by positivity) t.2.2⟩
  obtain ⟨δ₁, h₁, h₁'⟩ := exists_quarter β₁ (θ := fun t => Real.pi / 2 * t) (by fun_prop)
    (fun _ => rfl) ![negExp, exp] ![negExp, exp] (fun t => separates_first (ht t).1 (ht t).2)
    (isApartBoxes_cone _ ![negExp, exp] (fun _ => .id)
      (fun i p => by simpa using rotate_mulMap_zero i p) (Or.inl ⟨hn, hp⟩))
    (isApartBoxes_cone _ (fun _ => .id) ![negExp, exp]
      (fun i p => by simpa using rotate_mulMap_pi_div_two i p) (Or.inr (Or.inr ⟨hn, hp⟩))) hb
  obtain ⟨δ₂, h₂, h₂'⟩ := exists_quarter β₂ (θ := fun t => Real.pi / 2 + Real.pi / 2 * t)
    (by fun_prop) (fun _ => rfl) ![exp, negExp] ![negExp, exp]
    (fun t => separates_second (by linarith [(ht t).1]) (by linarith [(ht t).2]))
    (isApartBoxes_cone _ (fun _ => .id) ![negExp, exp]
      (fun i p => by simpa using rotate_mulMap_pi_div_two i p) (Or.inr (Or.inr ⟨hn, hp⟩)))
    (isApartBoxes_cone _ ![exp, negExp] (fun _ => .id)
      (fun i p => by simpa using rotate_mulMap_pi i p) (Or.inr (Or.inl ⟨hn, hp⟩))) hb
  refine ⟨δ₁.trans δ₂, e ▸ h₁.hcomp h₂, fun t => ?_⟩
  rw [Path.trans_apply]
  split_ifs
  exacts [h₁' _, h₂' _]

end FactorizationHomology.Disk2Op
