/-
Simple closed curves of the torus: classes, straightening, crossing once.
-/
import Canon.Bridge.Proofs.Topology.TorusMeridianExtension
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.Surface.TorusCrossOnce

/-!
# Classes of simple closed curves of the torus

Write `v ∧ u = v 0 * u 1 - v 1 * u 0` for vectors of `ℤ²`.  A simple closed curve of class
`v ≠ 0` is a meridian in suitable coordinates, so a curve crossing it once has a class `u` with
`v ∧ u = ±1`, and a horizontal shear of those coordinates of degree `k` adds a multiple of `v` to
the class of every loop.  Two such shears reach every primitive vector from `±v`, by Euclid's
algorithm.

## Main results

* `BordismPresentation.Markings.TorusCurves.homotopic_of_loopClass_eq`: classes decide homotopy.
* `BordismPresentation.Markings.TorusCurves.exists_straighten`: the coordinates of a curve.
* `BordismPresentation.Markings.TorusCurves.wedge_eq_one_or_neg_one_of_crossOnce`: crossing once.
* `BordismPresentation.Markings.TorusCurves.induction_of_shears`: the orbit.
-/

noncomputable section

open Set Function Filter Topology Matrix
open Torus (loopClass monomialMap loopFst)
open Surface (CrossOnce)

namespace BordismPresentation.Markings.TorusCurves

/-- Self-maps of the circle of the same degree are homotopic. -/
private theorem homotopic_of_degree_eq {f g : C(Circle, Circle)}
    (h : Circle.degree f = Circle.degree g) : f.Homotopic g := by
  let q : C(Circle, Circle) := ⟨fun z => g z ^ (1 : ℤ) * f z ^ (-1 : ℤ), by fun_prop⟩
  have hq : Circle.degree q = 0 := by
    rw [show Circle.degree q = 1 * Circle.degree g + (-1) * Circle.degree f from
      Circle.degree_zpow_mul_zpow g f 1 (-1), h]
    ring
  obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero hq
  refine ⟨{ toFun := fun p => f p.2 * Circle.exp ((p.1 : ℝ) * φ p.2)
            continuous_toFun := by fun_prop
            map_zero_left := fun z => by simp
            map_one_left := fun z => ?_ }⟩
  simp only [Icc.coe_one, one_mul, ← hφ z]
  simp [q]

/-- Loops of the torus of the same class are homotopic. -/
theorem homotopic_of_loopClass_eq {γ δ : C(Circle, Circle × Circle)}
    (h : loopClass γ = loopClass δ) : γ.Homotopic δ := by
  have h1 : (ContinuousMap.fst.comp γ).Homotopic (ContinuousMap.fst.comp δ) :=
    homotopic_of_degree_eq (congrFun h 0)
  have h2 : (ContinuousMap.snd.comp γ).Homotopic (ContinuousMap.snd.comp δ) :=
    homotopic_of_degree_eq (congrFun h 1)
  obtain ⟨F⟩ := h1
  obtain ⟨G⟩ := h2
  exact ⟨{ toFun := fun p => (F p, G p)
           continuous_toFun := by fun_prop
           map_zero_left := fun z => by simp
           map_one_left := fun z => by simp }⟩

/-- A homeomorphism of the torus acts on classes by an invertible matrix. -/
theorem exists_matrix (H : Circle × Circle ≃ₜ Circle × Circle) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ, (A.det = 1 ∨ A.det = -1) ∧
      ∀ f : C(Circle, Circle × Circle),
        loopClass ((H : C(Circle × Circle, Circle × Circle)).comp f) = A *ᵥ loopClass f := by
  obtain ⟨A, hA, -⟩ := Torus.exists_homotopic_monomialMap
    (H : C(Circle × Circle, Circle × Circle))
  obtain ⟨B, hB, -⟩ := Torus.exists_homotopic_monomialMap
    (H.symm : C(Circle × Circle, Circle × Circle))
  have hAB : A * B = 1 := by
    refine Torus.monomialMap_homotopic_iff.1 ?_
    rw [Torus.monomialMap_mul, Torus.monomialMap_one]
    refine (hA.symm.comp hB.symm).trans ?_
    rw [show (H : C(Circle × Circle, Circle × Circle)).comp
      (H.symm : C(Circle × Circle, Circle × Circle)) = ContinuousMap.id _ from
        ContinuousMap.ext H.apply_symm_apply]
  refine ⟨A, Int.eq_one_or_neg_one_of_mul_eq_one (v := B.det) ?_,
    fun f => Torus.loopClass_comp_of_homotopic hA f⟩
  rw [← Matrix.det_mul, hAB, Matrix.det_one]

/-- A simple closed curve which is not null-homotopic is a meridian in suitable coordinates. -/
theorem exists_straighten {γ : C(Circle, Circle × Circle)} (hγ : Injective γ)
    (hne : ¬ γ.Nullhomotopic) :
    ∃ (H : Circle × Circle ≃ₜ Circle × Circle) (A : Matrix (Fin 2) (Fin 2) ℤ),
      (A.det = 1 ∨ A.det = -1) ∧ (∀ z, H (z, 1) = γ z) ∧
      (∀ f : C(Circle, Circle × Circle),
        loopClass ((H : C(Circle × Circle, Circle × Circle)).comp f) = A *ᵥ loopClass f) ∧
      loopClass γ = ![A 0 0, A 1 0] := by
  obtain ⟨H, hH⟩ := Jordan.exists_homeomorph_torus_meridian γ.continuous hγ hne
  obtain ⟨A, hd, hA⟩ := exists_matrix H
  refine ⟨H, A, hd, hH, hA, ?_⟩
  have e : (H : C(Circle × Circle, Circle × Circle)).comp loopFst = γ := ContinuousMap.ext hH
  rw [← e, hA, Torus.loopClass_loopFst]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The complement of a simple closed curve which is not null-homotopic is path connected. -/
theorem isPathConnected_compl_range {γ : C(Circle, Circle × Circle)} (hγ : Injective γ)
    (hne : ¬ γ.Nullhomotopic) : IsPathConnected (range γ)ᶜ := by
  obtain ⟨H, hH⟩ := Jordan.exists_homeomorph_torus_meridian γ.continuous hγ hne
  have e : (range γ)ᶜ = H '' (univ ×ˢ ({1}ᶜ : Set Circle)) := by
    ext w
    obtain ⟨⟨x, y⟩, rfl⟩ := H.surjective w
    simp only [mem_compl_iff, mem_range, ← hH, H.injective.eq_iff, mem_image, mem_prod,
      mem_univ, true_and, mem_singleton_iff, Prod.mk.injEq]
    constructor
    · exact fun h => ⟨(x, y), fun hy => h ⟨x, rfl, hy.symm⟩, rfl⟩
    · rintro ⟨_, hy, rfl⟩ ⟨_, -, rfl⟩
      exact hy rfl
  rw [e]
  exact (isPathConnected_univ.prod (Circle.isPathConnected_compl_singleton 1)).image H.continuous

/-- The class of a loop read in coordinates: the wedge with the meridian is the second degree, up
to the sign of the coordinates. -/
theorem wedge_mulVec (A : Matrix (Fin 2) (Fin 2) ℤ) (x : Fin 2 → ℤ) :
    A 0 0 * (A *ᵥ x) 1 - A 1 0 * (A *ᵥ x) 0 = A.det * x 1 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

/-- Curves crossing once have classes with wedge `±1`. -/
theorem wedge_eq_one_or_neg_one_of_crossOnce {γ δ : C(Circle, Circle × Circle)}
    (hγ : Injective γ) (hδ : Injective δ) (h : CrossOnce (range γ) (range δ)) :
    loopClass γ 0 * loopClass δ 1 - loopClass γ 1 * loopClass δ 0 = 1 ∨
      loopClass γ 0 * loopClass δ 1 - loopClass γ 1 * loopClass δ 0 = -1 := by
  obtain ⟨H, A, hd, hH, hA, hv⟩ := exists_straighten hγ (Torus.not_nullhomotopic_of_crossOnce
    hγ hδ h)
  let δ' : C(Circle, Circle × Circle) :=
    (H.symm : C(Circle × Circle, Circle × Circle)).comp δ
  have e : (H : C(Circle × Circle, Circle × Circle)).comp δ' = δ :=
    ContinuousMap.ext fun z => H.apply_symm_apply _
  have h' : CrossOnce (range loopFst) (range δ') := by
    refine (Surface.crossOnce_image_homeomorph H).1 ?_
    rw [← range_comp, ← range_comp, show H ∘ loopFst = γ from funext hH,
      show H ∘ δ' = δ from funext fun z => H.apply_symm_apply _]
    exact h
  have key := wedge_mulVec A (loopClass δ')
  rw [← hA, e] at key
  rw [hv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, key]
  rcases hd with hd | hd <;> rcases Torus.loopClass_one_eq_one_or_neg_one_of_crossOnce
    (H.symm.injective.comp hδ) h' with h1 | h1 <;> simp [hd, h1]

/-- A horizontal shear adds a multiple of the second degree to the first. -/
theorem loopClass_shear {f : C(Circle × Circle, Circle × Circle)} {m : C(Circle, Circle)}
    (hf : ∀ w, f w = (w.1 * m w.2, w.2)) (γ : C(Circle, Circle × Circle)) :
    loopClass (f.comp γ) = ![loopClass γ 0 + Circle.degree m * loopClass γ 1, loopClass γ 1] := by
  have h1 : ContinuousMap.fst.comp (f.comp γ) =
      ⟨fun z => (ContinuousMap.fst.comp γ) z ^ (1 : ℤ) *
        (m.comp (ContinuousMap.snd.comp γ)) z ^ (1 : ℤ), by fun_prop⟩ := by
    ext z : 1
    simp [hf]
  have h2 : ContinuousMap.snd.comp (f.comp γ) = ContinuousMap.snd.comp γ := by
    ext z : 1
    simp [hf]
  ext i
  fin_cases i
  · show loopClass (f.comp γ) 0 = _
    rw [Torus.loopClass_zero, h1, Circle.degree_zpow_mul_zpow, Circle.degree_comp]
    simp [Torus.loopClass_zero, Torus.loopClass_one]
  · simp [Torus.loopClass_one, h2]

/-- Euclid's algorithm: a predicate on pairs which holds at `(±1, 0)` and survives adding or
subtracting either entry to or from the other holds at every coprime pair. -/
theorem euclid {P : ℤ → ℤ → Prop} (h1 : P 1 0) (h2 : P (-1) 0)
    (hl : ∀ a b, P a b → P (a + b) b ∧ P (a - b) b)
    (hr : ∀ a b, P a b → P a (b + a) ∧ P a (b - a)) {a b : ℤ} (h : IsCoprime a b) : P a b := by
  induction hn : a.natAbs + b.natAbs using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
  subst hn
  have go : ∀ a' b', IsCoprime a' b' → a'.natAbs + b'.natAbs < a.natAbs + b.natAbs → P a' b' :=
    fun a' b' h' hlt => ih _ hlt h' rfl
  by_cases hb : b = 0
  · subst hb
    rcases Int.isUnit_iff.1 (isCoprime_zero_right.1 h) with rfl | rfl
    exacts [h1, h2]
  by_cases ha : a = 0
  · subst ha
    have hbP : P b 0 := by
      rcases Int.isUnit_iff.1 (isCoprime_zero_left.1 h) with rfl | rfl
      exacts [h1, h2]
    have h3 : P b b := by simpa using (hr _ _ hbP).1
    simpa using (hl _ _ h3).2
  rcases le_or_gt a.natAbs b.natAbs with hab | hab
  · rcases le_or_gt 0 (a * b) with hs | hs
    · have hlt : (b - a).natAbs < b.natAbs := by
        rcases Int.lt_or_lt_of_ne ha with h0 | h0 <;> rcases Int.lt_or_lt_of_ne hb with h0' | h0'
        all_goals first | omega | nlinarith
      have hc : IsCoprime a (b - a) := by
        simpa [sub_eq_add_neg, mul_comm] using h.add_mul_left_right (-1)
      simpa using (hr _ _ (go a (b - a) hc (by omega))).1
    · have hlt : (b + a).natAbs < b.natAbs := by
        rcases Int.lt_or_lt_of_ne ha with h0 | h0 <;> rcases Int.lt_or_lt_of_ne hb with h0' | h0'
        all_goals first | omega | nlinarith
      have hc : IsCoprime a (b + a) := by simpa using h.add_mul_left_right 1
      simpa using (hr _ _ (go a (b + a) hc (by omega))).2
  · rcases le_or_gt 0 (a * b) with hs | hs
    · have hlt : (a - b).natAbs < a.natAbs := by
        rcases Int.lt_or_lt_of_ne ha with h0 | h0 <;> rcases Int.lt_or_lt_of_ne hb with h0' | h0'
        all_goals first | omega | nlinarith
      have hc : IsCoprime (a - b) b := by
        simpa [sub_eq_add_neg, mul_comm] using h.add_mul_left_left (-1)
      simpa using (hl _ _ (go (a - b) b hc (by omega))).1
    · have hlt : (a + b).natAbs < a.natAbs := by
        rcases Int.lt_or_lt_of_ne ha with h0 | h0 <;> rcases Int.lt_or_lt_of_ne hb with h0' | h0'
        all_goals first | omega | nlinarith
      have hc : IsCoprime (a + b) b := by simpa using h.add_mul_left_left 1
      simpa using (hl _ _ (go (a + b) b hc (by omega))).2

/-- The vectors reached from `±v` by adding and subtracting `(v ∧ x) • v` and `(u ∧ x) • u`, for
a unimodular pair `v`, `u`, include every primitive vector. -/
theorem induction_of_shears {v u : Fin 2 → ℤ} (h : v 0 * u 1 - v 1 * u 0 = 1 ∨
      v 0 * u 1 - v 1 * u 0 = -1) {P : (Fin 2 → ℤ) → Prop} (hv : P v) (hv' : P (-v))
    (hsv : ∀ x, P x → P (x + (v 0 * x 1 - v 1 * x 0) • v) ∧ P (x - (v 0 * x 1 - v 1 * x 0) • v))
    (hsu : ∀ x, P x → P (x + (u 0 * x 1 - u 1 * x 0) • u) ∧ P (x - (u 0 * x 1 - u 1 * x 0) • u))
    {x : Fin 2 → ℤ} (hx : IsCoprime (x 0) (x 1)) : P x := by
  obtain ⟨D, hD, hDD⟩ : ∃ D, v 0 * u 1 - v 1 * u 0 = D ∧ D * D = 1 := ⟨_, rfl, by
    rcases h with h | h <;> simp [h]⟩
  have wv : ∀ a b : ℤ, v 0 * (a • v + b • u) 1 - v 1 * (a • v + b • u) 0 = b * D := fun a b => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hD]
    ring
  have wu : ∀ a b : ℤ, u 0 * (a • v + b • u) 1 - u 1 * (a • v + b • u) 0 = -(a * D) :=
    fun a b => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hD]
      ring
  have hDD' : D = 1 ∨ D = -1 := hD ▸ h
  have hP : ∀ a b : ℤ, IsCoprime a b → P (a • v + b • u) := fun a b hab => by
    refine euclid (P := fun a b => P (a • v + b • u)) (by simpa using hv) (by simpa using hv')
      (fun a b h0 => ?_) (fun a b h0 => ?_) hab
    · obtain ⟨h3, h4⟩ := hsv _ h0
      rw [wv] at h3 h4
      rcases hDD' with hD' | hD' <;> subst hD'
      · exact ⟨by convert h3 using 1; module, by convert h4 using 1; module⟩
      · exact ⟨by convert h4 using 1; module, by convert h3 using 1; module⟩
    · obtain ⟨h3, h4⟩ := hsu _ h0
      rw [wu] at h3 h4
      rcases hDD' with hD' | hD' <;> subst hD'
      · exact ⟨by convert h4 using 1; module, by convert h3 using 1; module⟩
      · exact ⟨by convert h3 using 1; module, by convert h4 using 1; module⟩
  obtain ⟨a, b, ha, hb⟩ : ∃ a b : ℤ, a * v 0 + b * u 0 = x 0 ∧ a * v 1 + b * u 1 = x 1 := by
    refine ⟨D * (x 0 * u 1 - x 1 * u 0), D * (v 0 * x 1 - v 1 * x 0), ?_, ?_⟩
    · linear_combination (x 0) * hDD + (D * x 0) * hD
    · linear_combination (x 1) * hDD + (D * x 1) * hD
  have hxe : a • v + b • u = x := by
    ext i
    fin_cases i <;> simp [ha, hb]
  rw [← hxe]
  refine hP a b ?_
  obtain ⟨p, q, hpq⟩ := hx
  exact ⟨p * v 0 + q * v 1, p * u 0 + q * u 1, by rw [← hpq, ← ha, ← hb]; ring⟩

end BordismPresentation.Markings.TorusCurves

end
