import Canon.Bridge.Proofs.Topology.CoverEuler
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Exterior
import Canon.Other.Proofs.Lemmas.Knot.WhiteheadPattern

/-!
# Surfaces that are rays in the discs of a tube: collar and deformation

A set that in every disc of a tube is the ray in one direction deforms, off the core, along the
rays onto its part in the exterior, and the annuli outside the tube give a collar of the boundary
torus of the exterior in which that part is the product with its trace on the torus.

## Main results

* `Canon.StateSurface.exists_rayDeformation`
* `Canon.StateSurface.hasEulerChar_exterior`, `Canon.StateSurface.hasEulerChar_exterior_covering`
* `Canon.StateSurface.rayCollar`, `Canon.StateSurface.isOpenEmbedding_rayCollar`,
  `Canon.StateSurface.rayCollar_mem_iff`
-/

noncomputable section

open Set Topology

namespace Canon.StateSurface

variable {X : Type} [TopologicalSpace X] {τ : SolidTorus → X} {f : Circle × ℂ → X}
  (hf : IsOpenEmbedding f) (hfτ : ∀ x : SolidTorus, τ x = f (x.1, x.2)) {S : Set X}
  {u : C(Circle, Circle)}
  (hray : ∀ (z : Circle) (w : ℂ), ‖w‖ < 2 → (f (z, w) ∈ S ↔ w = ‖w‖ * (u z : ℂ)))

include hf hfτ in
/-- In the coordinates of a tube the exterior is outside the unit discs. -/
theorem coord_mem_knotExterior_iff (y : Circle × ℂ) : f y ∈ knotExterior τ ↔ 1 ≤ ‖y.2‖ := by
  simp only [tubeExterior, iUnion_const, mem_compl_iff]
  constructor
  · intro h
    by_contra hy
    exact h ⟨(y.1, ⟨y.2, mem_closedBall_zero_iff.2 (not_le.1 hy).le⟩), not_le.1 hy, hfτ _⟩
  · rintro hy ⟨x, hx, e⟩
    rw [hfτ] at e
    rw [← hf.injective e] at hy
    exact not_lt.2 hy hx

include hf hfτ in
/-- In the coordinates of a tube the core is the middle of the discs. -/
theorem coord_mem_tubeCore_iff (y : Circle × ℂ) : f y ∈ tubeCore τ ↔ y.2 = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    rw [← hf.injective ((hfτ _).symm.trans hz)]
    rfl
  · intro hy
    refine ⟨y.1, (hfτ _).trans (congrArg f (Prod.ext rfl ?_))⟩
    rw [hy]
    rfl

/-- The collar of the boundary torus of the exterior given by the annuli outside the tube. -/
def rayCollar (y : Torus × Ico (0 : ℝ) 1) : knotExterior τ :=
  ⟨f (y.1.1, ((1 + (y.2 : ℝ) : ℝ) : ℂ) * y.1.2), (coord_mem_knotExterior_iff hf hfτ _).2 (by
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs]
    exact le_abs.2 (Or.inl (by linarith [y.2.2.1])))⟩

/-- The collar starts at the boundary torus. -/
theorem rayCollar_zero (hτ : IsTube τ) (x : Torus) :
    rayCollar hf hfτ (x, ⟨0, by simp⟩) = hτ.isTubeFamily.boundaryTorus () x := by
  refine Subtype.ext ?_
  show f (x.1, ((1 + (0 : ℝ) : ℝ) : ℂ) * x.2) = τ (SolidTorus.boundaryMap x)
  rw [hfτ]
  simp [SolidTorus.boundaryMap]

/-- The collar is open. -/
theorem isOpenEmbedding_rayCollar : IsOpenEmbedding (rayCollar hf hfτ) := by
  let A : Set (Circle × ℂ) := f ⁻¹' knotExterior τ
  have hA : ∀ y, y ∈ A ↔ 1 ≤ ‖y.2‖ := coord_mem_knotExterior_iff hf hfτ
  let O : Set A := {y | ‖y.1.2‖ < 2}
  have hO : IsOpen O :=
    isOpen_lt (continuous_subtype_val.snd.norm) continuous_const
  have hpos : ∀ y : A, (y.1.2 : ℂ) ≠ 0 := fun y h => by
    have := (hA y.1).1 y.2
    rw [h, norm_zero] at this
    linarith
  have hnorm : ∀ y : Torus × Ico (0 : ℝ) 1,
      ‖((1 + (y.2 : ℝ) : ℝ) : ℂ) * y.1.2‖ = 1 + y.2 := fun y => by
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (by linarith [y.2.2.1])]
  let e : Torus × Ico (0 : ℝ) 1 ≃ₜ O :=
    { toFun := fun y => ⟨⟨(y.1.1, ((1 + (y.2 : ℝ) : ℝ) : ℂ) * y.1.2), (hA _).2 (by
          show 1 ≤ ‖((1 + (y.2 : ℝ) : ℝ) : ℂ) * y.1.2‖
          rw [hnorm]
          linarith [y.2.2.1])⟩, by
        show ‖((1 + (y.2 : ℝ) : ℝ) : ℂ) * y.1.2‖ < 2
        rw [hnorm]
        linarith [y.2.2.2]⟩
      invFun := fun y => ((y.1.1.1, unitDirection ⟨y.1.1.2, hpos y.1⟩),
        ⟨‖y.1.1.2‖ - 1, by linarith [(hA _).1 y.1.2],
          by linarith [show ‖y.1.1.2‖ < 2 from y.2]⟩)
      left_inv := fun y => by
        refine Prod.ext (Prod.ext rfl (Circle.ext ?_)) (Subtype.ext ?_)
        · show ((1 + (y.2 : ℝ) : ℝ) : ℂ) * y.1.2 /
            (‖((1 + (y.2 : ℝ) : ℝ) : ℂ) * y.1.2‖ : ℂ) = _
          rw [hnorm]
          exact mul_div_cancel_left₀ _
            (by exact_mod_cast (by linarith [y.2.2.1] : (1 + (y.2 : ℝ)) ≠ 0))
        · show ‖((1 + (y.2 : ℝ) : ℝ) : ℂ) * y.1.2‖ - 1 = y.2
          rw [hnorm]
          ring
      right_inv := fun y => by
        refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
        show ((1 + (‖y.1.1.2‖ - 1) : ℝ) : ℂ) * (y.1.1.2 / (‖y.1.1.2‖ : ℂ)) = y.1.1.2
        rw [add_sub_cancel]
        exact mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 (hpos y.1))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (hf.restrictPreimage (knotExterior τ)).comp
    (hO.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding)

include hray in
/-- In the collar the surface is the product with its trace on the torus. -/
theorem rayCollar_mem_iff (x : Torus) (r : Ico (0 : ℝ) 1) :
    (rayCollar hf hfτ (x, r) : X) ∈ S ↔ x.2 = u x.1 := by
  have hn : ‖((1 + (r : ℝ) : ℝ) : ℂ) * x.2‖ = 1 + r := by
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (by linarith [r.2.1])]
  refine (hray _ _ (by rw [hn]; linarith [r.2.2])).trans ?_
  rw [hn, mul_right_inj' (by exact_mod_cast (by linarith [r.2.1] : (1 + (r : ℝ)) ≠ 0)),
    Circle.coe_inj]

include hf hfτ hray in
/-- The surface less the core retracts onto its part in the exterior by a deformation that moves
each point within a fibre of the retraction. -/
theorem exists_rayDeformation [T2Space X] :
    ∃ (r : C(↥(S \ tubeCore τ), (Subtype.val ⁻¹' S : Set (knotExterior τ))))
      (H : C(unitInterval × ↥(S \ tubeCore τ), ↥(S \ tubeCore τ))),
      (∀ y, r (toSdiffCore τ S y) = y) ∧ (∀ x, H (0, x) = x) ∧
      (∀ x, H (1, x) = toSdiffCore τ S (r x)) ∧ ∀ t x, r (H (t, x)) = r x := by
  classical
  have hτ : IsTube τ := ⟨f, hf, hfτ⟩
  -- the point at time `t` of the deformation along the rays
  let g : unitInterval × ↥(S \ tubeCore τ) → X := fun a =>
    if (a.2 : X) ∈ knotExterior τ then a.2
    else f ((Function.invFun τ a.2).1,
      (((1 - (a.1 : ℝ)) * ‖((Function.invFun τ a.2).2 : ℂ)‖ + a.1 : ℝ) : ℂ) *
        (u (Function.invFun τ a.2).1 : ℂ))
  -- on the closed tube it follows the rays
  have hB : ∀ (a : unitInterval × ↥(S \ tubeCore τ)) (y : SolidTorus), τ y = a.2 →
      g a = f (y.1, (((1 - (a.1 : ℝ)) * ‖(y.2 : ℂ)‖ + a.1 : ℝ) : ℂ) * (u y.1 : ℂ)) := by
    intro a y hy
    have hmem : f (y.1, (y.2 : ℂ)) ∈ S := by rw [← hfτ, hy]; exact a.2.2.1
    have hle : ‖(y.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2.2
    by_cases hx : (a.2 : X) ∈ knotExterior τ
    · have h1 : ‖(y.2 : ℂ)‖ = 1 := le_antisymm hle ((coord_mem_knotExterior_iff hf hfτ
        (y.1, (y.2 : ℂ))).1 (by rw [← hfτ, hy]; exact hx))
      have h2 := (hray y.1 y.2 (by linarith)).1 hmem
      simp only [g, if_pos hx]
      rw [h1] at h2 ⊢
      rw [← hy, hfτ, show (1 - (a.1 : ℝ)) * 1 + a.1 = 1 by ring]
      exact congrArg f (Prod.ext rfl h2)
    · simp only [g, if_neg hx, ← hy, Function.leftInverse_invFun hτ.isEmbedding.injective y]
  have hcases : ∀ a : unitInterval × ↥(S \ tubeCore τ),
      g a = a.2 ∧ (a.2 : X) ∈ knotExterior τ ∨
      ∃ (y : SolidTorus) (s : ℝ), 0 < s ∧ s ≤ 1 ∧ τ y = a.2 ∧
        s = (1 - (a.1 : ℝ)) * ‖(y.2 : ℂ)‖ + a.1 ∧ g a = f (y.1, (s : ℂ) * (u y.1 : ℂ)) := by
    intro a
    by_cases hx : (a.2 : X) ∈ knotExterior τ
    · exact Or.inl ⟨if_pos hx, hx⟩
    obtain ⟨y, hy⟩ := ((hτ.knotExterior_union_range ▸ mem_univ (a.2 : X) :
      (a.2 : X) ∈ knotExterior τ ∪ range τ)).resolve_left hx
    have h0 : 0 < ‖(y.2 : ℂ)‖ := norm_pos_iff.2 fun h0 => a.2.2.2 (hy ▸ (by
      rw [hfτ]; exact (coord_mem_tubeCore_iff hf hfτ _).2 h0))
    have hle : ‖(y.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2.2
    refine Or.inr ⟨y, _, ?_, ?_, hy, rfl, hB a y hy⟩
    · rcases eq_or_lt_of_le a.1.2.1 with h' | h'
      · rw [← h']; simpa using h0
      · nlinarith [mul_nonneg (sub_nonneg.2 a.1.2.2) h0.le]
    · nlinarith [a.1.2.2]
  have hmemS : ∀ a, g a ∈ S \ tubeCore τ := by
    intro a
    rcases hcases a with ⟨e, -⟩ | ⟨y, s, hs, hs1, -, -, e⟩
    · rw [e]; exact a.2.2
    · have hn : ‖((s : ℝ) : ℂ) * (u y.1 : ℂ)‖ = s := by
        rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hs.le]
      rw [e]
      exact ⟨(hray _ _ (by rw [hn]; linarith)).2 (by rw [hn]),
        fun h => mul_ne_zero (by exact_mod_cast hs.ne') (Circle.coe_ne_zero _)
          ((coord_mem_tubeCore_iff hf hfτ _).1 h)⟩
  have hg : Continuous g := by
    let A : Set (unitInterval × ↥(S \ tubeCore τ)) := {a | (a.2 : X) ∈ knotExterior τ}
    let B : Set (unitInterval × ↥(S \ tubeCore τ)) := {a | (a.2 : X) ∈ range τ}
    have hAB : A ∪ B = univ := eq_univ_of_forall fun a =>
      (hτ.knotExterior_union_range ▸ mem_univ (a.2 : X) :
        (a.2 : X) ∈ knotExterior τ ∪ range τ)
    rw [← continuousOn_univ, ← hAB]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hτ.isClosed_knotExterior.preimage (by fun_prop))
      ((isCompact_range hτ.isEmbedding.continuous).isClosed.preimage (by fun_prop))
    · exact (continuous_subtype_val.comp continuous_snd).continuousOn.congr
        fun a ha => if_pos ha
    · rw [continuousOn_iff_continuous_domRestrict]
      have hinv : Continuous fun a : B =>
          hτ.isEmbedding.toHomeomorph.symm ⟨a.1.2, a.2⟩ := by fun_prop
      refine (hf.continuous.comp (hinv.fst.prodMk ((Complex.continuous_ofReal.comp
        ((((continuous_const : Continuous fun _ : B => (1 : ℝ)).sub
          (continuous_subtype_val.comp continuous_subtype_val.fst)).mul
          (continuous_subtype_val.comp hinv.snd).norm).add
          (continuous_subtype_val.comp continuous_subtype_val.fst))).mul
        (continuous_subtype_val.comp (u.continuous.comp hinv.fst))))).congr fun a => ?_
      exact (hB a.1 _ (congrArg Subtype.val
        (hτ.isEmbedding.toHomeomorph.apply_symm_apply ⟨a.1.2, a.2⟩))).symm
  have hext : ∀ x : ↥(S \ tubeCore τ), g (1, x) ∈ knotExterior τ := fun x => by
    rcases hcases (1, x) with ⟨e, hx⟩ | ⟨y, s, -, -, -, hs', e⟩
    · exact e ▸ hx
    · rw [e, coord_mem_knotExterior_iff hf hfτ]
      simp [hs', Circle.norm_coe]
  let ι := toSdiffCore τ S
  let r : C(↥(S \ tubeCore τ), (Subtype.val ⁻¹' S : Set (knotExterior τ))) :=
    ⟨fun x => ⟨⟨g (1, x), hext x⟩, (hmemS (1, x)).1⟩, by fun_prop⟩
  let H : C(unitInterval × ↥(S \ tubeCore τ), ↥(S \ tubeCore τ)) :=
    ⟨fun a => ⟨g a, hmemS a⟩, hg.subtype_mk _⟩
  have hstart : ∀ x, g (0, x) = x := fun x => by
    rcases hcases (0, x) with ⟨e, -⟩ | ⟨y, s, -, -, hy, hs', e⟩
    · exact e
    · have h2 := (hray y.1 y.2 ((mem_closedBall_zero_iff.1 y.2.2).trans_lt one_lt_two)).1
        (by rw [← hfτ, hy]; exact x.2.1)
      rw [e, show s = ‖(y.2 : ℂ)‖ by simp [hs'], ← h2, ← hfτ, hy]
  refine ⟨r, H, fun y => Subtype.ext (Subtype.ext (if_pos y.1.2)),
    fun x => Subtype.ext (hstart x), fun x => rfl, fun t x => Subtype.ext (Subtype.ext ?_)⟩
  show g (1, H (t, x)) = g (1, x)
  rcases hcases (t, x) with ⟨e, -⟩ | ⟨y, s, hs0, hs1, hy, -, e⟩
  · exact congrArg (fun z => g (1, z)) (Subtype.ext e : H (t, x) = x)
  · rw [hB (1, x) y hy]
    refine (hB (1, H (t, x)) (y.1, ⟨(s : ℂ) * (u y.1 : ℂ), mem_closedBall_zero_iff.2 ?_⟩)
      ((hfτ _).trans e.symm)).trans ?_
    · rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hs0.le]
      exact hs1
    · simp

include hf hfτ hray in
/-- The surface less the core has the Euler characteristic of its part in the exterior. -/
theorem hasEulerChar_exterior [T2Space X] {χ : ℤ}
    (h : HasEulerChar ↥(S \ tubeCore τ) χ) :
    HasEulerChar (Subtype.val ⁻¹' S : Set (knotExterior τ)) χ := by
  obtain ⟨r, H, hr, h0, h1, -⟩ := exists_rayDeformation hf hfτ hray
  exact h.of_homotopyEquiv
    { toFun := r
      invFun := toSdiffCore τ S
      left_inv := ContinuousMap.Homotopic.symm ⟨⟨H, h0, fun x => h1 x⟩⟩
      right_inv := (ContinuousMap.ext hr : r.comp (toSdiffCore τ S) = ContinuousMap.id _) ▸
        ContinuousMap.Homotopic.refl _ }

include hf hfτ hray in
/-- A compact covering with `k` sheets of the part in the exterior has the Euler characteristic
of every covering with `k` sheets of the surface less the core. -/
theorem hasEulerChar_exterior_covering [T2Space X] {E : Type} [TopologicalSpace E]
    [CompactSpace E] [T2Space E] {q : E → (Subtype.val ⁻¹' S : Set (knotExterior τ))}
    (hq : IsCoveringMap q) {k : ℕ} (hk : ∀ a, Nat.card (q ⁻¹' {a}) = k) (hk0 : k ≠ 0) {χ : ℤ}
    (h : ∀ (F : Type) [TopologicalSpace F] (p : F → ↥(S \ tubeCore τ)), IsCoveringMap p →
      (∀ b, Nat.card (p ⁻¹' {b}) = k) → HasEulerChar F χ) :
    HasEulerChar E χ := by
  obtain ⟨r, H, hr, h0, h1, hrH⟩ := exists_rayDeformation hf hfτ hray
  have hfin : ∀ a, (q ⁻¹' {a}).Finite := fun a => finite_coe_iff.1
    (Nat.finite_of_card_ne_zero (by rw [hk]; exact hk0))
  exact RetractCover.hasEulerChar_of_pullback hq.continuous (toSdiffCore τ S) H hr h0 h1 hrH
    (h _ _ (RetractCover.isCoveringMap_fst hq hfin) fun b =>
      (RetractCover.natCard_fiber b).trans (hk _))

end Canon.StateSurface

end
