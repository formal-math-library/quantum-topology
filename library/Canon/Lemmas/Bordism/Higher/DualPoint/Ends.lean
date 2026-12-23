import Canon.HigherCat.DualizableObject
import Canon.Lemmas.Bordism.Higher.DualPoint.Functor
import Canon.Lemmas.Supplements.FramedPoints.Components
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The curves of rising and of falling functions

The curve of a planar function that rises from its first interval to its second one crosses every
height once, and so it is a framed point. Its sign is that of the framing, and the curve of a
falling function is the point of the opposite sign.

## Main results

* `HigherBord.DualPoint.π₀_mk_curveTuple`: the object given by such a curve.
* `HigherBord.DualPoint.π₀_mk_planarCurves`: the same in the delooping.
-/

open CategoryTheory Simplicial Opposite Set Real Bundle Matrix HigherCat AdditionalLemmas
open AdditionalLemmas.PBordSegal Supplements.FramedPoints
open scoped ContDiff

noncomputable section

namespace HigherBord.DualPoint

/-- A function that does not fall and is not constant near its zeros has one zero between a
negative and a positive value. -/
theorem existsUnique_zero {f : ℝ → ℝ} (hf : Differentiable ℝ f) {p q : ℝ} (hpq : p ≤ q)
    (hp : f p < 0) (hq : 0 < f q) (hd : ∀ x ∈ Icc p q, 0 ≤ deriv f x)
    (hz : ∀ x ∈ Icc p q, f x = 0 → deriv f x ≠ 0) : ∃! x, x ∈ Icc p q ∧ f x = 0 := by
  obtain ⟨x, hx, hx₀⟩ := intermediate_value_Icc hpq hf.continuous.continuousOn ⟨hp.le, hq.le⟩
  have key : ∀ {x y}, x ∈ Icc p q → y ∈ Icc p q → f x = 0 → f y = 0 → ¬x < y := by
    intro x y hx hy hx₀ hy₀ hxy
    have hsub : Icc x y ⊆ Icc p q := Icc_subset_Icc hx.1 hy.2
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc x y) hf.continuous.continuousOn
      hf.differentiableOn fun z hz => hd z (hsub (interior_subset hz))
    have h₀ : ∀ z ∈ Icc x y, f z = 0 := fun z hz => le_antisymm
      ((hm hz (right_mem_Icc.2 hxy.le) hz.2).trans hy₀.le)
      (hx₀.ge.trans (hm (left_mem_Icc.2 hxy.le) hz hz.1))
    obtain ⟨z, hz₁, hz₂⟩ := exists_between hxy
    refine hz z (hsub ⟨hz₁.le, hz₂.le⟩) (h₀ z ⟨hz₁.le, hz₂.le⟩) ?_
    have h₁ : f =ᶠ[nhds z] fun _ => 0 := Filter.eventually_of_mem
      (isOpen_Ioo.mem_nhds (⟨hz₁, hz₂⟩ : z ∈ Ioo x y)) fun w hw => h₀ w ⟨hw.1.le, hw.2.le⟩
    rw [h₁.deriv_eq, deriv_const]
  exact ⟨x, ⟨hx, hx₀⟩, fun y hy => le_antisymm (not_lt.1 (key hx hy.1 hx₀ hy.2))
    (not_lt.1 (key hy.1 hx hy.2 hx₀))⟩

variable {n : ℕ} {A : IntSimplex 1 0} {J : Fin (n + 1) → IntSimplex 0 0}
  {φ : ExtSimplex 0 → ℝ → ℝ}

/-- **The object of a curve.** A curve in one gap that rises, for `δ = 1`, or falls, for `δ = -1`,
and is framed with the sign `ε` is joined by a path to the point of the sign `ε δ`. -/
theorem π₀_mk_curveTuple (h : IsCurve (k := fun _ => 0) A J φ) (ε δ : ℤˣ)
    (hδ : ∀ s, ∀ x ∈ Ioo (A.a 0 s) (A.b 1 s), ∀ y ∈ Ioo ((J 0).a 0 s) ((J 0).b 0 s),
      (x ≤ A.b 0 s → ((δ : ℤ) : ℝ) * (φ s x + 1 / 2 - y) < 0) ∧
      (A.a 1 s ≤ x → 0 < ((δ : ℤ) : ℝ) * (φ s x + 1 / 2 - y)) ∧
      0 ≤ ((δ : ℤ) : ℝ) * deriv (φ s) x) :
    SSet.π₀.mk (X := ((PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)).obj (op (zeroIndex (n + 1))))
      (curveTuple ε h) = SSet.π₀.mk (PBordFrGamma.signedPoint (n + 1) (ε * δ)) := by
  obtain ⟨σ, rfl, hG⟩ := h.exists_strSimplex ε 0
  obtain ⟨M, hM⟩ := exists_framed σ
  have hM' : ∀ z, _ ↔ _ := fun z => mem_graphInf_framed.symm.trans
    (Set.ext_iff.1 (hM.trans hG) z)
  obtain ⟨⟨Φ, hΦ, hφ⟩, hcut⟩ := h
  let s : ExtSimplex 0 := ExtSimplex.vertex 0
  let c : Fin (n + 1) → ℝ := fun i => ((σ.I i).a 0 s + (σ.I i).b 0 s) / 2
  have hc : ∀ i, c i ∈ Ioo ((σ.I i).a 0 s) ((σ.I i).b 0 s) := fun i =>
    ⟨left_lt_add_div_two.2 ((σ.I i).lt 0 _), add_div_two_lt_right.2 ((σ.I i).lt 0 _)⟩
  let p := (A.a 0 s + A.b 0 s) / 2
  let q := (A.a 1 s + A.b 1 s) / 2
  have hp : p ∈ Ioo (A.a 0 s) (A.b 0 s) :=
    ⟨left_lt_add_div_two.2 (A.lt 0 _), add_div_two_lt_right.2 (A.lt 0 _)⟩
  have hq : q ∈ Ioo (A.a 1 s) (A.b 1 s) :=
    ⟨left_lt_add_div_two.2 (A.lt 1 _), add_div_two_lt_right.2 (A.lt 1 _)⟩
  have ha : A.a 0 s ≤ A.a 1 s := A.a_mono _ _ zero_le_one s
  have hb : A.b 0 s ≤ A.b 1 s := A.b_mono _ _ zero_le_one s
  have hpq : Icc p q ⊆ Ioo (A.a 0 s) (A.b 1 s) := fun x hx =>
    ⟨hp.1.trans_le hx.1, hx.2.trans_lt hq.2⟩
  have hδ₀ : ((δ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast δ.ne_zero
  have hd : Differentiable ℝ (φ s) := by
    rw [← funext (hφ s)]
    exact (hΦ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hd' : ∀ x, deriv (fun x => ((δ : ℤ) : ℝ) * (φ s x + 1 / 2 - c 0)) x =
      ((δ : ℤ) : ℝ) * deriv (φ s) x := fun x => by
    simp
  have hcut' : ∀ x ∈ Icc p q, φ s x + 1 / 2 = c 0 → x ∉ cuts A s ∧ deriv (φ s) x ≠ 0 :=
    fun x hx h => by
      have h₁ := hcut s x (hpq hx) (h ▸ hc 0)
      exact ⟨h₁.1, h₁.2 (h ▸ mem_iUnion.2 ⟨0, (hc 0).1.le, (hc 0).2.le⟩)⟩
  have hzero : ∀ x, ((δ : ℤ) : ℝ) * (φ s x + 1 / 2 - c 0) = 0 ↔ φ s x + 1 / 2 = c 0 := fun x => by
    rw [mul_eq_zero, sub_eq_zero, or_iff_right hδ₀]
  obtain ⟨x₀, ⟨hx₀, h₀⟩, huniq⟩ := existsUnique_zero (p := p) (q := q)
    (f := fun x => ((δ : ℤ) : ℝ) * (φ s x + 1 / 2 - c 0)) (by fun_prop)
    (by simp only [p, q]; linarith)
    ((hδ s p ⟨hp.1, hp.2.trans_le hb⟩ _ (hc 0)).1 hp.2.le)
    ((hδ s q ⟨ha.trans_lt hq.1, hq.2⟩ _ (hc 0)).2.1 hq.1.le)
    (fun x hx => hd' x ▸ (hδ s x (hpq hx) _ (hc 0)).2.2)
    (fun x hx h => hd' x ▸ mul_ne_zero hδ₀ (hcut' x hx ((hzero x).1 h)).2)
  replace h₀ := (hzero x₀).1 h₀
  have hgap : A.InGap 0 s x₀ := by
    have h₁ := (hcut' x₀ hx₀ h₀).1
    exact ⟨not_le.1 fun h => h₁ (mem_iUnion.2 ⟨0, hp.1.le.trans hx₀.1, h⟩),
      not_le.1 fun h => h₁ (mem_iUnion.2 ⟨1, h, hx₀.2.trans hq.2.le⟩)⟩
  let K := deriv (φ s) x₀ * (1 + x₀ ^ 2)
  have hK : 0 < ((δ : ℤ) : ℝ) * K := by
    have h₁ := (hδ s x₀ (hpq hx₀) _ (hc 0)).2.2
    have h₂ := (hcut' x₀ hx₀ h₀).2
    rw [← mul_assoc]
    exact mul_pos (lt_of_le_of_ne h₁ (mul_ne_zero hδ₀ h₂).symm) (by positivity)
  have hK₀ : K ≠ 0 := fun h => by simp [h] at hK
  -- the points over the centre
  have pt : ∀ (x : σ.M) (_ : x.1.2.1 = c), ∀ v ∈ verticalSpace σ.M x.1,
      x.1.1 = (fun _ => arctan x₀) ∧
        (M x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ v.2 =
          Function.update v.2 0 (((ε : ℤ) : ℝ) * (v.2 0 / K)) := by
    intro x hx v hv
    obtain ⟨-, y, u, hy, h₁, h₂, -, h₃, h₄⟩ := (hM' _).1 ⟨x, v, hv, rfl⟩
    have hs : x.1.2.2 = s := Subsingleton.elim _ _
    change A.InGap 0 x.1.2.2 y at hy
    change x.1.2.1 0 = φ x.1.2.2 y + 1 / 2 at h₂
    change v.2 0 = deriv (φ x.1.2.2) y * ((1 + y ^ 2) * u) at h₃
    rw [hs] at hy h₂ h₃
    rw [hx] at h₂
    obtain rfl := huniq y ⟨⟨hp.2.le.trans hy.1.le, hy.2.le.trans hq.1.le⟩, (hzero y).2 h₂.symm⟩
    refine ⟨extendZero_injective 1 h₁, ?_⟩
    rw [h₃, ← mul_assoc, mul_div_cancel_left₀ u hK₀]
    exact congrArg (fun e : TotalSpace _ _ => WithLp.ofLp e.2) h₄
  obtain ⟨x₁, v₁, -, hz⟩ := (hM' (((extendZero 1 fun _ => arctan x₀, c, s),
    extendZero 1 fun _ => 0, 0), ⟨PUnit.unit, WithLp.toLp 2 (Function.update 0 0
      (((ε : ℤ) : ℝ) * 0))⟩)).2 ⟨hc, x₀, 0, hgap, rfl, h₀.symm, rfl, by simp, rfl⟩
  have hx₁ : x₁.1.2.1 = c := (congrArg (fun z => z.1.1.2.1) hz).symm
  have huniq' : ∀ x : σ.M, x.1.2.1 = c → x = x₁ := fun x hx => Subtype.ext (Prod.ext
    ((pt x hx 0 (zero_mem _)).1.trans (pt x₁ hx₁ 0 (zero_mem _)).1.symm)
      (Prod.ext (hx.trans hx₁.symm) (Subsingleton.elim _ _)))
  have hdet : (M x₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      diagonal fun i => if i = 0 then ((ε : ℤ) : ℝ) / K else 1 := by
    refine mulVec_injective (funext fun w => ?_)
    obtain ⟨v, rfl⟩ := (boxEquiv σ.toPBordSimplex x₁).surjective w
    refine (pt x₁ hx₁ v.1 v.2).2.trans (funext fun i => ?_)
    rw [mulVec_diagonal]
    by_cases hi : i = 0
    · subst hi
      rw [Function.update_self, if_pos rfl, mul_div_assoc', div_mul_eq_mul_div]
      rfl
    · rw [Function.update_of_ne hi, if_neg hi, one_mul]
      rfl
  have : Nonempty {x : σ.M // x.1.2.1 = c} := ⟨⟨x₁, hx₁⟩⟩
  refine Eq.trans (congrArg SSet.π₀.mk ?_) ((π₀_mk_object σ.toPBordSimplex M (c := c) hc
    (q := unitBox x₁.1.1 (M x₁)) rfl (funext fun _ => ((Set.iUnion_congr fun x => ?_).trans
      (Set.iUnion_const _)).symm)).trans (π₀_mk_unitBox x₁.1.1 ?_))
  · refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact (hM.trans hG).symm
  · exact congrArg (fun y : σ.M => strand (extendZero 1 y.1.1) (M y)) (huniq' x.1 x.2)
  · have hε : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by exact_mod_cast Int.units_coe_mul_self ε
    have h₁ : ((ε : ℤ) : ℝ) * ((δ : ℤ) : ℝ) * (((ε : ℤ) : ℝ) / K) = ((δ : ℤ) : ℝ) * K / K ^ 2 := by
      field_simp
      linear_combination hε
    rw [hdet, det_diagonal, Fin.prod_univ_succ]
    simpa [h₁] using div_pos hK (by positivity)

/-- **Rising and falling functions as points.** The cell of the delooping given by the sign `ε` and
a planar function that rises, for `δ = 1`, or falls, for `δ = -1`, is joined by a path to the point
of the sign `ε δ`. -/
theorem π₀_mk_planarCurves (ε δ : ℤˣ) (P : PlanarSimplex 1 0 0)
    (hδ : ∀ s, ∀ z ∈ planarBox P.I P.J s,
      (z.1 ≤ P.I.b 0 s → ((δ : ℤ) : ℝ) * (P.φ s z.1 + 1 / 2 - z.2) < 0) ∧
      (P.I.a 1 s ≤ z.1 → 0 < ((δ : ℤ) : ℝ) * (P.φ s z.1 + 1 / 2 - z.2)) ∧
      0 ≤ ((δ : ℤ) : ℝ) * deriv (P.φ s) z.1) :
    SSet.π₀.mk (X := (((deloopingSpace (PBordFrGamma (n + 1) (n + 1))).cells 1) _⦋1⦌) _⦋0⦌)
        (((planarCurves n ε).app (op (⦋1⦌, ⦋0⦌))).app (op ⦋0⦌) P) =
      SSet.π₀.mk (deloopingArrow (PBordFrGamma (n + 1) (n + 1))
        (PBordFrGamma.signedPoint (n + 1) (ε * δ))) := by
  let k : Fin (n + 1) → SimplexCategory := fun i =>
    (cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋0⦌) i.succ
  have hk : ∀ i, k i = ⦋0⦌ := fun i => by
    simp only [k, cellIndexFunctor, Functor.pi'_obj, Fin.val_succ]
    split_ifs <;> first | rfl | omega
  let e : zeroIndex (n + 1) ⟶ k := fun i => eqToHom (hk i).symm
  have he : toZero k ≫ e = 𝟙 k := funext fun i => by
    have : ∀ f g : k i ⟶ k i, f = g := by
      rw [hk i]
      exact SimplexCategory.isTerminalZero.hom_ext
    exact this _ _
  let T : (((PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)).obj (op k)) _⦋0⦌ :=
    curveTuple ε (isCurve n (K := (⦋1⦌, ⦋0⦌)) P)
  let D := (PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)
  have h₁ : SSet.π₀.mk ((D.map e.op).app (op ⦋0⦌) T) =
      SSet.π₀.mk (PBordFrGamma.signedPoint (n + 1) (ε * δ)) := by
    refine (congrArg SSet.π₀.mk (curveTuple_reindex (k' := fun _ => 0) ε
      (isCurve n (K := (⦋1⦌, ⦋0⦌)) P) fun i => (e i).toOrderHom)).trans
        (π₀_mk_curveTuple _ ε δ fun s x hx y hy => ?_)
    have h₀ : (e 0).toOrderHom 0 = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ _ _
    change y ∈ Ioo (P.J.a ((e 0).toOrderHom 0) s) (P.J.b ((e 0).toOrderHom 0) s) at hy
    rw [h₀] at hy
    exact hδ s (x, y) ⟨hx, hy⟩
  have h₂ : T = (D.map (toZero k).op).app (op ⦋0⦌) ((D.map e.op).app (op ⦋0⦌) T) := by
    have h₃ := D.map_comp e.op (toZero k).op
    rw [← op_comp, he, op_id, CategoryTheory.Functor.map_id] at h₃
    exact congrArg (fun t => t.app (op ⦋0⦌) T) h₃
  refine (congrArg SSet.π₀.mk h₂).trans ((SSet.mapπ₀_mk _ _).symm.trans ?_)
  exact (congrArg (SSet.mapπ₀ (D.map (toZero k).op)) h₁).trans (SSet.mapπ₀_mk _ _)

end HigherBord.DualPoint
