/-
Crossings of the curves of the standard diagram of the solid torus.
-/
import Canon.Lemmas.BorderedFloer.SolidTorus
import Canon.Lemmas.HeegaardFloer.AngleTorus
import Canon.Manifold3.PointedHeegaardDiagram

/-!
# Crossings on the inner torus of the standard decomposition

On the inner torus the two loops `u = 1` and `u v = 1` and the meridian `v = -1` meet in three
points, and at each of them a chart sends the curves through it to the axes of the plane.
-/

open Set Topology Metric

namespace BorderedFloer.SolidTorus

open HeegaardFloer (AngleTorus)

noncomputable section

/-- A point of the inner torus from a point of the product of two circles. -/
def innerPoint (q : Circle × Circle) : Space :=
  polar ⟨1, zero_le_one, one_le_two⟩ q.1 q.2

theorem innerPoint_mem (q : Circle × Circle) : innerPoint q ∈ collar ∩ core := by
  simp [innerPoint, collar, core, norm_polar]

/-- The inner torus as a product of two circles. -/
def innerTorus : (collar ∩ core : Set Space) ≃ₜ Circle × Circle where
  toFun p := (⟨(p.1.1 : ℂ), mem_sphere_zero_iff_norm.2 (le_antisymm p.2.2 p.2.1)⟩, p.1.2)
  invFun q := ⟨innerPoint q, innerPoint_mem q⟩
  left_inv p := Subtype.ext (Prod.ext (Subtype.ext (by simp [innerPoint, polar])) rfl)
  right_inv q := Prod.ext (Circle.ext (by simp [innerPoint, polar])) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := Continuous.subtype_mk
    (continuous_polar continuous_const continuous_fst continuous_snd) innerPoint_mem

theorem innerPoint_innerTorus (p : (collar ∩ core : Set Space)) :
    innerPoint (innerTorus p) = p :=
  congrArg Subtype.val (innerTorus.symm_apply_apply p)

theorem innerPoint_mem_range_annulus (q : Circle × Circle) (s : Fin 2) :
    innerPoint q ∈ range (fun u => annulus s (u, 0)) ↔
      if s = 0 then q.1 = 1 else q.1 * q.2 = 1 := by
  have h1 : radius 0 = ⟨1, zero_le_one, one_le_two⟩ := Subtype.ext (by simp [radius])
  fin_cases s <;>
    simp only [mem_range, annulus, innerPoint, h1, Fin.zero_eta, Fin.mk_one, if_true, one_ne_zero,
      if_false, polar_eq_iff (r := ⟨1, zero_le_one, one_le_two⟩) one_pos, true_and]
  · exact ⟨fun ⟨_, h, _⟩ => h.symm, fun h => ⟨_, h.symm, rfl⟩⟩
  · exact ⟨fun ⟨u, hu, hv⟩ => by rw [← hu, ← hv, mul_inv_cancel],
      fun h => ⟨_, rfl, (eq_inv_of_mul_eq_one_right h).symm⟩⟩

theorem innerPoint_mem_range_meridian (q : Circle × Circle) :
    innerPoint q ∈ range meridian ↔ q.2 = -1 := by
  simp only [mem_range, meridian, innerPoint,
    polar_eq_iff (r := ⟨1, zero_le_one, one_le_two⟩) one_pos, true_and]
  exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨_, rfl, h.symm⟩⟩

theorem arg_coe_eq_zero_iff {u : Circle} : ((u : ℂ)).arg = 0 ↔ u = 1 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  rw [← Circle.exp_arg u, h, Circle.exp_zero]

variable {M : Type*} [TopologicalSpace M] {J : Space → M}

/-- Two circle coordinates of the torus give a chart at their common base point in which the
sets where they take the base values are the two axes. -/
theorem exists_chart (hJ : IsEmbedding J) (e : (collar ∩ core : Set Space) ≃ₜ Circle × Circle)
    (W : Set (Circle × Circle)) (hW : IsOpen W) {S A B : Set M} (hS : S = J '' (collar ∩ core))
    {p : (collar ∩ core : Set Space)} {a b : Circle} (hp : e p = (a, b)) (hpW : (a, b) ∈ W)
    (hA : ∀ x, e x ∈ W → (J x ∈ A ↔ (e x).2 = b))
    (hB : ∀ x, e x ∈ W → (J x ∈ B ↔ (e x).1 = a)) :
    ∃ c : OpenPartialHomeomorph S ℂ, Manifold3.IsCrossingChart S A B (J p) c := by
  subst hS
  let φ : Circle × Circle ≃ₜ AngleTorus := Homeomorph.refl _
  let t : OpenPartialHomeomorph (Circle × Circle) ℂ :=
    (φ.toOpenPartialHomeomorph.trans (AngleTorus.chart (AngleTorus.mk a b))).restrOpen W hW
  let k : J '' (collar ∩ core) ≃ₜ Circle × Circle := (hJ.homeomorphImage _).symm.trans e
  have hk : ∀ x : (collar ∩ core : Set Space), k ⟨J x, x, x.2, rfl⟩ = e x := fun x => by
    have : (hJ.homeomorphImage _).symm ⟨J x, x, x.2, rfl⟩ = x :=
      (Homeomorph.symm_apply_eq _).2 (Subtype.ext rfl)
    simp [k, this]
  have ht : ∀ q : Circle × Circle, t q = AngleTorus.chart (AngleTorus.mk a b) (φ q) := fun _ => rfl
  have him : ∀ q : Circle × Circle, ((t q).re = 0 ↔ q.1 = a) ∧ ((t q).im = 0 ↔ q.2 = b) := by
    intro q
    rw [ht, AngleTorus.chart_apply]
    simp only [AngleTorus.angleChart_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add, arg_coe_eq_zero_iff]
    exact ⟨div_eq_one, div_eq_one⟩
  let c₀ := k.toOpenPartialHomeomorph.trans t
  have hmem : (⟨J p, p, p.2, rfl⟩ : J '' (collar ∩ core)) ∈ c₀.source := by
    refine ⟨trivial, ?_⟩
    show k ⟨J p, _⟩ ∈ t.source
    rw [hk, hp]
    exact ⟨⟨trivial, AngleTorus.self_mem_angleChart_source _,
      AngleTorus.self_mem_angleChart_source _⟩, hpW⟩
  have hc0 : c₀ ⟨J p, p, p.2, rfl⟩ = 0 := by
    show t (k ⟨J p, _⟩) = 0
    rw [hk, hp]
    exact Complex.ext ((him _).1.2 rfl) ((him _).2.2 rfl)
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.1 c₀.open_target 0 (hc0 ▸ c₀.map_source hmem)
  let sc : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ ((ε⁻¹ : ℝ) : ℂ) (by exact_mod_cast (inv_ne_zero hε.ne'))
  let c₁ := c₀.transHomeomorph sc
  have hsub : ball (0 : ℂ) 1 ⊆ c₁.target := fun z hz => by
    refine hball ?_
    show sc.symm z ∈ ball (0 : ℂ) ε
    rw [mem_ball_zero_iff] at hz ⊢
    have hs : sc.symm z = (ε : ℂ) * z := by
      simp [sc, Homeomorph.mulLeft₀, hε.le]
    rw [hs, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
    exact mul_lt_of_lt_one_right hε hz
  refine ⟨(c₁.symm.restrOpen (ball 0 1) isOpen_ball).symm,
    inter_eq_right.2 hsub, ?_, fun z hz => ?_⟩
  · show ((c₀.symm (sc.symm 0) : J '' (collar ∩ core)) : M) = J p
    rw [show sc.symm 0 = 0 by simp [sc, Homeomorph.mulLeft₀], ← hc0, c₀.left_inv hmem]
  · have key : ∀ x : (J '' (collar ∩ core) : Set M), x ∈ c₀.source →
        ((x : M) ∈ A ↔ (c₀ x).im = 0) ∧ ((x : M) ∈ B ↔ (c₀ x).re = 0) := by
      rintro ⟨_, x, hx, rfl⟩ hsrc
      have hxW : e ⟨x, hx⟩ ∈ W := hk ⟨x, hx⟩ ▸ hsrc.2.2
      show (J x ∈ A ↔ (t (k _)).im = 0) ∧ (J x ∈ B ↔ (t (k _)).re = 0)
      rw [hk ⟨x, hx⟩, (him _).1, (him _).2]
      exact ⟨hA ⟨x, hx⟩ hxW, hB ⟨x, hx⟩ hxW⟩
    have hw : sc.symm z ∈ c₀.target := hsub hz
    have hs : sc.symm z = (ε : ℂ) * z := by
      simp [sc, Homeomorph.mulLeft₀, hε.le]
    show (((c₀.symm (sc.symm z) : J '' (collar ∩ core)) : M) ∈ A ↔ _) ∧
      (((c₀.symm (sc.symm z) : J '' (collar ∩ core)) : M) ∈ B ↔ _)
    have := key _ (c₀.map_target hw)
    rw [c₀.right_inv hw] at this
    refine ⟨this.1.trans ?_, this.2.trans ?_⟩ <;> simp [hs, hε.ne']

/-- The torus in the coordinates `(u v, u)`. -/
def loopCoords : (collar ∩ core : Set Space) ≃ₜ Circle × Circle :=
  innerTorus.trans
    { toFun := fun q => (q.1 * q.2, q.1)
      invFun := fun q => (q.2, q.2⁻¹ * q.1)
      left_inv := fun q => Prod.ext rfl (inv_mul_cancel_left q.1 q.2)
      right_inv := fun q => Prod.ext (mul_inv_cancel_left q.2 q.1) rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- The torus in the coordinates `(v, u)`. -/
def swapCoords : (collar ∩ core : Set Space) ≃ₜ Circle × Circle :=
  innerTorus.trans (Homeomorph.prodComm Circle Circle)

/-- The torus in the coordinates `(v, u v)`. -/
def sumCoords : (collar ∩ core : Set Space) ≃ₜ Circle × Circle :=
  innerTorus.trans
    { toFun := fun q => (q.2, q.1 * q.2)
      invFun := fun q => (q.2 * q.1⁻¹, q.1)
      left_inv := fun q => Prod.ext (mul_inv_cancel_right q.1 q.2) rfl
      right_inv := fun q => Prod.ext rfl (inv_mul_cancel_right q.2 q.1)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- The curves of the standard diagram cross transversely: the two loops at their common point,
and the meridian crosses the loops at other points. -/
theorem exists_crossings (hJ : IsEmbedding J) {X : Set M} (hX : Disjoint X (range J)) :
    let S : Set M := (J '' collar ∪ X) ∩ J '' core
    let l : Fin 2 → Circle → M := fun s u => J (annulus s (u, 0))
    let A : Set M := (⋃ i : Fin 0, range (i.elim0 : Circle → M)) ∪ ⋃ s, range (l s)
    let B : Set M := ⋃ _j : Fin (0 + 1), range fun u => J (meridian u)
    (∃ c, Manifold3.IsCrossingChart S (range (l 0)) (range (l 1)) (l 0 1) c) ∧
    ∀ y ∈ A ∩ B, y ≠ l 0 1 ∧ ∃ c, Manifold3.IsCrossingChart S A B y c := by
  intro S l A B
  have hnot : ∀ x, J x ∉ X := fun x h => disjoint_right.1 hX (mem_range_self x) h
  have hS : S = J '' (collar ∩ core) := by
    rw [image_inter hJ.injective]
    refine subset_antisymm (fun y ⟨h, h'⟩ => ⟨h.resolve_right fun hy => ?_, h'⟩)
      fun y ⟨h, h'⟩ => ⟨Or.inl h, h'⟩
    obtain ⟨x, -, rfl⟩ := h'
    exact hnot x hy
  have hl : ∀ (x : (collar ∩ core : Set Space)) (s : Fin 2),
      J x ∈ range (l s) ↔
        if s = 0 then (innerTorus x).1 = 1 else (innerTorus x).1 * (innerTorus x).2 = 1 := by
    intro x s
    rw [← innerPoint_mem_range_annulus, innerPoint_innerTorus]
    simp [l, mem_range, hJ.injective.eq_iff]
  have hA : ∀ x : (collar ∩ core : Set Space), J x ∈ A ↔
      (innerTorus x).1 = 1 ∨ (innerTorus x).1 * (innerTorus x).2 = 1 := by
    intro x
    simp [A, Fin.exists_fin_two, hl]
  have hB : ∀ x : (collar ∩ core : Set Space), J x ∈ B ↔ (innerTorus x).2 = -1 := by
    intro x
    rw [← innerPoint_mem_range_meridian, innerPoint_innerTorus]
    simp [B, mem_range, hJ.injective.eq_iff]
  have h01 : l 0 1 = J (innerTorus.symm (1, 1)) := by
    have h1 : radius 0 = ⟨1, zero_le_one, one_le_two⟩ := Subtype.ext (by simp [radius])
    change J (annulus 0 (1, 0)) = J (innerPoint (1, 1))
    simp [annulus, h1, innerPoint]
  have hne : (-1 : Circle) ≠ 1 := fun h => by
    have h' := congrArg (fun z : Circle => (z : ℂ).re) h
    norm_num at h'
  refine ⟨?_, ?_⟩
  · rw [h01]
    refine exists_chart hJ loopCoords univ isOpen_univ hS (a := 1) (b := 1)
      (by simp [loopCoords]) trivial (fun x _ => (hl x 0).trans ?_) fun x _ => (hl x 1).trans ?_ <;>
      simp [loopCoords]
  · rintro y ⟨hyA, hyB⟩
    have hy : y ∈ J '' (collar ∩ core) := by
      obtain ⟨-, u, rfl⟩ := mem_iUnion.1 hyB
      exact ⟨_, ⟨by simp [meridian, collar, norm_polar], by simp [meridian, core, norm_polar]⟩, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hy
    have hb : (innerTorus ⟨x, hx⟩).2 = -1 := (hB ⟨x, hx⟩).1 hyB
    refine ⟨fun h => hne ?_, ?_⟩
    · rw [← hb, show (⟨x, hx⟩ : (collar ∩ core : Set Space)) = innerTorus.symm (1, 1) from
        Subtype.ext (hJ.injective (h.trans h01)), innerTorus.apply_symm_apply]
    · rcases (hA ⟨x, hx⟩).1 hyA with ha | ha
      · refine exists_chart hJ swapCoords {q | q.2 * q.1 ≠ 1}
          (isOpen_compl_singleton.preimage (continuous_snd.mul continuous_fst)) hS
          (a := -1) (b := 1) (p := ⟨x, hx⟩) (Prod.ext hb ha) (by simpa using hne)
          (fun z hz => (hA z).trans ?_) fun z _ => (hB z).trans (by simp [swapCoords])
        simp only [swapCoords, Homeomorph.trans_apply, Homeomorph.coe_prodComm, Prod.swap,
          mem_ofPred_eq] at hz ⊢
        exact or_iff_left hz
      · refine exists_chart hJ sumCoords {q | q.2 * q.1⁻¹ ≠ 1}
          (isOpen_compl_singleton.preimage (continuous_snd.mul continuous_fst.inv)) hS
          (a := -1) (b := 1) (p := ⟨x, hx⟩) (Prod.ext hb ha) ?_
          (fun z hz => (hA z).trans ?_) fun z _ => (hB z).trans (by simp [sumCoords])
        · show (1 : Circle) * (-1)⁻¹ ≠ 1
          rw [one_mul, ne_eq, inv_eq_one]
          exact hne
        · simp only [sumCoords, Homeomorph.trans_apply, Homeomorph.homeomorph_mk_coe,
            Equiv.coe_fn_mk, mem_ofPred_eq, mul_inv_cancel_right] at hz ⊢
          exact or_iff_right hz

end

end BorderedFloer.SolidTorus
