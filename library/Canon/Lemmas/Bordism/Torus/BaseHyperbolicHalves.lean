import Canon.Lemmas.Bordism.Torus.BaseHyperbolic
import Canon.Lemmas.Bordism.Torus.ComapHomotopy

/-!
# The halves of the hyperboloid

Over one of the halves `ε z > 0` the structure on the product with the hyperboloid corresponds,
up to a path, to a structure on the product with the plane of `(x, y)`: the one obtained by the
projection, composed for `ε = -1` with the reflection of the circle.

## Main definitions

* `HigherBord.Torus.IsHalf K M ε Φ`: over `ε z ≥ 1/2` the cells of `K` are those of `M` along the
  projection followed by `Φ`.
* `HigherBord.Torus.reflectStr`: a structure composed with the reflection of the circle.

## Main results

* `HigherBord.Torus.isHalf_hyperStr`: this correspondence of the cells.
-/

noncomputable section

open Bundle Set Function HigherCat HigherCat.TwoFold
open scoped ContDiff

namespace HigherBord.Torus

variable {κ : Type} [Fintype κ] {a : κ → ℕ}

section Chart

variable (Φ : PlaneSpace a ≃L[ℝ] PlaneSpace a)

/-- The square of the height of the hyperboloid over a point of the plane. -/
def halfDepth (z : PlaneSpace a) : ℝ := 1 + (Φ.symm z).2 1 ^ 2 - (Φ.symm z).2 0 ^ 2

/-- The point with height of sign `ε` over a point of the plane. -/
def halfSection (ε : ℝ) (z : PlaneSpace a) : SolidSpace a :=
  (z.1, ![(Φ.symm z).2 0, (Φ.symm z).2 1, ε * √(liftPos (halfDepth Φ z))])

/-- The squared height is smooth. -/
theorem contDiff_halfDepth : ContDiff ℝ ∞ (halfDepth Φ) := by
  have : ∀ j, ContDiff ℝ ∞ fun z : PlaneSpace a => (Φ.symm z).2 j := fun j =>
    (contDiff_apply ℝ ℝ j).comp (contDiff_snd.comp Φ.symm.contDiff)
  exact (contDiff_const.add ((this 1).pow 2)).sub ((this 0).pow 2)

/-- The point over the plane depends smoothly on it. -/
theorem contDiff_halfSection (ε : ℝ) : ContDiff ℝ ∞ (halfSection Φ ε) := by
  refine contDiff_fst.prodMk (contDiff_pi.2 fun j => ?_)
  have hj : ∀ j, ContDiff ℝ ∞ fun z : PlaneSpace a => (Φ.symm z).2 j := fun j =>
    (contDiff_apply ℝ ℝ j).comp (contDiff_snd.comp Φ.symm.contDiff)
  fin_cases j
  · exact hj 0
  · exact hj 1
  · exact contDiff_const.mul (contDiff_sqrt_liftPos.comp (contDiff_halfDepth Φ))

omit [Fintype κ] in
/-- Over the image of a point of the hyperboloid the squared height is its own. -/
theorem halfDepth_hyperProj {v : SolidSpace a} (hv : hyperForm v.2 = 1) :
    halfDepth Φ (Φ (hyperProj a v)) = v.2 2 ^ 2 := by
  have h : v.2 0 ^ 2 + v.2 2 ^ 2 - v.2 1 ^ 2 = 1 := hv
  simp only [halfDepth, ContinuousLinearEquiv.symm_apply_apply, hyperProj_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

omit [Fintype κ] in
/-- Where the squared height is over `1/8` the point lies on the hyperboloid, on the half of sign
`ε`. -/
theorem halfSection_spec {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {z : PlaneSpace a}
    (hz : 1 / 8 ≤ halfDepth Φ z) :
    hyperForm (halfSection Φ ε z).2 = 1 ∧ 0 < ε * (halfSection Φ ε z).2 2 ∧
      (halfSection Φ ε z).2 2 ^ 2 = halfDepth Φ z := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hsq : (halfSection Φ ε z).2 2 ^ 2 = halfDepth Φ z := by
    show (ε * √(liftPos (halfDepth Φ z))) ^ 2 = halfDepth Φ z
    rw [mul_pow, hε2, one_mul, liftPos_of_le hz,
      Real.sq_sqrt ((by norm_num : (0 : ℝ) ≤ 1 / 8).trans hz)]
  refine ⟨?_, ?_, hsq⟩
  · show (Φ.symm z).2 0 ^ 2 + (halfSection Φ ε z).2 2 ^ 2 - (Φ.symm z).2 1 ^ 2 = 1
    rw [hsq, halfDepth]
    ring
  · show 0 < ε * (ε * √(liftPos (halfDepth Φ z)))
    rw [← mul_assoc, ← sq, hε2, one_mul]
    exact Real.sqrt_pos.2 (liftPos_pos _)

omit [Fintype κ] in
/-- The projection takes the point back. -/
theorem hyperProj_halfSection (hΦ : ∀ z, (Φ z).1 = z.1) (ε : ℝ) (z : PlaneSpace a) :
    Φ (hyperProj a (halfSection Φ ε z)) = z := by
  have : hyperProj a (halfSection Φ ε z) = Φ.symm z := by
    refine Prod.ext ((show (halfSection Φ ε z).1 = z.1 from rfl).trans ?_)
      (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    · rw [← hΦ (Φ.symm z), Φ.apply_symm_apply]
    all_goals simp [halfSection, hyperProj_apply]
  rw [this, Φ.apply_symm_apply]

omit [Fintype κ] in
/-- Away from height `0` a point of a half is the point over its image. -/
theorem halfSection_hyperProj (hΦ : ∀ z, (Φ z).1 = z.1) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {v : SolidSpace a} (hv : hyperForm v.2 = 1) (hpos : 0 < ε * v.2 2)
    (hz : 1 / 8 ≤ v.2 2 ^ 2) : halfSection Φ ε (Φ (hyperProj a v)) = v := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hc : √(v.2 2 ^ 2) = ε * v.2 2 := by
    rw [Real.sqrt_sq_eq_abs, ← abs_of_pos hpos, abs_mul]
    rcases hε with rfl | rfl <;> simp
  refine Prod.ext ((hΦ _).trans (by rw [hyperProj_apply])) (funext fun j => ?_)
  fin_cases j
  · simp [halfSection, hyperProj_apply]
  · simp [halfSection, hyperProj_apply]
  · show ε * √(liftPos (halfDepth Φ (Φ (hyperProj a v)))) = v.2 2
    rw [halfDepth_hyperProj Φ hv, liftPos_of_le hz, hc, ← mul_assoc, ← sq, hε2, one_mul]

end Chart

variable [DecidableEq κ] {i₀ : κ}

/-- The reflection of the circle direction at a point. -/
def circleReflect (i₀ : κ) (v : PlaneSpace a) : PlaneSpace a →L[ℝ] PlaneSpace a :=
  ContinuousLinearMap.id ℝ _ - (2 : ℝ) •
    ((circleComp i₀ v.1).comp (ContinuousLinearMap.fst ℝ _ _)).smulRight
      ((circleField i₀ v.1, 0) : PlaneSpace a)

omit [Fintype κ] in
/-- The reflection in coordinates. -/
theorem circleReflect_apply (v u : PlaneSpace a) : circleReflect i₀ v u =
    (u.1 - (2 * circleComp i₀ v.1 u.1) • circleField i₀ v.1, u.2) := by
  refine Prod.ext ?_ ?_ <;> simp [circleReflect, smul_smul]

omit [Fintype κ] in
/-- The reflection is an involution. -/
theorem circleReflect_circleReflect (ha : a i₀ = 1) {v : PlaneSpace a} (hv : v.1 ∈ sphereProd a)
    (u : PlaneSpace a) : circleReflect i₀ v (circleReflect i₀ v u) = u := by
  rw [circleReflect_apply, circleReflect_apply]
  refine Prod.ext ?_ rfl
  simp only [map_sub, map_smul, circleComp_circleField ha hv, smul_eq_mul, mul_one]
  module

/-- The reflection keeps the tangent spaces. -/
theorem circleReflect_mem (ha : a i₀ = 1) {v : PlaneSpace a}
    (hv : v ∈ sphereProd a ×ˢ (univ : Set (Fin (1 + 1) → ℝ))) {u : PlaneSpace a}
    (hu : u ∈ tangentSpace (sphereProd a ×ˢ univ) v) :
    circleReflect i₀ v u ∈ tangentSpace (sphereProd a ×ˢ univ) v := by
  rw [circleReflect_apply]
  refine (mem_tangentSpace_sphereProd hv.1).2 fun i => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
    mul_left_comm (v.1 i _), ← Finset.mul_sum, sum_mul_circleField ha, mul_zero, sub_zero]
  exact (mem_tangentSpace_sphereProd hv.1).1 hu i

omit [Fintype κ] in
/-- The reflection depends continuously on the point. -/
theorem continuous_circleReflect [Finite κ] : Continuous (circleReflect (a := a) i₀) := by
  have := Fintype.ofFinite κ
  have hx : Continuous fun v : PlaneSpace a => v.1 := continuous_fst
  have hsr := (ContinuousLinearMap.smulRightL ℝ (PlaneSpace a) (PlaneSpace a)).continuous₂
  have hf : Continuous fun v : PlaneSpace a => ((circleField i₀ v.1, 0) : PlaneSpace a) :=
    ((circleField i₀).continuous.comp hx).prodMk continuous_const
  have hc := ((continuous_circleComp (a := a) i₀).comp hx).clm_comp
    (continuous_const (y := ContinuousLinearMap.fst ℝ ((i : κ) → Fin (a i + 1) → ℝ)
      (Fin (1 + 1) → ℝ)))
  exact continuous_const.sub ((hsr.comp (hc.prodMk hf)).const_smul (2 : ℝ))

omit [Fintype κ] in
/-- At time `1` the linear maps are the projection, followed for `ε = -1` by the reflection. -/
theorem hyperLift_one (ε : ℝ) (v u : SolidSpace a) :
    hyperLift i₀ ε 1 v u =
      ((hyperProj a u).1 + ((ε - 1) * circleComp i₀ v.1 u.1) • circleField i₀ v.1,
        (hyperProj a u).2) := by
  rw [hyperLift_apply, hyperProj_apply]
  simp

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n : ℕ}

/-- A structure on the product with the plane composed with the reflection of the circle. -/
def reflectStr (ha : a i₀ = 1) (N : StructuredSubset F E n (PlaneSpace a))
    (hN : N.carrier = sphereProd a ×ˢ univ) : StructuredSubset F E n (PlaneSpace a) :=
  N.comap N.isSubmanifold (g := id) (L := circleReflect i₀) (fun _ hv => hv)
    (fun v hv u hu => by
      rw [hN] at hv hu ⊢
      exact circleReflect_mem ha hv hu)
    (fun v hv u _ h => by
      rw [← circleReflect_circleReflect ha (hN ▸ hv : v ∈ sphereProd a ×ˢ univ).1 u, h, map_zero])
    continuousOn_id continuous_circleReflect.continuousOn

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- Over `ε z ≥ 1/2` the cells of `K` are, up to paths, those of `M` along the projection to the
plane of `(x, y)` followed by the linear change `Φ` of coordinates. -/
def IsHalf (K : StructuredSubset F E n (SolidSpace a)) (M : StructuredSubset F E n (PlaneSpace a))
    (ε : ℝ) (Φ : PlaneSpace a ≃L[ℝ] PlaneSpace a) : Prop :=
  ∀ (p q : ℕ) (f : SolidSpace a → Fin (1 + 1) → ℝ) (hf : ContDiff ℝ ∞ f)
    (f' : PlaneSpace a → Fin (1 + 1) → ℝ) (hf' : ContDiff ℝ ∞ f'),
    (∀ v ∈ hyperboloid a, 0 < ε * v.2 2 → 1 / 8 < v.2 2 ^ 2 → f' (Φ (hyperProj a v)) = f v) →
    ∀ (I : Cuts p q) (h : K.Fits f I) (h' : M.Fits f' I),
      (∀ v ∈ hyperboloid a, I.InBox (f v) → 1 / 2 ≤ ε * v.2 2) →
      (∀ z ∈ M.carrier, I.InBox (f' z) → 1 / 4 ≤ 1 + (Φ.symm z).2 1 ^ 2 - (Φ.symm z).2 0 ^ 2) →
        SSet.π₀.mk (K.cell f hf I h) = SSet.π₀.mk (M.cell f' hf' I h')

/-- **The halves of the hyperboloid**: over `ε z ≥ 1/2` the cells correspond to cells of a
structure on the product with the plane that agrees, along a linear change `Φ` of coordinates,
with the end of the path of linear maps. -/
theorem isHalf_hyperStr (ha : a i₀ = 1) (hn : n = ∑ i, a i + 2)
    (N : StructuredSubset F E n (PlaneSpace a)) (hN : N.carrier = sphereProd a ×ˢ univ)
    (N' : StructuredSubset F E n (PlaneSpace a)) (hN' : N'.carrier = sphereProd a ×ˢ univ)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (Φ : PlaneSpace a ≃L[ℝ] PlaneSpace a)
    (hΦ : ∀ z, (Φ z).1 = z.1)
    (hstr : ∀ (v : SolidSpace a) (u : SolidSpace a) (h : hyperProj a v ∈ N.carrier)
      (hu : hyperLift i₀ ε 1 v u ∈ tangentSpace N.carrier (hyperProj a v))
      (h' : Φ (hyperProj a v) ∈ N'.carrier)
      (hu' : Φ (hyperProj a u) ∈ tangentSpace N'.carrier (Φ (hyperProj a v))),
      N'.total ⟨_, h'⟩ ⟨_, hu'⟩ = N.total ⟨_, h⟩ ⟨_, hu⟩) :
    IsHalf (hyperStr (i₀ := i₀) ha hn N hN) N' ε Φ := by
  intro a' b' f hf f' hf' hff' I h h' hbox hbox'
  let d : PlaneSpace a → ℝ := halfDepth Φ
  have hd : ContDiff ℝ ∞ d := contDiff_halfDepth Φ
  let O : Set (SolidSpace a) := {v | 0 < ε * v.2 2 ∧ 1 / 8 < v.2 2 ^ 2}
  let O' : Set (PlaneSpace a) := {z | 1 / 8 < d z}
  have hz : Continuous fun v : SolidSpace a => v.2 2 :=
    (continuous_apply 2).comp continuous_snd
  have hO : IsOpen O := (isOpen_lt continuous_const (hz.const_mul ε)).inter
    (isOpen_lt continuous_const (hz.pow 2))
  have hO' : IsOpen O' := isOpen_lt continuous_const hd.continuous
  let g : SolidSpace a → PlaneSpace a := fun v => Φ (hyperProj a v)
  let k : PlaneSpace a → SolidSpace a := halfSection Φ ε
  have hg : ContDiff ℝ ∞ g := Φ.contDiff.comp (hyperProj a).contDiff
  have hk : ContDiff ℝ ∞ k := contDiff_halfSection Φ ε
  have hgM : MapsTo g (hyperboloid a ∩ O) (N'.carrier ∩ O') := fun v hv => by
    refine ⟨hN' ▸ ⟨?_, mem_univ _⟩, ?_⟩
    · rw [hΦ, hyperProj_apply]
      exact hv.1.1
    · show 1 / 8 < halfDepth Φ (Φ (hyperProj a v))
      rw [halfDepth_hyperProj Φ hv.1.2]
      exact hv.2.2
  have hkM : MapsTo k (N'.carrier ∩ O') (hyperboloid a ∩ O) := fun z hz => by
    obtain ⟨h₁, h₂, h₃⟩ := halfSection_spec Φ hε hz.2.le
    exact ⟨⟨(hN' ▸ hz.1 : z ∈ sphereProd a ×ˢ univ).1, h₁⟩, h₂, h₃.symm ▸ hz.2⟩
  have hkg : LeftInvOn k g (hyperboloid a ∩ O) := fun v hv =>
    halfSection_hyperProj Φ hΦ hε hv.1.2 hv.2.1 hv.2.2.le
  have hgk : LeftInvOn g k (N'.carrier ∩ O') := fun z _ => hyperProj_halfSection Φ hΦ ε z
  have hK : IsClosed {v : SolidSpace a | 1 / 2 ≤ ε * v.2 2} :=
    isClosed_le continuous_const (hz.const_mul ε)
  have hcont : Continuous fun z : (hyperboloid a ∩ O : Set (SolidSpace a)) × Icc (0 : ℝ) 1 =>
      hyperLift i₀ ε (z.2 : ℝ) (z.1 : SolidSpace a) := by
    have := Continuous.comp (continuous_hyperLift (a := a) (i₀ := i₀) ε)
      (((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst)) :
        Continuous fun z : (hyperboloid a ∩ O : Set (SolidSpace a)) × Icc (0 : ℝ) 1 =>
          ((z.2 : ℝ), (z.1 : SolidSpace a)))
    exact this
  refine N.piZero_mk_cell_comap_chart (isSubmanifold_hyperboloid hn) _ _ _ _ _ hO
    (L := hyperLift i₀ ε) hcont
    (fun v _ => ContinuousLinearMap.ext fun u => by simp [hyperLift_apply])
    (fun p _ v hv u hu => hN ▸ hyperLift_mem ha ε p hv.1 hu)
    (fun p hp v hv u hu h0 => hyperLift_eq_zero ha hp hv.1 (Or.inr hv.2.1) hu h0)
    N' hO' hg hk hgM hkM hkg hgk (fun v u hv hu hv' hu' _ _ => ?_) hf hf'
    (fun v hv => hff' v hv.1 hv.2.1 hv.2.2) h h' hK
    (fun v (hv : 1 / 2 ≤ ε * v.2 2) => ⟨by linarith, by
      rcases hε with rfl | rfl <;> nlinarith⟩) hbox (K' := {z | 1 / 4 ≤ d z})
    (isClosed_le continuous_const hd.continuous)
    (fun z (hz : 1 / 4 ≤ d z) => show 1 / 8 < d z by linarith) hbox'
  have hd' : fderiv ℝ g v u = Φ (hyperProj a u) := by
    rw [show fderiv ℝ g v = (Φ : PlaneSpace a →L[ℝ] PlaneSpace a).comp (hyperProj a) from
      ((Φ : PlaneSpace a →L[ℝ] PlaneSpace a).comp (hyperProj a)).hasFDerivAt.fderiv]
    rfl
  exact (N'.total_congr rfl hd').trans (hstr v u hv hu hv' (hd' ▸ hu'))

end HigherBord.Torus
