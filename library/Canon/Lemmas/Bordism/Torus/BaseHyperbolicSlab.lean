/-
The slabs on the hyperboloid.
-/
import Canon.Lemmas.Bordism.Torus.BaseHyperbolicSheet

/-!
# The slabs on the hyperboloid

On `B` times the hyperboloid, with coordinates `(x, y, z)`, the function `x` or `y` and the
height `z`, cut at `±20`, give an invertible 2-morphism for the structures whose sheets continue
to planes, when the waist and the circles in these planes are invertible.
The bowl replaces the height: below it there are a regular slab and the birth of an annulus,
which is a birth on `B × S¹ × ℝ`; above it lie the two sheets.

## Main definitions

* `HigherBord.Torus.annulusMap`, `HigherBord.Torus.annulusProj`: the product with `S¹ × ℝ` and
  the hyperboloid.
* `HigherBord.Torus.waistStr`: the structure on the product with `S¹ × ℝ`.
* `HigherBord.Torus.HyperInvertible`: the waist and the circles of the sheets are invertible.

## Main results

* `HigherBord.Torus.invVert_cell_slab`: the slabs are invertible.
-/

noncomputable section

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
  FurtherTheorems.TorusCircles
open scoped ContDiff

namespace HigherBord.Torus

variable {κ : Type} {a : κ → ℕ}

/-- The point of the hyperboloid over a point of the circle and the height `y`. -/
def annulusMap (q : LineSpace (sphereDims a 1)) : SolidSpace a :=
  (fun i => q.1 (some i),
    ![√(1 + q.2 ^ 2) * q.1 none (0 : Fin 2), q.2, √(1 + q.2 ^ 2) * q.1 none (1 : Fin 2)])

/-- The direction in the plane of `(x, z)` and the height `y`. -/
def annulusProj (v : SolidSpace a) : LineSpace (sphereDims a 1) :=
  (fun o => match o with
    | none => (√(1 + v.2 1 ^ 2))⁻¹ • (sheetProj v).2
    | some i => v.1 i, v.2 1)

/-- The squared radius on the image of the annulus. -/
theorem sumSq_sheetProj_annulusMap {q : LineSpace (sphereDims a 1)}
    (hq : q.1 ∈ sphereProd (sphereDims a 1)) :
    sumSq (sheetProj (annulusMap q)).2 = 1 + q.2 ^ 2 := by
  have h : q.1 none (0 : Fin 2) ^ 2 + q.1 none (1 : Fin 2) ^ 2 = 1 :=
    (sumSq_two _).symm.trans (hq none)
  rw [sumSq_two]
  show (√(1 + q.2 ^ 2) * q.1 none (0 : Fin 2)) ^ 2 +
    (√(1 + q.2 ^ 2) * q.1 none (1 : Fin 2)) ^ 2 = _
  rw [mul_pow, mul_pow, ← mul_add, h, mul_one, Real.sq_sqrt (by positivity)]

/-- On the hyperboloid the squared radius is `1 + y²`. -/
theorem sumSq_sheetProj {v : SolidSpace a} (hv : v ∈ hyperboloid a) :
    sumSq (sheetProj v).2 = 1 + v.2 1 ^ 2 := by
  have h : v.2 0 ^ 2 + v.2 2 ^ 2 - v.2 1 ^ 2 = 1 := hv.2
  rw [sumSq_two]
  show v.2 0 ^ 2 + v.2 2 ^ 2 = _
  linarith

theorem annulusMap_mem {q : LineSpace (sphereDims a 1)}
    (hq : q.1 ∈ sphereProd (sphereDims a 1)) : annulusMap q ∈ hyperboloid a := by
  refine ⟨fun i => hq (some i), ?_⟩
  have h := sumSq_sheetProj_annulusMap hq
  rw [sumSq_two] at h
  show (annulusMap q).2 0 ^ 2 + (annulusMap q).2 2 ^ 2 - q.2 ^ 2 = 1
  linarith [show (sheetProj (annulusMap q)).2 0 = (annulusMap q).2 0 from rfl,
    show (sheetProj (annulusMap q)).2 1 ^ 2 = (annulusMap q).2 2 ^ 2 from rfl,
    show (sheetProj (annulusMap q)).2 0 ^ 2 = (annulusMap q).2 0 ^ 2 from rfl]

theorem annulusProj_mem {v : SolidSpace a} (hv : v ∈ hyperboloid a) :
    (annulusProj v).1 ∈ sphereProd (sphereDims a 1) := by
  rintro (_ | i)
  · show sumSq ((√(1 + v.2 1 ^ 2))⁻¹ • (sheetProj v).2) = 1
    rw [sumSq_smul, sumSq_sheetProj hv, inv_pow, Real.sq_sqrt (by positivity),
      inv_mul_cancel₀ (by positivity)]
  · exact hv.1 i

theorem annulusProj_annulusMap (q : LineSpace (sphereDims a 1)) :
    annulusProj (annulusMap q) = q := by
  refine Prod.ext (funext fun o => ?_) rfl
  rcases o with _ | i
  · have hne : √(1 + q.2 ^ 2) ≠ 0 := by positivity
    refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · show (√(1 + q.2 ^ 2))⁻¹ * (√(1 + q.2 ^ 2) * q.1 none (0 : Fin 2)) = q.1 none (0 : Fin 2)
      rw [inv_mul_cancel_left₀ hne]
    · show (√(1 + q.2 ^ 2))⁻¹ * (√(1 + q.2 ^ 2) * q.1 none (1 : Fin 2)) = q.1 none (1 : Fin 2)
      rw [inv_mul_cancel_left₀ hne]
  · rfl

theorem annulusMap_annulusProj (v : SolidSpace a) : annulusMap (annulusProj v) = v := by
  have hne : √(1 + v.2 1 ^ 2) ≠ 0 := by positivity
  refine Prod.ext rfl (funext fun j => ?_)
  fin_cases j
  · show √(1 + v.2 1 ^ 2) * ((√(1 + v.2 1 ^ 2))⁻¹ * v.2 0) = v.2 0
    rw [mul_inv_cancel_left₀ hne]
  · rfl
  · show √(1 + v.2 1 ^ 2) * ((√(1 + v.2 1 ^ 2))⁻¹ * v.2 2) = v.2 2
    rw [mul_inv_cancel_left₀ hne]

variable [Fintype κ]

theorem contDiff_annulusMap : ContDiff ℝ ∞ (annulusMap (a := a)) := by
  have hr : ContDiff ℝ ∞ fun q : LineSpace (sphereDims a 1) => √(1 + q.2 ^ 2) :=
    (contDiff_const.add (contDiff_snd.pow 2)).sqrt fun q => by positivity
  have hq : ∀ (o : Option κ), ContDiff ℝ ∞ fun q : LineSpace (sphereDims a 1) => q.1 o := fun o =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun o => Fin (sphereDims a 1 o + 1) → ℝ) o).comp
      (ContinuousLinearMap.fst ℝ _ ℝ)).contDiff (𝕜 := ℝ)
  refine (contDiff_pi.2 fun i => hq (some i)).prodMk (contDiff_pi.2 fun j => ?_)
  fin_cases j
  · exact hr.mul ((contDiff_apply ℝ ℝ (0 : Fin 2)).comp (hq none))
  · exact contDiff_snd
  · exact hr.mul ((contDiff_apply ℝ ℝ (1 : Fin 2)).comp (hq none))

theorem contDiff_annulusProj : ContDiff ℝ ∞ (annulusProj (a := a)) := by
  have hy : ContDiff ℝ ∞ fun v : SolidSpace a => v.2 1 :=
    (contDiff_apply ℝ ℝ (1 : Fin 3)).comp contDiff_snd
  refine (contDiff_pi.2 fun o => ?_).prodMk hy
  rcases o with _ | i
  · exact (((contDiff_const.add (hy.pow 2)).sqrt fun v => by positivity).inv
      fun v => by positivity).smul contDiff_sheetProj.snd
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun i : κ => Fin (a i + 1) → ℝ) i).comp
      (ContinuousLinearMap.fst ℝ _ (Fin 3 → ℝ))).contDiff (𝕜 := ℝ)

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n : ℕ}
  {K : StructuredSubset F E n (SolidSpace a)}

/-- A vector of space orthogonal to `(x, -y, z)` is tangent to the product with the hyperboloid. -/
theorem solid_mem_tangentSpace {v : SolidSpace a} (hv : v ∈ hyperboloid a) {w : Fin 3 → ℝ}
    (hw : v.2 0 * w 0 + v.2 2 * w 2 - v.2 1 * w 1 = 0) :
    ((0, w) : SolidSpace a) ∈ tangentSpace (hyperboloid a) v :=
  (mem_tangentSpace_hyperboloid hv).2
    ⟨fun _ => Finset.sum_eq_zero fun _ _ => mul_zero _, hw⟩

/-- **A bowl setting on the hyperboloid**, for `S = x` and for `S = y`. -/
theorem isBowlSetting_hyperboloid (hK : K.carrier = hyperboloid a) {i : Fin 3}
    (hi : i = 0 ∨ i = 1) : K.IsBowlSetting (fun v => v.2 i) (fun v => v.2 2)
      (fun v => sumSq (sheetProj v).2) := by
  have hp : ∀ j, ContDiff ℝ ∞ fun v : SolidSpace a => v.2 j := fun j =>
    (contDiff_apply ℝ ℝ j).comp contDiff_snd
  have hd : ∀ (v x : SolidSpace a) (j : Fin 3),
      fderiv ℝ (fun v : SolidSpace a => v.2 j) v x = x.2 j := fun v x j => by
    have h : HasFDerivAt (fun v : SolidSpace a => v.2 j) ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 3 => ℝ) j).comp (ContinuousLinearMap.snd ℝ _ _)) v :=
      (hasFDerivAt_apply (𝕜 := ℝ) j v.2).comp v hasFDerivAt_snd
    rw [h.fderiv]
    rfl
  have hr : ∀ v : SolidSpace a, sumSq (sheetProj v).2 = v.2 0 ^ 2 + v.2 2 ^ 2 := fun v =>
    sumSq_two _
  have hq : ∀ v ∈ K.carrier, v.2 0 ^ 2 + v.2 2 ^ 2 = 1 + v.2 1 ^ 2 :=
    fun v hv => (hr v).symm.trans (sumSq_sheetProj (hK ▸ hv))
  have ht : ∀ {v : SolidSpace a}, v ∈ K.carrier → ∀ {w : Fin 3 → ℝ},
      v.2 0 * w 0 + v.2 2 * w 2 - v.2 1 * w 1 = 0 →
        ((0, w) : SolidSpace a) ∈ tangentSpace K.carrier v := fun hv _ hw => by
    rw [hK] at hv ⊢
    exact solid_mem_tangentSpace hv hw
  refine ⟨hp i, hp 2, contDiff_sumSq.comp contDiff_sheetProj.snd,
    fun v _ => (hr v).symm ▸ le_add_of_nonneg_left (sq_nonneg _), ?_,
    fun v hv hS => ?_, fun v hv hz => ?_, fun v hv hu _ => ?_, fun v hv hS hz q => ?_⟩
  · rw [hK] at hq ⊢
    refine ((isCompact_sphereProd a).prod (isCompact_univ_pi fun _ : Fin 3 =>
      isCompact_Icc (a := -(2000 : ℝ)) (b := 2000))).of_isClosed_subset ?_ ?_
    · exact ((((isCompact_sphereProd a).isClosed.preimage continuous_fst).inter
        (isClosed_eq (contDiff_hyperForm.continuous.comp continuous_snd) continuous_const)).inter
        ((isClosed_le (hp i).continuous.abs continuous_const).inter
          (isClosed_le ((hp 2).continuous.pow 2) continuous_const)))
    · rintro v ⟨hv, hS, hz⟩
      refine ⟨hv.1, ?_⟩
      have h := hq v hv
      have hsum : v.2 0 ^ 2 + v.2 1 ^ 2 + v.2 2 ^ 2 ≤ 4000 := by
        obtain ⟨h₁, h₂⟩ := abs_le.1 hS
        rcases hi with rfl | rfl <;> nlinarith
      simp only [mem_univ_pi, mem_Icc]
      intro j
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      all_goals constructor <;>
        nlinarith [sq_nonneg (v.2 0), sq_nonneg (v.2 1), sq_nonneg (v.2 2)]
  · have h := hq v hv
    rw [hr]
    have hS' : 841 ≤ v.2 i ^ 2 := by nlinarith [sq_abs (v.2 i), abs_nonneg (v.2 i)]
    rcases hi with rfl | rfl <;> nlinarith [sq_nonneg (v.2 2)]
  · have h := hq v hv
    have hy : v.2 1 ≠ 0 := fun hy => by
      rw [hy] at h
      nlinarith [sq_abs (v.2 2), abs_nonneg (v.2 2), sq_nonneg (v.2 0)]
    refine ⟨(0, ![0, v.2 2 / v.2 1, 1]), ht hv ?_, by simp [hd]⟩
    simp only [Matrix.cons_val]
    field_simp
    ring
  · have h := hq v hv
    rw [hr, h] at hu
    have hy : v.2 1 ≠ 0 := fun hy => by rw [hy] at hu; norm_num at hu
    refine ⟨(0, ![v.2 0, (1 + v.2 1 ^ 2) / v.2 1, v.2 2]), ht hv ?_, ?_⟩
    · simp only [Matrix.cons_val]
      field_simp
      linear_combination h
    · have hf : (fun v : SolidSpace a => sumSq (sheetProj v).2) =
          fun v => v.2 0 ^ 2 + v.2 2 ^ 2 := funext hr
      have hD : HasFDerivAt (fun v : SolidSpace a => v.2 0 ^ 2 + v.2 2 ^ 2) _ v :=
        (((hp 0).differentiable (by simp) v).hasFDerivAt.pow 2).add
          (((hp 2).differentiable (by simp) v).hasFDerivAt.pow 2)
      rw [hf, hD.fderiv]
      simp [hd]
      nlinarith
  · obtain ⟨q₀, q₁⟩ := q
    have h := hq v hv
    have hS' : 841 ≤ v.2 i ^ 2 := by nlinarith [sq_abs (v.2 i), abs_nonneg (v.2 i)]
    have hz' : v.2 2 ^ 2 ≤ 441 := by nlinarith [sq_abs (v.2 2), abs_nonneg (v.2 2)]
    rcases hi with rfl | rfl
    · have hy : v.2 1 ≠ 0 := fun hy => by rw [hy] at h; nlinarith [sq_nonneg (v.2 2)]
      refine ⟨(0, ![q₀, (v.2 0 * q₀ + v.2 2 * q₁) / v.2 1, q₁]), ht hv ?_,
        by simp [hd], by simp [hd]⟩
      simp only [Matrix.cons_val]
      field_simp
      ring
    · have hx : v.2 0 ≠ 0 := fun hx => by rw [hx] at h; nlinarith
      refine ⟨(0, ![(v.2 1 * q₀ - v.2 2 * q₁) / v.2 0, q₀, q₁]), ht hv ?_,
        by simp [hd], by simp [hd]⟩
      simp only [Matrix.cons_val]
      field_simp
      ring

/-- **The structure on the product with a circle and a line** that the hyperboloid gives. -/
def waistStr (hn : n = ∑ i, a i + 2) (K : StructuredSubset F E n (SolidSpace a))
    (hK : K.carrier = hyperboloid a) : StructuredSubset F E n (LineSpace (sphereDims a 1)) :=
  K.pullChart (isSubmanifold_sphereDims_line hn) contDiff_annulusMap contDiff_annulusProj
    (O := univ) isOpen_univ (fun _ hq => hK ▸ annulusMap_mem hq.1.1)
    (fun q _ => annulusProj_annulusMap q) continuous_id (fun _ hq => ⟨hq, mem_univ _⟩)
    fun _ _ => rfl

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- The waist of the hyperboloid and the circles of its two sheets have invertible values. -/
structure HyperInvertible (Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj)
    (hn : n = ∑ i, a i + 2) (K : StructuredSubset F E n (SolidSpace a))
    (hK : K.carrier = hyperboloid a) : Prop where
  /-- The waist. -/
  waist : AxisInvertible Z (waistStr hn K hK)
  /-- The sheets. -/
  sheet : ∀ ε : ℝ, ε ^ 2 = 1 → ∃ (T : StructuredSubset F E n (PlaneSpace a))
    (hT : T.carrier = sphereProd a ×ˢ univ), IsPlaneSheet K ε T ∧ CircleInvertible Z hn T hT

/-- The case of invertible closed 1-morphisms for every structure. -/
theorem HasPlaneSheets.hyperInvertible (hC : IsSymmetricMonoidalComplete C)
    (hS : HasPlaneSheets K) (hP : ClosedInvertible Z (sphereDims a 1)) (hn : n = ∑ i, a i + 2)
    (hK : K.carrier = hyperboloid a) : HyperInvertible Z hn K hK :=
  ⟨hP.axisInvertible hC _ rfl, fun ε hε => (hS ε hε).imp fun T hT =>
    ⟨hT.1, hT.2, circleInvertible_of_closedInvertible hC hP hn T hT.1⟩⟩

/-- **The birth of the annulus**: the part of the lower bowl near the waist. -/
theorem invVert_waist (hC : IsSymmetricMonoidalComplete C) {hn : n = ∑ i, a i + 2}
    {hK : K.carrier = hyperboloid a} (hP : AxisInvertible Z (waistStr hn K hK)) {i : Fin 3}
    (hi : i = 0 ∨ i = 1)
    {U : Set (SolidSpace a)} (hU : IsOpen U) (hU' : U = {v | sumSq (sheetProj v).2 < 3})
    (h : (K.restrict U hU).Fits
      (pairMap (fun v => v.2 i) fun v => bowl (sumSq (sheetProj v).2) (v.2 2))
      (Cuts.around StructuredSubset.outerValues (Cuts.two (-20) (-8) (by norm_num))
        (show (0 : ℝ) < 1 / 2 by norm_num))) :
    InvVert C Z ((K.restrict U hU).cell _
      (contDiff_pairMap ((contDiff_apply ℝ ℝ i).comp contDiff_snd)
        (contDiff_bowl (contDiff_sumSq.comp contDiff_sheetProj.snd)
          ((contDiff_apply ℝ ℝ (2 : Fin 3)).comp contDiff_snd))) _ h) := by
  subst hU'
  have hmem : ∀ v, v ∈ hyperboloid a → v ∈ K.carrier := fun v hv => hK.symm ▸ hv
  set I := Cuts.around StructuredSubset.outerValues (Cuts.two (-20 : ℝ) (-8) (by norm_num))
    (show (0 : ℝ) < 1 / 2 by norm_num) with hI
  let c : Option κ → ℕ := sphereDims a 1
  let N' := waistStr hn K hK
  let s : LineSpace c → ℝ := fun q => (annulusMap q).2 i
  have hs : ContDiff ℝ ∞ s := (contDiff_apply ℝ ℝ i).comp contDiff_annulusMap.snd
  have hw : ContDiff ℝ ∞ fun q : LineSpace c => q.2 ^ 2 := contDiff_snd.pow 2
  have hsmall : ∀ q ∈ sphereProd c ×ˢ (univ : Set ℝ), q.2 ^ 2 ≤ 2 → |s q| ≤ 2 := fun q hq hq2 => by
    have h₁ := sumSq_sheetProj_annulusMap hq.1
    rw [sumSq_two] at h₁
    change (annulusMap q).2 0 ^ 2 + (annulusMap q).2 2 ^ 2 = _ at h₁
    rw [abs_le]
    rcases hi with rfl | rfl
    · show -2 ≤ (annulusMap q).2 0 ∧ (annulusMap q).2 0 ≤ 2
      constructor <;> nlinarith [sq_nonneg ((annulusMap q).2 2)]
    · show -2 ≤ q.2 ∧ q.2 ≤ 2
      constructor <;> nlinarith
  let f' : LineSpace c → Fin (1 + 1) → ℝ := pairMap s fun q => q.2 ^ 2 - 9
  have hf' : ContDiff ℝ ∞ f' := contDiff_pairMap hs (hw.sub contDiff_const)
  have hfd : N'.Fits f' I := by
    refine StructuredSubset.IsTame.fits ⟨?_, fun q hq ⟨j, hj⟩ => ?_, fun q hq ⟨j, hj⟩ => ?_⟩
      hs (hw.sub contDiff_const) (by norm_num)
    · exact N'.isCompact_setOf_mem_Icc hs.continuous (hw.sub contDiff_const).continuous
        (C := sphereProd c ×ˢ Icc (-2 : ℝ) 2) ((isCompact_sphereProd c).prod isCompact_Icc)
        (fun q hq => ⟨hq.1, mem_univ _⟩) fun q hq h₀ h₁ => ⟨hq.1, by
          have h₂ : q.2 ^ 2 - 9 ≤ -8 + 1 / 2 := h₁.2
          constructor <;> nlinarith⟩
    · have h₂ : q.2 ^ 2 - 9 ≤ -8 + 1 / 2 := hq.2.2.2
      obtain ⟨h₃, h₄⟩ := abs_le.1 (hsmall q hq.1 (by linarith))
      obtain ⟨h₀, h₁⟩ := abs_le.1 hj
      fin_cases j <;> simp at h₀ h₁ <;> linarith
    · obtain ⟨h₀, h₁⟩ := abs_le.1 hj
      fin_cases j
      · simp at h₀ h₁
        nlinarith
      · simp at h₀ h₁
        have hq2 : q.2 ≠ 0 := fun e => by rw [e] at h₀; norm_num at h₀
        refine ⟨(0, 1), (mem_tangentSpace_sphereProd hq.1.1).2
          fun _ => Finset.sum_eq_zero fun _ _ => mul_zero _, ?_⟩
        have hD : HasFDerivAt (fun q : LineSpace c => q.2 ^ 2 - 9) _ q :=
          ((hasFDerivAt_snd (𝕜 := ℝ)).pow 2).sub_const 9
        rw [hD.fderiv]
        simpa using hq2
  have hbox : ∀ q ∈ N'.carrier, I.InBox (f' q) → q ∈ {q | q.2 ^ 2 ≤ 3 / 2} := fun q _ hb => by
    obtain ⟨-, -, h₂⟩ := Cuts.inBox_around_iff.1 hb
    show q.2 ^ 2 ≤ 3 / 2
    linarith [show q.2 ^ 2 - 9 < -8 + 1 / 2 from h₂]
  have hO : IsOpen {q : LineSpace c | q.2 ^ 2 < 2} := isOpen_lt hw.continuous continuous_const
  have hfr : (N'.restrict _ hO).Fits f' I := hfd.restrict hO
    (isClosed_le hw.continuous continuous_const)
    (fun q (hq : q.2 ^ 2 ≤ 3 / 2) => show q.2 ^ 2 < 2 by linarith) hbox
  refine (invVert_congr hC (StructuredSubset.piZero_mk_cell_restrict_pullChart K
    (isSubmanifold_sphereDims_line hn) contDiff_annulusMap contDiff_annulusProj (O := univ)
    isOpen_univ
    (fun q hq => hmem _ (annulusMap_mem hq.1.1)) (fun q _ => annulusProj_annulusMap q) continuous_id
    (fun q hq => ⟨hq, mem_univ _⟩) (fun q _ => rfl) hO (fun q _ => rfl) hU
    (fun q hq => ⟨hmem _ (annulusMap_mem hq.1.1), ?_⟩)
    (fun v hv => ⟨⟨annulusProj_mem (hK ▸ hv.1), mem_univ _⟩, ?_⟩)
    (fun v _ => annulusMap_annulusProj v) _ hf' (fun q hq => ?_) h hfr)).1 ?_
  · show sumSq (sheetProj (annulusMap q)).2 < 3
    rw [sumSq_sheetProj_annulusMap hq.1.1]
    linarith [show q.2 ^ 2 < 2 from hq.2]
  · show v.2 1 ^ 2 < 2
    linarith [sumSq_sheetProj (hK ▸ hv.1 : v ∈ hyperboloid a),
      show sumSq (sheetProj v).2 < 3 from hv.2]
  · have hq2 : q.2 ^ 2 < 2 := hq.2
    refine funext (Fin.forall_fin_two.2 ⟨rfl, ?_⟩)
    show bowl (sumSq (sheetProj (annulusMap q)).2) _ = q.2 ^ 2 - 9
    rw [sumSq_sheetProj_annulusMap hq.1.1, bowl_of_le (by linarith)]
    ring
  change InvVert C Z ((N'.restrict _ hO).cell f' hf' I hfr)
  rw [N'.cell_restrict hf' hO hfd hfr fun q hq hb => show q.2 ^ 2 < 2 by
    linarith [show q.2 ^ 2 ≤ 3 / 2 from hbox q hq hb]]
  obtain ⟨hJ, e⟩ := N'.piZero_mk_cell_eq_of_affine hf' (I := I)
    (J := Cuts.around StructuredSubset.outerValues (Cuts.two (-11 : ℝ) 1 (by norm_num))
      (show (0 : ℝ) < 1 / 2 by norm_num)) (fun _ => 1) ![0, 9] (fun _ => one_pos)
    (Fin.forall_fin_two.2 ⟨fun j => ((one_mul _).symm.trans (add_zero _).symm),
      Fin.forall_fin_two.2 ⟨show (-11 : ℝ) - 1 / 2 = 1 * (-20 - 1 / 2) + 9 by norm_num,
        show (1 : ℝ) - 1 / 2 = 1 * (-8 - 1 / 2) + 9 by norm_num⟩⟩)
    (Fin.forall_fin_two.2 ⟨fun j => ((one_mul _).symm.trans (add_zero _).symm),
      Fin.forall_fin_two.2 ⟨show (-11 : ℝ) + 1 / 2 = 1 * (-20 + 1 / 2) + 9 by norm_num,
        show (1 : ℝ) + 1 / 2 = 1 * (-8 + 1 / 2) + 9 by norm_num⟩⟩)
    (g := pairMap s fun q => q.2 ^ 2) (contDiff_pairMap hs hw)
    (fun q => Fin.forall_fin_two.2 ⟨by simp [f', pairMap], by simp [f', pairMap]⟩) hfd
  refine (invVert_congr hC e).2 (invVert_cell_birth hC N' rfl hP hs ?_ ?_ (fun q hq hq2 => ?_) hJ)
  · show (-11 : ℝ) + 1 / 2 < 0
    norm_num
  · show (0 : ℝ) < 1 - 1 / 2
    norm_num
  · have h₂ : q.2 ^ 2 ≤ (1 : ℝ) + 1 / 2 := hq2
    obtain ⟨h₃, h₄⟩ := abs_le.1 (hsmall q hq (by linarith))
    exact ⟨show (-30 : ℝ) + 1 / 2 < s q by linarith, show s q < (30 : ℝ) - 1 / 2 by linarith⟩

/-- **The upper bowl on the hyperboloid**: its two sheets. -/
theorem invVert_sheets (hC : IsSymmetricMonoidalComplete C) {hn : n = ∑ i, a i + 2}
    {hK : K.carrier = hyperboloid a} (hP : HyperInvertible Z hn K hK) {i : Fin 3}
    (hi : i = 0 ∨ i = 1)
    (h : K.Fits
      (pairMap (fun v => v.2 i) fun v => bowl (sumSq (sheetProj v).2) (v.2 2))
      (Cuts.around StructuredSubset.outerValues (Cuts.two (-8) 20 (by norm_num))
        (show (0 : ℝ) < 1 / 2 by norm_num))) :
    InvVert C Z (K.cell _
      (contDiff_pairMap ((contDiff_apply ℝ ℝ i).comp contDiff_snd)
        (contDiff_bowl (contDiff_sumSq.comp contDiff_sheetProj.snd)
          ((contDiff_apply ℝ ℝ (2 : Fin 3)).comp contDiff_snd))) _ h) := by
  set I := Cuts.around StructuredSubset.outerValues (Cuts.two (-8 : ℝ) 20 (by norm_num))
    (show (0 : ℝ) < 1 / 2 by norm_num) with hI
  have hu : Continuous fun v : SolidSpace a => sumSq (sheetProj v).2 :=
    (contDiff_sumSq.comp contDiff_sheetProj.snd).continuous
  have hy : ∀ ε : ℝ, Continuous fun v : SolidSpace a => ε * v.2 1 := fun ε =>
    continuous_const.mul ((continuous_apply 1).comp continuous_snd)
  have hr : ∀ {r z : ℝ}, -8 - 1 / 2 < bowl r z → 3 / 2 ≤ r := fun {r z} hb => by
    by_contra hlt
    rw [bowl_of_le (by linarith)] at hb
    linarith
  have hU : ∀ ε : ℝ, IsOpen {v : SolidSpace a | 0 < ε * v.2 1 ∧ 7 / 5 < sumSq (sheetProj v).2} :=
    fun ε => (isOpen_lt continuous_const (hy ε)).inter (isOpen_lt continuous_const hu)
  have hin : ∀ v ∈ K.carrier,
      I.InBox (pairMap (fun v : SolidSpace a => v.2 i)
        (fun v => bowl (sumSq (sheetProj v).2) (v.2 2)) v) →
      3 / 2 ≤ sumSq (sheetProj v).2 ∧ 1 / 2 ≤ |v.2 1| := fun v hv hb => by
    obtain ⟨-, h₁, -⟩ := Cuts.inBox_around_iff.1 hb
    have h₂ : 3 / 2 ≤ sumSq (sheetProj v).2 := hr h₁
    refine ⟨h₂, ?_⟩
    rw [sumSq_sheetProj (hK ▸ hv : v ∈ hyperboloid a)] at h₂
    nlinarith [sq_abs (v.2 1), abs_nonneg (v.2 1)]
  have hres : ∀ {ε : ℝ}, ε ^ 2 = 1 → (K.restrict _ (hU ε)).Fits
      (pairMap (fun v => v.2 i) fun v => bowl (sumSq (sheetProj v).2) (v.2 2)) I := fun {ε} hε =>
    h.restrict_of_subset (hU ε)
      (K := {v | 1 / 2 ≤ ε * v.2 1 ∧ 3 / 2 ≤ sumSq (sheetProj v).2})
      ((isClosed_le continuous_const (hy ε)).inter (isClosed_le continuous_const hu))
      (fun v hv => ⟨lt_of_lt_of_le (by norm_num) hv.1, lt_of_lt_of_le (by norm_num) hv.2⟩)
      fun v hv hb => by
        obtain ⟨h₁, h₂⟩ := hin v hv.1 hb
        refine ⟨?_, h₁⟩
        have he : |ε| = 1 := by nlinarith [sq_abs ε, abs_nonneg ε]
        rwa [← abs_of_pos hv.2.1, abs_mul, he, one_mul]
  have piece : ∀ {ε : ℝ} (hε : ε ^ 2 = 1), InvVert C Z
      ((K.restrict _ (hU ε)).cell _
        (contDiff_pairMap ((contDiff_apply ℝ ℝ i).comp contDiff_snd)
          (contDiff_bowl (contDiff_sumSq.comp contDiff_sheetProj.snd)
            ((contDiff_apply ℝ ℝ (2 : Fin 3)).comp contDiff_snd))) I (hres hε)) := by
    intro ε hε
    obtain ⟨T, hT, hKT, hTP⟩ := hP.sheet ε hε
    have B := isBowlSetting_sheet hT hε hi
    have hb' : ContDiff ℝ ∞ fun w : PlaneSpace a => bowl (sumSq w.2) (w.2 1) :=
      contDiff_bowl B.smooth_u B.smooth_z
    have hfit : T.Fits
        (pairMap (fun w => (sheetMap ε w).2 i) fun w => bowl (sumSq w.2) (w.2 1)) I := by
      have ht := B.isTame_bowl.comp B.smooth_S.continuous hb'.continuous OrderHom.id
        (SimplexCategory.δ (0 : Fin 3)).toOrderHom le_rfl
      rw [Cuts.three_comp_δ_zero] at ht
      exact ht.fits B.smooth_S hb' (by norm_num)
    have hO : IsOpen {w : PlaneSpace a | 7 / 5 < sumSq w.2} :=
      isOpen_lt continuous_const B.smooth_u.continuous
    have hbox : ∀ w ∈ T.carrier,
        I.InBox (pairMap (fun w : PlaneSpace a => (sheetMap ε w).2 i)
          (fun w => bowl (sumSq w.2) (w.2 1)) w) → w ∈ {w : PlaneSpace a | 3 / 2 ≤ sumSq w.2} :=
      fun w _ hb => by
        obtain ⟨-, h₁, -⟩ := Cuts.inBox_around_iff.1 hb
        exact hr (show -8 - 1 / 2 < bowl (sumSq w.2) (w.2 1) from h₁)
    have hfr := hfit.restrict hO (isClosed_le continuous_const B.smooth_u.continuous)
      (fun w (hw : 3 / 2 ≤ sumSq w.2) => show 7 / 5 < sumSq w.2 by linarith) hbox
    refine (invVert_congr hC (piZero_mk_cell_sheet_eq hK hT hε hKT _
      (contDiff_pairMap B.smooth_S hb')
      (fun w => ?_) hO rfl (hU ε) rfl hfr (hres hε))).1 ?_
    · refine funext (Fin.forall_fin_two.2 ⟨rfl, ?_⟩)
      show bowl (sumSq (sheetProj (sheetMap ε w)).2) _ = _
      rw [sheetProj_sheetMap]
      rfl
    · rw [T.cell_restrict _ hO hfit hfr
        fun w hw hb => show 7 / 5 < sumSq w.2 by
          linarith [show 3 / 2 ≤ sumSq w.2 from hbox w hw hb]]
      exact invVert_sheet_upper hC hTP hε hi hfit
  refine K.invVert_cell_of_two_pieces hC _ h (hU 1) (hU (-1))
    (Set.disjoint_left.2 fun v h₁ h₂ => by linarith [h₁.2.1, h₂.2.1])
    (fun v hv hb => ?_) (hres (one_pow 2)) (hres (by norm_num))
    (piece (one_pow 2)) (piece (by norm_num))
  obtain ⟨h₁, h₂⟩ := hin v hv hb
  rcases le_abs.1 h₂ with h₂ | h₂
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

/-- **The slabs on the hyperboloid are invertible**, for `S = x` and for `S = y`, when the waist and
the circles of the sheets are. -/
theorem invVert_cell_slab (hC : IsSymmetricMonoidalComplete C) {hn : n = ∑ i, a i + 2}
    {hK : K.carrier = hyperboloid a} (hP : HyperInvertible Z hn K hK) {i : Fin 3}
    (hi : i = 0 ∨ i = 1)
    (h : K.Fits (pairMap (fun v => v.2 i) fun v => v.2 2)
      (Cuts.around StructuredSubset.outerValues StructuredSubset.outerLevels
        (show (0 : ℝ) < 1 / 2 by norm_num))) :
    InvVert C Z (K.cell _
      (contDiff_pairMap ((contDiff_apply ℝ ℝ i).comp contDiff_snd)
        ((contDiff_apply ℝ ℝ (2 : Fin 3)).comp contDiff_snd)) _ h) :=
  (isBowlSetting_hyperboloid hK hi).invVert_height hC
    (fun h' => (isBowlSetting_hyperboloid hK hi).invVert_lower hC
      (fun hw => invVert_waist hC hP.waist hi _ rfl hw) h')
    fun h' => invVert_sheets hC hP hi h'

end HigherBord.Torus
