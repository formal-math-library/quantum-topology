import Canon.Lemmas.Bordism.Torus.BaseHyperbolicHalves
import Canon.Lemmas.Bordism.Torus.BaseHyperbolicSlab
import Canon.Lemmas.Bordism.Torus.BaseSaddleCuts

/-!
# The saddles from the hyperboloid

Cut at height `0` the slabs of the hyperboloid with `S = x` and with `S = y` are vertical
composites, and a given saddle over `B × ℝ²` is the lower half of one and the upper half of
another, for suitable structures.  As both composites are invertible, so is the saddle; hence so
are the objects `B × ℝ²`, if `B` has a circle factor.

## Main results

* `HigherBord.Torus.invVert_saddle_of_hyperboloids`: one saddle, from two structures on the
  hyperboloid with halves given by it.
* `HigherBord.Torus.saddleInvertible_of_closedInvertible`: the saddles.
* `HigherBord.Torus.objectInvertible_of_closedInvertible`: the objects.
-/

noncomputable section

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff

namespace HigherBord.Torus

variable {κ : Type} [Fintype κ] {a : κ → ℕ}

/-- The exchange of the two coordinates of the plane. -/
def planeSwap (a : κ → ℕ) : PlaneSpace a ≃L[ℝ] PlaneSpace a :=
  (ContinuousLinearEquiv.refl ℝ ((i : κ) → Fin (a i + 1) → ℝ)).prodCongr
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (1 + 1) => ℝ) (Equiv.swap 0 1))

omit [Fintype κ] in
/-- The exchange in coordinates. -/
theorem planeSwap_apply (v : PlaneSpace a) : planeSwap a v = (v.1, ![v.2 1, v.2 0]) := by
  refine Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;>
    simp [planeSwap, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft_apply]

omit [Fintype κ] in
/-- The exchange is its own inverse. -/
theorem planeSwap_symm_apply (v : PlaneSpace a) :
    (planeSwap a).symm v = (v.1, ![v.2 1, v.2 0]) := by
  refine (planeSwap a).injective ?_
  rw [(planeSwap a).apply_symm_apply, planeSwap_apply]
  exact Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n : ℕ}

/-- A structure on the product with the plane with the two coordinates exchanged. -/
def swapStr (N : StructuredSubset F E n (PlaneSpace a))
    (hN : N.carrier = sphereProd a ×ˢ univ) : StructuredSubset F E n (PlaneSpace a) :=
  N.comap N.isSubmanifold (g := planeSwap a) (L := fun _ => (planeSwap a : _ →L[ℝ] _))
    (fun v hv => by
      rw [hN] at hv ⊢
      rw [planeSwap_apply]
      exact ⟨hv.1, mem_univ _⟩)
    (fun v hv u hu => by
      rw [hN] at hv hu ⊢
      rw [ContinuousLinearEquiv.coe_coe, planeSwap_apply, planeSwap_apply]
      exact (mem_tangentSpace_sphereProd (z := ((v.1, ![v.2 1, v.2 0]) : PlaneSpace a)) hv.1).2
        ((mem_tangentSpace_sphereProd (u := u) hv.1).1 hu))
    (fun v _ u _ h => (planeSwap a).injective (h.trans (map_zero _).symm))
    (planeSwap a).continuous.continuousOn continuousOn_const

variable {K : StructuredSubset F E n (SolidSpace a)} {i : Fin 3}

/-- Away from the levels `±1` the height is regular on the product with the hyperboloid. -/
theorem isSubmersiveAt_height (hK : K.carrier = hyperboloid a) {v : SolidSpace a}
    (hv : v ∈ K.carrier) (hz : v.2 2 ^ 2 ≠ 1) :
    K.IsSubmersiveAt (fun w : SolidSpace a => w.2 2) v := by
  have hv' : v ∈ hyperboloid a := hK ▸ hv
  rw [StructuredSubset.IsSubmersiveAt, hK]
  have hd : ∀ x : SolidSpace a, fderiv ℝ (fun w : SolidSpace a => w.2 2) v x = x.2 2 := fun x => by
    rw [show fderiv ℝ (fun w : SolidSpace a => w.2 2) v = _ from
      ((hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) v.2).comp v hasFDerivAt_snd :
        HasFDerivAt (fun w : SolidSpace a => w.2 2) _ v).fderiv]
    rfl
  have hq : v.2 0 ^ 2 + v.2 2 ^ 2 - v.2 1 ^ 2 = 1 := hv'.2
  by_cases hy : v.2 1 = 0
  · have hx : v.2 0 ≠ 0 := fun hx => hz (by rw [hx, hy] at hq; linarith)
    refine ⟨(0, ![-(v.2 2 / v.2 0), 0, 1]), solid_mem_tangentSpace hv' ?_, by simp [hd]⟩
    simp only [Matrix.cons_val]
    field_simp
    ring
  · refine ⟨(0, ![0, v.2 2 / v.2 1, 1]), solid_mem_tangentSpace hv' ?_, by simp [hd]⟩
    simp only [Matrix.cons_val]
    field_simp
    ring

/-- Cuts of the height away from `±1` give cells. -/
theorem isTame_hyperboloid (hK : K.carrier = hyperboloid a) (hi : i = 0 ∨ i = 1) {b : ℕ}
    {y : Fin (b + 1) →o ℝ} {δ : ℝ}
    (hδ : δ ≤ 1 / 2) (hy₀ : -20 ≤ y 0) (hy₁ : y (Fin.last b) ≤ 20)
    (hy : ∀ j w, |w - y j| ≤ δ → w ^ 2 ≠ 1) :
    K.IsTame (fun v : SolidSpace a => v.2 i) (fun v => v.2 2)
      StructuredSubset.outerValues y δ := by
  have B := isBowlSetting_hyperboloid hK hi
  have hb : ∀ v, v ∈ K.closedBox (fun v : SolidSpace a => v.2 i)
      (fun v => v.2 2) StructuredSubset.outerValues y δ →
      v ∈ K.carrier ∧ |v.2 i| ≤ 31 ∧ |v.2 2| ≤ 21 := by
    rintro v ⟨hv, ⟨a₁, a₂⟩, b₁, b₂⟩
    replace a₁ : (-30 : ℝ) - δ ≤ v.2 i := a₁
    replace a₂ : v.2 i ≤ (30 : ℝ) + δ := a₂
    exact ⟨hv, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  refine ⟨K.isCompact_setOf_mem_Icc B.smooth_S.continuous
    B.smooth_z.continuous B.isCompact (fun v hv => hv.1) fun v hv h₀ h₁ => ?_,
    fun v hv ⟨j, hj⟩ => ?_, fun v hv ⟨j, hj⟩ => isSubmersiveAt_height hK hv.1 (hy j _ hj)⟩
  · obtain ⟨-, hS, hz⟩ := hb v ⟨hv, h₀, h₁⟩
    exact ⟨hv, hS, by nlinarith [sq_abs (v.2 2), abs_nonneg (v.2 2)]⟩
  · obtain ⟨hv', -, hz⟩ := hb v hv
    refine B.jointly v hv' ?_ hz
    obtain ⟨h₁, h₂⟩ := abs_le.1 hj
    fin_cases j <;> simp at h₁ h₂ <;> rw [le_abs]
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- **A half of a slab of the hyperboloid is a saddle**: `ε = -1` below with `S = x`, `ε = 1`
above with `S = y`. -/
theorem piZero_mk_cell_eq_saddle (hK : K.carrier = hyperboloid a)
    (M : StructuredSubset F E n (PlaneSpace a))
    (hM : M.carrier = sphereProd a ×ˢ univ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hi : i = 0 ∨ i = 1)
    (Φ : PlaneSpace a ≃L[ℝ] PlaneSpace a)
    (hΦi : ∀ v : SolidSpace a, (Φ (hyperProj a v)).2 0 = v.2 i)
    (hΦd : ∀ q : PlaneSpace a,
      1 + (Φ.symm q).2 1 ^ 2 - (Φ.symm q).2 0 ^ 2 = heightSq ε q.2)
    (hhalf : IsHalf K M ε Φ)
    {y : Fin (1 + 1) →o ℝ} (hy : y = Cuts.two (min 0 (20 * ε)) (max 0 (20 * ε)) min_le_max)
    (h : K.Fits (pairMap (fun v => v.2 i) fun v => v.2 2)
      (Cuts.around StructuredSubset.outerValues y (show (0 : ℝ) < 1 / 2 by norm_num)))
    (h' : M.Fits (planeMap (fun x _ => x) saddleFun ∘ Prod.snd) Cuts.saddleSlab) :
    SSet.π₀.mk (K.cell (pairMap (fun v => v.2 i) fun v => v.2 2)
      (contDiff_pairMap ((contDiff_apply ℝ ℝ i).comp contDiff_snd)
        ((contDiff_apply ℝ ℝ (2 : Fin 3)).comp contDiff_snd)) _ h) =
      SSet.π₀.mk (M.cell _ ((contDiff_planeMap_cupFun_apply 0).comp contDiff_snd) _ h') := by
  subst hy
  have hs : ContDiff ℝ ∞ fun v : SolidSpace a => v.2 i :=
    (contDiff_apply ℝ ℝ i).comp contDiff_snd
  have ht : ContDiff ℝ ∞ fun v : SolidSpace a => v.2 2 :=
    (contDiff_apply ℝ ℝ (2 : Fin 3)).comp contDiff_snd
  have B := isBowlSetting_hyperboloid hK hi
  -- the cut moves away from `0`
  have htame := isTame_hyperboloid hK hi
    (y := halfLevels ε) (δ := 1 / 5) (by norm_num)
    (by rcases hε with rfl | rfl <;> norm_num [halfLevels])
    (by rcases hε with rfl | rfl <;> norm_num [halfLevels])
    (fun j w hw hw1 => by
      obtain ⟨h₁, h₂⟩ := abs_le.1 hw
      rcases hε with rfl | rfl <;> fin_cases j <;> norm_num [halfLevels] at h₁ h₂ <;> nlinarith)
  have e₁ := K.piZero_mk_cell_pairMap_eq hs ht hs ht _ _ h
    (htame.fits hs ht (by norm_num)) B.isCompact (fun v hv => hv.1) fun p hp v hv hsv htv => by
      simp only [← add_mul, sub_add_cancel, one_mul, Cuts.two_zero, Cuts.two_last] at hsv htv ⊢
      have h₁ := htv.1
      have h₂ := htv.2
      have hz : |v.2 2| ≤ 21 := by
        rw [abs_le]
        rcases hε with rfl | rfl <;> norm_num [halfLevels] at h₁ h₂ <;> constructor <;>
          linarith [hp.1, hp.2]
      have hS : |v.2 i| ≤ 31 := abs_le.2 ⟨by linarith [hsv.1, hp.1], by linarith [hsv.2, hp.1]⟩
      refine ⟨⟨hv, hS, by nlinarith [sq_abs (v.2 2), abs_nonneg (v.2 2)]⟩, fun j hj => ?_,
        fun j hj => isSubmersiveAt_height hK hv fun hz1 => ?_⟩
      · refine B.jointly v hv ?_ hz
        obtain ⟨h₃, h₄⟩ := abs_le.1 hj
        fin_cases j <;> simp at h₃ h₄ <;> rw [le_abs]
        · exact Or.inr (by linarith [hp.1, hp.2])
        · exact Or.inl (by linarith [hp.1, hp.2])
      · obtain ⟨h₃, h₄⟩ := abs_le.1 hj
        rcases hε with rfl | rfl <;> fin_cases j <;> norm_num [halfLevels] at h₃ h₄ <;>
          nlinarith [hp.1, hp.2]
  refine e₁.trans ?_
  -- over the half the slab is one of the height on the plane
  have hbox' : ∀ q : PlaneSpace a,
      (Cuts.around StructuredSubset.outerValues (halfLevels ε)
        (show (0 : ℝ) < 1 / 5 by norm_num)).InBox
        (pairMap (fun w : PlaneSpace a => w.2 0) (fun w => heightFun ε w.2) q) →
      |q.2 0| ≤ 31 ∧ 1 / 4 < heightSq ε q.2 ∧ heightSq ε q.2 < 440 := fun q hq => by
    obtain ⟨⟨hx₀, hx₁⟩, hy₀, hy₁⟩ := Cuts.inBox_around_iff.1 hq
    simp [pairMap] at hx₀ hx₁ hy₀ hy₁
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · by_contra hle
      have h4 := heightFun_le_half (not_lt.1 hle)
      rw [heightFun] at hy₀ hy₁
      rcases hε with rfl | rfl <;> norm_num [halfLevels] at hy₀ hy₁ <;> linarith
    · by_contra hge
      rw [heightFun_of_le ε (by linarith)] at hy₀ hy₁
      have : 209 / 10 ≤ √(heightSq ε q.2) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]
        linarith
      rcases hε with rfl | rfl <;> norm_num [halfLevels] at hy₀ hy₁ <;> linarith
  have hfit : M.Fits (pairMap (fun v : PlaneSpace a => v.2 0) fun v => heightFun ε v.2)
      (Cuts.around StructuredSubset.outerValues (halfLevels ε)
        (show (0 : ℝ) < 1 / 5 by norm_num)) := by
    have hs' : ContDiff ℝ ∞ fun v : PlaneSpace a => v.2 0 :=
      (contDiff_apply ℝ ℝ (0 : Fin (1 + 1))).comp contDiff_snd
    have ht' : ContDiff ℝ ∞ fun v : PlaneSpace a => heightFun ε v.2 :=
      (contDiff_heightFun ε).comp contDiff_snd
    refine ⟨⟨sphereProd a ×ˢ univ.pi fun _ : Fin (1 + 1) => Icc (-(100 : ℝ)) 100,
      fun v hv => hM ▸ ⟨hv.1, mem_univ _⟩,
      (isCompact_sphereProd a).prod (isCompact_univ_pi fun _ => isCompact_Icc), fun v hv hb => ?_⟩,
      StructuredSubset.transversal_around hs' ht' (by norm_num) (fun v hv hb ⟨j, hj⟩ => ?_)
        fun v hv hb ⟨j, hj⟩ => ?_⟩
    all_goals
      obtain ⟨hx, hd, hd'⟩ := hbox' v hb
      have hd2 : heightSq ε v.2 = 1 + ε * (v.2 0 ^ 2 - v.2 1 ^ 2) := rfl
    · refine ⟨(hM ▸ hv : v ∈ sphereProd a ×ˢ univ).1, fun j _ => ?_⟩
      obtain ⟨hx0, hx1⟩ := abs_le.1 hx
      obtain rfl | rfl : j = 0 ∨ j = 1 := by
        rcases j with ⟨_ | _ | j, hj⟩
        exacts [Or.inl rfl, Or.inr rfl, absurd hj (by omega)]
      · exact ⟨by linarith, by linarith⟩
      · rcases hε with rfl | rfl <;> constructor <;> nlinarith
    all_goals
      obtain ⟨c, hc, hdp⟩ := exists_fderiv_height_lerp (by rcases hε with rfl | rfl <;> norm_num :
        ε ^ 2 = 1) (p := 0) ⟨le_rfl, zero_le_one⟩ (show 1 / 8 < heightSq ε v.2 by linarith)
      simp only [sub_zero, zero_mul, one_mul, add_zero] at hdp
      obtain ⟨hj', hsub⟩ := submersive_plane M hM (contDiff_heightFun ε) hv hc hdp
      obtain ⟨h₁, h₂⟩ := abs_le.1 hj
    · refine hj' fun hy => ?_
      rw [hy] at hd2
      fin_cases j <;> simp at h₁ h₂ <;> rcases hε with rfl | rfl <;> nlinarith
    · refine hsub fun hv0 => ?_
      have hd1 : heightSq ε v.2 = 1 := by rw [hd2, hv0]; simp
      rw [heightFun_of_le ε (by linarith), hd1, Real.sqrt_one] at h₁ h₂
      rcases hε with rfl | rfl <;> fin_cases j <;> revert h₁ h₂ <;>
        norm_num [halfLevels]
  refine (hhalf _ _ _ _ _ _ (fun v hv hpos hz => ?_)
    _ _ hfit (fun v hv hb => ?_) fun q hq hb => ?_).trans
    (piZero_mk_cell_height_eq_saddle M hM hε hfit h')
  · have hd : heightSq ε (Φ (hyperProj a v)).2 = v.2 2 ^ 2 := by
      rw [← hΦd, ContinuousLinearEquiv.symm_apply_apply, hyperProj_apply]
      have hq : v.2 0 ^ 2 + v.2 2 ^ 2 - v.2 1 ^ 2 = 1 := hv.2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    refine funext (Fin.forall_fin_two.2 ⟨hΦi v, ?_⟩)
    show heightFun ε (Φ (hyperProj a v)).2 = v.2 2
    rw [heightFun_of_le ε (by linarith), hd, Real.sqrt_sq_eq_abs]
    rcases hε with rfl | rfl
    · rw [abs_of_pos (by linarith), one_mul]
    · rw [abs_of_neg (by linarith)]
      ring
  · obtain ⟨-, hy₀, hy₁⟩ := Cuts.inBox_around_iff.1 hb
    simp [pairMap] at hy₀ hy₁
    rcases hε with rfl | rfl <;> norm_num [halfLevels] at hy₀ hy₁ <;> linarith
  · rw [hΦd]
    exact (hbox' q hb).2.1.le

/-- **A saddle is invertible** when it is the lower half, with `S = x`, and the upper half, with
`S = y`, of structures on the hyperboloid whose waist and whose circles are invertible. -/
theorem invVert_saddle_of_hyperboloids (hC : IsSymmetricMonoidalComplete C)
    {hn : n = ∑ i, a i + 2} (M : StructuredSubset F E n (PlaneSpace a))
    (hM : M.carrier = sphereProd a ×ˢ univ) {R W : StructuredSubset F E n (SolidSpace a)}
    {hR : R.carrier = hyperboloid a} {hW : W.carrier = hyperboloid a}
    (hRi : HyperInvertible Z hn R hR) (hWi : HyperInvertible Z hn W hW)
    (hRh : IsHalf R M (-1) (ContinuousLinearEquiv.refl ℝ _)) (hWh : IsHalf W M 1 (planeSwap a))
    (hs : M.Fits (planeMap (fun x _ => x) saddleFun ∘ Prod.snd) Cuts.saddleSlab) :
    InvVert C Z (M.cell _ ((contDiff_planeMap_cupFun_apply 0).comp contDiff_snd) _ hs) := by
  let hz : (0 : ℝ) < 1 / 2 := by norm_num
  let ys : Fin (2 + 1) →o ℝ := Cuts.three (-20) 0 20 (by norm_num) (by norm_num)
  have htame : ∀ (K : StructuredSubset F E n (SolidSpace a)) (hK : K.carrier = hyperboloid a)
      {i : Fin 3}, i = 0 ∨ i = 1 →
      K.IsTame (fun v : SolidSpace a => v.2 i) (fun v => v.2 2)
        StructuredSubset.outerValues ys (1 / 2) := fun K hK i hi =>
    isTame_hyperboloid hK hi le_rfl (by simp [ys, Cuts.three]) (by simp [ys, Cuts.three])
      fun j w hw => by
        obtain ⟨h₁, h₂⟩ := abs_le.1 hw
        intro hw1
        fin_cases j <;> simp [ys, Cuts.three] at h₁ h₂ <;> nlinarith
  have hs' : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : SolidSpace a => v.2 i := fun i =>
    (contDiff_apply ℝ ℝ i).comp contDiff_snd
  let T : ∀ (K : StructuredSubset F E n (SolidSpace a)) (hK : K.carrier = hyperboloid a)
      {i : Fin 3}, i = 0 ∨ i = 1 → Cell (PBordStrGamma F E n (1 + 1)) 1 1 2 := fun K hK i hi =>
    K.cell _ (contDiff_pairMap (hs' i) (hs' 2)) _ ((htame K hK hi).fits (hs' i) (hs' 2) hz)
  have hface : ∀ (K : StructuredSubset F E n (SolidSpace a)) (hK : K.carrier = hyperboloid a)
      {i : Fin 3} (hi : i = 0 ∨ i = 1) (j : Fin 3),
      ∃ h, (T K hK hi).vertFace j = K.cell _
        (contDiff_pairMap (hs' i) (hs' 2)) (Cuts.around StructuredSubset.outerValues
          (ys.comp (SimplexCategory.δ j).toOrderHom) hz) h := fun K hK i hi j =>
    have e : (Cuts.around StructuredSubset.outerValues ys hz).select (𝟙 _) (SimplexCategory.δ j) =
        Cuts.around StructuredSubset.outerValues (ys.comp (SimplexCategory.δ j).toOrderHom) hz :=
      Cuts.select_around _ _
    ⟨e ▸ ((htame K hK hi).fits (hs' i) (hs' 2) hz).select _ _,
      (K.reindex_cell _ ((htame K hK hi).fits (hs' i) (hs' 2) hz) _ _).trans
        (K.cell_congr _ _ rfl e)⟩
  have hmid : ∀ (K : StructuredSubset F E n (SolidSpace a)) (hK : K.carrier = hyperboloid a),
      HyperInvertible Z hn K hK → ∀ {i : Fin 3} (hi : i = 0 ∨ i = 1),
        InvVert C Z ((T K hK hi).vertFace 1) := fun K hK hKi i hi => by
    obtain ⟨h, e⟩ := hface K hK hi 1
    rw [e]
    simp only [ys, Cuts.three_comp_δ_one]
    exact invVert_cell_slab hC hKi hi _
  have e₀ : ((T _ hR (Or.inl rfl : (0 : Fin 3) = 0 ∨ _)).vertFace 2).cls =
      (M.cell _ ((contDiff_planeMap_cupFun_apply 0).comp contDiff_snd) _ hs).cls := by
    obtain ⟨h, e⟩ := hface _ hR (Or.inl rfl : (0 : Fin 3) = 0 ∨ _) 2
    rw [e]
    exact piZero_mk_cell_eq_saddle hR M hM (ε := -1) (Or.inr rfl) (Or.inl rfl)
      (ContinuousLinearEquiv.refl ℝ _) (fun v => by simp [hyperProj_apply])
      (fun q => by simp [heightSq]; ring) hRh (by simp [ys, Cuts.three_comp_δ_two]) h hs
  have e₁ : ((T _ hW (Or.inr rfl : (1 : Fin 3) = 0 ∨ _)).vertFace 0).cls =
      (M.cell _ ((contDiff_planeMap_cupFun_apply 0).comp contDiff_snd) _ hs).cls := by
    obtain ⟨h, e⟩ := hface _ hW (Or.inr rfl : (1 : Fin 3) = 0 ∨ _) 0
    rw [e]
    exact piZero_mk_cell_eq_saddle hW M hM (ε := 1) (Or.inl rfl) (Or.inr rfl)
      (planeSwap a) (fun v => by simp [hyperProj_apply, planeSwap_apply])
      (fun q => by simp [heightSq, planeSwap_symm_apply]; ring) hWh
      (by simp [ys, Cuts.three_comp_δ_zero]) h hs
  have key := invVert_of_triangles hC (T _ hR (Or.inl rfl : (0 : Fin 3) = 0 ∨ _))
    (T _ hW (Or.inr rfl : (1 : Fin 3) = 0 ∨ _)) (hmid _ hR hRi (Or.inl rfl))
    (hmid _ hW hWi (Or.inr rfl)) (e₀.trans e₁.symm)
  exact (invVert_congr hC e₀).1 key

/-- **The saddles are invertible** when each is the lower half, with `S = x`, and the upper half,
with `S = y`, of structures on the hyperboloid whose sheets continue to planes. -/
theorem saddleInvertible_of_hyperboloids (hC : IsSymmetricMonoidalComplete C)
    (hn : n = ∑ i, a i + 2) (hP : ClosedInvertible Z (sphereDims a 1))
    (hex : ∀ M : StructuredSubset F E n (PlaneSpace a), M.carrier = sphereProd a ×ˢ univ →
      (∃ K : StructuredSubset F E n (SolidSpace a), K.carrier = hyperboloid a ∧ HasPlaneSheets K ∧
        IsHalf K M (-1) (ContinuousLinearEquiv.refl ℝ _)) ∧
      ∃ K : StructuredSubset F E n (SolidSpace a), K.carrier = hyperboloid a ∧ HasPlaneSheets K ∧
        IsHalf K M 1 (planeSwap a)) :
    SaddleInvertible Z a := fun M hM hs => by
  obtain ⟨⟨R, hR, hRs, hRh⟩, W, hW, hWs, hWh⟩ := hex M hM
  exact invVert_saddle_of_hyperboloids hC M hM (hRs.hyperInvertible hC hP hn hR)
    (hWs.hyperInvertible hC hP hn hW) hRh hWh hs

variable [DecidableEq κ] {i₀ : κ}

/-- **A structure is the lower half** of the one on the hyperboloid made from its reflection. -/
theorem isHalf_hyperStr_reflectStr (ha : a i₀ = 1) (hn : n = ∑ i, a i + 2)
    (M : StructuredSubset F E n (PlaneSpace a)) (hM : M.carrier = sphereProd a ×ˢ univ) :
    IsHalf (hyperStr ha hn (reflectStr ha M hM) hM) M (-1) (ContinuousLinearEquiv.refl ℝ _) := by
  refine isHalf_hyperStr ha hn _ _ M hM (Or.inr rfl) _ (fun _ => rfl) fun v u hv hu hv' hu' =>
    M.total_congr rfl ?_
  have hv1 : v.1 ∈ sphereProd a := by
    have h' := hv
    rw [show (reflectStr ha M hM).carrier = sphereProd a ×ˢ univ from hM, hyperProj_apply] at h'
    exact h'.1
  show hyperProj a u = circleReflect i₀ (hyperProj a v) (hyperLift i₀ (-1) 1 v u)
  rw [hyperLift_one, circleReflect_apply]
  refine Prod.ext ?_ rfl
  simp only [hyperProj_apply, map_add, map_smul, smul_eq_mul, circleComp_circleField ha hv1]
  module

/-- **A structure is the upper half** of the one on the hyperboloid made from the structure with
the coordinates of the plane exchanged. -/
theorem isHalf_hyperStr_swapStr (ha : a i₀ = 1) (hn : n = ∑ i, a i + 2)
    (M : StructuredSubset F E n (PlaneSpace a)) (hM : M.carrier = sphereProd a ×ˢ univ) :
    IsHalf (hyperStr ha hn (swapStr M hM) hM) M 1 (planeSwap a) := by
  refine isHalf_hyperStr ha hn _ _ M hM (Or.inl rfl) _ (fun z => by rw [planeSwap_apply])
    fun v u hv hu hv' hu' => M.total_congr rfl ?_
  show planeSwap a (hyperProj a u) = planeSwap a (hyperLift i₀ 1 1 v u)
  rw [hyperLift_one]
  simp

/-- **The saddles are invertible** when the closed 1-morphisms `B × S¹` are, `B` having a circle
factor. -/
theorem saddleInvertible_of_closedInvertible (hC : IsSymmetricMonoidalComplete C)
    (ha : a i₀ = 1) (hn : n = ∑ i, a i + 2) (hP : ClosedInvertible Z (sphereDims a 1)) :
    SaddleInvertible Z a :=
  saddleInvertible_of_hyperboloids hC hn hP fun M hM =>
    ⟨⟨_, rfl, hasPlaneSheets_hyperStr ha hn _ _, isHalf_hyperStr_reflectStr ha hn M hM⟩,
      _, rfl, hasPlaneSheets_hyperStr ha hn _ _, isHalf_hyperStr_swapStr ha hn M hM⟩

/-- **The objects `B × ℝ²` are invertible** when the closed 1-morphisms `B × S¹` are, `B` having a
circle factor. -/
theorem objectInvertible_of_closedInvertible (hC : IsSymmetricMonoidalComplete C)
    (hn : n = ∑ i, a i + 2) (ha : ∃ i, a i = 1) (hP : ClosedInvertible Z (sphereDims a 1)) :
    ObjectInvertible Z a := by
  obtain ⟨i₀, hi₀⟩ := ha
  exact objectInvertible_of_saddleInvertible hC hn hP
    (saddleInvertible_of_closedInvertible hC hi₀ hn hP)

end HigherBord.Torus
