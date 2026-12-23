/-
Equivalence of bordisms and germs of collars.
-/
import Canon.Lemmas.DefectTQFT.Bord.Absorb
import Canon.Lemmas.DefectTQFT.Bord.CollarExchange

/-!
# Equivalence of bordisms and germs of collars

Bordisms of stratified polyhedra are composed along collars of their ends, `M × [0, 1)` and
`N × (-1, 0]`, of which only the germ at the height zero matters.  Two such bordisms are isomorphic
if an isomorphism carries the germs of the one to those of the other.  This is the relation
`DefectBordism.Equivalent`, in which only the ends themselves are fixed and a cylinder is attached
to each of them: an isomorphism that fixes the ends can be changed near them so that it respects the
collars, as the collar of an end is unique up to isomorphism.

## Main definitions

* `DefectTQFT.StratifiedComplex.Collar`: a collar of an end of a labelled complex.
* `DefectTQFT.DefectBordism.Collars`: collars of both ends of a bordism.

## Main results

* `DefectTQFT.StratifiedComplex.Collar.exists_iso`: collars are unique.
* `DefectTQFT.DefectBordism.equivalent_iff_exists_collars`: equivalence of bordisms is isomorphism
  that respects germs of collars.
-/

open Set Topology Filter OrientedStratified

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- The coordinates of a point of the product of a complex with an interval. -/
def prodVal {M : StratifiedComplex L (c + 1)} {J : Set ℝ} (q : M.Space × J) : (ℕ → ℝ) × ℝ :=
  (q.1.1, q.2)

/-- A collar of the end of `W` marked by `e`: a piecewise linear homeomorphism of the product of `M`
with the interval `J` onto an open set of `W`, that is the marking at the height `0` and keeps the
labels and the orientations of all strata, those of the product being oriented by `M` and then the
interval. -/
structure Collar (M : StratifiedComplex L (c + 1)) (J : Set ℝ) (W : StratifiedComplex L c)
    (e : ℕ → ℕ) where
  /-- The embedding. -/
  toFun : M.Space × J → W.Space
  isOpenEmbedding : IsOpenEmbedding toFun
  isPL : ∀ q, PL.IsAffineSelectionAt prodVal (fun q => (toFun q).1) q
  isPL_symm : ∀ q, PL.IsAffineSelectionAt (fun q => (toFun q).1) prodVal q
  apply_zero : ∀ q, (q.2 : ℝ) = 0 → (toFun q).1 = markPoint e M.vertexFinset q.1.1
  labelAt_eq : ∀ q, W.labelAt (toFun q) = M.labelAt q.1
  orientation_eq : ∀ (u s : Finset ℕ) (k : ℕ) (hu : u.card = k) (hs : s.card = k + 1)
    (q : Fin (k + 1) → M.Space × J), M.IsTop u → W.IsTop s → (∀ a, M.support (q a).1.1 ⊆ u) →
    (∀ a, W.support (toFun (q a)).1 ⊆ s) →
    (∀ w ∈ stdSimplex ℝ (Fin (k + 1)), ∃ z, prodVal z = ∑ a, w a • prodVal (q a) ∧
      (toFun z).1 = ∑ a, w a • (toFun (q a)).1) →
    prodDet u hu (fun a => prodVal (q a)) ≠ 0 → frameDet s hs (fun a => (toFun (q a)).1) ≠ 0 →
    0 < ((M.orient u : ℤ) : ℝ) * prodDet u hu (fun a => prodVal (q a)) *
      (((W.orient s : ℤ) : ℝ) * frameDet s hs fun a => (toFun (q a)).1)

namespace Collar

variable {M : StratifiedComplex L (c + 1)} {J : Set ℝ} {W : StratifiedComplex L c} {e : ℕ → ℕ}
  {κ : ℤˣ}

theorem isEmbedding_sign (J : Set ℝ) (κ : ℤˣ) :
    IsEmbedding fun t : J => ((κ : ℤ) : ℝ) * (t : ℝ) :=
  (Homeomorph.mulLeft₀ ((κ : ℤ) : ℝ) (by simp)).isEmbedding.comp .subtypeVal

theorem sign_mul_sign (κ : ℤˣ) : ((κ : ℤ) : ℝ) * ((κ : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or κ with rfl | rfl <;> simp

/-- The coordinates of the product with an interval, the height being the distance from the end. -/
abbrev coordinates (M : StratifiedComplex L (c + 1)) (hJ : ∀ t : J, 0 ≤ ((κ : ℤ) : ℝ) * (t : ℝ)) :
    Coordinates L c (M.Space × J) :=
  M.prodCoordinates (isEmbedding_sign J κ) hJ κ

theorem vol_coordinates {hJ : ∀ t : J, 0 ≤ ((κ : ℤ) : ℝ) * (t : ℝ)} {k : ℕ} {u : Finset ℕ}
    (hu : u.card = k) (huM : u ⊆ M.vertexFinset) (hs : (insert M.nextVertex u).card = k + 1)
    {q : Fin (k + 1) → M.Space × J} (hq : ∀ a, M.support (q a).1.1 ⊆ u) :
    (coordinates M hJ).vol _ hs q =
      ((M.orient u : ℤ) : ℝ) * prodDet u hu fun a => prodVal (q a) := by
  rw [vol_prodCoordinates hu huM, prodDet_of_height hu (y := fun a => (q a).1.1)
    (t := fun a => ((q a).2 : ℝ)) (β := 0) (fun a => sum_eq_one M (q a).1 huM (hq a))
    fun a => (add_zero _).symm]
  change _ * (_ * prodDet u hu fun a => prodVal (q a)) = _
  linear_combination ((M.orient u : ℤ) : ℝ) * (prodDet u hu fun a => prodVal (q a)) *
    sign_mul_sign κ

/-- A collar keeps the strata near every point. -/
theorem keepsAt (γ : Collar M J W e) (hJ : ∀ t : J, 0 ≤ ((κ : ℤ) : ℝ) * (t : ℝ)) (q : M.Space × J) :
    (coordinates M hJ).KeepsAt W.coordinates γ.toFun q := by
  set D := coordinates M hJ
  have hval (q : M.Space × J) : D.val q = Function.update q.1.1 M.nextVertex (κ * (q.2 : ℝ)) := rfl
  obtain ⟨a, ha⟩ := M.exists_affine_prodCoordinates_symm ((κ : ℤ) : ℝ) 0
  have ha' (q : M.Space × J) : prodVal q = a (D.val q) := by
    rw [hval, ha, ← mul_assoc, sign_mul_sign, one_mul, add_zero]
    rfl
  refine ⟨.of_forall fun y => γ.isOpenEmbedding.continuous.continuousAt,
    PL.IsAffineSelectionAt.comp (f' := id) (κ := prodVal) (g := fun q => (γ.toFun q).1) (γ.isPL q)
      (PL.isAffineSelectionAt_of_eventually_eq_affine a (.of_forall ha')) continuousAt_id,
    .of_forall γ.labelAt_eq, univ, univ_mem, fun k s t hs ht p hk hp hv hv' => ?_⟩
  obtain ⟨-, -, hpt, σ, hσ, hσc⟩ := hp.vertex ⟨0, hk⟩
  have htT : W.IsTop t := ⟨σ, by
    rw [← support_eq_of_iff _ hpt]
    exact (γ.labelAt_eq _).trans hσ, by omega⟩
  obtain ⟨u, k, huk, rfl, rfl, huT, huM, hpu⟩ := exists_of_isFrame hk hs hp
  rw [vol_coordinates huk huM hs hpu] at hv ⊢
  refine γ.orientation_eq u t k huk ht p huT htT hpu
    (fun a => (support_eq_of_iff _ (hp.vertex a).2.2.1).le) (fun w hw => ?_)
    (right_ne_zero_of_mul hv) (Coordinates.vol_ne_zero_iff.1 hv')
  obtain ⟨z, -, hz, hγz, -⟩ := hp w hw
  refine ⟨z, ?_, hγz⟩
  simp only [ha', hz]
  exact affineMap_sum_smul a w hw.2 _

/-- An open embedding that keeps the strata near every point is a collar. -/
def ofKeepsAt {f : M.Space × J → W.Space} (hJ : ∀ t : J, 0 ≤ ((κ : ℤ) : ℝ) * (t : ℝ))
    (hf : IsOpenEmbedding f) (h : ∀ q, (coordinates M hJ).KeepsAt W.coordinates f q)
    (h' : ∀ q, PL.IsAffineSelectionAt (fun q => (f q).1) prodVal q)
    (h0 : ∀ q, (q.2 : ℝ) = 0 → (f q).1 = markPoint e M.vertexFinset q.1.1) : Collar M J W e where
  toFun := f
  isOpenEmbedding := hf
  isPL q := by
    obtain ⟨a, ha⟩ := M.exists_affine_prodCoordinates ((κ : ℤ) : ℝ) 0
    exact PL.IsAffineSelectionAt.comp (f' := id) (κ := (coordinates M hJ).val)
      (g := fun q => (f q).1) (h q).isPL (PL.isAffineSelectionAt_of_eventually_eq_affine a
        (.of_forall fun q => ((ha q.1 q.2).trans (by rw [add_zero]; rfl)).symm)) continuousAt_id
  isPL_symm := h'
  apply_zero := h0
  labelAt_eq q := (h q).label_eq.self_of_nhds
  orientation_eq u s k hu hs q huT hsT hqu hqs hq hv hv' := by
    obtain ⟨a, ha⟩ := M.exists_affine_prodCoordinates ((κ : ℤ) : ℝ) 0
    have ha' (q : M.Space × J) : (coordinates M hJ).val q = a (prodVal q) :=
      ((ha q.1 q.2).trans (by rw [add_zero]; rfl)).symm
    have huM := subset_vertexFinset huT.mem_faces
    have hN : (insert M.nextVertex u).card = k + 1 := by
      rw [Finset.card_insert_of_notMem fun h => M.nextVertex_notMem (huM h), hu]
    have hvol := vol_coordinates (hJ := hJ) hu huM hN hqu
    rw [← hvol]
    refine Coordinates.vol_pos_of_keepsAt h k.succ_pos hN hs (fun w hw => ?_) (fun b v hv => ?_)
      (fun b v hv => eq_zero_of_support_subset _ (hqs b) hv) (fun x hx => ?_)
      (hvol ▸ mul_ne_zero (by simp) hv) (Coordinates.vol_ne_zero_iff.2 hv')
    · obtain ⟨z, hz, hfz⟩ := hq w hw
      refine ⟨z, ?_, hfz⟩
      simp only [ha', hz]
      exact affineMap_sum_smul a w hw.2 _
    · rw [Finset.mem_insert, not_or] at hv
      rw [val_prodCoordinates, Function.update_of_ne hv.1]
      exact eq_zero_of_support_subset _ (hqu b) hv.2
    · obtain ⟨σ, hσ, hc⟩ := huT
      have hx' : M.support x.1.1 = u := by
        refine (support_subset_of_prodCoordinates hx).antisymm fun v hv => ?_
        have h1 := (hx v).2 (Finset.mem_insert_of_mem hv)
        rw [val_prodCoordinates, Function.update_of_ne (lt_nextVertex (huM hv)).ne] at h1
        exact (ne_zero_iff_mem_support x.1 v).1 h1
      exact ⟨σ, (congrArg M.label hx').trans hσ, by omega⟩

/-- The half line is homeomorphic to a half-open interval of length one by a map that is the
identity near the end, up to the sign `κ`. -/
theorem exists_halfLine_homeomorph
    (hJ : ∀ t, t ∈ J ↔ 0 ≤ ((κ : ℤ) : ℝ) * t ∧ ((κ : ℤ) : ℝ) * t < 1) :
    ∃ j : (Ici 0 : Set ℝ) ≃ₜ J,
      ∀ t : (Ici 0 : Set ℝ), (t : ℝ) ≤ 1 / 2 → (j t : ℝ) = ((κ : ℤ) : ℝ) * t := by
  let ρ (t : ℝ) : ℝ := min t (1 / 2) + (1 / 2 - 1 / (4 * max t (1 / 2)))
  let σ (s : ℝ) : ℝ := min s (1 / 2) + (1 / (4 * (1 - max s (1 / 2))) - 1 / 2)
  have hρ₁ {t : ℝ} (ht : t ≤ 1 / 2) : ρ t = t := by
    simp only [ρ, min_eq_left ht, max_eq_right ht]
    norm_num
  have hρ₂ {t : ℝ} (ht : 1 / 2 ≤ t) : ρ t = 1 - 1 / (4 * t) := by
    simp only [ρ, min_eq_right ht, max_eq_left ht]
    ring
  have hσ₁ {s : ℝ} (hs : s ≤ 1 / 2) : σ s = s := by
    simp only [σ, min_eq_left hs, max_eq_right hs]
    norm_num
  have hσ₂ {s : ℝ} (hs : 1 / 2 ≤ s) : σ s = 1 / (4 * (1 - s)) := by
    simp only [σ, min_eq_right hs, max_eq_left hs]
    ring
  have hκ (t : ℝ) : ((κ : ℤ) : ℝ) * (((κ : ℤ) : ℝ) * t) = t := by
    rw [← mul_assoc, sign_mul_sign, one_mul]
  have hρ {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ρ t ∧ ρ t < 1 ∧ σ (ρ t) = t := by
    rcases le_total t (1 / 2) with h | h
    · rw [hρ₁ h, hσ₁ h]
      exact ⟨ht, by linarith, rfl⟩
    · have h0 : 0 < 1 / (4 * t) := by positivity
      have h1 : 1 / (4 * t) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      rw [hρ₂ h, hσ₂ (by linarith)]
      refine ⟨by linarith, by linarith, ?_⟩
      field_simp
      ring
  have hσ {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) : 0 ≤ σ s ∧ ρ (σ s) = s := by
    rcases le_total s (1 / 2) with h | h
    · rw [hσ₁ h, hρ₁ h]
      exact ⟨hs, rfl⟩
    · have h0 : 0 < 1 - s := by linarith
      have h1 : 1 / 2 ≤ 1 / (4 * (1 - s)) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        linarith
      rw [hσ₂ h, hρ₂ h1]
      refine ⟨by linarith, ?_⟩
      field_simp
      ring
  refine ⟨{
    toFun t := ⟨((κ : ℤ) : ℝ) * ρ t, (hJ _).2 (by rw [hκ]; exact ⟨(hρ t.2).1, (hρ t.2).2.1⟩)⟩
    invFun s := ⟨σ (((κ : ℤ) : ℝ) * s), (hσ ((hJ s).1 s.2).1 ((hJ s).1 s.2).2).1⟩
    left_inv t := Subtype.ext (by simp only [hκ, (hρ t.2).2.2])
    right_inv s := Subtype.ext (by
      simp only [(hσ ((hJ s).1 s.2).1 ((hJ s).1 s.2).2).2, hκ])
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun t ht => congrArg (((κ : ℤ) : ℝ) * ·) (hρ₁ ht)⟩
  · exact Continuous.subtype_mk (continuous_const.mul ((continuous_subtype_val.min
      continuous_const).add (continuous_const.sub (continuous_const.div (continuous_const.mul
        (continuous_subtype_val.max continuous_const)) fun t => (mul_pos four_pos
          (lt_max_of_lt_right one_half_pos)).ne')))) _
  · have h : Continuous fun s : J => ((κ : ℤ) : ℝ) * (s : ℝ) :=
      continuous_const.mul continuous_subtype_val
    exact Continuous.subtype_mk ((h.min continuous_const).add ((continuous_const.div
      (continuous_const.mul (continuous_const.sub (h.max continuous_const))) fun s => (mul_pos
        four_pos (sub_pos.2 (max_lt ((hJ s).1 s.2).2 one_half_lt_one))).ne').sub
          continuous_const)) _

/-- The height of a collar may be spread over the half line. -/
theorem isCollar (γ : Collar M J W e) (hJ : ∀ t : J, 0 ≤ ((κ : ℤ) : ℝ) * (t : ℝ))
    {j : (Ici 0 : Set ℝ) ≃ₜ J}
    (hj : ∀ t : (Ici 0 : Set ℝ), (t : ℝ) ≤ 1 / 2 → (j t : ℝ) = ((κ : ℤ) : ℝ) * t) :
    IsCollar M W κ (1 / 2) (γ.toFun ∘ Prod.map id j) where
  isOpenEmbedding := γ.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap j.isOpenEmbedding)
  keepsAt q hq := by
    refine (γ.keepsAt hJ _).comp (Coordinates.keepsAt_of_val_eq ?_ fun _ _ _ _ _ _ => rfl)
    filter_upwards [(isOpen_lt (f := fun q : M.Space × (Ici 0 : Set ℝ) => (q.2 : ℝ)) (by fun_prop)
      continuous_const).mem_nhds hq] with y hy
    refine ⟨?_, rfl⟩
    change Function.update y.1.1 M.nextVertex (((κ : ℤ) : ℝ) * (j y.2 : ℝ)) = _
    rw [hj _ (le_of_lt hy), ← mul_assoc, sign_mul_sign, one_mul]
    rfl
  isPL_symm q hq := by
    classical
    obtain ⟨u, hu, A, hA⟩ := γ.isPL_symm (Prod.map id j q)
    obtain ⟨a, ha⟩ := M.exists_affine_prodCoordinates ((κ : ℤ) : ℝ) 0
    refine ⟨Prod.map id j ⁻¹' u ∩ {y | (y.2 : ℝ) < 1 / 2},
      inter_mem ((continuous_id.prodMap j.continuous).continuousAt hu)
        ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hq), A.image a.comp, fun y hy => ?_⟩
    obtain ⟨b, hb, hby⟩ := hA _ hy.1
    refine ⟨_, Finset.mem_image_of_mem _ hb, ?_⟩
    refine ((congrArg a hby.symm).trans ((ha y.1 (j y.2)).trans ?_)).symm
    rw [hj _ (le_of_lt hy.2), ← mul_assoc, sign_mul_sign, one_mul, add_zero]
    rfl

theorem markPoint_eq {s : Finset ℕ} (hs : s ∈ M.faces) {y w : ℕ → ℝ} (hw : ∀ v ∈ s, y v = w v)
    (hy : ∀ v ∉ s, y v = 0) (e : ℕ → ℕ) : markPoint e M.vertexFinset y = markPoint e s w :=
  funext fun u => by
    rw [markPoint, markPoint, ← Finset.sum_subset
      (Finset.filter_subset_filter _ (subset_vertexFinset hs)) fun v hv hv' => hy v fun h =>
        hv' (Finset.mem_filter.2 ⟨h, (Finset.mem_filter.1 hv).2⟩)]
    exact Finset.sum_congr rfl fun v hv => hw v (Finset.mem_filter.1 hv).1

variable {W' : StratifiedComplex L c} {e' : ℕ → ℕ}

/-- An isomorphism fixes an end if and only if it carries the slice of a collar at the end to the
end. -/
theorem fixes_iff (γ : Collar M J W e) (f : Iso W W') (h0 : (0 : ℝ) ∈ J) : f.Fixes M.faces e e' ↔
    ∀ x : M.Space, (f.toHomeomorph (γ.toFun (x, ⟨0, h0⟩))).1 = markPoint e' M.vertexFinset x.1 := by
  refine ⟨fun h x => ?_, fun h s hs w hw hw1 => ?_⟩
  · obtain ⟨z, hz, hfz⟩ := h (M.support x.1) x.2.2.2.1 x.1 x.2.1
      (sum_eq_one M x (Finset.filter_subset _ _) subset_rfl)
    have hk := markPoint_eq x.2.2.2.1 (y := x.1) (fun _ _ => rfl)
      fun v hv => eq_zero_of_support_subset x subset_rfl hv
    obtain rfl : z = γ.toFun (x, ⟨0, h0⟩) := Subtype.ext
      (hz.trans ((γ.apply_zero _ rfl).trans (hk e)).symm)
    exact hfz.trans (hk e').symm
  · classical
    let x : M.Space := ⟨fun v => if v ∈ s then w v else 0, mem_points_of_mem_faces hs
      (fun v => by split_ifs; exacts [hw v, le_rfl]) (fun v hv => if_neg hv)
      ((Finset.sum_congr rfl fun v hv => if_pos hv).trans hw1)⟩
    have hk := markPoint_eq hs (y := x.1) (w := w) (fun v hv => if_pos hv) fun v hv => if_neg hv
    exact ⟨_, (γ.apply_zero (x, ⟨0, h0⟩) rfl).trans (hk e), (h x).trans (hk e')⟩

/-- The image of a collar under an isomorphism. -/
def mapIso (γ : Collar M J W e) (hJ : ∀ t : J, 0 ≤ ((κ : ℤ) : ℝ) * (t : ℝ)) (f : Iso W W')
    (hf : f.Fixes M.faces e e') : Collar M J W' e' :=
  ofKeepsAt hJ (f.toHomeomorph.isOpenEmbedding.comp γ.isOpenEmbedding)
    (fun q => (f.keepsAt _).comp (γ.keepsAt hJ q))
    (fun q => PL.IsAffineSelectionAt.comp (f' := id) (κ := fun q => (γ.toFun q).1) (g := prodVal)
      (γ.isPL_symm q) ((PL.IsAffineSelectionAt.comp (f' := f.toHomeomorph ∘ γ.toFun)
        (f.isPL_symm _) (PL.isAffineSelectionAt_of_eventually_eq_affine (AffineMap.id ℝ _)
          (.of_forall fun _ => rfl))
            (f.toHomeomorph.continuous.comp γ.isOpenEmbedding.continuous).continuousAt)
        |>.congr_of_eventuallyEq (.of_forall fun y => by simp)) continuousAt_id)
    fun ⟨x, t, ht⟩ hq => by
      obtain rfl : t = 0 := hq
      exact (γ.fixes_iff f ht).1 hf x

/-- **Uniqueness of collars**: two collars of one end are carried to each other near the end by an
isomorphism of the complex that fixes the points outside of both. -/
theorem exists_iso (γ γ' : Collar M J W e)
    (hJ : ∀ t, t ∈ J ↔ 0 ≤ ((κ : ℤ) : ℝ) * t ∧ ((κ : ℤ) : ℝ) * t < 1) :
    ∃ f : Iso W W, (∀ q, ((κ : ℤ) : ℝ) * (q.2 : ℝ) < 1 / 8 →
      f.toHomeomorph (γ.toFun q) = γ'.toFun q) ∧
      ∀ p ∉ range γ.toFun, p ∉ range γ'.toFun → f.toHomeomorph p = p := by
  have hJ' (t : J) := ((hJ t).1 t.2).1
  obtain ⟨j, hj⟩ := exists_halfLine_homeomorph hJ
  have hc := γ.isCollar hJ' hj
  have hc' := γ'.isCollar hJ' hj
  obtain ⟨f, hf⟩ := hc.exists_iso_exchange hc' (r := 1 / 8) (fun y => Subtype.ext (by
    have hz : (j halfLineZero : ℝ) = 0 := (hj _ (by simp [halfLineZero])).trans
      (by simp [halfLineZero])
    exact (γ.apply_zero (y, j halfLineZero) hz).trans (γ'.apply_zero (y, j halfLineZero) hz).symm))
    (by norm_num) (by norm_num)
  refine ⟨f, fun q hq => ?_, fun p hp hp' => (hf p).trans (exchange_of_notMem
    (fun h => hp (range_comp_subset_range _ _ h)) fun h => hp' (range_comp_subset_range _ _ h))⟩
  let t : (Ici 0 : Set ℝ) := ⟨_, hJ' q.2⟩
  have ht : Prod.map id j (q.1, t) = q := Prod.ext rfl (Subtype.ext ((hj t (by
    simp only [t]; linarith)).trans (by rw [← mul_assoc, sign_mul_sign, one_mul])))
  have h := (hf _).trans (exchange_apply hc.isOpenEmbedding.injective
    (c' := γ'.toFun ∘ Prod.map id j) (q := (q.1, t)) hq.le)
  rwa [Function.comp_apply, Function.comp_apply, ht] at h

end Collar

end StratifiedComplex

namespace DefectBordism

variable {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D}

/-- A parametrisation of the boundary of a bordism by collars, of which only the germ at the height
`0` matters: disjoint collars `M × [0, 1)` of the incoming and `N × (-1, 0]` of the outgoing end. -/
structure Collars (W : DefectBordism M N) where
  /-- The collar of the incoming end. -/
  incoming : Collar M.complex (Ico 0 1) W.complex W.inMap
  /-- The collar of the outgoing end. -/
  outgoing : Collar N.complex (Ioc (-1) 0) W.complex W.outMap
  disjoint_range : Disjoint (range incoming.toFun) (range outgoing.toFun)

/-- **Equivalence of bordisms is isomorphism respecting germs of collars**: two bordisms with
parametrised boundaries are equivalent if and only if there is a piecewise linear isomorphism of the
one with the other that carries the collars of the one to those of the other near the ends. -/
theorem equivalent_iff_exists_collars {W W' : DefectBordism M N} (ι : W.Collars)
    (ι' : W'.Collars) :
    W.Equivalent W' ↔ ∃ f : Iso W.complex W'.complex, ∃ δ > 0,
      (∀ q, (q.2 : ℝ) < δ → f.toHomeomorph (ι.incoming.toFun q) = ι'.incoming.toFun q) ∧
      ∀ q, -δ < (q.2 : ℝ) → f.toHomeomorph (ι.outgoing.toFun q) = ι'.outgoing.toFun q := by
  rw [equivalent_iff_isoRelEnds]
  have h₁ : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have h₂ : (0 : ℝ) ∈ Ioc (-1 : ℝ) 0 := ⟨neg_one_lt_zero, le_rfl⟩
  refine ⟨fun ⟨e, he, he'⟩ => ?_, fun ⟨f, δ, hδ, hin, hout⟩ => ⟨f,
    (ι.incoming.fixes_iff f h₁).2 fun x => ?_, (ι.outgoing.fixes_iff f h₂).2 fun x => ?_⟩⟩
  · have hJ₁ : ∀ t, t ∈ Ico (0 : ℝ) 1 ↔ 0 ≤ (((1 : ℤˣ) : ℤ) : ℝ) * t ∧
        (((1 : ℤˣ) : ℤ) : ℝ) * t < 1 := fun t => by simp
    have hJ₂ : ∀ t, t ∈ Ioc (-1 : ℝ) 0 ↔ 0 ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * t ∧
        (((-1 : ℤˣ) : ℤ) : ℝ) * t < 1 := fun t => by
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      exact ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩, fun h => ⟨by linarith, by linarith⟩⟩
    -- first the collar of the incoming end
    obtain ⟨e₁, h1, h1'⟩ := (ι.incoming.mapIso (fun t => ((hJ₁ t).1 t.2).1) e he).exists_iso
      ι'.incoming hJ₁
    have hdisj {q q'} : ι'.outgoing.toFun q' ≠ ι'.incoming.toFun q := fun h =>
      disjoint_left.1 ι'.disjoint_range (mem_range_self q) (h ▸ mem_range_self q')
    have hout (x : N.complex.Space) : e.toHomeomorph (ι.outgoing.toFun (x, ⟨0, h₂⟩)) =
        ι'.outgoing.toFun (x, ⟨0, h₂⟩) :=
      Subtype.ext (((ι.outgoing.fixes_iff e h₂).1 he' x).trans
        (ι'.outgoing.apply_zero (x, ⟨0, h₂⟩) rfl).symm)
    have he₁ : (e.trans e₁).Fixes N.complex.faces W.outMap W'.outMap :=
      (ι.outgoing.fixes_iff _ h₂).2 fun x => by
        refine (congrArg Subtype.val ((congrArg e₁.toHomeomorph (hout x)).trans
          (h1' _ ?_ ?_))).trans (ι'.outgoing.apply_zero _ rfl)
        · rintro ⟨q, hq⟩
          exact disjoint_left.1 ι.disjoint_range (mem_range_self q)
            (e.toHomeomorph.injective (hq.trans (hout x).symm) ▸ mem_range_self _)
        · rintro ⟨q, hq⟩
          exact hdisj hq.symm
    -- then the collar of the outgoing end, away from the first one
    obtain ⟨e₂, h2, h2'⟩ := (ι.outgoing.mapIso (fun t => ((hJ₂ t).1 t.2).1) (e.trans e₁)
      he₁).exists_iso ι'.outgoing hJ₂
    refine ⟨(e.trans e₁).trans e₂, 1 / 8, by norm_num, fun q hq => ?_, fun q hq => h2 q (by
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      linarith)⟩
    have hq' : e₁.toHomeomorph (e.toHomeomorph (ι.incoming.toFun q)) = ι'.incoming.toFun q :=
      h1 q (by simpa using hq)
    refine (congrArg e₂.toHomeomorph hq').trans (h2' _ ?_ ?_)
    · rintro ⟨q', h⟩
      exact disjoint_left.1 ι.disjoint_range (mem_range_self q) (e.toHomeomorph.injective
        (e₁.toHomeomorph.injective (h.trans hq'.symm)) ▸ mem_range_self q')
    · rintro ⟨q', h⟩
      exact hdisj h
  · rw [hin _ hδ]
    exact ι'.incoming.apply_zero _ rfl
  · rw [hout _ (neg_lt_zero.2 hδ)]
    exact ι'.outgoing.apply_zero _ rfl

end DefectBordism

end DefectTQFT

end
