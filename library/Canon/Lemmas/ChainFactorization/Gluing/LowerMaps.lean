/-
Homeomorphisms of marked intervals on the parts of a collared gluing.
-/
import Canon.ChainFactorization.IntervalCategory
import Canon.Lemmas.ChainFactorization.Gluing.CylinderMaps

/-!
# Homeomorphisms of marked intervals on the parts of a collared gluing

An increasing homeomorphism `[0, t] ≃ [0, t']` moves the collar and fixes `M`, giving a
homeomorphism of the parts below `t` and below `t'`, which keeps their boundary values.

## Main definitions

* `BlobComplex.CollaredGluing.lowerMap`: the homeomorphism of lower parts.
* `BlobComplex.flipIso`: an increasing homeomorphism read from the other end of `[0, 1]`.
-/

open Set Topology

noncomputable section

namespace BlobComplex

/-- An increasing homeomorphism `[r, 1] ≃ [r', 1]` read from the other end. -/
def flipIso {r r' : ℝ} (φ : Icc r 1 ≃o Icc r' 1) : Icc 0 (1 - r) ≃o Icc 0 (1 - r') where
  toFun q := ⟨1 - φ ⟨1 - q, by linarith [q.2.2], by linarith [q.2.1]⟩,
    sub_nonneg.2 (φ _).2.2, sub_le_sub_left (φ _).2.1 1⟩
  invFun q := ⟨1 - φ.symm ⟨1 - q, by linarith [q.2.2], by linarith [q.2.1]⟩,
    sub_nonneg.2 (φ.symm _).2.2, sub_le_sub_left (φ.symm _).2.1 1⟩
  left_inv q := Subtype.ext (by
    simp only [sub_sub_cancel, Subtype.coe_eta, OrderIso.symm_apply_apply])
  right_inv q := Subtype.ext (by
    simp only [sub_sub_cancel, Subtype.coe_eta, OrderIso.apply_symm_apply])
  map_rel_iff' {a b} := by
    refine (sub_le_sub_iff_left (1 : ℝ)).trans (Subtype.coe_le_coe.trans (φ.le_iff_le.trans ?_))
    exact (sub_le_sub_iff_left (1 : ℝ))

namespace CollaredGluing

variable {k : ℕ} {M M' : Manifold (k + 1)} {Y : Manifold k} {p : BoundaryPart M Y}
  {p' : BoundaryPart M' Y} (X : CollaredGluing p p') {s s' : ℝ}

/-- `M` and the collar cover the lower part. -/
def lowerCover (h0 : 0 < s) (h1 : s < 1) : C(M.sum (Y.cylinder h0), X.lower h0 h1) :=
  ⟨Sum.elim (X.leftIncl h0 h1) (X.collarIncl h0 h1),
    continuous_sumElim.2 ⟨ContinuousMap.continuous _, ContinuousMap.continuous _⟩⟩

theorem lowerCover_surjective (h0 : 0 < s) (h1 : s < 1) :
    Function.Surjective (X.lowerCover h0 h1) := by
  rintro ⟨x, ⟨m, rfl⟩ | ⟨q, hq, rfl⟩⟩
  · exact ⟨Sum.inl m, rfl⟩
  · exact ⟨Sum.inr (q.1, ⟨q.2.1, q.2.2.1, hq⟩), rfl⟩

theorem isQuotientMap_lowerCover (h0 : 0 < s) (h1 : s < 1) :
    IsQuotientMap (X.lowerCover h0 h1) :=
  (X.lowerCover h0 h1).continuous.isClosedMap.isQuotientMap (X.lowerCover h0 h1).continuous
    (X.lowerCover_surjective h0 h1)

variable (h0 : 0 < s) (h1 : s < 1) (h0' : 0 < s') (h1' : s' < 1) (φ : Icc 0 s ≃o Icc 0 s')

/-- `M` fixed and the collar moved by `φ`. -/
def lowerMove : C(M.sum (Y.cylinder h0), X.lower h0' h1') :=
  (X.lowerCover h0' h1').comp
    ⟨Sum.map id (Y.cylinderMap h0 h0' φ),
      continuous_id.sumMap (Y.cylinderMap h0 h0' φ).continuous⟩

theorem lowerMove_factors :
    Function.FactorsThrough (X.lowerMove h0 h0' h1' φ) (X.lowerCover h0 h1) := by
  have key : ∀ (m : M) (q : Y.cylinder h0), X.leftIncl h0 h1 m = X.collarIncl h0 h1 q →
      X.leftIncl h0' h1' m = X.collarIncl h0' h1' (Y.cylinderMap h0 h0' φ q) := fun m q he => by
    obtain ⟨hm, hq⟩ := (X.leftIncl_eq_collarIncl_iff h0 h1 m q).1 he
    refine (X.leftIncl_eq_collarIncl_iff h0' h1' m _).2 ⟨hm, ?_⟩
    show (φ q.2 : ℝ) = 0
    rw [show q.2 = (⟨0, left_mem_Icc.2 h0.le⟩ : Icc 0 s) from Subtype.ext hq]
    exact orderIso_left h0.le h0'.le φ
  rintro (m | q) (m' | q') he
  · exact congrArg (X.leftIncl h0' h1') (X.left_injective (congrArg Subtype.val he))
  · exact key m q' he
  · exact (key m' q he.symm).symm
  · exact congrArg (fun q => X.collarIncl h0' h1' (Y.cylinderMap h0 h0' φ q))
      (X.collarIncl_injective h0 h1 he)

/-- The map of lower parts over `φ`. -/
def lowerLift : C(X.lower h0 h1, X.lower h0' h1') :=
  (X.isQuotientMap_lowerCover h0 h1).lift (f := X.lowerCover h0 h1) (X.lowerMove h0 h0' h1' φ)
    (X.lowerMove_factors h0 h1 h0' h1' φ)

theorem lowerLift_cover (x : M.sum (Y.cylinder h0)) :
    X.lowerLift h0 h1 h0' h1' φ (X.lowerCover h0 h1 x) = X.lowerMove h0 h0' h1' φ x :=
  ContinuousMap.congr_fun ((X.isQuotientMap_lowerCover h0 h1).lift_comp (f := X.lowerCover h0 h1)
    (g := X.lowerMove h0 h0' h1' φ) (h := X.lowerMove_factors h0 h1 h0' h1' φ)) x

theorem lowerLift_symm (x : X.lower h0 h1) :
    X.lowerLift h0' h1' h0 h1 φ.symm (X.lowerLift h0 h1 h0' h1' φ x) = x := by
  obtain ⟨x, rfl⟩ := X.lowerCover_surjective h0 h1 x
  rw [lowerLift_cover]
  refine (X.lowerLift_cover h0' h1' h0 h1 φ.symm _).trans ?_
  rcases x with m | q
  · rfl
  · exact congrArg (X.collarIncl h0 h1) (Prod.ext rfl (φ.symm_apply_apply q.2))

/-- The homeomorphism of lower parts over an increasing homeomorphism of marked intervals. -/
def lowerMap : X.lower h0 h1 ≃ₜ X.lower h0' h1' where
  toFun := X.lowerLift h0 h1 h0' h1' φ
  invFun := X.lowerLift h0' h1' h0 h1 φ.symm
  left_inv := X.lowerLift_symm h0 h1 h0' h1' φ
  right_inv := X.lowerLift_symm h0' h1' h0 h1 φ.symm
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

theorem lowerMap_leftIncl (m : M) :
    X.lowerMap h0 h1 h0' h1' φ (X.leftIncl h0 h1 m) = X.leftIncl h0' h1' m :=
  X.lowerLift_cover h0 h1 h0' h1' φ (Sum.inl m)

theorem lowerMap_collarIncl (q : Y.cylinder h0) :
    X.lowerMap h0 h1 h0' h1' φ (X.collarIncl h0 h1 q) =
      X.collarIncl h0' h1' (q.1, φ q.2) :=
  X.lowerLift_cover h0 h1 h0' h1' φ (Sum.inr q)

/-- Maps of lower parts that agree on `M` and on the collar agree. -/
theorem lower_ext {Z : Type*} {f g : X.lower h0 h1 → Z}
    (hl : ∀ m, f (X.leftIncl h0 h1 m) = g (X.leftIncl h0 h1 m))
    (hc : ∀ q, f (X.collarIncl h0 h1 q) = g (X.collarIncl h0 h1 q)) (x : X.lower h0 h1) :
    f x = g x := by
  obtain ⟨m | q, rfl⟩ := X.lowerCover_surjective h0 h1 x
  exacts [hl m, hc q]

theorem lowerMap_refl (x : X.lower h0 h1) :
    X.lowerMap h0 h1 h0 h1 (OrderIso.refl _) x = x :=
  X.lower_ext h0 h1 (g := id) (fun m => X.lowerMap_leftIncl h0 h1 h0 h1 _ m)
    (fun q => X.lowerMap_collarIncl h0 h1 h0 h1 _ q) x

theorem lowerMap_trans {s'' : ℝ} (h0'' : 0 < s'') (h1'' : s'' < 1) (ψ : Icc 0 s' ≃o Icc 0 s'')
    (x : X.lower h0 h1) : X.lowerMap h0 h1 h0'' h1'' (φ.trans ψ) x =
      X.lowerMap h0' h1' h0'' h1'' ψ (X.lowerMap h0 h1 h0' h1' φ x) :=
  X.lower_ext h0 h1 (g := fun x => X.lowerMap h0' h1' h0'' h1'' ψ
      (X.lowerMap h0 h1 h0' h1' φ x))
    (fun m => by rw [lowerMap_leftIncl, lowerMap_leftIncl, lowerMap_leftIncl])
    (fun q => (X.lowerMap_collarIncl h0 h1 h0'' h1'' _ q).trans (Eq.trans
      (X.lowerMap_collarIncl h0' h1' h0'' h1'' ψ (q.1, φ q.2)).symm
      (congrArg _ (X.lowerMap_collarIncl h0 h1 h0' h1' φ q).symm))) x

theorem lowerGlue_lowerMap_left {r r' : ℝ} (hr : 0 < r) (h : r < s) (hs : s < 1) (hr' : 0 < r')
    (h' : r' < s') (hs' : s' < 1) (φ : Icc 0 r ≃o Icc 0 r') (ψ : Icc r s ≃o Icc r' s')
    (χ : Icc 0 s ≃o Icc 0 s') (hj : ChainFactorization.Joins φ ψ χ)
    (x : X.lower hr (h.trans hs)) :
    (X.lowerGlue hr' h' hs').proj
        (Sum.inl (X.lowerMap hr (h.trans hs) hr' (h'.trans hs') φ x)) =
      X.lowerMap (hr.trans h) hs (hr'.trans h') hs' χ
        ((X.lowerGlue hr h hs).proj (Sum.inl x)) := by
  refine X.lower_ext hr (h.trans hs)
    (f := fun x => (X.lowerGlue hr' h' hs').proj
      (Sum.inl (X.lowerMap hr (h.trans hs) hr' (h'.trans hs') φ x)))
    (g := fun x => X.lowerMap (hr.trans h) hs (hr'.trans h') hs' χ
      ((X.lowerGlue hr h hs).proj (Sum.inl x))) (fun m => ?_) (fun q => ?_) x
  · rw [lowerMap_leftIncl]
    exact (X.lowerMap_leftIncl (hr.trans h) hs (hr'.trans h') hs' χ m).symm
  · rw [lowerMap_collarIncl]
    exact (congrArg (X.collarIncl (hr'.trans h') hs')
      (show (q.1, (⟨φ q.2, (φ q.2).2.1, (φ q.2).2.2.trans h'.le⟩ : Icc 0 s')) =
          (q.1, χ ⟨q.2, q.2.2.1, q.2.2.2.trans h.le⟩) from
        Prod.ext rfl (Subtype.ext (hj.1 q.2 _ rfl)))).trans
      (X.lowerMap_collarIncl (hr.trans h) hs (hr'.trans h') hs' χ
        (q.1, ⟨q.2, q.2.2.1, q.2.2.2.trans h.le⟩)).symm

theorem lowerGlue_lowerMap_right {r r' : ℝ} (hr : 0 < r) (h : r < s) (hs : s < 1) (hr' : 0 < r')
    (h' : r' < s') (hs' : s' < 1) (φ : Icc 0 r ≃o Icc 0 r') (ψ : Icc r s ≃o Icc r' s')
    (χ : Icc 0 s ≃o Icc 0 s') (hj : ChainFactorization.Joins φ ψ χ) (q : Y.cylinder h) :
    (X.lowerGlue hr' h' hs').proj (Sum.inr (Y.cylinderMap h h' ψ q)) =
      X.lowerMap (hr.trans h) hs (hr'.trans h') hs' χ
        ((X.lowerGlue hr h hs).proj (Sum.inr q)) :=
  (congrArg (X.collarIncl (hr'.trans h') hs')
    (show (q.1, (⟨ψ q.2, hr'.le.trans (ψ q.2).2.1, (ψ q.2).2.2⟩ : Icc 0 s')) =
        (q.1, χ ⟨q.2, hr.le.trans q.2.2.1, q.2.2.2⟩) from
      Prod.ext rfl (Subtype.ext (hj.2 q.2 _ rfl)))).trans
    (X.lowerMap_collarIncl (hr.trans h) hs (hr'.trans h') hs' χ
      (q.1, ⟨q.2, hr.le.trans q.2.2.1, q.2.2.2⟩)).symm

/-- The homeomorphism of upper parts over an increasing homeomorphism of marked intervals. -/
def upperMap {r r' : ℝ} (hr : 0 < r) (h : r < 1) (hr' : 0 < r') (h' : r' < 1)
    (φ : Icc r 1 ≃o Icc r' 1) :
    X.symm.lower (sub_pos.2 h) (sub_lt_self 1 hr) ≃ₜ
      X.symm.lower (sub_pos.2 h') (sub_lt_self 1 hr') :=
  X.symm.lowerMap _ _ _ _ (flipIso φ)

theorem upperMap_refl {r : ℝ} (hr : 0 < r) (h : r < 1)
    (x : X.symm.lower (sub_pos.2 h) (sub_lt_self 1 hr)) :
    X.upperMap hr h hr h (OrderIso.refl _) x = x := by
  have he : flipIso (OrderIso.refl (Icc r 1)) = OrderIso.refl _ :=
    RelIso.ext fun q => Subtype.ext (sub_sub_cancel 1 (q : ℝ))
  unfold upperMap
  rw [he]
  exact X.symm.lowerMap_refl _ _ x

theorem upperMap_trans {r r' r'' : ℝ} (hr : 0 < r) (h : r < 1) (hr' : 0 < r') (h' : r' < 1)
    (φ : Icc r 1 ≃o Icc r' 1) (hr'' : 0 < r'') (h'' : r'' < 1) (ψ : Icc r' 1 ≃o Icc r'' 1)
    (x : X.symm.lower (sub_pos.2 h) (sub_lt_self 1 hr)) :
    X.upperMap hr h hr'' h'' (φ.trans ψ) x =
      X.upperMap hr' h' hr'' h'' ψ (X.upperMap hr h hr' h' φ x) := by
  have he : flipIso (φ.trans ψ) = (flipIso φ).trans (flipIso ψ) :=
    RelIso.ext fun q => Subtype.ext (congrArg (fun y : Icc r' 1 => 1 - (ψ y : ℝ))
      (Subtype.ext (sub_sub_cancel 1 _).symm))
  unfold upperMap
  rw [he]
  exact X.symm.lowerMap_trans _ _ _ _ _ _ _ _ x

theorem upperGlue_upperMap_left {r r' : ℝ} (hr : 0 < r) (h : r < s) (hs : s < 1) (hr' : 0 < r')
    (h' : r' < s') (hs' : s' < 1) (φ : Icc r s ≃o Icc r' s') (ψ : Icc s 1 ≃o Icc s' 1)
    (χ : Icc r 1 ≃o Icc r' 1) (hj : ChainFactorization.Joins φ ψ χ) (q : Y.cylinder h) :
    (X.upperGlue hr' h' hs').proj (Sum.inl (Y.cylinderMap h h' φ q)) =
      X.upperMap hr (h.trans hs) hr' (h'.trans hs') χ
        ((X.upperGlue hr h hs).proj (Sum.inl q)) :=
  (congrArg (X.symm.collarIncl (sub_pos.2 (h'.trans hs')) (sub_lt_self 1 hr'))
    (show (q.1, (⟨1 - φ q.2, sub_nonneg.2 ((φ q.2).2.2.trans hs'.le),
          sub_le_sub_left (φ q.2).2.1 1⟩ : Icc 0 (1 - r'))) =
        (q.1, flipIso χ ⟨1 - q.2, sub_nonneg.2 (q.2.2.2.trans hs.le),
          sub_le_sub_left q.2.2.1 1⟩) from
      Prod.ext rfl (Subtype.ext (congrArg (fun v => 1 - v)
        (hj.1 q.2 _ (sub_sub_cancel 1 (q.2 : ℝ)).symm))))).trans
    (X.symm.lowerMap_collarIncl (sub_pos.2 (h.trans hs)) (sub_lt_self 1 hr)
      (sub_pos.2 (h'.trans hs')) (sub_lt_self 1 hr') (flipIso χ)
      (q.1, ⟨1 - q.2, sub_nonneg.2 (q.2.2.2.trans hs.le), sub_le_sub_left q.2.2.1 1⟩)).symm

theorem upperGlue_upperMap_right {r r' : ℝ} (hr : 0 < r) (h : r < s) (hs : s < 1) (hr' : 0 < r')
    (h' : r' < s') (hs' : s' < 1) (φ : Icc r s ≃o Icc r' s') (ψ : Icc s 1 ≃o Icc s' 1)
    (χ : Icc r 1 ≃o Icc r' 1) (hj : ChainFactorization.Joins φ ψ χ)
    (x : X.symm.lower (sub_pos.2 hs) (sub_lt_self 1 (hr.trans h))) :
    (X.upperGlue hr' h' hs').proj
        (Sum.inr (X.upperMap (hr.trans h) hs (hr'.trans h') hs' ψ x)) =
      X.upperMap hr (h.trans hs) hr' (h'.trans hs') χ
        ((X.upperGlue hr h hs).proj (Sum.inr x)) := by
  refine X.symm.lower_ext _ _
    (f := fun x => (X.upperGlue hr' h' hs').proj
      (Sum.inr (X.upperMap (hr.trans h) hs (hr'.trans h') hs' ψ x)))
    (g := fun x => X.upperMap hr (h.trans hs) hr' (h'.trans hs') χ
      ((X.upperGlue hr h hs).proj (Sum.inr x))) (fun m => ?_) (fun q => ?_) x
  · unfold upperMap
    rw [lowerMap_leftIncl]
    exact (X.symm.lowerMap_leftIncl (sub_pos.2 (h.trans hs)) (sub_lt_self 1 hr)
      (sub_pos.2 (h'.trans hs')) (sub_lt_self 1 hr') _ m).symm
  · unfold upperMap
    rw [lowerMap_collarIncl]
    exact (congrArg (X.symm.collarIncl (sub_pos.2 (h'.trans hs')) (sub_lt_self 1 hr'))
      (show (q.1, (⟨flipIso ψ q.2, (flipIso ψ q.2).2.1,
            (flipIso ψ q.2).2.2.trans (sub_le_sub_left h'.le 1)⟩ : Icc 0 (1 - r'))) =
          (q.1, flipIso χ ⟨q.2, q.2.2.1, q.2.2.2.trans (sub_le_sub_left h.le 1)⟩) from
        Prod.ext rfl (Subtype.ext (congrArg (fun v => 1 - v) (hj.2 _ _ rfl))))).trans
      (X.symm.lowerMap_collarIncl (sub_pos.2 (h.trans hs)) (sub_lt_self 1 hr)
        (sub_pos.2 (h'.trans hs')) (sub_lt_self 1 hr') (flipIso χ)
        (q.1, ⟨q.2, q.2.2.1, q.2.2.2.trans (sub_le_sub_left h.le 1)⟩)).symm

end CollaredGluing

namespace SystemOfFields

variable {n : ℕ} (S : SystemOfFields (n + 1)) {M M' : Manifold (n + 1)} {Y : Manifold n}
  {p : BoundaryPart M Y} {p' : BoundaryPart M' Y}

/-- Homeomorphisms of lower parts keep their boundary values. -/
theorem map_lowerField (X : CollaredGluing p p') {d : S.BoundaryValue Y} {c : S.Field p.rest}
    (hc : p.Restricts d c) {s s' : ℝ} (h0 : 0 < s) (h1 : s < 1) (h0' : 0 < s') (h1' : s' < 1)
    (φ : Icc 0 s ≃o Icc 0 s') (a : S.EndField Y d) :
    S.map (Manifold.boundaryMap (X.lowerMap h0 h1 h0' h1' φ)) (S.lowerField X hc h0 h1 a) =
      S.lowerField X hc h0' h1' a := by
  have h₁ := Assembles.homeo (S := S)
    (Manifold.sumMap (Homeomorph.refl (p.rest.sum Y)) (Y.sideMap h0' h0 φ.symm))
    (S.sumEquiv _ _ (S.sumEquiv p.rest Y (c, a.1), S.sideField Y n.le_succ d h0'))
  rw [show S.map (Manifold.sumMap (Homeomorph.refl (p.rest.sum Y)) (Y.sideMap h0' h0 φ.symm)) _ =
      S.sumEquiv _ _ (S.sumEquiv p.rest Y (c, a.1), S.sideField Y n.le_succ d h0) from
    (S.map_sumEquiv _ _ _ _).trans (congrArg _ (Prod.ext (S.map_refl _ _)
      (S.map_sideField Y n.le_succ d h0' h0 _ fun _ => rfl)))] at h₁
  refine (((h₁.comp (S.assembles_lowerField X hc h0 h1 a)).comp_homeo
    (Manifold.boundaryMap (X.lowerMap h0 h1 h0' h1' φ))).congr_map fun q => Subtype.ext ?_).unique
      (S.assembles_lowerField X hc h0' h1' a)
  rcases q with (q | q) | q
  · exact X.lowerMap_leftIncl h0 h1 h0' h1' φ _
  · exact (X.lowerMap_collarIncl h0 h1 h0' h1' φ _).trans (congrArg (X.collarIncl h0' h1')
      (Prod.ext rfl (Subtype.ext (orderIso_right h0.le h0'.le φ))))
  · exact (X.lowerMap_collarIncl h0 h1 h0' h1' φ _).trans (congrArg (X.collarIncl h0' h1')
      (Prod.ext rfl (φ.apply_symm_apply q.2)))

end SystemOfFields

end BlobComplex

end
