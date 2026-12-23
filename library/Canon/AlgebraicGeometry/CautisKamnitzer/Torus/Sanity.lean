/-
Tests for the torus actions on the varieties of Cautis and Kamnitzer.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Torus
import Canon.AlgebraicGeometry.CautisKamnitzer.Loci
import Canon.AlgebraicGeometry.CautisKamnitzer.Variety.Sanity
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.LociExamples
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.ScalingHom

/-!
# Tests for the torus actions

The exponents of the source's action and of the action with weights `2, 0`; the images of lines
and planes in `ℂ⁴`; the laws of an action; the correspondences of caps and crossings are stable
and `q` is equivariant; the morphism `𝔾ₘ × Y → Y` exists, is unique and is not the trivial one.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits Submodule

namespace CautisKamnitzer.TorusSanity

variable {A : Type} [CommRing A] {N n : ℕ}

/-- The page's action multiplies `e_j` and `f_j` by `t ^ (-2j)`. -/
theorem mem_torusSMul_page (t : Aˣ) (L : Chain A N n) (k : ℕ) (v : Fin 2 × Fin N → A) :
    v ∈ L.member k → (fun p => ((t ^ (-2 * ((p.2 : ℕ) + 1 : ℤ)) : Aˣ) : A) * v p) ∈
      (L.torusSMul (-2) ![-2, -2] t).member k := fun hv => by
  rw [Chain.torusSMul, Chain.member_scale]
  refine ⟨v, hv, funext fun p => ?_⟩
  obtain ⟨b, j⟩ := p
  rw [LinearEquiv.coe_coe, scaleEquiv_apply]
  congr 3
  fin_cases b <;> simp [torusWeight] <;> ring

/-- With the weights `2, 0` it multiplies `e_j` by `t ^ (2j)` and `f_j` by `t ^ (2j - 2)`. -/
theorem mem_torusSMul_two (t : Aˣ) (L : Chain A N n) (k : ℕ) (v : Fin 2 × Fin N → A) :
    v ∈ L.member k → (fun p => ((t ^ (if p.1 = 0 then 2 * ((p.2 : ℕ) + 1 : ℤ)
      else 2 * (p.2 : ℕ))) : Aˣ) * v p) ∈ (L.torusSMul 2 ![2, 0] t).member k := fun hv => by
  rw [Chain.torusSMul, Chain.member_scale]
  refine ⟨v, hv, funext fun p => ?_⟩
  obtain ⟨b, j⟩ := p
  rw [LinearEquiv.coe_coe, scaleEquiv_apply]
  congr 3
  fin_cases b <;> simp [torusWeight]; ring

/-- A line spanned by a combination of `e₁` and `f₁` moves with the first weights. -/
theorem member_one_torusSMul (d : ℤ) (w : Fin 2 → ℤ) (t : ℂˣ) (c : ℂ) (L : Chain ℂ 2 2)
    (h : L.member 1 = span ℂ {Pi.single (0, 0) 1 + Pi.single (1, 0) c}) :
    (L.torusSMul d w t).member 1 =
      span ℂ {Pi.single (0, 0) ((t ^ w 0 : ℂˣ) : ℂ) + Pi.single (1, 0) ((t ^ w 1 : ℂˣ) * c)} := by
  rw [Chain.torusSMul, Chain.member_scale, h, map_span, Set.image_singleton]
  congr 2
  funext ⟨b, j⟩
  rw [LinearEquiv.coe_coe, scaleEquiv_apply]
  fin_cases b <;> fin_cases j <;> simp [torusWeight]

/-- A plane spanned by `e₁` and a combination of `e₂` and `f₁` moves with the step as well. -/
theorem member_two_torusSMul (d : ℤ) (w : Fin 2 → ℤ) (t : ℂˣ) (c : ℂ) (L : Chain ℂ 2 2)
    (h : L.member 2 = span ℂ {Pi.single (0, 0) 1, Pi.single (0, 1) 1 + Pi.single (1, 0) c}) :
    (Pi.single (0, 1) ((t ^ (w 0 + d) : ℂˣ) : ℂ) + Pi.single (1, 0) ((t ^ w 1 : ℂˣ) * c) :
      Fin 2 × Fin 2 → ℂ) ∈ (L.torusSMul d w t).member 2 := by
  rw [Chain.torusSMul, Chain.member_scale, h]
  refine ⟨Pi.single (0, 1) 1 + Pi.single (1, 0) c, subset_span (by simp), ?_⟩
  funext ⟨b, j⟩
  rw [LinearEquiv.coe_coe, scaleEquiv_apply]
  fin_cases b <;> fin_cases j <;> simp [torusWeight]

/-- The element one moves nothing. -/
theorem torusSMul_one (d : ℤ) (w : Fin 2 → ℤ) (L : Chain A N n) : L.torusSMul d w 1 = L := by
  refine Chain.ext_member fun k _ => ?_
  rw [Chain.torusSMul, Chain.member_scale,
    show (scaleEquiv fun p : Fin 2 × Fin N => (1 : Aˣ) ^ torusWeight d w p).toLinearMap =
      LinearMap.id from LinearMap.ext fun v => funext fun p => by simp [scaleEquiv_apply],
    Submodule.map_id]

/-- The moves compose by multiplication. -/
theorem torusSMul_mul (d : ℤ) (w : Fin 2 → ℤ) (s t : Aˣ) (L : Chain A N n) :
    L.torusSMul d w (s * t) = (L.torusSMul d w t).torusSMul d w s := by
  refine Chain.ext_member fun k _ => ?_
  simp only [Chain.torusSMul, Chain.member_scale, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun v => funext fun p => ?_
  simp [scaleEquiv_apply, mul_zpow, mul_assoc]

/-- The loci of the caps are stable and `q` is equivariant. -/
theorem torusSMul_inCapCorrespondence (d : ℤ) (w : Fin 2 → ℤ) (t : Aˣ) (i : Fin (n + 1))
    {M : Chain A N n} {L : Chain A N (n + 2)} (h : Chain.InCapCorrespondence i M L) :
    Chain.InCapCorrespondence i (M.torusSMul d w t) (L.torusSMul d w t) :=
  ⟨fun k hk => by rw [Chain.torusSMul, Chain.torusSMul, Chain.member_scale, Chain.member_scale,
      h.1 k hk],
    fun k hk hk' => by rw [Chain.torusSMul, Chain.torusSMul, Chain.member_scale,
      Chain.member_scale, h.2 k hk hk',
      map_scaleEquiv_comap_shift (isShiftCompatible_torusWeight d w t)]⟩

/-- The loci of the crossings are stable. -/
theorem torusSMul_inCrossingLocus (d : ℤ) (w : Fin 2 → ℤ) (t : Aˣ) (i : Fin (n + 1))
    {L L' : Chain A N (n + 2)} (h : Chain.InCrossingLocus i L L') :
    Chain.InCrossingLocus i (L.torusSMul d w t) (L'.torusSMul d w t) := fun k hk hk' => by
  rw [Chain.torusSMul, Chain.torusSMul, Chain.member_scale, Chain.member_scale, h k hk hk']

/-! ### The morphism -/

variable {Y : Scheme.{0}} {p : Y ⟶ Spec (.of ℂ)}

/-- The spectrum of `ℂ[T, T⁻¹]` over that of `ℂ`. -/
abbrev laurentMap :
    Spec (.of (LaurentPolynomial ℂ)) ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (LaurentPolynomial ℂ)))

/-- The value of a point at `T`. -/
def unitOfPoint (A : Type) [CommRing A] [Algebra ℂ A] (g : complexAlgebraPoints laurentMap A) :
    Aˣ :=
  Units.map ((VarietySanity.pointsEquivAlgHom (LaurentPolynomial ℂ) A g).toRingHom :
    LaurentPolynomial ℂ →* A) (LaurentPolynomial.isUnit_T 1).unit

/-- Every point is the point of its value at `T`. -/
theorem point_eq (A : Type) [CommRing A] [Algebra ℂ A] (g : complexAlgebraPoints laurentMap A) :
    g.1 = Spec.map (CommRingCat.ofHom
      (LaurentPolynomial.eval₂ (algebraMap ℂ A) (unitOfPoint A g))) := by
  rw [← (VarietySanity.pointsEquivAlgHom (LaurentPolynomial ℂ) A).symm_apply_apply g]
  show Spec.map (CommRingCat.ofHom (VarietySanity.pointsEquivAlgHom _ A g).toRingHom) = _
  congr 2
  refine RingHom.ext fun x => ?_
  induction x using LaurentPolynomial.induction_on' with
  | add x y hx hy => simp only [map_add, hx, hy]
  | C_mul_T m c =>
    rw [map_mul, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
    congr 1
    · exact (VarietySanity.pointsEquivAlgHom _ A g).commutes c
    · rw [show unitOfPoint A _ = Units.map ((VarietySanity.pointsEquivAlgHom _ A g).toRingHom :
        LaurentPolynomial ℂ →* A) (LaurentPolynomial.isUnit_T 1).unit from by
          rw [Equiv.symm_apply_apply]; rfl, ← map_zpow, Units.coe_map]
      refine congrArg _ ?_
      induction m using Int.induction_on with
      | zero => simp
      | succ m ih => rw [zpow_add_one, Units.val_mul, ← ih, IsUnit.unit_spec, ← LaurentPolynomial.T_add]
      | pred m ih =>
        rw [zpow_sub_one, Units.val_mul, ← ih]
        refine (LaurentPolynomial.isUnit_T 1).mul_right_cancel ?_
        rw [mul_assoc, ← LaurentPolynomial.T_add, IsUnit.val_inv_mul, mul_one, sub_add_cancel]

/-- The torus action exists. -/
theorem exists_isTorusAction (P : PointsModel N n p) (d : ℤ) (w : Fin 2 → ℤ) :
    ∃ act, IsTorusAction P d w act := by
  obtain ⟨act, hact, hpts⟩ := exists_scaleHom (r := laurentMap) P
    (fun A _ _ g i => unitOfPoint A g ^ torusWeight d w i) (fun A _ _ g => unitOfPoint A g ^ d)
    (fun A _ _ g => isShiftCompatible_torusWeight d w (unitOfPoint A g))
    fun A B _ _ _ _ f g g' e i => by
      rw [map_zpow]
      refine congrArg (fun u : Bˣ => u ^ torusWeight d w i) ?_
      have he : VarietySanity.pointsEquivAlgHom (LaurentPolynomial ℂ) B g' =
          f.comp (VarietySanity.pointsEquivAlgHom (LaurentPolynomial ℂ) A g) :=
        AlgHom.ext fun x => by
          show (Spec.preimage g'.1).hom x = f ((Spec.preimage g.1).hom x)
          rw [e, Spec.preimage_comp, Spec.preimage_map]
          rfl
      refine Units.ext ?_
      show (VarietySanity.pointsEquivAlgHom _ B g') _ = _
      rw [he]
      rfl
  refine ⟨act, hact, fun A _ _ t s y y' h₁ h₂ h₃ => ?_⟩
  let g₀ : complexAlgebraPoints laurentMap A := ⟨s ≫ pullback.fst _ p, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, h₂, y.2]⟩
  have ht : unitOfPoint A g₀ = t := by
    refine Units.ext ?_
    show (Spec.preimage (s ≫ pullback.fst _ p)).hom
      ((LaurentPolynomial.isUnit_T (R := ℂ) 1).unit : LaurentPolynomial ℂ) = _
    rw [h₁, Spec.preimage_map, IsUnit.unit_spec]
    show LaurentPolynomial.eval₂ (algebraMap ℂ A) t (LaurentPolynomial.T 1) = _
    rw [LaurentPolynomial.eval₂_T, zpow_one]
  have := hpts A ⟨s, by rw [← Category.assoc, h₂, y.2]⟩ g₀ y y' rfl h₂.symm h₃.symm
  rw [this]
  refine Chain.ext_member fun k _ => ?_
  simp only [Chain.torusSMul, Chain.member_scale]
  rw [ht]

/-- The torus action is unique. -/
theorem isTorusAction_unique {P : PointsModel N n p} {d : ℤ} {w : Fin 2 → ℤ}
    {act act' : pullback laurentMap p ⟶ Y} (h : IsTorusAction P d w act)
    (h' : IsTorusAction P d w act') : act = act' :=
  eq_of_forall_complexAlgebraPoints (p := pullback.snd laurentMap p ≫ p) fun A _ _ s => by
    obtain ⟨g, hg⟩ := exists_point_comp (pullback.fst laurentMap p) pullback.condition s
    obtain ⟨y, hy⟩ := exists_point_comp (pullback.snd laurentMap p) rfl s
    obtain ⟨z, hz⟩ := exists_point_comp act h.1 s
    obtain ⟨z', hz'⟩ := exists_point_comp act' h'.1 s
    rw [← hz, ← hz']
    refine congrArg Subtype.val ((P.pointsEquiv A).injective ?_)
    rw [h.2 A _ s.1 y z (hg.symm.trans (point_eq A g)) hy.symm hz.symm,
      h'.2 A _ s.1 y z' (hg.symm.trans (point_eq A g)) hy.symm hz'.symm]

/-- With the weights `2, 0` the projection is not the action. -/
theorem not_isTorusAction_snd (P : PointsModel 2 2 p) :
    ¬ IsTorusAction P 2 ![2, 0] (pullback.snd _ p) := fun h => by
  obtain ⟨L, h1, -⟩ := exists_chain_pair (u := Pi.single (0, 0) 1 + Pi.single (1, 0) 1)
    (v := Pi.single (0, 0) 1)
    (LinearIndependent.pair_iff.2 fun a b hab => by
      have e1 := congrFun hab (1, 0)
      have e0 := congrFun hab (0, 0)
      simp at e0 e1
      exact ⟨e1, by rw [e1, zero_add] at e0; exact e0⟩)
    (by rw [map_add, shift_two_single_zero, shift_two_single_zero, add_zero])
    (by rw [shift_two_single_zero]; exact zero_mem _)
  let t : ℂˣ := Units.mk0 2 two_ne_zero
  let y := (P.pointsEquiv ℂ).symm L
  have hs : Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (algebraMap ℂ ℂ) t)) ≫
      laurentMap = y.1 ≫ p := by
    rw [y.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun c => LaurentPolynomial.eval₂_C _ _ c
  have hfix := h.2 ℂ t (pullback.lift _ y.1 hs) y y (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _)
  rw [Equiv.apply_symm_apply] at hfix
  have hm := member_one_torusSMul 2 ![2, 0] t 1 L h1
  rw [← hfix, h1] at hm
  have hu : (Pi.single (0, 0) 1 + Pi.single (1, 0) 1 : Fin 2 × Fin 2 → ℂ) ∈
      span ℂ {(Pi.single (0, 0) ((t ^ (![2, 0] : Fin 2 → ℤ) 0 : ℂˣ) : ℂ) +
        Pi.single (1, 0) ((t ^ (![2, 0] : Fin 2 → ℤ) 1 : ℂˣ) * 1) : Fin 2 × Fin 2 → ℂ)} :=
    hm ▸ subset_span rfl
  obtain ⟨a, ha⟩ := mem_span_singleton.1 hu
  have e0 := congrFun ha (0, 0)
  have e1 := congrFun ha (1, 0)
  simp [t] at e0 e1
  rw [e1] at e0
  norm_num at e0

/-- The action exists on `Y_2`. -/
theorem exists_isTorusAction_two :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ Spec (.of ℂ)) (P : PointsModel 2 2 p), ∃ act,
      IsTorusAction P 2 ![2, 0] act ∧ act ≠ pullback.snd _ p := by
  obtain ⟨Y, p, ⟨P⟩, -⟩ := VarietySanity.exists_pointsModel (N := 2) (n := 2) le_rfl
  obtain ⟨act, h⟩ := exists_isTorusAction P 2 ![2, 0]
  exact ⟨Y, p, P, act, h, fun e => not_isTorusAction_snd P (e ▸ h)⟩

end CautisKamnitzer.TorusSanity

end
