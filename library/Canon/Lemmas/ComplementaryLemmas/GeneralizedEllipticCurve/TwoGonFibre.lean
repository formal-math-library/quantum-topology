import Canon.Lemmas.ComplementaryLemmas.GeneralizedEllipticCurve.NodeStalk
import Canon.Lemmas.ComplementaryLemmas.GeneralizedEllipticCurve.SolutionsBaseChange

/-!
# The points of two lines that meet in two points, over a field
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

open scoped MonObj

noncomputable section

namespace ComplementaryLemmas

namespace UnitIdempotent

/-- Over a field the only idempotents are zero and one. -/
theorem nonempty_equiv_of_field (L : Type u) [Field L] :
    Nonempty (Lˣ × Multiplicative (ZMod 2) ≃* UnitIdempotent L) := by
  have hd : ∀ z w : ZMod 2, decide (z + w ≠ 0) = (decide (z ≠ 0) ^^ decide (w ≠ 0)) := by decide
  have hi : ∀ z w : ZMod 2, decide (z ≠ 0) = decide (w ≠ 0) → z = w := by decide
  have hb : ∀ a b : Bool, (bif a then (1 : L) else 0) = (bif b then 1 else 0) → a = b := by
    rintro (_ | _) (_ | _) <;> simp
  let f : Lˣ × Multiplicative (ZMod 2) →* UnitIdempotent L :=
    { toFun p := TwoGon.onComponent (decide (p.2.toAdd ≠ 0)) p.1
      map_one' := rfl
      map_mul' p q := by
        rw [TwoGon.onComponent_mul, ← hd]
        rfl }
  refine ⟨MulEquiv.ofBijective f ⟨fun p q h => ?_, fun x => ?_⟩⟩
  · exact Prod.ext (congrArg unit h) (hi _ _ (hb _ _ (congrArg idem h)))
  · have h : x.idem = 0 ∨ x.idem - 1 = 0 :=
      mul_eq_zero.1 (by rw [mul_sub, mul_one, x.isIdem, sub_self])
    rcases h with h | h
    · exact ⟨(x.unit, .ofAdd 0), UnitIdempotent.ext rfl h.symm⟩
    · exact ⟨(x.unit, .ofAdd 1), UnitIdempotent.ext rfl (sub_eq_zero.1 h).symm⟩

/-- Isomorphic rings have the same units and idempotents. -/
def congr {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
    UnitIdempotent A ≃* UnitIdempotent B where
  __ := map e.toRingHom
  invFun := map e.symm.toRingHom
  left_inv _ := UnitIdempotent.ext (Units.ext (e.symm_apply_apply _)) (e.symm_apply_apply _)
  right_inv _ := UnitIdempotent.ext (Units.ext (e.apply_symm_apply _)) (e.apply_symm_apply _)

variable {K : Type u} [CommRing K]

/-- **The group of points over a field.** -/
theorem nonempty_points_equiv {L : Type u} [Field L] (s : Spec (.of L) ⟶ Spec (.of K)) :
    Nonempty ((Over.mk s ⟶ scheme K) ≃* Lˣ × Multiplicative (ZMod 2)) := by
  obtain ⟨e⟩ := nonempty_equiv_of_field L
  exact ⟨(pointsEquiv _).trans ((congr (Scheme.ΓSpecIso (.of L)).commRingCatIsoToRingEquiv).trans
    e.symm)⟩

end UnitIdempotent

namespace TwoGon

variable {K : Type u} [CommRing K] {m : ℕ}

section Points

variable {L : Type u} [Field L] {s : Spec (.of L) ⟶ Spec (.of K)}

variable (K m s) in
/-- The two singular points. -/
def singular (b : Bool) : Over.mk s ⟶ curve K m := firstLine 0 ≫ chart K m b

theorem toNode_ne_zero (x : UnitIdempotent Γ((Over.mk s).left, ⊤)) :
    toNode (K := K) m x ≠ firstLine 0 := by
  intro h
  have hu := isUnit_coord_toNode (K := K) (m := m) x
  rw [h, coord_firstLine_zero, coord_firstLine_one, add_zero] at hu
  have : Nontrivial Γ((Over.mk s).left, ⊤) := (isField_functions L).nontrivial
  exact not_isUnit_zero hu

theorem comp_incl_ne_singular (g : Over.mk s ⟶ UnitIdempotent.scheme K) (b : Bool) :
    g ≫ incl K m ≠ singular K m s b := by
  intro h
  rw [comp_incl, singular] at h
  cases b
  · exact toNode_ne_zero _ ((cancel_mono _).1 h)
  · obtain ⟨x, -, hx⟩ := exists_of_comp_chart_eq h
    exact toNode_ne_zero _ hx

theorem singular_injective : Function.Injective (singular K m s) := by
  intro a b h
  rcases Bool.eq_or_eq_not b a with h' | rfl
  · exact h'.symm
  · obtain ⟨x, hx, -⟩ := exists_of_comp_chart_eq h
    exact absurd hx (toNode_ne_zero _)

/-- A point outside the group is one of the two singular points. -/
theorem exists_singular_eq {x : Over.mk s ⟶ curve K m} (hx : ¬∃ y, y ≫ incl K m = x) :
    ∃ b, singular K m s b = x := by
  obtain ⟨b, g, rfl⟩ := (isOverCover_chart K m).exists_comp_eq s x
  rcases exists_toNode_eq_or_eq_zero (isField_functions L) g with ⟨z, rfl⟩ | rfl
  · exact absurd (exists_comp_incl_eq z b) hx
  · exact ⟨b, rfl⟩

/-- **There are two singular points.** -/
theorem card_singular : Nat.card {x : Over.mk s ⟶ curve K m // ¬∃ y, y ≫ incl K m = x} = 2 := by
  let f (b : Bool) : {x : Over.mk s ⟶ curve K m // ¬∃ y, y ≫ incl K m = x} :=
    ⟨singular K m s b, fun ⟨y, hy⟩ => comp_incl_ne_singular y b hy⟩
  have hf : Function.Bijective f := ⟨fun a b h => singular_injective (congrArg Subtype.val h),
    fun x => (exists_singular_eq x.2).imp fun b hb => Subtype.ext hb⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_bool]

/-- **The group exchanges the singular points.** -/
theorem exists_smul_eq {x x' : Over.mk s ⟶ curve K m} (hx : ¬∃ y, y ≫ incl K m = x)
    (hx' : ¬∃ y, y ≫ incl K m = x') :
    ∃ g : Over.mk s ⟶ UnitIdempotent.scheme K, lift g x ≫ act K m = x' := by
  obtain ⟨a, rfl⟩ := exists_singular_eq hx
  obtain ⟨b, rfl⟩ := exists_singular_eq hx'
  refine ⟨unitPoint 1 ≫ component K (b ^^ a), ?_⟩
  rw [singular, lift_comp_act, unitOf_unitPoint, one_scale, Bool.xor_assoc, Bool.xor_self,
    Bool.xor_false, singular]

theorem coord_firstLine_zero_eq {T : Over (Spec (.of K))} (i : Fin 2) :
    solutions.coord (firstLine (K := K) (m := m) (0 : Γ(T.left, ⊤))) i = 0 := by
  fin_cases i
  exacts [coord_firstLine_zero _, coord_firstLine_one _]

/-- Near a singular point the fibre over `L` looks like the node over `L`. -/
theorem exists_isOpenImmersion_singular {x : Over.mk s ⟶ curve K m}
    (hx : ¬∃ y, y ≫ incl K m = x) {y : ↥(pullback (curve K m).hom s)}
    (hy : ∀ h, pullback.lift x.left (𝟙 _) h (IsLocalRing.closedPoint L) = y) :
    ∃ e : (node L m).left ⟶ pullback (curve K m).hom s, IsOpenImmersion e ∧
      e ((firstLine 0 : Over.mk (𝟙 (Spec (.of L))) ⟶ node L m).left
        (IsLocalRing.closedPoint L)) = y := by
  obtain ⟨b, rfl⟩ := exists_singular_eq hx
  obtain ⟨β, hβ, hβ'⟩ := solutions.exists_isPullback (K := K) (e := nodeEquations m) s
  have hw : (β ≫ (chart K m b).left) ≫ (curve K m).hom = (node L m).hom ≫ s := by
    rw [Category.assoc, Over.w, hβ.w]
  let e : (node L m).left ⟶ pullback (curve K m).hom s :=
    pullback.lift (β ≫ (chart K m b).left) (node L m).hom hw
  have he : IsPullback β e (chart K m b).left (pullback.fst _ _) := by
    refine IsPullback.of_bot (v₂₁ := pullback.snd _ _) (v₂₂ := (curve K m).hom) (h₃₁ := s) ?_
      (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)
    rw [Over.w, pullback.lift_snd]
    exact hβ
  refine ⟨e, MorphismProperty.of_isPullback he inferInstance, ?_⟩
  let z : Over.mk (𝟙 (Spec (.of L))) ⟶ node L m := firstLine 0
  let z' : Over.mk s ⟶ node K m := firstLine 0
  have hz : z.left ≫ β = z'.left := by
    refine solutions.ext_left ?_ fun i => ?_
    · rw [Category.assoc, hβ.w, Over.w_assoc, Over.w]
      exact Category.id_comp s
    · rw [Scheme.Hom.comp_appTop]
      refine (congrArg z.left.appTop (hβ' i)).trans ?_
      rw [solutions.appTop_tautological, solutions.appTop_tautological]
      have h₁ : solutions.coord z i = 0 := coord_firstLine_zero_eq i
      have h₂ : solutions.coord z' i = 0 := coord_firstLine_zero_eq i
      exact h₁.trans h₂.symm
  have hs : (singular K m s b).left ≫ (curve K m).hom = 𝟙 _ ≫ s :=
    (Over.w (singular K m s b)).trans (Category.id_comp s).symm
  refine Eq.trans ?_ (hy hs)
  refine congrArg (fun q : Spec (.of L) ⟶ pullback (curve K m).hom s =>
    q (IsLocalRing.closedPoint L)) (?_ : z.left ≫ e = _)
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc, hz]
    rfl
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    exact Over.w z

/-- **The singular points are ordinary double points** of the fibre. -/
theorem nonempty_completion_singular {x : Over.mk s ⟶ curve K 0}
    (hx : ¬∃ y, y ≫ incl K 0 = x) (y : ↥(pullback (curve K 0).hom s))
    (hy : ∀ h, pullback.lift x.left (𝟙 _) h (IsLocalRing.closedPoint L) = y) :
    Nonempty (AdicCompletion
      (IsLocalRing.maximalIdeal ((pullback (curve K 0).hom s).presheaf.stalk y))
      ((pullback (curve K 0).hom s).presheaf.stalk y) ≃+* MvPowerSeries (Fin 2) L ⧸
        Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) L)}) := by
  obtain ⟨e, _, he⟩ := exists_isOpenImmersion_singular hx hy
  obtain ⟨P, _, _, hP, _⟩ := exists_isLocalization_stalk L e he
  exact nonempty_completion_localization hP _

end Points

end TwoGon

end ComplementaryLemmas
