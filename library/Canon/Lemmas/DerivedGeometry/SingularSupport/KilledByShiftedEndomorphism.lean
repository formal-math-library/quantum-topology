import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Shift.ShiftedHom
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.Tactic.Ring

/-!
# Objects killed by powers of natural shifted endomorphisms

A homogeneous class `f` of degree `a` acting on a triangulated category is a natural map
`η : 𝟭 ⟶ shiftFunctor C a`. The graded endomorphism module of `X` is supported away from the
locus where `f` is invertible exactly when a power of `η` vanishes at `X`, the identity being
a generator. These objects form a thick subcategory: powers add along distinguished triangles.
So do the objects killed by every member of a family, that is, those with singular support in
a given closed conical subset, or in particular in the nilpotent cone.

* `CategoryTheory.ShiftedEndomorphism.power`: the powers of `η`.
* `CategoryTheory.ShiftedEndomorphism.killed`: the objects killed by a power of each member.
* `CategoryTheory.ShiftedEndomorphism.killed_iff_forall_comp`: the test on all maps out.
-/

namespace CategoryTheory.ShiftedEndomorphism

open Category Limits Pretriangulated ZeroObject

variable {C : Type*} [Category* C] [HasShift C ℤ]

/-- The `p`-th power of a natural map `η : 𝟭 ⟶ shiftFunctor C a` at `X`. -/
noncomputable def power {a : ℤ} (η : 𝟭 C ⟶ shiftFunctor C a) :
    (p : ℕ) → (X : C) → ShiftedHom X X ((p : ℤ) * a)
  | 0, X => ShiftedHom.mk₀ _ (by simp) (𝟙 X)
  | p + 1, X => (power η p X).comp (η.app X) (by push_cast; ring)

variable {a : ℤ} (η : 𝟭 C ⟶ shiftFunctor C a)

/-- The powers are natural. -/
@[reassoc]
lemma comp_power (p : ℕ) {X Y : C} (f : X ⟶ Y) :
    f ≫ power η p Y = power η p X ≫ f⟦(p : ℤ) * a⟧' := by
  induction p with
  | zero =>
    simp only [power, ShiftedHom.mk₀, id_comp]
    exact (shiftFunctorZero' C _ _).inv.naturality f
  | succ p ih =>
    have h := η.naturality f
    dsimp at h
    simp only [power, ShiftedHom.comp, reassoc_of% ih, assoc, ← Functor.map_comp_assoc, h]
    simp only [Functor.map_comp, assoc]
    congr 2
    exact (shiftFunctorAdd' C a _ _ _).inv.naturality f

/-- Powers add. -/
lemma power_add (p q : ℕ) (X : C) :
    power η (p + q) X =
      (power η p X).comp (power η q X) (show (q : ℤ) * a + p * a = ((p + q : ℕ) : ℤ) * a by
        push_cast; ring) := by
  induction q with
  | zero =>
    simp only [power]
    exact (ShiftedHom.comp_mk₀_id _ _ (by simp)).symm
  | succ q ih =>
    change (power η (p + q) X).comp (η.app X) _ = _
    rw [ih, ShiftedHom.comp_assoc (a₂₃ := ((q + 1 : ℕ) : ℤ) * a) (h₂₃ := by push_cast; ring)
      (h := by simp only [Nat.add_eq]; push_cast; ring)]
    rfl

/-- If `η` commutes with a shift up to a natural isomorphism, so do its powers. -/
lemma exists_power_shift {s : ℤ}
    (hη : ∃ c : shiftFunctor C a ⋙ shiftFunctor C s ≅ shiftFunctor C s ⋙ shiftFunctor C a,
      ∀ X, η.app (X⟦s⟧) = (η.app X)⟦s⟧' ≫ c.hom.app X) (p : ℕ) :
    ∃ e : shiftFunctor C ((p : ℤ) * a) ⋙ shiftFunctor C s ≅
        shiftFunctor C s ⋙ shiftFunctor C ((p : ℤ) * a),
      ∀ X, power η p (X⟦s⟧) = (power η p X)⟦s⟧' ≫ e.hom.app X := by
  obtain ⟨c, hc⟩ := hη
  induction p with
  | zero =>
    have h₀ : ((0 : ℕ) : ℤ) * a = 0 := by simp
    refine ⟨Functor.isoWhiskerRight (shiftFunctorZero' C _ h₀) _ ≪≫ Functor.leftUnitor _ ≪≫
      (Functor.rightUnitor _).symm ≪≫
        (Functor.isoWhiskerLeft _ (shiftFunctorZero' C _ h₀)).symm, fun X => ?_⟩
    simp [power, ShiftedHom.mk₀, ← Functor.map_comp_assoc]
  | succ p ih =>
    obtain ⟨e, he⟩ := ih
    have hp : a + (p : ℤ) * a = ((p + 1 : ℕ) : ℤ) * a := by push_cast; ring
    refine ⟨Functor.isoWhiskerRight (shiftFunctorAdd' C a _ _ hp) _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ e ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight c _ ≪≫ Functor.associator _ _ _ ≪≫
      (Functor.isoWhiskerLeft _ (shiftFunctorAdd' C a _ _ hp)).symm, fun X => ?_⟩
    have h := e.hom.naturality (η.app X)
    dsimp at h
    simp only [power, ShiftedHom.comp, he, hc, Functor.map_comp, assoc, Iso.trans_hom,
      NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Iso.symm_hom, Functor.isoWhiskerLeft_inv, id_comp]
    rw [← Functor.map_comp_assoc _ ((shiftFunctorAdd' C a _ _ hp).inv.app X),
      Iso.inv_hom_id_app, Functor.map_id, id_comp, reassoc_of% h]

variable {ι : Type*} {d : ι → ℤ}

/-- The objects killed by a power of every member of a family of shifted endomorphisms. -/
def killed (θ : (i : ι) → 𝟭 C ⟶ shiftFunctor C (d i)) [HasZeroMorphisms C] : ObjectProperty C :=
  fun X => ∀ i, ∃ p, power (θ i) p X = 0

section

variable [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  (θ : (i : ι) → 𝟭 C ⟶ shiftFunctor C (d i))

omit [∀ n : ℤ, (shiftFunctor C n).Additive] in
/-- An object is killed iff every map out of it is killed by a power of every member. -/
lemma killed_iff_forall_comp (X : C) :
    killed θ X ↔ ∀ i ⦃Y : C⦄ (f : X ⟶ Y), ∃ p, f ≫ power (θ i) p Y = 0 := by
  refine ⟨fun hX i Y f => (hX i).imp fun p hp => ?_, fun h i =>
    (h i (𝟙 X)).imp fun p hp => by simpa using hp⟩
  rw [comp_power, hp, zero_comp]

instance : (killed θ).IsStableUnderRetracts where
  of_retract {X Y} r hY i := (hY i).imp fun p hp => by
    have h := comp_power_assoc (θ i) p r.i (r.r⟦_⟧' )
    rw [hp, zero_comp, comp_zero, ← Functor.map_comp, r.retract, Functor.map_id, comp_id] at h
    exact h.symm

variable [HasZeroObject C]

instance : (killed θ).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, fun _ => ⟨0, (isZero_zero C).eq_of_src _ _⟩⟩

variable [Pretriangulated C]

instance : (killed θ).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ i => by
    obtain ⟨p, hp⟩ := h₁ i
    obtain ⟨q, hq⟩ := h₃ i
    set n : ℤ := (q : ℤ) * d i with hn
    obtain ⟨u, hu⟩ : ∃ u : T.obj₂ ⟶ T.obj₁⟦n⟧,
        power (θ i) q T.obj₂ = u ≫ (n.negOnePow • T.mor₁⟦n⟧' ) :=
      Triangle.coyoneda_exact₂ _ (Triangle.shift_distinguished T hT n)
        (power (θ i) q T.obj₂) (by
          change power (θ i) q T.obj₂ ≫ (n.negOnePow • T.mor₂⟦n⟧' ) = 0
          rw [Linear.comp_units_smul, ← comp_power, hq, comp_zero, smul_zero])
    refine ⟨q + p, ?_⟩
    rw [power_add, ShiftedHom.comp, hu, assoc, Linear.units_smul_comp,
      ← Functor.map_comp_assoc, comp_power, hp, zero_comp, Functor.map_zero, zero_comp,
      smul_zero, comp_zero]

omit [HasZeroObject C] [Pretriangulated C] in
/-- If each member commutes with shifts up to natural isomorphisms, killed objects are stable
under shifts. -/
lemma killed_isStableUnderShift
    (hθ : ∀ (i : ι) (s : ℤ), ∃ c : shiftFunctor C (d i) ⋙ shiftFunctor C s ≅
        shiftFunctor C s ⋙ shiftFunctor C (d i),
      ∀ X : C, (θ i).app (X⟦s⟧) = ((θ i).app X)⟦s⟧' ≫ c.hom.app X) :
    (killed θ).IsStableUnderShift ℤ where
  isStableUnderShiftBy s := ⟨fun X hX i => (hX i).imp fun p hp => by
    obtain ⟨e, he⟩ := exists_power_shift (θ i) (hθ i s) p
    rw [he, hp, Functor.map_zero, zero_comp]⟩

/-- If each member commutes with shifts, killed objects form a triangulated subcategory, closed
under retracts by the instance above: the thick subcategory cut out by a support condition. -/
lemma killed_isTriangulated
    (hθ : ∀ (i : ι) (s : ℤ), ∃ c : shiftFunctor C (d i) ⋙ shiftFunctor C s ≅
        shiftFunctor C s ⋙ shiftFunctor C (d i),
      ∀ X : C, (θ i).app (X⟦s⟧) = ((θ i).app X)⟦s⟧' ≫ c.hom.app X) :
    (killed θ).IsTriangulated :=
  have := killed_isStableUnderShift θ hθ
  { }

end

end CategoryTheory.ShiftedEndomorphism
