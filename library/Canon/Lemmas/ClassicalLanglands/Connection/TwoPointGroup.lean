import Canon.Lemmas.ClassicalLanglands.Connection.TrivialFamily

/-!
# The group scheme with two points

Away from characteristic two the spectrum of the group algebra of `ℤ/2` is a group scheme with two
points: it has no vector fields, its identity is an open immersion, and the idempotent `(1 + T)/2`
is one at the identity and zero at the other point.

## Main results

* `ClassicalLanglands.TwoPointGroup.vectorField_eq_zero`: there are no vector fields.
* `ClassicalLanglands.TwoPointGroup.pullSection_one`: the value at the identity is the counit.
* `ClassicalLanglands.TwoPointGroup.isOpenImmersion_one`: the identity is an open immersion.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  DerivedGeometry TopologicalSpace

namespace ClassicalLanglands.TwoPointGroup

attribute [local instance] sectionsAlgebra

variable (k : Type u) [Field k]

/-- The group algebra of `ℤ/2`. -/
abbrev Functions : Type u := AddMonoidAlgebra k (ZMod 2)

/-- The group scheme with two points. -/
abbrev space : Over (Spec (CommRingCat.of k)) :=
  (Spec (CommRingCat.of (Functions k))).asOver (Spec (CommRingCat.of k))

/-- The element `T`. -/
abbrev flip : Functions k := AddMonoidAlgebra.single 1 1

lemma flip_mul_flip : flip k * flip k = 1 := by
  rw [AddMonoidAlgebra.single_mul_single, _root_.one_mul, show (1 : ZMod 2) + 1 = 0 from rfl]
  rfl

lemma algebraMap_eq_single (c : k) :
    algebraMap k (Functions k) c = AddMonoidAlgebra.single 0 c := by
  simp

lemma exists_eq (x : Functions k) :
    ∃ c d : k, x = algebraMap k _ c + algebraMap k _ d * flip k := by
  refine ⟨x.coeff 0, x.coeff 1, ?_⟩
  rw [algebraMap_eq_single, algebraMap_eq_single, AddMonoidAlgebra.single_mul_single, zero_add,
    _root_.mul_one]
  ext i
  rcases (show i = 0 ∨ i = 1 by revert i; decide) with rfl | rfl <;> simp

/-- The functions on the two points. -/
def functionsEquiv : Functions k ≃+* Γ((space k).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (Functions k))).symm.commRingCatIsoToRingEquiv

lemma functionsEquiv_algebraMap (c : k) :
    functionsEquiv k (algebraMap k _ c) = algebraMap k Γ((space k).left, ⊤) c := by
  have e : (Spec.map (CommRingCat.ofHom (algebraMap k (Functions k)))).appLE ⊤ ⊤ le_top =
      (Spec.map (CommRingCat.ofHom (algebraMap k (Functions k)))).appTop := by
    simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    exact Category.comp_id _
  change (CommRingCat.ofHom (algebraMap k (Functions k)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (Functions k))).inv).hom c =
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap k (Functions k)))).appLE ⊤ ⊤ le_top).hom c
  rw [e, Scheme.ΓSpecIso_inv_naturality]

variable {k}

lemma apply_algebraMap {X : Over (Spec (CommRingCat.of k))} {V : X.left.Opens}
    (P : vectorFields X V) (c : k) : vectorFieldApply P (algebraMap k Γ(X.left, V) c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, TrivialFamily.apply_one, smul_zero]

lemma isUnit_two [NeZero (2 : k)] {X : Over (Spec (CommRingCat.of k))} {V : X.left.Opens} :
    IsUnit (2 : Γ(X.left, V)) := by
  have h := (isUnit_iff_ne_zero.2 (two_ne_zero (α := k))).map (algebraMap k Γ(X.left, V))
  rwa [map_ofNat] at h

variable [NeZero (2 : k)]

/-- A vector field kills the restrictions of the global functions. -/
lemma apply_restrict_top {V : (space k).left.Opens} (P : vectorFields (space k) V)
    (x : Functions k) :
    vectorFieldApply P (restrictSections (space k) le_top (functionsEquiv k x)) = 0 := by
  obtain ⟨c, d, rfl⟩ := exists_eq k x
  set t := restrictSections (space k) (le_top : V ≤ ⊤) (functionsEquiv k (flip k))
  have ht : t * t = 1 := by
    rw [← map_mul, ← map_mul, flip_mul_flip, map_one, map_one]
  have h0 : vectorFieldApply P t = 0 := by
    have e := vectorFieldApply_mul P t t
    rw [ht, TrivialFamily.apply_one] at e
    have e2 : (2 * t) * vectorFieldApply P t = 0 := by linear_combination -e
    exact (isUnit_two.mul (IsUnit.of_mul_eq_one _ ht)).mul_right_eq_zero.1 e2
  simp only [map_add, map_mul, functionsEquiv_algebraMap, AlgHom.commutes,
    vectorFieldApply_mul, apply_algebraMap, MulZeroClass.mul_zero, zero_add, h0, t]

/-- The two points have no vector fields. -/
theorem vectorField_eq_zero {U : (space k).left.Opens} (P : vectorFields (space k) U) : P = 0 := by
  have : IsAffine (space k).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (Functions k))))
  refine Subtype.ext (Subtype.ext (funext fun V => LinearMap.ext fun s => ?_))
  change vectorFieldApply (restrictVectorField V.2 P) s = 0
  refine eq_of_restrictSections_eq (space k) (fun i : {f : Γ((space k).left, ⊤) //
      (space k).left.basicOpen f ≤ V.1} => (space k).left.basicOpen i.1) (fun i => i.2)
    (le_iSup_basicOpen (isAffineOpen_top _) le_top) _ _ fun i => ?_
  rw [map_zero, restrictSections_vectorFieldApply]
  obtain ⟨a, N, e⟩ := exists_mul_pow_eq (isAffineOpen_top _) i.1 (restrictSections (space k) i.2 s)
  set Q := restrictVectorField i.2 (restrictVectorField V.2 P)
  set f' := restrictSections (space k) ((space k).left.basicOpen_le i.1) i.1
  have kill : ∀ b : Γ((space k).left, ⊤),
      vectorFieldApply Q (restrictSections (space k) ((space k).left.basicOpen_le i.1) b) = 0 :=
    fun b => by
      obtain ⟨x, rfl⟩ := (functionsEquiv k).surjective b
      exact apply_restrict_top Q x
  have hN : vectorFieldApply Q (f' ^ N) = 0 := by
    rw [← map_pow]; exact kill _
  have e' := kill a
  rw [← e, vectorFieldApply_mul, hN, MulZeroClass.mul_zero, zero_add] at e'
  exact ((isUnit_restrict_self (isAffineOpen_top _) i.1).pow N).mul_right_eq_zero.1 e'

variable (k)

/-- The idempotent that is one at the identity and zero at the other point. -/
abbrev idem : Functions k := algebraMap k _ (1 / 2) * (1 + flip k)

lemma isIdempotentElem_idem : IsIdempotentElem (idem k) := by
  have h : algebraMap k (Functions k) (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap k (Functions k)) 2, ← map_mul, div_mul_cancel₀ _ two_ne_zero,
      map_one]
  unfold IsIdempotentElem idem
  linear_combination (algebraMap k (Functions k) (1 / 2) ^ 2) * flip_mul_flip k +
    (algebraMap k (Functions k) (1 / 2) * (1 + flip k)) * h

omit [NeZero (2 : k)] in
lemma counit_flip : Bialgebra.counitAlgHom k (Functions k) (flip k) = 1 := by
  simp

lemma counit_idem : Bialgebra.counitAlgHom k (Functions k) (idem k) = 1 := by
  rw [map_mul, map_add, map_one, counit_flip, AlgHom.commutes, Algebra.algebraMap_self_apply,
    one_add_one_eq_two, div_mul_cancel₀ _ two_ne_zero]

lemma idem_ne_one : idem k ≠ 1 := fun h => by
  have e := congrArg (fun p : Functions k => p.coeff 1) h
  rw [idem, algebraMap_eq_single, mul_add, _root_.mul_one, AddMonoidAlgebra.single_mul_single] at e
  simp [AddMonoidAlgebra.one_def] at e
  exact two_ne_zero e

omit [NeZero (2 : k)] in
/-- The value of a function at the identity is its counit. -/
lemma pullSection_one (x : Functions k)
    (h : (⊤ : (TrivialFamily.point k).left.Opens) ≤ η[space k].left ⁻¹ᵁ ⊤) :
    pullSection η[space k] h (functionsEquiv k x) =
      algebraMap k _ (Bialgebra.counitAlgHom k (Functions k) x) := by
  let ε : CommRingCat.of (Functions k) ⟶ CommRingCat.of k :=
    CommRingCat.ofHom (Bialgebra.counitAlgHom k (Functions k))
  have e1 : (Spec.map ε).appLE ⊤ ⊤ h = (Spec.map ε).appTop := by
    simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    exact Category.comp_id _
  change ((Scheme.ΓSpecIso (CommRingCat.of (Functions k))).inv ≫ (Spec.map ε).appLE ⊤ ⊤ h).hom x =
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      (TrivialFamily.point k).hom.appLE ⊤ ⊤ le_top).hom _
  rw [e1, ← Scheme.ΓSpecIso_inv_naturality]
  have e2 : (TrivialFamily.point k).hom.appLE ⊤ ⊤ le_top = 𝟙 _ := by
    change (𝟙 (Spec (CommRingCat.of k)) : Spec _ ⟶ _).appLE ⊤ ⊤ le_top = _
    simp [Scheme.Hom.appLE]
  rw [e2, Category.comp_id]
  rfl

/-- The identity is an open immersion. -/
theorem isOpenImmersion_one : IsOpenImmersion η[space k].left := by
  refine (isOpenImmersion_SpecMap_iff_of_surjective (R := CommRingCat.of (Functions k))
    (S := CommRingCat.of k) (CommRingCat.ofHom (Bialgebra.counitAlgHom k (Functions k)))
    fun c => ⟨algebraMap k (Functions k) c,
      (Bialgebra.counitAlgHom k (Functions k)).commutes c⟩).2
    ⟨1 - idem k, (isIdempotentElem_idem k).one_sub, le_antisymm (fun x hx => ?_) ?_⟩
  · obtain ⟨c, d, rfl⟩ := exists_eq k x
    have hx' : c + d = 0 := by
      have : Bialgebra.counitAlgHom k (Functions k)
          (algebraMap k _ c + algebraMap k _ d * flip k) = 0 := hx
      rwa [map_add, map_mul, counit_flip, AlgHom.commutes, AlgHom.commutes,
        Algebra.algebraMap_self_apply, Algebra.algebraMap_self_apply, _root_.mul_one] at this
    refine Ideal.mem_span_singleton.2 ⟨algebraMap k _ (-2 * d), ?_⟩
    have h : algebraMap k (Functions k) (1 / 2) * 2 = 1 := by
      rw [← map_ofNat (algebraMap k (Functions k)) 2, ← map_mul, div_mul_cancel₀ _ two_ne_zero,
        map_one]
    rw [eq_neg_of_add_eq_zero_left hx', map_neg, map_mul, map_neg, map_ofNat, idem]
    linear_combination (-(algebraMap k (Functions k) d) * (1 + flip k)) * h
  · refine Ideal.span_le.2 (Set.singleton_subset_iff.2 ?_)
    change Bialgebra.counitAlgHom k (Functions k) (1 - idem k) = 0
    rw [map_sub, map_one, counit_idem, sub_self]

end ClassicalLanglands.TwoPointGroup

end
