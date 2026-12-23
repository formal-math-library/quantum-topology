import Canon.CategoryTheory.Monoidal.CategoricalGroup.Basic
import Canon.CategoryTheory.Monoidal.Graphical.Pivotal
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace CategoricalGroupSanity

section Func

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- Objects of `Func(C, D)` are strong monoidal: `ε` and `μ` are invertible.
Catalogue: qt-def-category-of-monoidal-functors. -/
theorem isIso_ε_μ (F : MonoidalFunctor C D) (X Y : C) :
    IsIso (ε F.toFunctor) ∧ IsIso (μ F.toFunctor X Y) :=
  ⟨inferInstance, inferInstance⟩

/-- Morphisms of `Func(C, D)` are monoidal: they commute with the unit maps.
Catalogue: qt-def-category-of-monoidal-functors. -/
theorem hom_unit {F G : MonoidalFunctor C D} (α : F ⟶ G) :
    ε F.toFunctor ≫ α.hom.app (𝟙_ C) = ε G.toFunctor :=
  NatTrans.IsMonoidal.unit

/-- An object of `Func(M, N)` (discrete monoids) is a monoid hom on objects.
Catalogue: qt-def-category-of-monoidal-functors. -/
theorem discrete_obj_mul {M N : Type} [Monoid M] [Monoid N]
    (F : MonoidalFunctor (Discrete M) (Discrete N)) (m n : M) :
    (F.obj ⟨m * n⟩).as = (F.obj ⟨m⟩).as * (F.obj ⟨n⟩).as ∧ (F.obj ⟨1⟩).as = 1 :=
  ⟨(Discrete.eq_of_hom (μ F.toFunctor ⟨m⟩ ⟨n⟩)).symm, (Discrete.eq_of_hom (ε F.toFunctor)).symm⟩

/-- The trivial functor sends every object to `𝟙` and every morphism to `𝟙 (𝟙_ D)`.
Catalogue: qt-def-trivial-monoidal-functor. -/
theorem trivial_obj_map {X Y : C} (f : X ⟶ Y) :
    (MonoidalFunctor.trivial C D).obj X = 𝟙_ D ∧ (MonoidalFunctor.trivial C D).map f = 𝟙 (𝟙_ D) :=
  ⟨rfl, rfl⟩

/-- The tensor structure of the trivial functor is the unitor `𝟙 ⊗ 𝟙 ≅ 𝟙`.
Catalogue: qt-def-trivial-monoidal-functor. -/
theorem trivial_μ (X Y : C) : μ (MonoidalFunctor.trivial C D).toFunctor X Y = (λ_ (𝟙_ D)).hom :=
  rfl

/-- For discrete monoids the trivial functor is the monoidal functor of the trivial hom
`1 : M →* N`.
Catalogue: qt-def-trivial-monoidal-functor. -/
theorem trivial_discrete_iso (M N : Type) [Monoid M] [Monoid N] :
    Nonempty (MonoidalFunctor.trivial (Discrete M) (Discrete N) ≅
      ({ toFunctor := Discrete.monoidalFunctor (1 : M →* N) } :
        MonoidalFunctor (Discrete M) (Discrete N))) :=
  ⟨{ hom :=
      { hom := { app := fun _ => 𝟙 (𝟙_ (Discrete N)), naturality := fun _ _ _ => rfl }
        isMonoidal := ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩ }
     inv :=
      { hom := { app := fun _ => 𝟙 (𝟙_ (Discrete N)), naturality := fun _ _ _ => rfl }
        isMonoidal := ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩ }
     hom_inv_id := MonoidalFunctor.Hom.ext (NatTrans.ext (funext fun _ => Subsingleton.elim _ _))
     inv_hom_id := MonoidalFunctor.Hom.ext (NatTrans.ext (funext fun _ => Subsingleton.elim _ _)) }⟩

/-- A trivialization of `F` gives isomorphisms `F X ≅ 𝟙` for every `X`.
Catalogue: qt-def-trivialization-of-a-monoidal-functor. -/
theorem trivialization_nonempty_iso {F : MonoidalFunctor C D} (e : F.Trivialization) (X : C) :
    Nonempty (F.obj X ≅ 𝟙_ D) := by
  let e' : F ≅ MonoidalFunctor.trivial C D := e
  refine ⟨⟨e'.hom.hom.app X, e'.inv.hom.app X, ?_, ?_⟩⟩
  · exact congrArg (fun φ : F ⟶ F => φ.hom.app X) e'.hom_inv_id
  · exact congrArg (fun φ : MonoidalFunctor.trivial C D ⟶ _ => φ.hom.app X) e'.inv_hom_id

/-- The identity of `Discrete M` has no trivialization when `M ≠ 1`.
Catalogue: qt-def-trivialization-of-a-monoidal-functor. -/
theorem isEmpty_trivialization_id {M : Type} [Monoid M] (m : M) (hm : m ≠ 1) :
    IsEmpty (MonoidalFunctor.Trivialization
      ({ toFunctor := 𝟭 (Discrete M) } : MonoidalFunctor (Discrete M) (Discrete M))) := by
  refine ⟨fun e => ?_⟩
  let e' : _ ≅ MonoidalFunctor.trivial (Discrete M) (Discrete M) := e
  exact hm (Discrete.eq_of_hom (e'.hom.hom.app ⟨m⟩))

end Func

section Pi0

/-- `m ↦ [m]`, `M → π₀(Discrete M)`. -/
noncomputable def discreteToSkeleton (M : Type) [Monoid M] : M →* Skeleton (Discrete M) where
  toFun m := toSkeleton (Discrete.mk m)
  map_one' := rfl
  map_mul' a b := Skeleton.toSkeleton_tensorObj (Discrete.mk a) (Discrete.mk b)

theorem discreteToSkeleton_bijective (M : Type) [Monoid M] :
    Function.Bijective (discreteToSkeleton M) := by
  refine ⟨fun a b h => ?_, fun x => ⟨(Quotient.out x : Discrete M).as, Quotient.out_eq x⟩⟩
  have h' : toSkeleton (Discrete.mk a) = toSkeleton (Discrete.mk b) := h
  obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.1 h'
  exact Discrete.eq_of_hom e.hom

/-- `π₀(Discrete M) ≃* M`. -/
noncomputable def pi0DiscreteEquiv (M : Type) [Monoid M] : Skeleton (Discrete M) ≃* M :=
  (MulEquiv.ofBijective (discreteToSkeleton M) (discreteToSkeleton_bijective M)).symm

/-- `π₀` of the discrete monoidal category on `M` is `M`, as a monoid, via `[m] ↦ m`.
Catalogue: qt-def-set-monoid-of-isomorphism-classes-of-objects-0. -/
theorem pi0DiscreteEquiv_toSkeleton (M : Type) [Monoid M] (m : M) :
    pi0DiscreteEquiv M (toSkeleton (Discrete.mk m)) = m :=
  (MulEquiv.ofBijective (discreteToSkeleton M) (discreteToSkeleton_bijective M)).symm_apply_apply m

/-- The discrete monoidal category of a group is a gr-category.
Catalogue: qt-def-categorical-group. -/
theorem isCategoricalGroup_discrete (G : Type) [Group G] : IsCategoricalGroup (Discrete G) where
  isUnit_skeleton x := by
    have h := (Group.isUnit (pi0DiscreteEquiv G x)).map (pi0DiscreteEquiv G).symm
    rwa [MulEquiv.symm_apply_apply] at h

/-- Non-instance: the discrete monoidal category of `(ℕ, ·)` (here `Multiplicative ℕ`, whose only
unit is `1`) is a monoidal groupoid but not a gr-category.
Catalogue: qt-def-categorical-group. -/
theorem not_isCategoricalGroup_discrete_nat :
    ¬ IsCategoricalGroup (Discrete (Multiplicative ℕ)) := fun h => by
  have h2 := (h.isUnit_skeleton (toSkeleton (Discrete.mk (Multiplicative.ofAdd 1)))).map
    (pi0DiscreteEquiv (Multiplicative ℕ))
  rw [pi0DiscreteEquiv_toSkeleton] at h2
  obtain ⟨u, hu⟩ := h2
  have h3 := congrArg Multiplicative.toAdd u.mul_inv
  rw [toAdd_mul, hu] at h3
  simp only [toAdd_ofAdd, toAdd_one] at h3
  omega

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- A gr-category is in particular a groupoid.
Catalogue: qt-def-categorical-group. -/
theorem isGroupoid_of_isCategoricalGroup [IsCategoricalGroup C] : IsGroupoid C := inferInstance

/-- Agreement: for braided `C`, being a gr-category is being a braided 2-group.
Catalogue: qt-def-categorical-group. -/
theorem isCategoricalGroup_iff_isBraidedTwoGroup [BraidedCategory C] :
    IsCategoricalGroup C ↔ IsBraidedTwoGroup C := by
  constructor
  · intro h
    refine { toIsGroupoid := h.toIsGroupoid, exists_tensor_inverse := fun X => ?_ }
    obtain ⟨u, hu⟩ := h.isUnit_skeleton (toSkeleton X)
    have e1 : toSkeleton (Quotient.out (↑u⁻¹ : Skeleton C)) = ↑u⁻¹ := Quotient.out_eq _
    refine ⟨Quotient.out (↑u⁻¹ : Skeleton C), toSkeleton_eq_toSkeleton_iff.1 ?_,
      toSkeleton_eq_toSkeleton_iff.1 ?_⟩
    · refine (Skeleton.toSkeleton_tensorObj _ _).trans ?_
      rw [e1, ← hu]
      exact Units.mul_inv u
    · refine (Skeleton.toSkeleton_tensorObj _ _).trans ?_
      rw [e1, ← hu]
      exact Units.inv_mul u
  · intro h
    refine { toIsGroupoid := h.toIsGroupoid, isUnit_skeleton := fun x => ?_ }
    obtain ⟨Y, ⟨e⟩, ⟨e'⟩⟩ := h.exists_tensor_inverse (Quotient.out x)
    refine ⟨⟨x, toSkeleton Y, ?_, ?_⟩, rfl⟩
    · rw [← Quotient.out_eq x]
      exact (Skeleton.toSkeleton_tensorObj _ Y).symm.trans (Quotient.sound ⟨e⟩)
    · rw [← Quotient.out_eq x]
      exact (Skeleton.toSkeleton_tensorObj Y _).symm.trans (Quotient.sound ⟨e'⟩)

end Pi0

section Grading

variable {G H : Type} [Group G] [Group H]

/-- The projection `Discrete (G × H) → G` is a faithful `G`-grading (surjective, not injective).
Catalogue: qt-def-grading-of-a-monoidal-category-by-a-group. -/
theorem fst_isFaithful : GradingFunctor.IsFaithful
    ({ toFunctor := Discrete.monoidalFunctor (MonoidHom.fst G H) } :
      GradingFunctor G (Discrete (G × H))) :=
  fun g => ⟨Discrete.mk (g, 1), rfl⟩

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- Non-instance: the trivial grading `C → G` is not faithful when `G ≠ 1`.
Catalogue: qt-def-grading-of-a-monoidal-category-by-a-group. -/
theorem trivial_not_isFaithful (g : G) (hg : g ≠ 1) :
    ¬ GradingFunctor.IsFaithful (MonoidalFunctor.trivial C (Discrete G) : GradingFunctor G C) :=
  fun h => by
    obtain ⟨X, hX⟩ := h g
    exact hg hX.symm

/-- `C_g ⊗ C_h ⊆ C_{gh}`.
Catalogue: qt-def-grading-of-a-monoidal-category-by-a-group. -/
theorem component_tensor (d : GradingFunctor G C) {g h : G} {X Y : C}
    (hX : d.component g X) (hY : d.component h Y) : d.component (g * h) (X ⊗ Y) := by
  have hX' : (d.obj X).as = g := hX
  have hY' : (d.obj Y).as = h := hY
  have hμ := Discrete.eq_of_hom (μ d.toFunctor X Y)
  change (d.obj X).as * (d.obj Y).as = _ at hμ
  change (d.obj (X ⊗ Y)).as = g * h
  rw [← hμ, hX', hY']

/-- A morphism joins objects of the same degree, so with zero morphisms every object has degree
`1`. The linear category of `G`-graded vector spaces is graded by a direct sum, not in this sense.
-/
theorem as_obj_eq_one [Limits.HasZeroMorphisms C] (d : GradingFunctor G C) (X : C) :
    (d.obj X).as = 1 :=
  (Discrete.eq_of_hom (d.map (0 : X ⟶ 𝟙_ C))).trans
    (ObjectProperty.prop_unit (P := d.component 1))

end Grading

section Adjoint

variable {G A : Type} [Group G] [CommGroup A] (ρ : G →* MulAut A)

/-- The constant cochain `1` is a cocycle for any action (helper instance). -/
instance factOne :
    Fact (letI := MulAction.compHom A ρ;
      groupCohomology.IsMulActionCocycle₃ (fun _ : G × G × G => (1 : A))) :=
  let _ : MulAction G A := MulAction.compHom A ρ
  ⟨⟨fun g _ _ _ => show (1 : A) * 1 = 1 * 1 * ρ g 1 by simp only [mul_one, map_one]⟩⟩

/-- `C_G^1(A)`: the gr-category of `GrCategory` with trivial cocycle. -/
abbrev Gr1 : Type := GrCategory ρ (fun _ : G × G × G => (1 : A))

/-- The object `δ_g` of `C_G^1(A)`. -/
abbrev dg (g : G) : Gr1 ρ := TensorCat.DeltaCategory.of g

instance : IsGroupoid (Gr1 ρ) where
  all_isIso f := ⟨⟨TensorCat.DeltaCategory.homMk (TensorCat.DeltaCategory.as_eq_of_hom f).symm
      (TensorCat.DeltaCategory.scalar f)⁻¹,
    TensorCat.DeltaCategory.hom_ext (mul_inv_cancel _),
    TensorCat.DeltaCategory.hom_ext (inv_mul_cancel _)⟩⟩

instance (g : G) : ExactPairing (dg ρ g) (dg ρ g⁻¹) where
  coevaluation' := TensorCat.DeltaCategory.homMk (mul_inv_cancel g).symm 1
  evaluation' := TensorCat.DeltaCategory.homMk (inv_mul_cancel g) 1
  coevaluation_evaluation' :=
    TensorCat.DeltaCategory.hom_ext (show ρ g⁻¹ 1 * ((1 : A)⁻¹ * 1) = 1 * 1 by
      simp only [map_inv, map_one, inv_one, mul_one])
  evaluation_coevaluation' :=
    TensorCat.DeltaCategory.hom_ext (show (1 : A) * (1 * ρ g 1) = (1 : A)⁻¹ * (1 : A)⁻¹ by
      simp only [map_one, mul_one, inv_one])

/-- In `C_G^1(A)` the action of `δ_g` on `π₁ = End(δ_1) = A` induced by `Ad_{δ_g}`
is `ρ(g)`.
Catalogue: qt-con-adjoint-conjugation-action-of-a-2-group-on-itself. -/
theorem conjugationEnd_scalar (g : G) (u : End (𝟙_ (Gr1 ρ))) :
    TensorCat.DeltaCategory.scalar
        (conjugationEnd (dg ρ g) (dg ρ g⁻¹) u) =
      ρ g (TensorCat.DeltaCategory.scalar u) := by
  set e := Functor.Monoidal.εIso (adjointConjugation (dg ρ g) (dg ρ g⁻¹))
  have h1 : TensorCat.DeltaCategory.scalar e.hom * TensorCat.DeltaCategory.scalar e.inv = 1 :=
    congrArg TensorCat.DeltaCategory.scalar e.hom_inv_id
  have h2 : TensorCat.DeltaCategory.scalar
      (conjugationEnd (dg ρ g) (dg ρ g⁻¹) u) =
      TensorCat.DeltaCategory.scalar e.hom *
        (ρ g (TensorCat.DeltaCategory.scalar u) * TensorCat.DeltaCategory.scalar e.inv) := rfl
  rw [h2, mul_left_comm, h1, mul_one]

/-- `C_G^1(A)` is right rigid, `δ_g^ᘁ = δ_{g⁻¹}` (helper instance). -/
instance : RightRigidCategory (Gr1 ρ) where
  rightDual X :=
    { rightDual := dg ρ X.as⁻¹
      exact := (inferInstance : ExactPairing (dg ρ X.as) (dg ρ X.as⁻¹)) }

/-- `Ad` on morphisms in `C_G^1(A)`: for an automorphism `f` of `δ_g` (a scalar `a ∈ A`), the
component of `Ad(f)` at `δ_h` is the scalar `a · ρ(g h g⁻¹)(a)⁻¹`
(`f ⊗ δ_h ⊗ (f⁻¹)ᘁ`, with `(f⁻¹)ᘁ` the scalar `ρ(g⁻¹)(a⁻¹)` on `δ_{g⁻¹}`).
Catalogue: qt-con-adjoint-conjugation-action-of-a-2-group-on-itself. -/
theorem adjointActionFunctor_map_scalar (g h : G) (f : dg ρ g ⟶ dg ρ g) :
    TensorCat.DeltaCategory.scalar (((adjointActionFunctor (Gr1 ρ)).map f).hom.app (dg ρ h)) =
      TensorCat.DeltaCategory.scalar f *
        (ρ (g * h * g⁻¹) (TensorCat.DeltaCategory.scalar f))⁻¹ := by
  have hinv : TensorCat.DeltaCategory.scalar (inv f :) = (TensorCat.DeltaCategory.scalar f)⁻¹ :=
    eq_inv_of_mul_eq_one_right (congrArg TensorCat.DeltaCategory.scalar (IsIso.hom_inv_id f))
  change TensorCat.DeltaCategory.scalar f * ρ g (ρ h
    (TensorCat.DeltaCategory.scalar (rightAdjointMate (inv f :) :))) = _
  change _ * ρ g (ρ h ((1 : A)⁻¹ * (ρ g⁻¹ 1 * (ρ g⁻¹ (TensorCat.DeltaCategory.scalar (inv f :)) *
    ((1 : A)⁻¹ * (1 * (1 : A)⁻¹)))))) = _
  rw [hinv]
  simp only [inv_one, map_inv, MulAut.inv_apply, map_one, mul_one, one_mul, map_mul,
    MulAut.mul_apply]

end Adjoint

section AdjointGeneral

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- The `π₀`-action is `conjugationEnd` on representatives: `[X] ↦ conjugationEnd X Xᘁ`.
Catalogue: qt-con-adjoint-conjugation-action-of-a-2-group-on-itself. -/
theorem conjugationAction_toSkeleton [IsGroupoid C] [RightRigidCategory C] (X : C)
    (u : End (𝟙_ C)) : conjugationAction C (toSkeleton X) u = conjugationEnd X Xᘁ u :=
  rfl

/-- For braided `C` the action of `π₀(C)` on `π₁(C)` is trivial.
Catalogue: qt-con-adjoint-conjugation-action-of-a-2-group-on-itself. -/
theorem conjugationEnd_eq_id_of_braided [BraidedCategory C] [IsGroupoid C] (X X' : C)
    [ExactPairing X X'] : conjugationEnd X X' = MonoidHom.id _ := by
  refine MonoidHom.ext fun (u : 𝟙_ C ⟶ 𝟙_ C) => ?_
  refine eq_of_whiskerRight_eq_of_exactPairing X X' ?_
  unfold conjugationEnd
  rw [conjugation_unitEnd_whiskerRight, MonoidHom.id_apply]
  have h := BraidedCategory.braiding_naturality_left u X
  rw [braiding_tensorUnit_left, Category.assoc] at h
  calc _ = (λ_ X).inv ≫ ((λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ u) ≫ (ρ_ X).hom := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = _ := by rw [← h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end AdjointGeneral

section Defect

variable {k : Type} [CommRing k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [RightRigidCategory C]

/-- For a pivotal structure `ψ_X : X ≅ Xᘁᘁ` (monoidal: `ψ_{Y⊗Z} = can ∘ (ψ_Y ⊗ ψ_Z)`, the square
(4.3) for right double duals) the defect `t^W_{YZ}` is the identity.
Catalogue: qt-con-automorphisms-t-w-yz-measuring-the-failure-of-psi-to-be-a-te. -/
theorem doubleDualTensorDefect_pivot (ψ : ∀ X : C, X ≅ ((Xᘁ)ᘁ : C))
    (hψ : ∀ Y Z : C, (ψ (Y ⊗ Z)).hom = ((ψ Y).hom ⊗ₘ (ψ Z).hom) ≫
      (rightDualTensorIso Zᘁ Yᘁ).inv ≫ (rightDualTensorIso Y Z).homᘁ) (W Y Z : C) :
    doubleDualTensorDefect k ψ W Y Z = LinearMap.id := by
  have h := hψ Y Z
  refine LinearMap.ext fun f => ?_
  simp only [doubleDualTensorDefect, Linear.rightComp_apply, LinearMap.id_apply]
  rw [← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

/-- `ψ` rescaled by a unit `c`. -/
@[simps]
def scaledIso (c : kˣ) (ψ : ∀ X : C, X ≅ ((Xᘁ)ᘁ : C)) (X : C) : X ≅ ((Xᘁ)ᘁ : C) where
  hom := (c : k) • (ψ X).hom
  inv := ((c⁻¹ : kˣ) : k) • (ψ X).inv
  hom_inv_id := by
    simp only [Linear.comp_smul, Linear.smul_comp, Iso.hom_inv_id, smul_smul, Units.inv_mul,
      one_smul]
  inv_hom_id := by
    simp only [Linear.comp_smul, Linear.smul_comp, Iso.inv_hom_id, smul_smul, Units.mul_inv,
      one_smul]

/-- Rescaling `ψ` by `c` rescales `t^W_{YZ}` by `c²/c = c`.
Catalogue: qt-con-automorphisms-t-w-yz-measuring-the-failure-of-psi-to-be-a-te. -/
theorem doubleDualTensorDefect_smul [MonoidalPreadditive C] [MonoidalLinear k C] (c : kˣ)
    (ψ : ∀ X : C, X ≅ ((Xᘁ)ᘁ : C)) (W Y Z : C) :
    doubleDualTensorDefect k (scaledIso c ψ) W Y Z =
      (c : k) • doubleDualTensorDefect k ψ W Y Z := by
  refine LinearMap.ext fun f => ?_
  simp only [doubleDualTensorDefect, Linear.rightComp_apply, LinearMap.smul_apply,
    scaledIso_hom, scaledIso_inv, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
  congr 1
  simp only [Units.inv_mul_cancel_left]

end Defect

section Trace

variable {K : Type} [Field K] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear K C] [RightRigidCategory C]

/-- For a pivotal structure `ψ_X : X ≅ Xᘁᘁ`, `T^W_{YZ} = dim Hom(W, Y ⊗ Z)` (the spherical
Verlinde coefficient).
Catalogue: qt-con-automorphisms-t-w-yz-measuring-the-failure-of-psi-to-be-a-te. -/
theorem doubleDualTensorDefectTrace_pivot (ψ : ∀ X : C, X ≅ ((Xᘁ)ᘁ : C))
    (hψ : ∀ Y Z : C, (ψ (Y ⊗ Z)).hom = ((ψ Y).hom ⊗ₘ (ψ Z).hom) ≫
      (rightDualTensorIso Zᘁ Yᘁ).inv ≫ (rightDualTensorIso Y Z).homᘁ) (W Y Z : C)
    [FiniteDimensional K (W ⟶ Y ⊗ Z)] :
    doubleDualTensorDefectTrace K ψ W Y Z = Module.finrank K (W ⟶ Y ⊗ Z) := by
  rw [doubleDualTensorDefectTrace, doubleDualTensorDefect_pivot ψ hψ, LinearMap.trace_id]

end Trace

section Models

/-- Reduction mod 2 as a hom of multiplicative groups. -/
def modTwo : Multiplicative ℤ →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))

/-- The monoidal functor `Discrete ℤ → Discrete ℤ/2` induced by reduction mod 2 (a group hom as a
monoidal functor of discrete monoidal categories): an object of `Func(Discrete ℤ, Discrete ℤ/2)`.
Catalogue: qt-def-category-of-monoidal-functors. -/
def modTwoFunctor :
    MonoidalFunctor (Discrete (Multiplicative ℤ)) (Discrete (Multiplicative (ZMod 2))) :=
  { toFunctor := Discrete.monoidalFunctor modTwo }

/-- The identity monoidal functor of `(Type, ×)`. -/
def idType : MonoidalFunctor (Type) (Type) := { toFunctor := 𝟭 (Type) }

/-- The monoidal natural transformation `𝟭 (Type) ⟶ 1` to the trivial monoidal functor,
`X → 𝟙_ = PUnit`: a morphism of `Func(Type, Type)` that is not an identity.
Catalogue: qt-def-category-of-monoidal-functors. -/
def toTrivialHom : MonoidalFunctor.Hom idType (MonoidalFunctor.trivial (Type) (Type)) where
  hom := { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit }
  isMonoidal := { unit := rfl, tensor := fun _ _ => rfl }

/-- `C_G^1(A)` is a gr-category: `δ_g ⊗ δ_{g⁻¹} = δ_1` (helper, any `G`, `A`, `ρ`). -/
theorem isCategoricalGroup_gr1 {G A : Type} [Group G] [CommGroup A] (ρ : G →* MulAut A) :
    IsCategoricalGroup (Gr1 ρ) where
  isUnit_skeleton x := by
    obtain ⟨X, rfl⟩ : ∃ X, toSkeleton X = x := ⟨_, Quotient.out_eq x⟩
    let Y : Gr1 ρ := TensorCat.DeltaCategory.of X.as⁻¹
    have e : ∀ Z W : Gr1 ρ, Z.as = W.as → Nonempty (Z ≅ W) :=
      fun Z W h => ⟨⟨TensorCat.DeltaCategory.homMk h 1, TensorCat.DeltaCategory.homMk h.symm 1, TensorCat.DeltaCategory.hom_ext (mul_one 1),
        TensorCat.DeltaCategory.hom_ext (mul_one 1)⟩⟩
    refine ⟨⟨toSkeleton X, toSkeleton Y, ?_, ?_⟩, rfl⟩
    · exact (Skeleton.toSkeleton_tensorObj X Y).symm.trans
        (Quotient.sound (e (X ⊗ Y) (𝟙_ _) (mul_inv_cancel X.as)))
    · exact (Skeleton.toSkeleton_tensorObj Y X).symm.trans
        (Quotient.sound (e (Y ⊗ X) (𝟙_ _) (inv_mul_cancel X.as)))

/-- Through the `π₀`-action: in `C_G^1(A)` the class `[δ_g] ∈ π₀` acts on `π₁ = A` by
`ρ(g)`.
Catalogue: qt-con-adjoint-conjugation-action-of-a-2-group-on-itself. -/
theorem conjugationAction_scalar {G A : Type} [Group G] [CommGroup A] (ρ : G →* MulAut A)
    (g : G) (u : End (𝟙_ (Gr1 ρ))) :
    TensorCat.DeltaCategory.scalar (conjugationAction (Gr1 ρ) (toSkeleton (dg ρ g)) u) =
      ρ g (TensorCat.DeltaCategory.scalar u) := by
  rw [conjugationAction_toSkeleton]
  exact conjugationEnd_scalar ρ g u

/-- The identity of `C_G^1(A)` with the trivial action, as an object of `Func`. -/
def idGr1 (G A : Type) [Group G] [CommGroup A] :
    MonoidalFunctor (Gr1 (1 : G →* MulAut A)) (Gr1 (1 : G →* MulAut A)) :=
  { toFunctor := 𝟭 _ }

/-- The monoidal automorphism of the identity of `C_G^1(A)` (trivial action) with component
`χ(g)` on `δ_g`, for a hom `χ : G →* A`. Its tensor equation is `χ(gh) = χ(g) χ(h)`.
Catalogue: qt-def-category-of-monoidal-functors. -/
def chiHom {G A : Type} [Group G] [CommGroup A] (χ : G →* A) : idGr1 G A ⟶ idGr1 G A where
  hom :=
    { app X := TensorCat.DeltaCategory.homMk rfl (χ X.as)
      naturality X Y f := TensorCat.DeltaCategory.hom_ext <| by
        change TensorCat.DeltaCategory.scalar f * χ Y.as =
          χ X.as * TensorCat.DeltaCategory.scalar f
        rw [← TensorCat.DeltaCategory.as_eq_of_hom f, mul_comm] }
  isMonoidal :=
    { unit := TensorCat.DeltaCategory.hom_ext <| by
        change (1 : A) * χ 1 = 1
        rw [map_one, mul_one]
      tensor X Y := TensorCat.DeltaCategory.hom_ext <| by
        change (1 : A) * χ (X.as * Y.as) = χ X.as * (1 : G →* MulAut A) X.as (χ Y.as) * 1
        rw [map_mul, MonoidHom.one_apply, MulAut.one_apply, one_mul, mul_one] }

/-- `chiHom` at `χ = id` on `ℤ/2`: a morphism of `Func(C_{ℤ/2}^1(ℤ/2), C_{ℤ/2}^1(ℤ/2))` whose
monoidality is the multiplicativity of `χ` (helper model). -/
abbrev chiHomZ2 :
    idGr1 (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) ⟶ idGr1 _ _ :=
  chiHom (MonoidHom.id _)

/-- The model `chiHomZ2` is not the identity: its component on `δ_g`, `g ≠ 1`, is `g ≠ 1`.
Catalogue: qt-def-category-of-monoidal-functors. -/
theorem chiHomZ2_ne_id : chiHomZ2 ≠ 𝟙 _ := fun h => by
  have h' := congrArg (fun α : idGr1 _ _ ⟶ idGr1 _ _ =>
    TensorCat.DeltaCategory.scalar (α.hom.app (dg 1 (Multiplicative.ofAdd 1)))) h
  exact absurd h' (by decide)

/-- `chiHomZ2` stated as a term of `MonoidalFunctor.Hom`: the monoidal automorphism of the
identity of `C_{ℤ/2}^1(ℤ/2)` with component `g` on `δ_g` (not the identity, `chiHomZ2_ne_id`).
Catalogue: qt-def-category-of-monoidal-functors. -/
def chiHomZ2Model :
    MonoidalFunctor.Hom (idGr1 (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))
      (idGr1 (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) :=
  chiHomZ2

/-- The trivial action of `ℤ/2` on `ℤ/3`. -/
abbrev trivAct : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 3)) := 1

/-- The gr-category `C_{ℤ/2}^1(ℤ/3)` (EGNO's `C_G^ω(A)` with `ω = 1`): objects `δ_g`, `g ∈ ℤ/2`,
automorphisms `ℤ/3`, trivial associator; `π₀ = ℤ/2`, `π₁ = ℤ/3`, not discrete.
Catalogue: qt-def-categorical-group. -/
theorem isCategoricalGroup_gr1_z2_z3 : IsCategoricalGroup (Gr1 trivAct) :=
  isCategoricalGroup_gr1 trivAct

end Models

end CategoricalGroupSanity

namespace CategoricalGroupSanity

section FloorAdjoint

/-- The action of `ℤ` on `ℤ/3` in which the generator acts by inversion. -/
def invAct : Multiplicative ℤ →* MulAut (Multiplicative (ZMod 3)) :=
  zpowersHom (MulAut (Multiplicative (ZMod 3))) (MulEquiv.inv (Multiplicative (ZMod 3)))

/-- The action of `π₀` on `π₁` is genuinely non-trivial: in `C_ℤ^1(ℤ/3)`, `ℤ` acting on `ℤ/3` by
inversion, `δ_1` sends the generator `1 ∈ ℤ/3 = End(δ_0)` to `2 = -1`. Catches a conjugation
map that acts trivially on `π₁`.
Catalogue: qt-con-adjoint-conjugation-action-of-a-2-group-on-itself. -/
theorem conjugationEnd_invAct_scalar :
    TensorCat.DeltaCategory.scalar (conjugationEnd (dg invAct (Multiplicative.ofAdd 1))
      (dg invAct (Multiplicative.ofAdd 1)⁻¹)
        (TensorCat.DeltaCategory.homMk rfl (Multiplicative.ofAdd 1) : End (𝟙_ (Gr1 invAct)))) = Multiplicative.ofAdd 2 := by
  refine (conjugationEnd_scalar invAct (Multiplicative.ofAdd 1) _).trans ?_
  change invAct (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 2
  rw [invAct, zpowersHom_apply, toAdd_ofAdd, zpow_one, MulEquiv.inv_apply]
  rfl

end FloorAdjoint

section FloorDefect

variable {k : Type} [CommRing k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [RightRigidCategory C]

/-- For a pivotal structure `ψ` the automorphism `t^W_{YZ}` of `Hom(W, Y ⊗ Z)` fixes every
`f : W ⟶ Y ⊗ Z`. Catches a `t^W_{YZ}` acting on the wrong hom-space `Hom(Y ⊗ Z, W)`.
Catalogue: qt-con-automorphisms-t-w-yz-measuring-the-failure-of-psi-to-be-a-te. -/
theorem doubleDualTensorDefect_pivot_apply (ψ : ∀ X : C, X ≅ ((Xᘁ)ᘁ : C))
    (hψ : ∀ Y Z : C, (ψ (Y ⊗ Z)).hom = ((ψ Y).hom ⊗ₘ (ψ Z).hom) ≫
      (rightDualTensorIso Zᘁ Yᘁ).inv ≫ (rightDualTensorIso Y Z).homᘁ) {W Y Z : C}
    (f : W ⟶ Y ⊗ Z) : doubleDualTensorDefect k ψ W Y Z f = f := by
  rw [doubleDualTensorDefect_pivot ψ hψ, LinearMap.id_apply]

end FloorDefect

section FloorGr

/-- In a gr-category every class `x ∈ π₀(C)` is invertible: the inverse supplied by the defining
condition satisfies `x⁻¹ x = 1`. Catches a gr-category whose `π₀` is merely a monoid.
Catalogue: qt-def-categorical-group. -/
theorem isUnit_skeleton_unit_inv_mul {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [IsCategoricalGroup C] (x : Skeleton C) :
    (((IsCategoricalGroup.isUnit_skeleton x).unit⁻¹ : (Skeleton C)ˣ) : Skeleton C) * x = 1 :=
  (IsCategoricalGroup.isUnit_skeleton x).val_inv_mul

end FloorGr

section FloorTrivial

deriving instance DecidableEq for FreeMonoidalCategory

/-- The trivial functor sends every object to the unit object itself: into the free monoidal
category on `Bool` (where `𝟙 ⊗ 𝟙 ≠ 𝟙` as objects) the image of `unit` is `unit`. Catches a
constant functor at `𝟙 ⊗ 𝟙`.
Catalogue: qt-def-trivial-monoidal-functor. -/
theorem trivial_obj_free :
    (MonoidalFunctor.trivial (FreeMonoidalCategory Bool) (FreeMonoidalCategory Bool)).obj
      FreeMonoidalCategory.unit = FreeMonoidalCategory.unit := by
  decide

/-- The identity of `(Type, ×)` has no trivialization: it would give `PEmpty ≅ PUnit`. (There is
a morphism `𝟭 ⟶ 1`, `toTrivialHom`; a trivialization is an isomorphism.) Catches a
trivialization taken to be a mere morphism `F ⟶ 1`.
Catalogue: qt-def-trivialization-of-a-monoidal-functor. -/
theorem isEmpty_trivialization_typeId :
    IsEmpty (MonoidalFunctor.Trivialization
      ({ toFunctor := 𝟭 (Type) } : MonoidalFunctor (Type) (Type))) := by
  refine ⟨fun e => ?_⟩
  let e' : _ ≅ MonoidalFunctor.trivial (Type) (Type) := e
  exact PEmpty.elim ((e'.inv.hom.app PEmpty) PUnit.unit)

end FloorTrivial

section Agreement

/-- Mathlib agreement for `π₁(C)`: `End (𝟙_ C)` is the type `𝟙_ C ⟶ 𝟙_ C` of endomorphisms of
the unit object, with product composition (`f * g = g ≫ f`) and unit the identity.
Catalogue: qt-def-group-of-automorphisms-of-the-unit-object-1. -/
theorem end_tensorUnit_mathlib_agreement (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] :
    End (𝟙_ C) = (𝟙_ C ⟶ 𝟙_ C) ∧ (∀ f g : End (𝟙_ C), f * g = g ≫ f) ∧
      (1 : End (𝟙_ C)) = 𝟙 (𝟙_ C) :=
  ⟨rfl, fun _ _ => rfl, rfl⟩

/-- Mathlib agreement for `π₀(C)`: `Skeleton C` is the type of isomorphism classes of objects
(`toSkeleton` is onto and identifies exactly the isomorphic objects), with the monoid structure
induced by `⊗`: `[X][Y] = [X ⊗ Y]`, unit `[𝟙]`.
Catalogue: qt-def-set-monoid-of-isomorphism-classes-of-objects-0. -/
theorem skeleton_mathlib_agreement (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] :
    Function.Surjective (toSkeleton : C → Skeleton C) ∧
      (∀ X Y : C, toSkeleton X = toSkeleton Y ↔ Nonempty (X ≅ Y)) ∧
      (∀ X Y : C, toSkeleton X * toSkeleton Y = toSkeleton (X ⊗ Y)) ∧
      (1 : Skeleton C) = toSkeleton (𝟙_ C) :=
  ⟨fun x => ⟨Quotient.out x, Quotient.out_eq x⟩, fun _ _ => toSkeleton_eq_toSkeleton_iff,
    fun X Y => (Skeleton.toSkeleton_tensorObj X Y).symm, rfl⟩

/-- Mathlib agreement for the discrete monoidal category of a monoid `M`: `Discrete.monoidal M`
tensors objects by the multiplication of `M`, has unit object `1`, and has only identities.
Catalogue: qt-not-discrete-category. -/
theorem discrete_monoidal_mathlib_agreement (M : Type) [Monoid M] (a b : M) :
    (Discrete.monoidal M).tensorObj ⟨a⟩ ⟨b⟩ = ⟨a * b⟩ ∧
      (Discrete.monoidal M).tensorUnit = ⟨1⟩ ∧
      (∀ X Y : Discrete M, (X ⟶ Y) → X = Y) :=
  ⟨rfl, rfl, fun _ _ f => Discrete.ext (Discrete.eq_of_hom f)⟩

end Agreement

end CategoricalGroupSanity

namespace CategoricalGroupSanity

section MonoidGrading

/-- The grading of the discrete monoidal category on a monoid `M` along a monoid homomorphism
`M →* G`. -/
abbrev homGrading {M G : Type} [Monoid M] [Monoid G] (f : M →* G) :
    GradingFunctor G (Discrete M) :=
  { toFunctor := Discrete.monoidalFunctor f }

/-- The word length `FreeMonoid Bool →* Multiplicative ℕ`. -/
abbrev wordLength : FreeMonoid Bool →* Multiplicative ℕ :=
  FreeMonoid.lift fun _ => Multiplicative.ofAdd 1

/-- Value: the component of degree `g` of the grading along `f : M →* G` is the fibre of `f`. -/
theorem homGrading_component {M G : Type} [Monoid M] [Monoid G] (f : M →* G) (g : G) (m : M) :
    (homGrading f).component g (Discrete.mk m) ↔ f m = g :=
  Iff.rfl

/-- The grading along `f : M →* G` is faithful exactly when `f` is onto. -/
theorem homGrading_isFaithful_iff {M G : Type} [Monoid M] [Monoid G] (f : M →* G) :
    (homGrading f).IsFaithful ↔ Function.Surjective f :=
  ⟨fun h g => let ⟨X, hX⟩ := h g; ⟨X.as, hX⟩, fun h g => let ⟨m, hm⟩ := h g; ⟨Discrete.mk m, hm⟩⟩

/-- A grading by a monoid that is not a group: words in two letters, graded by their length. The
word `ab` has degree `2` and not degree `1`. -/
theorem wordLength_component :
    (homGrading wordLength).component (Multiplicative.ofAdd 2)
        (Discrete.mk (FreeMonoid.of true * FreeMonoid.of false)) ∧
      ¬ (homGrading wordLength).component (Multiplicative.ofAdd 1)
        (Discrete.mk (FreeMonoid.of true * FreeMonoid.of false)) := by
  constructor
  · change wordLength (FreeMonoid.of true * FreeMonoid.of false) = Multiplicative.ofAdd 2
    simp [wordLength]
    rfl
  · change ¬ wordLength (FreeMonoid.of true * FreeMonoid.of false) = Multiplicative.ofAdd 1
    simp [wordLength]

/-- The length grading is faithful: every `n` is the length of a word. -/
theorem wordLength_isFaithful : (homGrading wordLength).IsFaithful := by
  rw [homGrading_isFaithful_iff]
  intro n
  refine ⟨FreeMonoid.of true ^ Multiplicative.toAdd n, ?_⟩
  rw [map_pow]
  simp only [wordLength, FreeMonoid.lift_eval_of]
  rw [← ofAdd_nsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

/-- Non-example: the grading of `ℕ` by `ℕ` along `n ↦ 2 n` is not faithful, as nothing has
degree `1`. -/
theorem double_not_isFaithful :
    ¬ (homGrading (powMonoidHom 2 : Multiplicative ℕ →* Multiplicative ℕ)).IsFaithful := by
  rw [homGrading_isFaithful_iff]
  intro h
  obtain ⟨m, hm⟩ := h (Multiplicative.ofAdd 1)
  have h2 : 2 * Multiplicative.toAdd m = 1 := by
    have := congrArg Multiplicative.toAdd hm
    simpa [two_mul, pow_two] using this
  omega

variable {G : Type} [Monoid G] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- Non-example: the constant grading by a monoid with more than one element is not faithful. -/
theorem trivial_not_isFaithful_of_nontrivial [Nontrivial G] :
    ¬ GradingFunctor.IsFaithful (MonoidalFunctor.trivial C (Discrete G) : GradingFunctor G C) :=
  fun h => by
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    obtain ⟨X, hX⟩ := h g
    exact hg hX.symm

/-- `C` is the disjoint union of the components: each object lies in exactly one of them. -/
theorem existsUnique_component (d : GradingFunctor G C) (X : C) : ∃! g, d.component g X :=
  ⟨(d.obj X).as, rfl, fun _ h => h.symm⟩

/-- There are no morphisms between different components. -/
theorem component_of_hom (d : GradingFunctor G C) {g : G} {X Y : C} (f : X ⟶ Y)
    (hX : d.component g X) : d.component g Y :=
  (Discrete.eq_of_hom (d.map f)).symm.trans hX

/-- The unit object lies in the trivial component. -/
theorem component_one_unit (d : GradingFunctor G C) : d.component 1 (𝟙_ C) :=
  (Discrete.eq_of_hom (ε d.toFunctor)).symm

/-- Over a monoid, `C_g ⊗ C_h ⊆ C_{gh}`. -/
theorem component_mul (d : GradingFunctor G C) {g h : G} {X Y : C}
    (hX : d.component g X) (hY : d.component h Y) : d.component (g * h) (X ⊗ Y) := by
  have hX' : (d.obj X).as = g := hX
  have hY' : (d.obj Y).as = h := hY
  have hμ := Discrete.eq_of_hom (μ d.toFunctor X Y)
  change (d.obj X).as * (d.obj Y).as = _ at hμ
  change (d.obj (X ⊗ Y)).as = g * h
  rw [← hμ, hX', hY']

/-- The trivial component is closed under the monoidal structure of `C`. -/
theorem component_one_isMonoidal (d : GradingFunctor G C) : (d.component 1).IsMonoidal :=
  inferInstance

end MonoidGrading

end CategoricalGroupSanity

namespace CategoricalGroupSanity

section FuncLaws

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- An object of `Func(C, D)` preserves the unit object and the tensor product of two objects up
to isomorphism.
Catalogue: qt-def-category-of-monoidal-functors. -/
theorem nonempty_obj_iso (F : MonoidalFunctor C D) (X Y : C) :
    Nonempty (𝟙_ D ≅ F.obj (𝟙_ C)) ∧ Nonempty (F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)) :=
  ⟨⟨Functor.Monoidal.εIso F.toFunctor⟩, ⟨Functor.Monoidal.μIso F.toFunctor X Y⟩⟩

/-- Morphisms of `Func(C, D)` are monoidal: they commute with the tensor structure maps.
Catalogue: qt-def-category-of-monoidal-functors. -/
theorem hom_tensor {F G : MonoidalFunctor C D} (α : F ⟶ G) (X Y : C) :
    μ F.toFunctor X Y ≫ α.hom.app (X ⊗ Y) =
      (α.hom.app X ⊗ₘ α.hom.app Y) ≫ μ G.toFunctor X Y :=
  NatTrans.IsMonoidal.tensor X Y

/-- Composition in `Func(C, D)` is componentwise.
Catalogue: qt-def-category-of-monoidal-functors. -/
theorem comp_hom_app {F G H : MonoidalFunctor C D} (α : F ⟶ G) (β : G ⟶ H) (X : C) :
    (α ≫ β).hom.app X = α.hom.app X ≫ β.hom.app X :=
  rfl

/-- The identities of `Func(C, D)` are the identity transformations.
Catalogue: qt-def-category-of-monoidal-functors. -/
theorem id_hom_app (F : MonoidalFunctor C D) (X : C) : (𝟙 F : F ⟶ F).hom.app X = 𝟙 (F.obj X) :=
  rfl

/-- The unit isomorphism of the trivial functor is the identity of `𝟙`.
Catalogue: qt-def-trivial-monoidal-functor. -/
theorem trivial_ε : ε (MonoidalFunctor.trivial C D).toFunctor = 𝟙 (𝟙_ D) :=
  rfl

/-- The structure isomorphism `G (X ⊗ Y) ⟶ G X ⊗ G Y` of the trivial functor is the inverse
unitor `𝟙 ⟶ 𝟙 ⊗ 𝟙`.
Catalogue: qt-def-trivial-monoidal-functor. -/
theorem trivial_δ (X Y : C) :
    Functor.OplaxMonoidal.δ (MonoidalFunctor.trivial C D).toFunctor X Y = (λ_ (𝟙_ D)).inv :=
  rfl

end FuncLaws

section FuncGr

variable {G A : Type} [Group G] [CommGroup A]

/-- In `Func(C_G^1(A), C_G^1(A))` (trivial action) the components of an endomorphism of the
identity functor are multiplicative in `g`: this is its tensor equation.
Catalogue: qt-def-category-of-monoidal-functors. -/
theorem hom_idGr1_scalar_mul (α : idGr1 G A ⟶ idGr1 G A) (g h : G) :
    TensorCat.DeltaCategory.scalar (α.hom.app (dg 1 (g * h))) =
      TensorCat.DeltaCategory.scalar (α.hom.app (dg 1 g)) *
        TensorCat.DeltaCategory.scalar (α.hom.app (dg 1 h)) := by
  have key := congrArg TensorCat.DeltaCategory.scalar (hom_tensor α (dg 1 g) (dg 1 h))
  change (1 : A) * TensorCat.DeltaCategory.scalar (α.hom.app (dg 1 (g * h))) =
    TensorCat.DeltaCategory.scalar (α.hom.app (dg 1 g)) *
      (1 : G →* MulAut A) g (TensorCat.DeltaCategory.scalar (α.hom.app (dg 1 h))) * 1 at key
  rwa [one_mul, mul_one, MonoidHom.one_apply, MulAut.one_apply] at key

/-- Non-example: the family with the same component `c ≠ 1` on every object of `C_G^1(A)` is a
natural transformation of the identity functor, but it is the underlying transformation of no
morphism of `Func`: a monoidal transformation has component `1` on the unit object.
Catalogue: qt-def-category-of-monoidal-functors. -/
theorem not_exists_hom_scalar_const (c : A) (hc : c ≠ 1) :
    ¬ ∃ α : idGr1 G A ⟶ idGr1 G A,
      ∀ X, TensorCat.DeltaCategory.scalar (α.hom.app X) = c := by
  rintro ⟨α, hα⟩
  have key := congrArg TensorCat.DeltaCategory.scalar (hom_unit α)
  change (1 : A) * TensorCat.DeltaCategory.scalar (α.hom.app (𝟙_ _)) = 1 at key
  rw [one_mul, hα] at key
  exact hc key

end FuncGr

section Preordered

/-- The integers as the objects of a category: there is a morphism `m ⟶ n` exactly when
`m ≤ n`. -/
structure IntLine where
  /-- The integer. -/
  val : ℤ

noncomputable instance : Preorder IntLine := Preorder.lift IntLine.val

/-- The monoidal category of the ordered group `(ℤ, ≤, +)`: the tensor product is the sum and
the unit is `0`. -/
noncomputable instance : MonoidalCategory IntLine where
  tensorObj x y := ⟨x.val + y.val⟩
  whiskerLeft x {y z} f := homOfLE (by
    have h : y.val ≤ z.val := leOfHom f
    change x.val + y.val ≤ x.val + z.val
    omega)
  whiskerRight {x y} f z := homOfLE (by
    have h : x.val ≤ y.val := leOfHom f
    change x.val + z.val ≤ y.val + z.val
    omega)
  tensorUnit := ⟨0⟩
  associator x y z := eqToIso (congrArg IntLine.mk (add_assoc _ _ _))
  leftUnitor x := eqToIso (congrArg IntLine.mk (zero_add _))
  rightUnitor x := eqToIso (congrArg IntLine.mk (add_zero _))
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- In the monoidal category of `(ℤ, ≤, +)` every class of objects is invertible: the classes
form the group `ℤ`.
Catalogue: qt-def-categorical-group. -/
theorem isUnit_skeleton_intLine (x : Skeleton IntLine) : IsUnit x := by
  obtain ⟨X, rfl⟩ : ∃ X : IntLine, toSkeleton X = x := Quotient.exists_rep x
  refine isUnit_iff_exists.2 ⟨toSkeleton ⟨-X.val⟩, ?_, ?_⟩
  · rw [← Skeleton.toSkeleton_tensorObj]
    exact Quotient.sound ⟨eqToIso (congrArg IntLine.mk (add_neg_cancel _))⟩
  · rw [← Skeleton.toSkeleton_tensorObj]
    exact Quotient.sound ⟨eqToIso (congrArg IntLine.mk (neg_add_cancel _))⟩

/-- Non-instance: the monoidal category of `(ℤ, ≤, +)` has a group of classes of objects, but
its morphism `0 ⟶ 1` is not invertible, so it is no gr-category.
Catalogue: qt-def-categorical-group. -/
theorem not_isCategoricalGroup_intLine : ¬ IsCategoricalGroup IntLine := fun h => by
  have f : (⟨0⟩ : IntLine) ⟶ ⟨1⟩ := homOfLE (show (0 : ℤ) ≤ 1 by decide)
  have hf := h.toIsGroupoid.all_isIso f
  exact absurd (leOfHom (inv f)) (show ¬ ((1 : ℤ) ≤ 0) by decide)

end Preordered

end CategoricalGroupSanity
