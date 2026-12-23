import Canon.ClassicalLanglands.AlgebraicStack.Sanity
import Canon.ClassicalLanglands.Representation.Character
import Canon.ClassicalLanglands.StackPoints
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.FixedVector
import Canon.Lemmas.ClassicalLanglands.StackPoints.AdditiveGroup
import Canon.Lemmas.ClassicalLanglands.StackPoints.ClassifyingStack
import Canon.Lemmas.ClassicalLanglands.StackPoints.QuasiCompact
import Canon.Lemmas.Comodule.Tannaka.Corestriction
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Examples for quasi-compact stacks and unipotent automorphism groups

A scheme is a quasi-compact stack exactly when it is quasi-compact, and so is the classifying stack
of a smooth affine group exactly when its base is. The automorphism group of the point of a
classifying stack is the group itself: it is unipotent for the additive group and not for a
diagonalisable group. The points of a scheme have trivial automorphism groups. Automorphisms that no
algebraic group represents do not count as unipotent.
-/

noncomputable section

universe w v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj TensorProduct Polynomial

namespace ClassicalLanglands.StackPointsSanity

section QuasiCompact

variable {B : Scheme.{u}}

/-- An algebraic stack with a quasi-compact atlas is quasi-compact. -/
theorem isQuasiCompact_iff {𝒳 : Type w} [Category.{u} 𝒳] (p : 𝒳 ⥤ Over B) :
    p.IsQuasiCompact ↔ p.IsAlgebraicStack ∧
      ∃ x : 𝒳, p.IsSchematicAt (@Smooth ⊓ @Surjective) x ∧ CompactSpace (p.obj x).left :=
  and_congr_right fun h ↦ ⟨fun ⟨x, hx, _⟩ ↦ ⟨x, hx, inferInstance⟩, fun ⟨_, hx, _⟩ ↦
    have := h.toIsFiberedInGroupoids
    hx.exists_isAffine h.hasSchematicDiagonal⟩

/-- A scheme is a quasi-compact stack exactly when it is quasi-compact. -/
theorem isQuasiCompact_forget_iff (U : Over B) :
    (Over.forget U).IsQuasiCompact ↔ CompactSpace U.left := by
  have := MorphismProperty.IsStableUnderBaseChange.inf (P := @Smooth) (Q := @Surjective)
  rw [isQuasiCompact_iff]
  refine ⟨?_, fun h ↦ ⟨AlgebraicStackTest.isAlgebraicStack_forget U, _,
    AlgebraicStackTest.isSchematicAt_smooth_surjective U, h⟩⟩
  rintro ⟨-, x, hx, hc⟩
  have : Surjective x.hom.left :=
    ((AlgebraicStackTest.isSchematicAt_iff (@Smooth ⊓ @Surjective) x).1 hx).2
  have : CompactSpace x.left.left := hc
  exact ⟨x.hom.left.surjective.range_eq ▸ isCompact_range x.hom.left.continuous⟩

/-- Infinitely many points do not form a quasi-compact stack. -/
theorem not_isQuasiCompact_sigma (k : Type) [Field k] : ¬ (Over.forget (Over.mk
    (Sigma.desc fun _ : ℕ => 𝟙 (Spec (CommRingCat.of k))))).IsQuasiCompact := by
  rw [isQuasiCompact_forget_iff]
  exact not_compactSpace_sigma k

/-- The classifying stack of a smooth affine group is quasi-compact exactly when the base is. -/
theorem isQuasiCompact_classifyingStack_iff (G : Over B) [GrpObj G] [IsAffineHom G.hom] (r : ℕ)
    [SmoothOfRelativeDimension r G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] :
    (ClassifyingStack.toBase G).IsQuasiCompact ↔ CompactSpace B := by
  rw [isQuasiCompact_iff]
  refine ⟨?_, fun h ↦ ⟨ClassifyingStack.isAlgebraicStack (r := r), _,
    ClassifyingStack.isSchematicAt_smooth_surjective (r := r), h⟩⟩
  rintro ⟨-, x, hx, hc⟩
  obtain ⟨c, φ, ψ, -, -, hψ⟩ := hx (ClassifyingStack.point G)
  have h : φ.base.left ≫ x.base.hom = ψ.base.left :=
    (Over.w φ.base).trans ((Over.w ψ.base).symm.trans (Category.comp_id _))
  have : Surjective (φ.base.left ≫ x.base.hom) := h ▸ hψ
  have : Surjective x.base.hom := .of_comp φ.base.left _
  have : CompactSpace x.base.left := hc
  exact ⟨x.base.hom.surjective.range_eq ▸ isCompact_range x.base.hom.continuous⟩

/-- One object over the point without its pullbacks to other schemes is not a stack, hence not a
quasi-compact one. -/
theorem not_isQuasiCompact_const (k : Type) [Field k] : ¬ ((Functor.const (Discrete PUnit.{1})).obj
    (Over.mk (𝟙 (Spec (CommRingCat.of k))))).IsQuasiCompact := by
  rintro ⟨h, -⟩
  obtain ⟨b, φ, hφ⟩ := h.toIsFiberedInGroupoids.exists_lift (a := Discrete.mk PUnit.unit)
    (Over.homMk (Scheme.emptyTo _) : Over.mk (Scheme.emptyTo _) ⟶ Over.mk (𝟙 _))
  have hb : IsEmpty (Over.mk (Scheme.emptyTo (Spec (CommRingCat.of k)))).left :=
    inferInstanceAs (IsEmpty (∅ : Scheme))
  rw [← @IsHomLift.domain_eq _ _ _ _ _ _ _ _ _ _ φ hφ] at hb
  exact hb.false (IsLocalRing.closedPoint k)

end QuasiCompact

section AutomorphismGroup

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

section General

variable {𝒳 : Type w} [Category.{v} 𝒳] {p : 𝒳 ⥤ Over (Spec (CommRingCat.of k))} {x : 𝒳}

/-- The automorphism group depends on the point only up to isomorphism. -/
theorem hasUnipotentAutomorphismGroup_of_iso {x' : 𝒳} (i : x ≅ x')
    (h : p.HasUnipotentAutomorphismGroup x) : p.HasUnipotentAutomorphismGroup x' := by
  obtain ⟨hp, hx, A, hA, hV, e, he⟩ := h
  refine ⟨hp, ?_, A, hA, hV, fun a ↦ e ((Over.map i.inv).obj a),
    fun a b f ↦ he _ _ ((Over.map i.inv).map f)⟩
  rw [← Over.w (p.map i.inv)]
  have : IsIso (p.map i.inv).left := inferInstanceAs (IsIso ((p ⋙ Over.forget _).map i.inv))
  infer_instance

/-- Unipotence does not depend on the algebraic group that represents the automorphisms. -/
theorem hasUnipotentAutomorphismGroup_iff [p.IsFiberedInGroupoids] [IsIso (p.obj x).hom]
    (e : ∀ a : Over x, (p.obj a.left ⟶ (Spec (.of A)).asOver (Spec (.of k))) ≃*
      (p.mapAut a.left).ker)
    (he : ∀ (a b : Over x) (f : a ⟶ b) (g : p.obj b.left ⟶ _),
      (e a (p.map f.left ≫ g)).1.hom ≫ f.left = f.left ≫ (e b g).1.hom) :
    p.HasUnipotentAutomorphismGroup x ↔
      ∀ V : FDComod k A, Nontrivial V → ∃ v : V, v ≠ 0 ∧ V.coact v = v ⊗ₜ 1 := by
  refine ⟨?_, fun h ↦ ⟨‹_›, ‹_›, .of k A, ‹_›, h, e, he⟩⟩
  rintro ⟨-, -, A', -, h, e', he'⟩ V hV
  obtain ⟨i⟩ := Functor.nonempty_hopfIso (A := .of k A) e he e' he'
  obtain ⟨v, hv, hv'⟩ := h (FDComod.corestrictObj i.hom.hom.toCoalgHom V) hV
  refine ⟨v, hv, ?_⟩
  have hi : i.inv.hom.toCoalgHom.toLinearMap ∘ₗ i.hom.hom.toCoalgHom.toLinearMap = LinearMap.id :=
    LinearMap.ext fun a ↦ CommHopfAlgCat.inv_hom_apply i a
  calc V.coact v
      = i.inv.hom.toCoalgHom.toLinearMap.lTensor V
          (i.hom.hom.toCoalgHom.toLinearMap.lTensor V (V.coact v)) := by
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hi, LinearMap.lTensor_id,
          LinearMap.id_apply]
    _ = v ⊗ₜ 1 := (congrArg _ hv').trans (congrArg (v ⊗ₜ[k] ·) (map_one i.inv.hom))

/-- Automorphisms that are the points of an affine group which is not of finite type do not form a
unipotent algebraic group, whatever the representations of that group are. -/
theorem not_hasUnipotentAutomorphismGroup_of_not_finiteType {A : CommHopfAlgCat.{u} k}
    (hA : ¬ Algebra.FiniteType k A)
    (e : ∀ a : Over x, (p.obj a.left ⟶ ((hopfSpec (.of k)).obj (.op A)).X) ≃*
      (p.mapAut a.left).ker)
    (he : ∀ (a b : Over x) (f : a ⟶ b) (g : p.obj b.left ⟶ _),
      (e a (p.map f.left ≫ g)).1.hom ≫ f.left = f.left ≫ (e b g).1.hom) :
    ¬ p.HasUnipotentAutomorphismGroup x := by
  rintro ⟨_, _, A', hA', -, e', he'⟩
  obtain ⟨i⟩ := Functor.nonempty_hopfIso e he e' he'
  exact hA (hA'.of_surjective (f := i.inv.hom.toAlgHom) fun a ↦
    ⟨i.hom.hom a, CommHopfAlgCat.inv_hom_apply i a⟩)

/-- Automorphisms that form one fixed group over every scheme, the empty one included, are not the
points of an algebraic group unless they are trivial. -/
theorem not_hasUnipotentAutomorphismGroup_constant (k : Type u) [Field k] (Γ : Type v) [Group Γ]
    [Nontrivial Γ] : ¬ (CategoryTheory.Prod.fst (Over (Spec (CommRingCat.of k)))
      (SingleObj Γ)).HasUnipotentAutomorphismGroup (𝟙_ _, SingleObj.star Γ) := by
  rintro ⟨-, -, A, -, -, e, -⟩
  obtain ⟨γ, hγ⟩ := exists_ne (1 : Γ)
  let a : Over ((𝟙_ (Over (Spec (CommRingCat.of k))), SingleObj.star Γ) :
      Over (Spec (CommRingCat.of k)) × SingleObj Γ) :=
    Over.mk (Y := (Over.mk (Scheme.emptyTo (Spec (CommRingCat.of k))), SingleObj.star Γ))
      (toUnit _, 𝟙 _)
  have : Subsingleton ((CategoryTheory.Prod.fst _ (SingleObj Γ)).obj a.left ⟶
      ((hopfSpec (.of k)).obj (.op A)).X) :=
    ⟨fun f g ↦ Over.OverMorphism.ext (emptyIsInitial.hom_ext _ _)⟩
  have := (e a).symm.injective.subsingleton
  let σ : Aut a.left := Iso.prod (Iso.refl _) (Units.toAut Γ (toUnits γ))
  have h := this.elim ⟨σ, MonoidHom.mem_ker.2 (Iso.ext rfl)⟩ 1
  exact hγ (congrArg (fun τ : ((CategoryTheory.Prod.fst _ (SingleObj Γ)).mapAut a.left).ker ↦
    τ.1.hom.2) h)

end General

instance : LocallyOfFiniteType ((Spec (.of A)).asOver (Spec (.of k))).hom :=
  inferInstanceAs (LocallyOfFiniteType (Spec (.of A) ↘ Spec (.of k)))

/-- The automorphism group of the point of a classifying stack is the group. It is unipotent
exactly when every nonzero representation of the group has a nonzero fixed vector. -/
theorem hasUnipotentAutomorphismGroup_point_iff :
    (ClassifyingStack.toBase ((Spec (.of A)).asOver (Spec (.of k)))).HasUnipotentAutomorphismGroup
        (ClassifyingStack.point _) ↔
      ∀ V : FDComod k A, Nontrivial V → ∃ v : V, v ≠ 0 ∧ V.coact v = v ⊗ₜ 1 := by
  obtain ⟨e, he⟩ := ClassifyingStack.exists_equiv ((Spec (.of A)).asOver (Spec (.of k)))
  exact hasUnipotentAutomorphismGroup_iff e he

/-- Over an algebraically closed field of characteristic zero a group is unipotent exactly when its
rational points are. -/
theorem hasUnipotentAutomorphismGroup_point_iff_isUnipotentPoint [IsAlgClosed k] [CharZero k] :
    (ClassifyingStack.toBase ((Spec (.of A)).asOver (Spec (.of k)))).HasUnipotentAutomorphismGroup
        (ClassifyingStack.point _) ↔ ∀ h : A →ₐ[k] k, HopfAlgebra.IsUnipotentPoint k h :=
  hasUnipotentAutomorphismGroup_point_iff.trans
    ⟨fun h ↦ BunUnipotent.isUnipotentPoint_of_forall_exists_coact_eq_tmul_one h,
      fun h V _ ↦ BunUnipotent.exists_coact_eq_tmul_one h V⟩

/-- A diagonalisable group with a character other than zero is not a unipotent automorphism group,
for example the multiplicative group and the roots of unity of order the characteristic. -/
theorem not_hasUnipotentAutomorphismGroup_diagonalisable {X : Type u} [AddCommGroup X]
    [AddGroup.FG X] [Nontrivial X] :
    ¬ (ClassifyingStack.toBase ((Spec (.of (AddMonoidAlgebra k X))).asOver
      (Spec (.of k)))).HasUnipotentAutomorphismGroup (ClassifyingStack.point _) := by
  rw [hasUnipotentAutomorphismGroup_point_iff]
  intro h
  obtain ⟨χ, hχ⟩ := exists_ne (0 : X)
  obtain ⟨(c : k), hc, h⟩ := h (FDComod.character k χ) (inferInstanceAs (Nontrivial k))
  have h : c • AddMonoidAlgebra.single χ (1 : k) = c • AddMonoidAlgebra.single (0 : X) (1 : k) :=
    congrArg (TensorProduct.lid k (AddMonoidAlgebra k X)) h
  exact hχ (AddMonoidAlgebra.single_left_injective (one_ne_zero (α := k))
    (smul_right_injective (AddMonoidAlgebra k X) (r := c) hc h))

/-- The points of a scheme have trivial automorphism groups, so the rational points among them have
unipotent ones. -/
theorem hasUnipotentAutomorphismGroup_forget_iff {U : Over (Spec (CommRingCat.of k))} (x : Over U) :
    (Over.forget U).HasUnipotentAutomorphismGroup x ↔ IsIso x.left.hom := by
  refine ⟨fun h ↦ h.2.1, fun h ↦ ?_⟩
  have : IsIso ((Over.forget U).obj x).hom := h
  have : IsIso ((Spec (.of k)).asOver (Spec (.of k))).hom :=
    inferInstanceAs (IsIso (Spec.map (𝟙 (CommRingCat.of k))))
  obtain ⟨e, he⟩ := Functor.exists_equiv_of_simplyTransitive (p := Over.forget U) (x := x)
    (G := (Spec (.of k)).asOver (Spec (.of k))) (fun _ m ↦ m) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    fun m m' ↦ ⟨1, Over.OverMorphism.ext (Functor.hom_ext_point (p := Over.forget U) (x := x) _ _),
      fun g _ ↦ Over.OverMorphism.ext ((cancel_mono ((Spec (.of k)).asOver (Spec (.of k))).hom).1
        ((Over.w g).trans (Over.w _).symm))⟩
  refine (hasUnipotentAutomorphismGroup_iff e he).2 fun V _ ↦ ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h := V.counit_apply v
  rw [show Coalgebra.counit = LinearMap.id (R := k) (M := k) from rfl, LinearMap.lTensor_id] at h
  exact ⟨v, hv, h⟩

section AdditiveGroup

attribute [local instance] HopfPoint.AdditiveGroup.bialgebra HopfPoint.AdditiveGroup.hopfAlgebra

/-- The additive group is a unipotent automorphism group, in every characteristic. -/
theorem hasUnipotentAutomorphismGroup_ga (k : Type) [Field k] :
    (ClassifyingStack.toBase ((Spec (.of k[X])).asOver
      (Spec (.of k)))).HasUnipotentAutomorphismGroup (ClassifyingStack.point _) :=
  hasUnipotentAutomorphismGroup_point_iff.2 fun V _ ↦
    HopfPoint.AdditiveGroup.exists_coact_eq_tmul_one k V

end AdditiveGroup

end AutomorphismGroup

end ClassicalLanglands.StackPointsSanity

end
