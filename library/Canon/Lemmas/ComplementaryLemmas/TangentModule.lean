import Canon.NumberTheory.EllipticCurve.Endomorphism
import Mathlib.AlgebraicGeometry.Morphisms.Separated

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonObj MonoidalCategory CartesianMonoidalCategory Limits

namespace ComplementaryLemmas.TangentModule

variable {k : Type u} [Field k]

section Points

variable (k) in
/-- `Spec (k ⊕ M)` over `k`, with `M² = 0`. -/
abbrev point (M : Type u) [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M] :
    Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k M))))

variable {M N P : Type u} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
  [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]
  [AddCommGroup P] [Module k P] [Module kᵐᵒᵖ P] [IsCentralScalar k P]

/-- The map of points of a linear map `f : M → N`. -/
def pointMap (f : M →ₗ[k] N) : point k N ⟶ point k M :=
  Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map f).toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x => TrivSqZeroExt.map_inl f x))

theorem pointMap_comp (g : N →ₗ[k] P) (f : M →ₗ[k] N) :
    pointMap (g ∘ₗ f) = pointMap g ≫ pointMap f := by
  ext1
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun x =>
    congrArg (fun g => g x) (TrivSqZeroExt.map_comp_map f g))

theorem pointMap_zero : pointMap (0 : k →ₗ[k] N) = toUnit _ ≫ dualNumberPoint.closed k := by
  ext1
  rw [Over.comp_left, Over.toUnit_left]
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun x => by
    change TrivSqZeroExt.map (0 : k →ₗ[k] N) x = TrivSqZeroExt.inl x.fst
    ext <;> simp)

theorem point_ext {A : Over (Spec (.of k))} [IsSeparated A.hom] {x y : point k (k × k) ⟶ A}
    (h₁ : pointMap (LinearMap.fst k k k) ≫ x = pointMap (LinearMap.fst k k k) ≫ y)
    (h₂ : pointMap (LinearMap.snd k k k) ≫ x = pointMap (LinearMap.snd k k k) ≫ y) : x = y := by
  let e := (equalizer.ι x y).left
  have key (f : k × k →ₗ[k] k) (h : pointMap f ≫ x = pointMap f ≫ y)
      (a : Γ(Spec (.of (TrivSqZeroExt k (k × k))), ⊤)) (ha : e.appTop a = 0) :
      TrivSqZeroExt.map f ((Scheme.ΓSpecIso (.of (TrivSqZeroExt k (k × k)))).hom a) = 0 := by
    have h1 : (pointMap f).left = (equalizer.lift _ h).left ≫ e := by
      rw [← Over.comp_left, equalizer.lift_ι]
    have h2 : (pointMap f).left.appTop a = 0 := by
      rw [h1, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ha, map_zero]
    have h3 := congrArg (fun g => g.hom a)
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (TrivSqZeroExt.map f).toRingHom))
    refine Eq.trans h3.symm ?_
    change (Scheme.ΓSpecIso _).hom ((pointMap f).left.appTop a) = 0
    rw [h2, map_zero]
  have : IsAffine (point k (k × k)).left :=
    inferInstanceAs (IsAffine (Spec (.of (TrivSqZeroExt k (k × k)))))
  have : IsIso e := by
    refine IsClosedImmersion.isIso_of_injective_of_isAffine
      ((injective_iff_map_eq_zero _).2 fun a ha => ?_)
    have h₁ := key _ h₁ a ha
    have h₂ := key _ h₂ a ha
    refine (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of (TrivSqZeroExt k (k × k)))).hom).1 ?_
    rw [map_zero]
    ext
    · simpa using congrArg TrivSqZeroExt.fst h₁
    · simpa using congrArg TrivSqZeroExt.snd h₁
    · simpa using congrArg TrivSqZeroExt.snd h₂
  have : IsIso ((Over.forget _).map (equalizer.ι x y)) := ‹IsIso e›
  have : IsIso (equalizer.ι x y) := isIso_of_reflects_iso _ (Over.forget _)
  rw [← cancel_epi (equalizer.ι x y), equalizer.condition]

end Points

variable {A : Over (Spec (.of k))} [GrpObj A]

theorem pointMap_zero_comp {N : Type u} [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N]
    [IsCentralScalar k N] (t : tangentSpace A) : pointMap (0 : k →ₗ[k] N) ≫ t.1 = 1 := by
  rw [pointMap_zero, Category.assoc, show dualNumberPoint.closed k ≫ t.1 = 1 from t.2,
    MonObj.comp_one]

/-- The second law of the `k`-action on `Tgt_0(A)`. -/
theorem tangentSpace_add_smul [IsSeparated A.hom] (c d : k) (t : tangentSpace A) :
    (c + d) • t = c • t * d • t := by
  have h : pointMap (c • LinearMap.inl k k k + d • LinearMap.inr k k k) ≫ t.1 =
      pointMap (c • LinearMap.inl k k k) ≫ t.1 * pointMap (d • LinearMap.inr k k k) ≫ t.1 := by
    refine point_ext ?_ ?_
    · rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← pointMap_comp,
        ← pointMap_comp, ← pointMap_comp,
        show LinearMap.fst k k k ∘ₗ (d • LinearMap.inr k k k) = 0 by ext; simp,
        pointMap_zero_comp, _root_.mul_one]
      congr 2
      ext; simp
    · rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← pointMap_comp,
        ← pointMap_comp, ← pointMap_comp,
        show LinearMap.snd k k k ∘ₗ (c • LinearMap.inl k k k) = 0 by ext; simp,
        pointMap_zero_comp, _root_.one_mul]
      congr 2
      ext; simp
  have h' := congrArg (pointMap (LinearMap.coprod LinearMap.id LinearMap.id) ≫ ·) h
  rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← pointMap_comp,
    ← pointMap_comp, ← pointMap_comp] at h'
  refine Subtype.ext (Eq.trans (Eq.trans ?_ h') ?_)
  · change pointMap ((c + d) • LinearMap.id) ≫ t.1 = _
    congr 2
    ext; simp
  · change _ = pointMap (c • LinearMap.id) ≫ t.1 * pointMap (d • LinearMap.id) ≫ t.1
    congr 3 <;> (ext; simp)

end ComplementaryLemmas.TangentModule

namespace ComplementaryLemmas

open TangentModule

/-- The tangent space `Tgt_0(A)` of a group scheme over `k` is a vector space over `k`. -/
instance tangentModule {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A] [IsCommMonObj A]
    [IsSeparated A.hom] : Module k (Additive (tangentSpace A)) where
  smul c t := .ofMul (c • t.toMul)
  one_smul t := congrArg Additive.ofMul (Subtype.ext (by
    change dualNumberPoint.scale k 1 ≫ t.toMul.1 = t.toMul.1
    have : dualNumberPoint.scale k 1 = 𝟙 _ := by
      ext1
      change Spec.map _ = 𝟙 _
      rw [← Spec.map_id]
      congr 1
      exact CommRingCat.hom_ext (RingHom.ext fun x => by
        change TrivSqZeroExt.map ((1 : k) • LinearMap.id) x = x
        rw [one_smul, TrivSqZeroExt.map_id, AlgHom.id_apply])
    rw [this, Category.id_comp]))
  mul_smul c d t := congrArg Additive.ofMul (Subtype.ext (by
    change pointMap ((c * d) • LinearMap.id) ≫ t.toMul.1 =
      pointMap (c • LinearMap.id) ≫ pointMap (d • LinearMap.id) ≫ t.toMul.1
    rw [← Category.assoc, ← pointMap_comp]
    congr 2
    ext; simp))
  smul_zero c := congrArg Additive.ofMul (Subtype.ext (MonObj.comp_one _))
  smul_add c s t := congrArg Additive.ofMul (Subtype.ext (MonObj.comp_mul _ _ _))
  add_smul c d t := congrArg Additive.ofMul (tangentSpace_add_smul c d t.toMul)
  zero_smul t := congrArg Additive.ofMul (Subtype.ext (by
    change pointMap ((0 : k) • LinearMap.id) ≫ t.toMul.1 = 1
    rw [zero_smul, pointMap_zero_comp]))

end ComplementaryLemmas
