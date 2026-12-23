import Canon.AlgebraicGeometry.AbelianVariety.Virtual
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Field.ZMod

open CategoryTheory Limits

universe u v

namespace CategoryTheory.Endofunctor.Sanity

/-- The invertible `𝟭`-algebra `(⋆, u)` on the one-object groupoid of `ℤ`, `u = ofAdd 1`. -/
def shift : InvertibleAlgebra (𝟭 (SingleObj (Multiplicative ℤ))) :=
  ⟨⟨SingleObj.star _, (Multiplicative.ofAdd (1 : ℤ) : SingleObj.star _ ⟶ SingleObj.star _)⟩,
    inferInstance⟩

/-- Non-instance: on the one-object category of the monoid `ℕ`, no invertible `𝟭`-algebra has
structure map `2` (it is not invertible). -/
theorem invertibleAlgebra_str_ne_two (X : InvertibleAlgebra (𝟭 (SingleObj ℕ))) :
    X.obj.str ≠ show (𝟭 (SingleObj ℕ)).obj X.obj.a ⟶ X.obj.a from (2 : ℕ) := by
  intro h
  have hX : IsIso X.obj.str := X.property
  obtain ⟨g, hg, -⟩ := hX.out
  rw [h] at hg
  have h2 : (show ℕ from g) * 2 = 1 := hg
  omega

/-- Test (toy): base change by `s = 2` has structure map `u ∘ T(u) = ofAdd 2`. -/
theorem baseChange_two_shift :
    (((InvertibleAlgebra.baseChange 2).obj shift).obj.str : Multiplicative ℤ) =
      Multiplicative.ofAdd 2 := rfl

variable {C : Type u} [Category.{v} C] {T : C ⥤ C}

/-- Degenerate `s = 0`: base change sends `(A, u)` to `(A, 𝟙)`. -/
theorem baseChange_zero_str (X : InvertibleAlgebra T) :
    ((InvertibleAlgebra.baseChange 0).obj X).obj.str = 𝟙 X.obj.a := rfl

/-- Weil restriction for `s = 1`: `(B, w) ↦ (B, w)` is right adjoint to `(A, u) ↦ (A, u ∘ T(𝟙))`. -/
def weilRestrictionOne (T : C ⥤ C) : InvertibleAlgebra.WeilRestriction T 1 where
  functor := InvertibleAlgebra.mapIso (T := pow T 1) (Functor.leftUnitor T)
  adj := Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := ObjectProperty.homMk
            { f := f.hom.f
              h := by
                have h := f.hom.h
                change T.map f.hom.f ≫ Y.obj.str = (T.map (𝟙 _) ≫ X.obj.str) ≫ f.hom.f at h
                change T.map f.hom.f ≫ 𝟙 _ ≫ Y.obj.str = X.obj.str ≫ f.hom.f
                erw [Category.id_comp, h, T.map_id, Category.id_comp] }
          invFun g := ObjectProperty.homMk
            { f := g.hom.f
              h := by
                have h := g.hom.h
                change T.map g.hom.f ≫ 𝟙 _ ≫ Y.obj.str = X.obj.str ≫ g.hom.f at h
                change T.map g.hom.f ≫ Y.obj.str = (T.map (𝟙 _) ≫ X.obj.str) ≫ g.hom.f
                erw [T.map_id, Category.id_comp, ← h, Category.id_comp] }
          left_inv _ := rfl
          right_inv _ := rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

/-- Existence of the Weil restriction for `s = 1`, for every `T`. -/
theorem weilRestriction_one_nonempty (T : C ⥤ C) :
    Nonempty (InvertibleAlgebra.WeilRestriction T 1) :=
  ⟨weilRestrictionOne T⟩

/-- Characterisation: morphisms of invertible algebras commute with the Frobenius elements
(`f π₁ = π₂ f`). -/
theorem frob_comp_eq (Φ : 𝟭 C ⟶ T) {X Y : InvertibleAlgebra T} (f : X ⟶ Y) :
    InvertibleAlgebra.frob Φ X ≫ f.hom.f = f.hom.f ≫ InvertibleAlgebra.frob Φ Y := by
  change (Φ.app X.obj.a ≫ X.obj.str) ≫ f.hom.f = f.hom.f ≫ Φ.app Y.obj.a ≫ Y.obj.str
  rw [Category.assoc, ← f.hom.h, ← Category.assoc, ← Φ.naturality f.hom.f]
  exact Category.assoc _ _ _

/-- Characterisation (`s = 2`): the Frobenius element of the base change, for `Φ_2 = T(Φ) ∘ Φ`,
is `π_A²`. -/
theorem frob_baseChange_two (Φ : 𝟭 C ⟶ T) (X : InvertibleAlgebra T) :
    (Φ.app X.obj.a ≫ Φ.app (T.obj X.obj.a)) ≫ ((InvertibleAlgebra.baseChange 2).obj X).obj.str =
      InvertibleAlgebra.frob Φ X ≫ InvertibleAlgebra.frob Φ X := by
  have h : Φ.app (T.obj X.obj.a) ≫ T.map X.obj.str = X.obj.str ≫ Φ.app X.obj.a :=
    (Φ.naturality X.obj.str).symm
  change (Φ.app X.obj.a ≫ Φ.app (T.obj X.obj.a)) ≫ T.map (T.map (𝟙 X.obj.a) ≫ X.obj.str) ≫
      X.obj.str = (Φ.app X.obj.a ≫ X.obj.str) ≫ Φ.app X.obj.a ≫ X.obj.str
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc, reassoc_of% h,
    Category.assoc]

/-- Characterisation: a Weil restriction is unique up to isomorphism (a right adjoint of base
change). -/
theorem weilRestriction_nonempty_iso {s : ℕ} (W₁ W₂ : InvertibleAlgebra.WeilRestriction T s) :
    Nonempty (W₁.functor ≅ W₂.functor) :=
  ⟨W₁.adj.rightAdjointUniq W₂.adj⟩

/-- `Φ_s(A) ≫ u_s = π_A^s`. -/
theorem powNatTrans_app_comp_powStr (Φ : 𝟭 C ⟶ T) (X : InvertibleAlgebra T) (s : ℕ) :
    End.of ((powNatTrans Φ s).app X.obj.a ≫ X.obj.powStr s) =
      End.of (InvertibleAlgebra.frob Φ X) ^ s := by
  induction s with
  | zero => exact Category.comp_id _
  | succ s ih =>
    rw [pow_succ', ← ih]
    change ((powNatTrans Φ s).app X.obj.a ≫ 𝟙 _ ≫ Φ.app _) ≫ T.map (X.obj.powStr s) ≫
      X.obj.str = ((powNatTrans Φ s).app X.obj.a ≫ X.obj.powStr s) ≫ Φ.app X.obj.a ≫ X.obj.str
    have n := Φ.naturality (X.obj.powStr s)
    simp only [Functor.id_map] at n
    rw [Category.id_comp, Category.assoc, Category.assoc]
    erw [← reassoc_of% n]

/-- Characterisation (every `s`): the Frobenius element of the base change by `s`, for
`Φ_s = powNatTrans Φ s`, is `π_A^s`. -/
theorem frob_baseChange_pow (Φ : 𝟭 C ⟶ T) (X : InvertibleAlgebra T) (s : ℕ) :
    End.of (InvertibleAlgebra.frob (powNatTrans Φ s) ((InvertibleAlgebra.baseChange s).obj X)) =
      End.of (InvertibleAlgebra.frob Φ X) ^ s :=
  powNatTrans_app_comp_powStr Φ X s

/-- Transport along `e : T ≅ T'` does not change the carrier. -/
theorem mapIso_obj_a {T' : C ⥤ C} (e : T ≅ T') (X : InvertibleAlgebra T) :
    ((InvertibleAlgebra.mapIso e).obj X).obj.a = X.obj.a := rfl

/-- Base change does not change the carrier. -/
theorem baseChange_obj_a (s : ℕ) (X : InvertibleAlgebra T) :
    ((InvertibleAlgebra.baseChange s).obj X).obj.a = X.obj.a := rfl

end CategoryTheory.Endofunctor.Sanity

namespace AlgebraicGeometry.Sanity

open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped Obj TensorProduct

/-- Agreement: the morphisms of the abelian varieties underlying virtual ones are
`ℤ₍ₚ₎ ⊗ Hom` (prime-to-`p` isogenies are invertible, isogenies of degree `p` are not). -/
theorem virtualAbelianVariety_hom (p : ℕ) [Fact p.Prime] (r : ℕ+)
    (X Y : VirtualAbelianVariety p r) :
    (X.obj.a ⟶ Y.obj.a) =
      (Localization.AtPrime (Ideal.span {(p : ℤ)}) ⊗[ℤ] HomGroup X.obj.a.toOver Y.obj.a.toOver) :=
  rfl

/-- Agreement: the descent isomorphism of a virtual abelian variety over `k_r` has source the twist
of `A` along `x ↦ x^{p^r}`, the Canon base change `A ×_{σ^r} 𝔽ₚᵃ`. -/
theorem virtualAbelianVariety_str_source (p : ℕ) [Fact p.Prime] (r : ℕ+)
    (X : VirtualAbelianVariety p r) :
    ((IsogenyCategory.twist (iterateFrobenius (AlgebraicClosure (ZMod p)) p r)).obj
        X.obj.a).toOver =
      baseChange (iterateFrobenius (AlgebraicClosure (ZMod p)) p r) X.obj.a.toOver :=
  rfl

section Frobenius
variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
/-- `p = 0` on `X` if it is so on a scheme receiving a morphism from `X`. -/
theorem natCast_eq_zero_of_hom {X Y : Scheme.{u}} (f : X ⟶ Y) (h : (p : Γ(Y, ⊤)) = 0) :
    (p : Γ(X, ⊤)) = 0 := by
  rw [← map_natCast f.appTop.hom p, h, map_zero]

omit [Fact p.Prime] in
/-- `p = 0` on every scheme over a field of characteristic `p`. -/
theorem natCast_left_eq_zero {K : Type u} [Field K] [CharP K p] (A : Over (Spec (.of K))) :
    (p : Γ(A.left, ⊤)) = 0 :=
  natCast_eq_zero_of_hom p A.hom (by
    rw [← map_natCast (Scheme.ΓSpecIso (.of K)).inv.hom p, CharP.cast_eq_zero, map_zero])

/-- The absolute Frobenius commutes with every morphism: `f ∘ F_X = F_Y ∘ f`. -/
theorem absoluteFrobenius_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) :
    f ≫ Y.absoluteFrobenius p hY = X.absoluteFrobenius p hX ≫ f := by
  refine Scheme.Hom.ext rfl fun U => ?_
  erw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
  ext s
  change f.app U ((Y.absoluteFrobenius p hY).app U s) =
    (X.absoluteFrobenius p hX).app (f ⁻¹ᵁ U) (f.app U s)
  exact map_pow (f.app U).hom s p

/-- The iterated absolute Frobenius `F^n = End.of F ^ n` commutes with every morphism. -/
theorem iterateAbsoluteFrobenius_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) (n : ℕ) :
    f ≫ (End.of (Y.absoluteFrobenius p hY) ^ n : Y ⟶ Y) =
      (End.of (X.absoluteFrobenius p hX) ^ n : X ⟶ X) ≫ f := by
  induction n with
  | zero => exact (Category.comp_id f).trans (Category.id_comp f).symm
  | succ n ih =>
    rw [pow_succ', pow_succ', End.mul_def, End.mul_def, reassoc_of% ih,
      absoluteFrobenius_naturality p f hX hY, Category.assoc]

/-- `F_X^a ≫ F_X^b = F_X^{a+b}` for `F_X^n = End.of F_X ^ n`. -/
theorem iterateAbsoluteFrobenius_add (X : Scheme.{u}) (h : (p : Γ(X, ⊤)) = 0) (a b : ℕ) :
    (End.of (X.absoluteFrobenius p h) ^ a : X ⟶ X) ≫
      (End.of (X.absoluteFrobenius p h) ^ b : X ⟶ X) =
      (End.of (X.absoluteFrobenius p h) ^ (a + b) : X ⟶ X) := by
  rw [← End.mul_def, ← pow_add, Nat.add_comm]

variable {K : Type u} [Field K] [CharP K p]

/-- First-projection law: `F_{A/K}` followed by the first projection is `F_A^r`. -/
theorem relativeFrobenius_fst (r : ℕ) (A : Over (Spec (.of K))) :
    (relativeFrobenius p r A).left ≫
      pullback.fst A.hom (Spec.map (CommRingCat.ofHom (iterateFrobenius K p r))) =
      (End.of (A.left.absoluteFrobenius p (natCast_left_eq_zero p A)) ^ r : A.left ⟶ A.left) := by
  simp only [relativeFrobenius, Scheme.relativeFrobenius, Over.homMk_left, Category.assoc,
    pullback.congrHom_inv, pullback.lift_fst, Category.comp_id]

/-- `F_{A/K}` followed by the second projection is the structure map of `A`. -/
theorem relativeFrobenius_snd (r : ℕ) (A : Over (Spec (.of K))) :
    (relativeFrobenius p r A).left ≫
      pullback.snd A.hom (Spec.map (CommRingCat.ofHom (iterateFrobenius K p r))) = A.hom := by
  simp only [relativeFrobenius, Scheme.relativeFrobenius, Over.homMk_left, Category.assoc,
    pullback.congrHom_inv, pullback.lift_snd, Category.comp_id]

/-- Degenerate case `r = 0`: `Φ_0 = 1 ⊗ F_{A/K}` is the canonical `A ≅ A^{id}`. -/
theorem isogenyRelativeFrobenius_zero (R : Type v) [CommRing R] :
    IsogenyCategory.relativeFrobenius (R := R) (K := K) p 0 =
      (IsogenyCategory.twistIdIso _ (iterateFrobenius_zero K p)).hom := by
  ext A
  change (1 : R) ⊗ₜ[ℤ] _ = (1 : R) ⊗ₜ[ℤ] _
  refine congrArg _ (HomGroup.ext (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)))
  · erw [relativeFrobenius_fst, pullback.lift_fst]
    rfl
  · erw [relativeFrobenius_snd, pullback.lift_snd]
    rfl

/-- `F_{A/K}` for `A^{(q)}` after `F_{A/K}` for `A` is `F_{A/K}` at `r + r'`, up to pasting. -/
theorem relativeFrobenius_comp (r r' : ℕ) (A : Over (Spec (.of K))) :
    relativeFrobenius p r A ≫ relativeFrobenius p r' (baseChange (iterateFrobenius K p r) A) ≫
      (baseChangeCompIso _ _ _ (by rw [← iterateFrobenius_add, Nat.add_comm])).hom.app A =
      relativeFrobenius p (r + r') A := by
  ext : 1
  apply pullback.hom_ext
  · simp only [Over.comp_left, Category.assoc, baseChangeCompIso, NatIso.ofComponents_hom_app,
      Over.isoMk_hom_left, Iso.trans_hom, pullback.congrHom_hom, pullback.lift_fst,
      pullbackLeftPullbackSndIso_hom_fst_assoc]
    rw [Category.comp_id]
    erw [reassoc_of% (relativeFrobenius_fst p r' (baseChange (iterateFrobenius K p r) A))]
    rw [← iterateAbsoluteFrobenius_naturality]
    erw [reassoc_of% (relativeFrobenius_fst p r A), relativeFrobenius_fst]
    exact iterateAbsoluteFrobenius_add p _ _ r r'
  · simp only [Over.comp_left, Category.assoc, baseChangeCompIso, NatIso.ofComponents_hom_app,
      Over.isoMk_hom_left, Iso.trans_hom, pullback.congrHom_hom, pullback.lift_snd]
    rw [Category.comp_id, pullbackLeftPullbackSndIso_hom_snd]
    erw [relativeFrobenius_snd p r' (baseChange (iterateFrobenius K p r) A),
      relativeFrobenius_snd]
    exact (relativeFrobenius_snd p _ A).symm

/-- `Φ_{a+b} = Φ_b(σ^a ·) ∘ Φ_a` on abelian varieties up to `R`-isogeny, up to pasting. -/
theorem isogenyRelativeFrobenius_comp (R : Type v) [CommRing R] (a b : ℕ)
    (A : IsogenyCategory K R) :
    (IsogenyCategory.relativeFrobenius (R := R) p a).app A ≫
      (IsogenyCategory.relativeFrobenius p b).app
        ((IsogenyCategory.twist (iterateFrobenius K p a)).obj A) ≫
      (IsogenyCategory.twistCompIso _ _ _
        (by rw [← iterateFrobenius_add, Nat.add_comm])).hom.app A =
      (IsogenyCategory.relativeFrobenius p (a + b)).app A := by
  change IsogenyCategory.compR (IsogenyCategory.compR ((1 : R) ⊗ₜ[ℤ] _) ((1 : R) ⊗ₜ[ℤ] _))
    ((1 : R) ⊗ₜ[ℤ] _) = (1 : R) ⊗ₜ[ℤ] _
  rw [IsogenyCategory.compR_tmul, IsogenyCategory.compR_tmul, _root_.mul_one, _root_.mul_one]
  exact congrArg _ (HomGroup.ext (relativeFrobenius_comp p a b A.toOver))

/-- Compatibility: `Φ_s` for `Φ = Φ_r`, read through `(σ^r)^s ≅ σ^{rs}`, is `Φ_{rs}`. -/
theorem powNatTrans_relativeFrobenius (R : Type v) [CommRing R] (r s : ℕ) :
    Endofunctor.powNatTrans (IsogenyCategory.relativeFrobenius (R := R) (K := K) p r) s ≫
      (IsogenyCategory.powTwistIso p r s).hom = IsogenyCategory.relativeFrobenius p (r * s) := by
  induction s with
  | zero =>
    ext A
    show 𝟙 A ≫ (IsogenyCategory.twistIdIso _ (iterateFrobenius_zero K p)).hom.app A =
      (IsogenyCategory.relativeFrobenius p 0).app A
    rw [Category.id_comp, isogenyRelativeFrobenius_zero]
  | succ s ih =>
    ext A
    have hA := congrArg (NatTrans.app · A) ih
    simp only [NatTrans.comp_app] at hA
    show ((Endofunctor.powNatTrans (IsogenyCategory.relativeFrobenius (R := R) (K := K) p r) s).app
        A ≫ 𝟙 _ ≫ (IsogenyCategory.relativeFrobenius p r).app
          ((Endofunctor.pow (IsogenyCategory.twist (iterateFrobenius K p r)) s).obj A)) ≫
      ((IsogenyCategory.twist (iterateFrobenius K p r)).map
          ((IsogenyCategory.powTwistIso p r s).hom.app A) ≫
        (IsogenyCategory.twistCompIso (R := R) (iterateFrobenius K p (r * s))
          (iterateFrobenius K p r) (iterateFrobenius K p (r * (s + 1)))
          (by rw [← iterateFrobenius_add, Nat.mul_succ, Nat.add_comm])).hom.app A) = _
    rw [Category.id_comp, Category.assoc]
    have n := (IsogenyCategory.relativeFrobenius (R := R) (K := K) p r).naturality
      ((IsogenyCategory.powTwistIso p r s).hom.app A)
    simp only [Functor.id_map] at n
    rw [← reassoc_of% n, reassoc_of% hA]
    exact isogenyRelativeFrobenius_comp p R (r * s) r A

/-- A natural transformation `α : 𝟭 ⟶ G` into a product-preserving functor is monoidal, so each
component `A ⟶ G A` at a monoid object `A` is a monoid homomorphism. -/
theorem isMonHom_app_of_id {C : Type*} [Category C]
    [CartesianMonoidalCategory C] (G : C ⥤ C) [G.Monoidal] (α : 𝟭 C ⟶ G) (A : C) [MonObj A] :
    IsMonHom (M := A) (N := G.obj A) (α.app A) := by
  have hα := NatTrans.IsMonoidal.of_cartesianMonoidalCategory _ _ α
  have hu := hα.unit
  have ht := hα.tensor A A
  have n1 := α.naturality η[A]
  have n2 := α.naturality μ[A]
  simp only [Functor.LaxMonoidal.id_ε, Functor.LaxMonoidal.id_μ, Category.id_comp,
    Functor.id_map] at hu ht n1 n2
  constructor
  · change η[A] ≫ α.app A = _
    rw [n1, hu]
    rfl
  · change μ[A] ≫ α.app A = _
    rw [n2, ht, Category.assoc]
    rfl

/-- A natural transformation `α : F ⋙ G ⟶ H` of product-preserving functors is monoidal, so each
component `G (F A) ⟶ H A` at a monoid object `A` is a monoid homomorphism. -/
theorem isMonHom_app_of_comp {C D E : Type*} [Category C]
    [Category D] [Category E] [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    [CartesianMonoidalCategory E] (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E) [F.Monoidal] [G.Monoidal]
    [H.Monoidal] (α : F ⋙ G ⟶ H) (A : C) [MonObj A] :
    IsMonHom (M := G.obj (F.obj A)) (N := H.obj A) (α.app A) := by
  have hα := NatTrans.IsMonoidal.of_cartesianMonoidalCategory _ _ α
  have hu := hα.unit
  have ht := hα.tensor A A
  have n1 := α.naturality η[A]
  have n2 := α.naturality μ[A]
  simp only [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_μ, Functor.comp_map,
    Category.assoc] at hu ht n1 n2
  constructor
  · change (Functor.LaxMonoidal.ε G ≫ G.map (Functor.LaxMonoidal.ε F ≫ F.map η[A])) ≫
      α.app A = Functor.LaxMonoidal.ε H ≫ H.map η[A]
    rw [G.map_comp, Category.assoc, Category.assoc, n1, reassoc_of% hu]
  · change (Functor.LaxMonoidal.μ G _ _ ≫ G.map (Functor.LaxMonoidal.μ F A A ≫ F.map μ[A])) ≫
      α.app A = (α.app A ⊗ₘ α.app A) ≫ Functor.LaxMonoidal.μ H A A ≫ H.map μ[A]
    rw [G.map_comp, Category.assoc, Category.assoc, n2, reassoc_of% ht]

/-- Value check (`s = 1`): the component at `A` of `(σ^r)^1 ≅ σ^{r·1}` is `σ^r` of `A ≅ A^{id}`
followed by the pasting `(A^{id})^{σ^r} ≅ A^{σ^{r·1}}`, each `1 ⊗` an isomorphism of group schemes
(`twistIdIso`, `twistCompIso`); no sign or other automorphism is inserted. -/
theorem powTwistIso_one_hom_app (R : Type v) [CommRing R] (r : ℕ) (A : IsogenyCategory K R) :
    (IsogenyCategory.powTwistIso (R := R) p r 1).hom.app A =
      (IsogenyCategory.twist (iterateFrobenius K p r)).map
        ((IsogenyCategory.twistIdIso (R := R) _ (iterateFrobenius_zero K p)).hom.app A) ≫
      (IsogenyCategory.twistCompIso (iterateFrobenius K p 0) (iterateFrobenius K p r)
        (iterateFrobenius K p (r * 1))
        (by rw [← iterateFrobenius_add, Nat.add_zero, Nat.mul_one])).hom.app A :=
  rfl

/-- Agreement with Mathlib: `A ≅ A^{id}` followed by `pullback.congrHom` and Mathlib's
`Over.pullbackId` is the identity, so `baseChangeIdIso` is the inverse of `Over.pullbackId`. -/
theorem baseChangeIdIso_hom_pullbackId (τ : K →+* K) (h : τ = RingHom.id K)
    (A : Over (Spec (.of K))) (hs : Spec.map (CommRingCat.ofHom τ) = 𝟙 _) :
    ((baseChangeIdIso τ h).hom.app A).left ≫ (pullback.congrHom rfl hs).hom ≫
      (Over.pullbackId.hom.app A).left = 𝟙 A.left := by
  simp only [baseChangeIdIso, Over.pullbackId]
  simp only [Functor.id_obj, Over.pullback_obj_left, NatIso.ofComponents_hom_app,
    Over.isoMk_hom_left, pullback.congrHom_hom, pullback.map, Category.comp_id,
    conjugateIsoEquiv_apply_hom, Iso.symm_hom, conjugateEquiv_apply_app, Adjunction.id_unit,
    NatTrans.id_app, Functor.id_map, Over.mapPullbackAdj_counit_app, Category.id_comp,
    Over.comp_left, Over.map_obj_left, Over.mapId_inv_app_left, Over.homMk_left]
  erw [pullback.lift_fst, pullback.lift_fst]

end Frobenius

section Virtual
variable (p : ℕ) [Fact p.Prime] (r : ℕ+)
set_option hygiene false in
local notation "𝔽ₚᵃ" => AlgebraicClosure (ZMod p)
set_option hygiene false in
local notation "ℤ₍ₚ₎" => Localization.AtPrime (Ideal.span {(p : ℤ)})

/-- The zero abelian variety `Spec K` over `K`. -/
noncomputable def zeroAbelianVariety (K : Type u) [Field K] (R : Type v) [CommRing R] :
    IsogenyCategory K R :=
  haveI : IsProper (𝟙_ (Over (Spec (.of K)))).hom :=
    show IsProper (𝟙 (Spec (.of K))) from inferInstance
  haveI : GeometricallyIntegral (𝟙_ (Over (Spec (.of K)))).hom :=
    show GeometricallyIntegral (𝟙 (Spec (.of K))) from ⟨fun _ _ _ _ _ snd h => by
      have : IsIso snd := h.flip.isIso_fst_of_isIso
      exact IsIntegral.of_isIso (inv snd)⟩
  ⟨𝟙_ _⟩

/-- Degenerate case: the zero abelian variety has dimension `0`. -/
theorem dim_zeroAbelianVariety (K : Type u) [Field K] (R : Type v) [CommRing R] :
    (zeroAbelianVariety K R).dim = 0 := by
  change topologicalKrullDim (PrimeSpectrum K) = 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]

/-- The canonical `u : σ^r(Spec 𝔽ₚᵃ) ≅ Spec 𝔽ₚᵃ` (both are the terminal scheme over `𝔽ₚᵃ`), as
`1 ⊗ u` in the isogeny category. -/
noncomputable def pointDescent :
    (IsogenyCategory.twist (iterateFrobenius 𝔽ₚᵃ p r)).obj (zeroAbelianVariety 𝔽ₚᵃ ℤ₍ₚ₎) ≅
      zeroAbelianVariety 𝔽ₚᵃ ℤ₍ₚ₎ :=
  @IsogenyCategory.isoMk _ _ _ _ _ _ (Functor.Monoidal.εIso (Over.pullback
    (Spec.map (CommRingCat.ofHom (iterateFrobenius 𝔽ₚᵃ p r))))).symm
    ⟨toUnit_unique _ _, toUnit_unique _ _⟩

/-- The point virtual abelian variety `(Spec 𝔽ₚᵃ, canonical u)`. -/
noncomputable def pointVirtual : VirtualAbelianVariety p r :=
  ⟨⟨zeroAbelianVariety _ _, (pointDescent p r).hom⟩, inferInstanceAs (IsIso (pointDescent p r).hom)⟩

/-- Degenerate case (value): the point virtual abelian variety has dimension `0`. -/
theorem dim_pointVirtual : (pointVirtual p r).dim = 0 :=
  dim_zeroAbelianVariety _ _

/-- Degenerate case (value): the Frobenius element of the point virtual abelian variety is `1`. -/
theorem frobenius_pointVirtual : VirtualAbelianVariety.frobenius p (pointVirtual p r) = 𝟙 _ := by
  change IsogenyCategory.compR ((1 : ℤ₍ₚ₎) ⊗ₜ[ℤ] _) ((1 : ℤ₍ₚ₎) ⊗ₜ[ℤ] _) =
    (1 : ℤ₍ₚ₎) ⊗ₜ[ℤ] HomGroup.mk (𝟙 _)
  exact (IsogenyCategory.compR_tmul _ _ _ _).trans
    (congrArg₂ (· ⊗ₜ[ℤ] ·) (_root_.mul_one _) (HomGroup.ext (toUnit_unique _ _)))

variable {k : Type} [Field k] [Fintype k]

/-- `σ^r ∘ emb = emb` for an embedding of a field with `p^r` elements. -/
theorem iterateFrobenius_comp_emb (hk : Fintype.card k = p ^ (r : ℕ)) (emb : k →+* 𝔽ₚᵃ) :
    (iterateFrobenius 𝔽ₚᵃ p r).comp emb = emb :=
  RingHom.ext fun x => by
    rw [RingHom.comp_apply, iterateFrobenius_def, ← map_pow, ← hk, FiniteField.pow_card]

/-- Test (nt-def-virtual-abelian-variety…, the embedding is a functor): a homomorphism
`g : A₀ → B₀` over `k_r` gives a morphism `(A₀ ⊗ 𝔽ₚᵃ, u) → (B₀ ⊗ 𝔽ₚᵃ, u)` of virtual abelian
varieties with underlying `1 ⊗ (g ⊗ 𝔽ₚᵃ)` (the canonical descent isomorphism is natural). -/
theorem test_virtual (hk : Fintype.card k = p ^ (r : ℕ)) (emb : k →+* 𝔽ₚᵃ)
    (A₀ B₀ : IsogenyCategory k ℤ₍ₚ₎) (g : A₀.toOver ⟶ B₀.toOver)
    [IsMonHom (baseChangeMap emb g)] :
    ∃ f : virtualOfModel p r hk emb A₀ ⟶ virtualOfModel p r hk emb B₀,
      f.hom.f = ((1 : ℤ₍ₚ₎) ⊗ₜ[ℤ] HomGroup.mk (baseChangeMap emb g) :
        ofModel p emb A₀ ⟶ ofModel p emb B₀) :=
  ⟨ObjectProperty.homMk
    { f := ((1 : ℤ₍ₚ₎) ⊗ₜ[ℤ] HomGroup.mk (baseChangeMap emb g) :
        ofModel p emb A₀ ⟶ ofModel p emb B₀)
      h := by
        change IsogenyCategory.compR (A := (IsogenyCategory.twist (iterateFrobenius 𝔽ₚᵃ p r)).obj
            (ofModel p emb A₀)) (B := (IsogenyCategory.twist (iterateFrobenius 𝔽ₚᵃ p r)).obj
            (ofModel p emb B₀)) (C := ofModel p emb B₀) ((1 : ℤ₍ₚ₎) ⊗ₜ[ℤ] _) (LinearMap.lTensor ℤ₍ₚ₎
          (HomGroup.baseChange _ _ _) ((1 : ℤ₍ₚ₎) ⊗ₜ[ℤ] _)) =
            IsogenyCategory.compR (A := (IsogenyCategory.twist (iterateFrobenius 𝔽ₚᵃ p r)).obj
              (ofModel p emb A₀)) (B := ofModel p emb A₀) (C := ofModel p emb B₀)
              ((1 : ℤ₍ₚ₎) ⊗ₜ[ℤ] _) ((1 : ℤ₍ₚ₎) ⊗ₜ[ℤ] _)
        rw [LinearMap.lTensor_tmul, IsogenyCategory.compR_tmul, IsogenyCategory.compR_tmul]
        exact congrArg _ (HomGroup.ext ((baseChangeCompIso emb _ emb
          (iterateFrobenius_comp_emb p r hk emb)).hom.naturality g)) }, rfl⟩

/-- Test (nt-def-frobenius-endomorphism-3): `π` of `(A₀ ⊗ 𝔽ₚᵃ, canonical u)` is the base
change of the `q`-power Frobenius endomorphism of `A₀`. -/
theorem test_frob {k : Type} [Field k] [Fintype k] [CharP k p]
    (hk : Fintype.card k = p ^ (r : ℕ)) (emb : k →+* 𝔽ₚᵃ) (A₀ : IsogenyCategory k ℤ₍ₚ₎)
    [IsMonHom (baseChangeMap emb (frobModel p r hk A₀.toOver))] :
    VirtualAbelianVariety.frobenius p (virtualOfModel p r hk emb A₀) =
      ((1 : ℤ₍ₚ₎) ⊗ₜ[ℤ] HomGroup.mk (baseChangeMap emb (frobModel p r hk A₀.toOver)) :
        ofModel p emb A₀ ⟶ ofModel p emb A₀) := by
  change IsogenyCategory.compR (A := ofModel p emb A₀)
    (B := (IsogenyCategory.twist (iterateFrobenius 𝔽ₚᵃ p r)).obj (ofModel p emb A₀))
    (C := ofModel p emb A₀) ((1 : ℤ₍ₚ₎) ⊗ₜ[ℤ] _) ((1 : ℤ₍ₚ₎) ⊗ₜ[ℤ] _) = _
  refine (IsogenyCategory.compR_tmul _ _ _ _).trans
    (congrArg₂ (· ⊗ₜ[ℤ] ·) (_root_.mul_one _) (HomGroup.ext ?_))
  change (relativeFrobenius p r (baseChange emb A₀.toOver) ≫
    (canonicalDescent p r hk emb A₀.toOver).hom) = baseChangeMap emb (frobModel p r hk A₀.toOver)
  ext : 1
  apply pullback.hom_ext
  · simp only [Over.comp_left, Category.assoc, canonicalDescent, Iso.app_hom, baseChangeCompIso,
      NatIso.ofComponents_hom_app, Over.isoMk_hom_left, Iso.trans_hom, pullback.congrHom_hom,
      pullback.lift_fst, Over.pullback_map_left,
      frobModel, baseChangeIdIso, NatIso.ofComponents_inv_app, Over.isoMk_inv_left]
    rw [Category.comp_id, relativeFrobenius_fst p (r : ℕ) A₀.toOver,
      pullbackLeftPullbackSndIso_hom_fst]
    erw [reassoc_of% (relativeFrobenius_fst p (r : ℕ) (baseChange emb A₀.toOver))]
    exact (iterateAbsoluteFrobenius_naturality p _ _ _ _).symm
  · simp only [Over.comp_left, Category.assoc, canonicalDescent, Iso.app_hom, baseChangeCompIso,
      NatIso.ofComponents_hom_app, Over.isoMk_hom_left, Iso.trans_hom, pullback.congrHom_hom,
      pullback.lift_snd, Over.pullback_map_left]
    rw [Category.comp_id, pullbackLeftPullbackSndIso_hom_snd]
    exact relativeFrobenius_snd p (r : ℕ) (baseChange emb A₀.toOver)

/-- The carrier of the base change of `X` to `k_{rs}` is that of `X` (kernel-checked through the
two generic carrier lemmas; `rfl` on a variable `X` times out in the kernel). -/
theorem baseChange_obj_a (s : ℕ+) (X : VirtualAbelianVariety p r) :
    ((VirtualAbelianVariety.baseChange p r s).obj X).obj.a = X.obj.a :=
  (Endofunctor.Sanity.mapIso_obj_a _ _).trans (Endofunctor.Sanity.baseChange_obj_a _ _)

/-- Characterisation (the statement's conclusion), for every `X = (A, u)`: `π` of the base change of
`X` to `k_{rs}` is `π_X^s`. -/
theorem frobenius_baseChange_mk (s : ℕ+) (A : IsogenyCategory 𝔽ₚᵃ ℤ₍ₚ₎)
    (u : (IsogenyCategory.twist (iterateFrobenius 𝔽ₚᵃ p r)).obj A ⟶ A) (hu : IsIso u) :
    (End.of (VirtualAbelianVariety.frobenius p
        ((VirtualAbelianVariety.baseChange p r s).obj ⟨⟨A, u⟩, hu⟩)) : End A) =
      End.of (VirtualAbelianVariety.frobenius p ⟨⟨A, u⟩, hu⟩) ^ (s : ℕ) := by
  have h := congrArg (NatTrans.app · A) (powNatTrans_relativeFrobenius p (K := 𝔽ₚᵃ) ℤ₍ₚ₎ r s)
  simp only [NatTrans.comp_app] at h
  change End.of ((IsogenyCategory.relativeFrobenius p ((r : ℕ) * s)).app A ≫
    (IsogenyCategory.powTwistIso p r s).inv.app A ≫ Endofunctor.Algebra.powStr ⟨A, u⟩ s) = _
  rw [← h, Category.assoc, Iso.hom_inv_id_app_assoc]
  exact Endofunctor.Sanity.powNatTrans_app_comp_powStr _ ⟨⟨A, u⟩, hu⟩ s

end Virtual

section Tate
variable (p : ℕ) [Fact p.Prime]
set_option hygiene false in
local notation "ℤ₍ₚ₎" => Localization.AtPrime (Ideal.span {(p : ℤ)})

omit [Fact p.Prime] in
/-- Degenerate case: `V_ℓ` of the zero abelian variety `Spec K` is zero. -/
theorem rationalTateModule_zero (K : Type u) [Field K] (R : Type v) [CommRing R] (ℓ : ℕ)
    [Fact ℓ.Prime] : Subsingleton ((zeroAbelianVariety K R).rationalTateModule ℓ) := by
  have : Subsingleton (Additive (tateModule (zeroAbelianVariety K R).toOver ℓ)) :=
    ⟨fun x y => Additive.toMul.injective (Subtype.ext (funext fun _ => toUnit_unique _ _))⟩
  refine subsingleton_of_forall_eq 0 fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul q m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- The identity acts as the identity on `V_ℓ`. -/
theorem tateAction_id (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) {k : Type u} [Field k]
    (A : IsogenyCategory k ℤ₍ₚ₎) : IsogenyCategory.tateAction p ℓ hℓ (𝟙 A) = LinearMap.id := by
  change TensorProduct.lift _ ((1 : ℤ₍ₚ₎) ⊗ₜ[ℤ] HomGroup.mk (𝟙 A.toOver)) = _
  rw [TensorProduct.lift.tmul]
  change localizationToPadic p ℓ 1 • LinearMap.baseChange ℚ_[ℓ] (tateModuleMap ℓ (𝟙 A.toOver)) = _
  have h : tateModuleMap ℓ (𝟙 A.toOver) = LinearMap.id :=
    LinearMap.ext fun x => Subtype.ext (funext fun _ => Category.comp_id _)
  rw [map_one, one_smul, h, LinearMap.baseChange_id]

/-- Degenerate case: `H_1(A, 𝔸_f^p)` of the zero abelian variety `Spec K` is zero. -/
theorem rationalPrimeToPTateModule_zero (K : Type u) [Field K] (R : Type v) [CommRing R] :
    Subsingleton ((zeroAbelianVariety K R).rationalPrimeToPTateModule p) := by
  have : Subsingleton (Additive (primeToPTateModule p (zeroAbelianVariety K R).toOver)) :=
    ⟨fun x y => Additive.toMul.injective
      (Subtype.ext (Subtype.ext (funext fun _ => toUnit_unique _ _)))⟩
  have h : Subsingleton
      (ℚ ⊗[ℤ] Additive (primeToPTateModule p (zeroAbelianVariety K R).toOver)) := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul q m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact h

/-- The identity acts as the identity on `H_1(A, 𝔸_f^p)`. -/
theorem primeToPTateAction_id {k : Type u} [Field k] (A : IsogenyCategory k ℤ₍ₚ₎) :
    IsogenyCategory.primeToPTateAction p (𝟙 A) = LinearMap.id := by
  have e : IsogenyCategory.primeToPTateAction p (𝟙 A) = (localizationToRat p 1 •
      LinearMap.baseChange ℚ
        (MonoidHom.toAdditive (primeToPTateModuleMap p (𝟙 A.toOver))).toIntLinearMap :
      A.rationalPrimeToPTateModule p →ₗ[ℚ] A.rationalPrimeToPTateModule p) := rfl
  have h : (MonoidHom.toAdditive (primeToPTateModuleMap p (𝟙 A.toOver))).toIntLinearMap =
      LinearMap.id :=
    LinearMap.ext fun x => Subtype.ext (Subtype.ext (funext fun m =>
      Category.comp_id ((Additive.toMul x).1.1 m)))
  rw [e]
  simp only [map_one, one_smul]
  rw [h, LinearMap.baseChange_id]
  rfl

/-- `T_ℓ` of a composite is the composite: `T_ℓ(g ∘ f) = T_ℓ g ∘ T_ℓ f`. -/
theorem tateModuleMap_comp (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k]
    {A B C : Over (Spec (.of k))} [GrpObj A] [IsCommMonObj A] [GrpObj B] [IsCommMonObj B]
    [GrpObj C] [IsCommMonObj C] (f : A ⟶ B) (g : B ⟶ C) [IsMonHom f] [IsMonHom g] :
    tateModuleMap ℓ (f ≫ g) = tateModuleMap ℓ g ∘ₗ tateModuleMap ℓ f :=
  LinearMap.ext fun _ => Subtype.ext (funext fun _ => (Category.assoc _ _ _).symm)

/-- Characterisation: `V_ℓ` is covariantly functorial on `Hom = ℤ₍ₚ₎ ⊗ Hom`,
`(f ≫ g)_* = g_* ∘ f_*`. -/
theorem tateAction_comp (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) {k : Type u} [Field k]
    {A B C : IsogenyCategory k ℤ₍ₚ₎} (f : A ⟶ B) (g : B ⟶ C) :
    IsogenyCategory.tateAction p ℓ hℓ (f ≫ g) =
      IsogenyCategory.tateAction p ℓ hℓ g ∘ₗ IsogenyCategory.tateAction p ℓ hℓ f := by
  change IsogenyCategory.tateAction p ℓ hℓ (IsogenyCategory.compR g f) = _
  induction f using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.comp_zero]
  | add x y hx hy => simp only [map_add, LinearMap.comp_add, hx, hy]
  | tmul c a =>
    induction g using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply, LinearMap.zero_comp]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, LinearMap.add_comp, hx, hy]
    | tmul d b =>
      rw [IsogenyCategory.compR_tmul]
      change localizationToPadic p ℓ (d * c) • LinearMap.baseChange ℚ_[ℓ]
          (tateModuleMap ℓ (a.hom ≫ b.hom)) =
        (localizationToPadic p ℓ d • LinearMap.baseChange ℚ_[ℓ] (tateModuleMap ℓ b.hom)) ∘ₗ
          (localizationToPadic p ℓ c • LinearMap.baseChange ℚ_[ℓ] (tateModuleMap ℓ a.hom))
      rw [tateModuleMap_comp, LinearMap.baseChange_comp, LinearMap.smul_comp,
        LinearMap.comp_smul]
      exact (congrArg (· • (LinearMap.baseChange ℚ_[ℓ] (tateModuleMap ℓ b.hom) ∘ₗ
        LinearMap.baseChange ℚ_[ℓ] (tateModuleMap ℓ a.hom)))
          ((localizationToPadic p ℓ).map_mul d c)).trans (mul_smul _ _ _)

/-- `T^p` of a composite is the composite: `T^p(g ∘ f) = T^p g ∘ T^p f`. -/
theorem primeToPTateModuleMap_comp {k : Type u} [Field k]
    {A B C : Over (Spec (.of k))} [GrpObj A] [IsCommMonObj A] [GrpObj B] [IsCommMonObj B]
    [GrpObj C] [IsCommMonObj C] (f : A ⟶ B) (g : B ⟶ C) [IsMonHom f] [IsMonHom g] :
    (MonoidHom.toAdditive (primeToPTateModuleMap p (f ≫ g))).toIntLinearMap =
      (MonoidHom.toAdditive (primeToPTateModuleMap p g)).toIntLinearMap ∘ₗ
        (MonoidHom.toAdditive (primeToPTateModuleMap p f)).toIntLinearMap :=
  LinearMap.ext fun x => Subtype.ext (Subtype.ext (funext fun m =>
    (Category.assoc ((Additive.toMul x).1.1 m) f g).symm))

/-- `c ⊗ g` as a morphism of abelian varieties up to `R`-isogeny, elaborated for a general
coefficient ring `R` (so that it is syntactically the `c ⊗ g` of the composition law). -/
noncomputable abbrev homTmul {K : Type u} [Field K] {R : Type v} [CommRing R]
    {A B : IsogenyCategory K R} (c : R) (g : HomGroup A.toOver B.toOver) : A ⟶ B :=
  c ⊗ₜ[ℤ] g

/-- `1 ⊗ T^p g : H_1(A, 𝔸_f^p) → H_1(B, 𝔸_f^p)`, typed on `rationalPrimeToPTateModule`. -/
noncomputable abbrev primeToPTateBaseChange {k : Type u} [Field k] {A B : IsogenyCategory k ℤ₍ₚ₎}
    (g : HomGroup A.toOver B.toOver) :
    A.rationalPrimeToPTateModule p →ₗ[ℚ] B.rationalPrimeToPTateModule p :=
  LinearMap.baseChange ℚ (MonoidHom.toAdditive (primeToPTateModuleMap p g.hom)).toIntLinearMap

/-- `c ⊗ g` acts on `H_1(·, 𝔸_f^p)` as `c · (1 ⊗ T^p g)` (`c ⊗ g` as in the composition law). -/
theorem primeToPTateAction_homTmul {k : Type u} [Field k] {A B : IsogenyCategory k ℤ₍ₚ₎}
    (c : ℤ₍ₚ₎) (g : HomGroup A.toOver B.toOver) :
    IsogenyCategory.primeToPTateAction p (homTmul c g) =
      localizationToRat p c • primeToPTateBaseChange p g := by
  simp only [IsogenyCategory.primeToPTateAction]
  rfl

/-- `1 ⊗ T^p` of a composite is the composite. -/
theorem primeToPTateBaseChange_comp {k : Type u} [Field k] {A B C : IsogenyCategory k ℤ₍ₚ₎}
    (a : HomGroup A.toOver B.toOver) (b : HomGroup B.toOver C.toOver) :
    primeToPTateBaseChange p (HomGroup.mk (a.hom ≫ b.hom)) =
      primeToPTateBaseChange p b ∘ₗ primeToPTateBaseChange p a :=
  LinearMap.ext fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul q m =>
      exact congrArg (q ⊗ₜ[ℤ] ·) (LinearMap.congr_fun (primeToPTateModuleMap_comp p a.hom b.hom) m)
    | add x y hx hy =>
      exact ((map_add _ x y).trans (congrArg₂ (· + ·) hx hy)).trans (map_add _ x y).symm

/-- Characterisation: `H_1(·, 𝔸_f^p)` is covariantly functorial on `Hom = ℤ₍ₚ₎ ⊗ Hom`,
`(f ≫ g)_* = g_* ∘ f_*`. -/
theorem primeToPTateAction_comp {k : Type u} [Field k]
    {A B C : IsogenyCategory k ℤ₍ₚ₎} (f : A ⟶ B) (g : B ⟶ C) :
    IsogenyCategory.primeToPTateAction p (f ≫ g) =
      IsogenyCategory.primeToPTateAction p g ∘ₗ IsogenyCategory.primeToPTateAction p f := by
  change IsogenyCategory.primeToPTateAction p (IsogenyCategory.compR g f) = _
  induction f using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.comp_zero]
  | add x y hx hy => simp only [map_add, LinearMap.comp_add, hx, hy]
  | tmul c a =>
    induction g using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply, LinearMap.zero_comp]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, LinearMap.add_comp, hx, hy]
    | tmul d b =>
      rw [IsogenyCategory.compR_tmul]
      rw [primeToPTateAction_homTmul, primeToPTateAction_homTmul, primeToPTateAction_homTmul,
        primeToPTateBaseChange_comp, LinearMap.smul_comp, LinearMap.comp_smul, map_mul, mul_smul]

/-- Characterisation: `π` acts on `V_ℓ` compatibly with morphisms of virtual abelian varieties,
`f_* ∘ π_X = π_Y ∘ f_*`. -/
theorem tateFrobenius_comm (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) {r : ℕ+}
    {X Y : VirtualAbelianVariety p r} (f : X ⟶ Y) :
    IsogenyCategory.tateAction p ℓ hℓ f.hom.f ∘ₗ VirtualAbelianVariety.tateFrobenius p ℓ hℓ X =
      VirtualAbelianVariety.tateFrobenius p ℓ hℓ Y ∘ₗ IsogenyCategory.tateAction p ℓ hℓ f.hom.f :=
  (tateAction_comp p ℓ hℓ _ _).symm.trans
    ((congrArg (IsogenyCategory.tateAction p ℓ hℓ)
      (Endofunctor.Sanity.frob_comp_eq _ f)).trans (tateAction_comp p ℓ hℓ _ _))

/-- `π` commutes with the underlying morphism of a morphism of virtual abelian varieties. -/
theorem frobenius_comp_hom {r : ℕ+} {X Y : VirtualAbelianVariety p r} (f : X ⟶ Y) :
    VirtualAbelianVariety.frobenius p X ≫ f.hom.f =
      f.hom.f ≫ VirtualAbelianVariety.frobenius p Y := by
  change (_ ≫ X.obj.str) ≫ f.hom.f = f.hom.f ≫ _ ≫ Y.obj.str
  rw [Category.assoc, ← f.hom.h, ← Category.assoc, ← NatTrans.naturality]
  exact Category.assoc _ _ _

/-- Characterisation: `π` acts on `H_1(·, 𝔸_f^p)` compatibly with morphisms of virtual abelian
varieties, `f_* ∘ π_X = π_Y ∘ f_*`. -/
theorem primeToPTateFrobenius_comm {r : ℕ+} {X Y : VirtualAbelianVariety p r} (f : X ⟶ Y) :
    IsogenyCategory.primeToPTateAction p f.hom.f ∘ₗ
        VirtualAbelianVariety.primeToPTateFrobenius p X =
      VirtualAbelianVariety.primeToPTateFrobenius p Y ∘ₗ
        IsogenyCategory.primeToPTateAction p f.hom.f :=
  (primeToPTateAction_comp p _ _).symm.trans
    ((congrArg (IsogenyCategory.primeToPTateAction p) (frobenius_comp_hom p f)).trans
      (primeToPTateAction_comp p _ _))

/-- `1 ⊗ g` acts on `V_ℓ` as `1 ⊗ T_ℓ g`. -/
theorem tateAction_one_tmul (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) {k : Type u} [Field k]
    {A B : IsogenyCategory k ℤ₍ₚ₎} (g : A.toOver ⟶ B.toOver) [IsMonHom g] :
    IsogenyCategory.tateAction p ℓ hℓ ((1 : ℤ₍ₚ₎) ⊗ₜ[ℤ] HomGroup.mk g : A ⟶ B) =
      LinearMap.baseChange ℚ_[ℓ] (tateModuleMap ℓ g) := by
  change TensorProduct.lift _ ((1 : ℤ₍ₚ₎) ⊗ₜ[ℤ] HomGroup.mk g) = _
  rw [TensorProduct.lift.tmul]
  change localizationToPadic p ℓ 1 • LinearMap.baseChange ℚ_[ℓ] (tateModuleMap ℓ g) = _
  rw [map_one, one_smul]

/-- `c ⊗ g` acts on `H_1(·, 𝔸_f^p)` as `c · (1 ⊗ T^p g)` (`c ⊗ g` written at `ℤ₍ₚ₎`). -/
theorem primeToPTateAction_tmul {k : Type u} [Field k] {A B : IsogenyCategory k ℤ₍ₚ₎}
    (c : ℤ₍ₚ₎) (g : HomGroup A.toOver B.toOver) :
    IsogenyCategory.primeToPTateAction p (c ⊗ₜ[ℤ] g : A ⟶ B) =
      (localizationToRat p c • LinearMap.baseChange ℚ
        (MonoidHom.toAdditive (primeToPTateModuleMap p g.hom)).toIntLinearMap :
        A.rationalPrimeToPTateModule p →ₗ[ℚ] B.rationalPrimeToPTateModule p) := by
  simp only [IsogenyCategory.primeToPTateAction]
  rfl

/-- `1 ⊗ g` acts on `H_1(·, 𝔸_f^p)` as `1 ⊗ T^p g`. -/
theorem primeToPTateAction_one_tmul {k : Type u} [Field k] {A B : IsogenyCategory k ℤ₍ₚ₎}
    (g : A.toOver ⟶ B.toOver) [IsMonHom g] :
    IsogenyCategory.primeToPTateAction p ((1 : ℤ₍ₚ₎) ⊗ₜ[ℤ] HomGroup.mk g : A ⟶ B) =
      LinearMap.baseChange ℚ (MonoidHom.toAdditive (primeToPTateModuleMap p g)).toIntLinearMap := by
  rw [primeToPTateAction_tmul, map_one, one_smul]
  rfl

/-- Test (value at an honest model): for `A₀` over `k_r`, `π` of `(A₀ ⊗ 𝔽ₚᵃ, canonical u)` acts
on `V_ℓ` as `1 ⊗ T_ℓ(F_{A₀} ⊗ 𝔽ₚᵃ)`. -/
theorem tateFrobenius_virtualOfModel (r : ℕ+) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) {k : Type}
    [Field k] [Fintype k] [CharP k p] (hk : Fintype.card k = p ^ (r : ℕ))
    (emb : k →+* AlgebraicClosure (ZMod p)) (A₀ : IsogenyCategory k ℤ₍ₚ₎)
    [IsMonHom (baseChangeMap emb (frobModel p r hk A₀.toOver))] :
    VirtualAbelianVariety.tateFrobenius p ℓ hℓ (virtualOfModel p r hk emb A₀) =
      LinearMap.baseChange ℚ_[ℓ]
        (tateModuleMap ℓ (baseChangeMap emb (frobModel p r hk A₀.toOver))) := by
  have h := @test_frob p _ r k _ _ _ hk emb A₀ (by assumption)
  change IsogenyCategory.tateAction p ℓ hℓ (VirtualAbelianVariety.frobenius p _) = _
  rw [h]
  exact @tateAction_one_tmul p _ ℓ _ hℓ _ _ _ _ _ (by assumption)

/-- Test (value at an honest model): for `A₀` over `k_r`, `π` of `(A₀ ⊗ 𝔽ₚᵃ, canonical u)` acts
on `H_1(·, 𝔸_f^p)` as `1 ⊗ T^p(F_{A₀} ⊗ 𝔽ₚᵃ)` (the right side typed on `H_1(·, 𝔸_f^p)` of the
carrier, so that both sides share one `ℚ`-module structure). -/
theorem primeToPTateFrobenius_virtualOfModel (r : ℕ+) {k : Type} [Field k] [Fintype k]
    [CharP k p] (hk : Fintype.card k = p ^ (r : ℕ)) (emb : k →+* AlgebraicClosure (ZMod p))
    (A₀ : IsogenyCategory k ℤ₍ₚ₎) [IsMonHom (baseChangeMap emb (frobModel p r hk A₀.toOver))] :
    VirtualAbelianVariety.primeToPTateFrobenius p (virtualOfModel p r hk emb A₀) =
      primeToPTateBaseChange p (A := (virtualOfModel p r hk emb A₀).obj.a)
        (B := (virtualOfModel p r hk emb A₀).obj.a)
        (HomGroup.mk (baseChangeMap emb (frobModel p r hk A₀.toOver)) :
          HomGroup (ofModel p emb A₀).toOver (ofModel p emb A₀).toOver) := by
  have h := @test_frob p _ r k _ _ _ hk emb A₀ (by assumption)
  change IsogenyCategory.primeToPTateAction p (VirtualAbelianVariety.frobenius p _) = _
  rw [h]
  exact (primeToPTateAction_homTmul p 1 _).trans (by rw [map_one, one_smul])

end Tate

end AlgebraicGeometry.Sanity

namespace LinearMap.BilinForm.Sanity

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Characterisation: if `π = 2` is a similitude of a Weil pairing with `e(v, w) ≠ 0`, then
`c = 4`. -/
theorem isWeilPairing_two_smul {c : F} {e : LinearMap.BilinForm F V}
    (h : e.IsWeilPairing ((2 : F) • LinearMap.id) c) {v w : V} (hvw : e v w ≠ 0) : c = 4 := by
  have h1 := h.2.2 v w
  simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.BilinForm.smul_left,
    LinearMap.BilinForm.smul_right] at h1
  have h4 : (c - 4) * e v w = 0 := by linear_combination -h1
  rcases mul_eq_zero.1 h4 with h0 | h0
  · linear_combination h0
  · exact absurd h0 hvw

/-- Non-instance: on a nonzero space the zero form is not a Weil pairing. -/
theorem not_isWeilPairing_zero [Nontrivial V] (π : Module.End F V) (c : F) :
    ¬ (0 : LinearMap.BilinForm F V).IsWeilPairing π c :=
  fun h => LinearMap.BilinForm.not_nondegenerate_zero F V h.2.1

/-- Non-instance: on a nonzero space the zero form is not a crystalline pairing. -/
theorem not_isCrystallinePairing_zero [Nontrivial V] (σ : F →+* F) (Φ : V →ₛₗ[σ] V) (c : F) :
    ¬ (0 : LinearMap.BilinForm F V).IsCrystallinePairing σ Φ c :=
  fun h => LinearMap.BilinForm.not_nondegenerate_zero F V h.2.1

/-- Agreement: for `σ = id` a crystalline pairing is a Weil pairing. -/
theorem isCrystallinePairing_id_iff (π : Module.End F V) (c : F) (e : LinearMap.BilinForm F V) :
    e.IsCrystallinePairing (RingHom.id F) π c ↔ e.IsWeilPairing π c :=
  Iff.rfl

/-- Characterisation (Kottwitz's `(·,·)₂ = d (·,·)₁`): rescaling by `a ≠ 0` multiplies the
constant by `a / σ(a)`. -/
theorem isCrystallinePairing_smul {σ : F →+* F} {Φ : V →ₛₗ[σ] V} {c' a : F}
    {e : LinearMap.BilinForm F V} (h : e.IsCrystallinePairing σ Φ c') (ha : a ≠ 0) :
    (a • e).IsCrystallinePairing σ Φ (c' * a / σ a) := by
  have hσ : σ a ≠ 0 := (map_ne_zero σ).2 ha
  refine ⟨fun x => ?_, ⟨fun x hx => h.2.1.1 x fun y => ?_, fun y hy => h.2.1.2 y fun x => ?_⟩,
    fun v w => ?_⟩
  · simp only [LinearMap.smul_apply, h.1 x, smul_zero]
  · have h0 := hx y
    simp only [LinearMap.smul_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left ha
  · have h0 := hy x
    simp only [LinearMap.smul_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left ha
  · simp only [LinearMap.smul_apply, smul_eq_mul, map_mul, h.2.2 v w]
    field_simp

end LinearMap.BilinForm.Sanity

namespace CategoryTheory.Endofunctor.Sanity.WeilRestrictionPrep

noncomputable section

variable {L : Type} [Ring L] (σ : L →+* L)

/-- The twist `M ↦ σM` (restriction of scalars along `σ`). -/
abbrev twPrep : ModuleCat.{0} L ⥤ ModuleCat.{0} L := ModuleCat.restrictScalars.{0} σ

variable {σ}

/-- The underlying module `B × σB` of Kottwitz's model. -/
abbrev prodObjPrep (Y : InvertibleAlgebra (pow (twPrep σ) 2)) : ModuleCat.{0} L :=
  ModuleCat.of L (Y.obj.a × (twPrep σ).obj Y.obj.a)

/-- The cyclic map `σ(B × σB) → B × σB`, `(b₀, b₁) ↦ (w b₁, b₀)`. -/
def cycHomPrep (Y : InvertibleAlgebra (pow (twPrep σ) 2)) :
    (twPrep σ).obj (prodObjPrep Y) ⟶ prodObjPrep Y :=
  ModuleCat.ofHom (X := (twPrep σ).obj (prodObjPrep Y)) (Y := prodObjPrep Y)
    { toFun := fun b => (Y.obj.str.hom b.2, b.1)
      map_add' := fun a b => by
        refine Prod.ext ?_ rfl
        exact Y.obj.str.hom.map_add a.2 b.2
      map_smul' := fun r b => by
        refine Prod.ext ?_ rfl
        exact Y.obj.str.hom.map_smul r b.2 }

/-- Its inverse `(c₀, c₁) ↦ (c₁, w⁻¹ c₀)`. -/
def cycInvPrep (Y : InvertibleAlgebra (pow (twPrep σ) 2)) :
    prodObjPrep Y ⟶ (twPrep σ).obj (prodObjPrep Y) :=
  have : IsIso Y.obj.str := Y.property
  ModuleCat.ofHom (X := prodObjPrep Y) (Y := (twPrep σ).obj (prodObjPrep Y))
    { toFun := fun c => (c.2, (inv Y.obj.str).hom c.1)
      map_add' := fun a b => by
        refine Prod.ext rfl ?_
        exact (inv Y.obj.str).hom.map_add a.1 b.1
      map_smul' := fun r c => by
        refine Prod.ext rfl ?_
        exact (inv Y.obj.str).hom.map_smul r c.1 }

/-- The restricted object `(B × σB, (b₀, b₁) ↦ (w b₁, b₀))`. -/
def twRestrObjPrep (Y : InvertibleAlgebra (pow (twPrep σ) 2)) : InvertibleAlgebra (twPrep σ) :=
  ⟨⟨prodObjPrep Y, cycHomPrep Y⟩, by
    have : IsIso Y.obj.str := Y.property
    refine ⟨cycInvPrep Y, ModuleCat.hom_ext (LinearMap.ext fun b => Prod.ext rfl ?_),
      ModuleCat.hom_ext (LinearMap.ext fun c => Prod.ext ?_ rfl)⟩
    · exact ConcreteCategory.congr_hom (IsIso.hom_inv_id Y.obj.str) b.2
    · exact ConcreteCategory.congr_hom (IsIso.inv_hom_id Y.obj.str) c.1⟩

/-- The restriction functor: `f ↦ f × σf`. -/
def twRestrPrep : InvertibleAlgebra (pow (twPrep σ) 2) ⥤ InvertibleAlgebra (twPrep σ) where
  obj := twRestrObjPrep
  map {Y Y'} f := ObjectProperty.homMk
    { f := ModuleCat.ofHom (X := prodObjPrep Y) (Y := prodObjPrep Y')
        (LinearMap.prodMap f.hom.f.hom ((twPrep σ).map f.hom.f).hom)
      h := ModuleCat.hom_ext (LinearMap.ext fun b =>
        Prod.ext (by exact ConcreteCategory.congr_hom f.hom.h b.2) rfl) }
  map_id _ := rfl
  map_comp _ _ := rfl

variable {X : InvertibleAlgebra (twPrep σ)} {Y : InvertibleAlgebra (pow (twPrep σ) 2)}

/-- The inverse `u⁻¹ : A → σA` of the structure map of `(A, u)`. -/
def strInvPrep (X : InvertibleAlgebra (twPrep σ)) : X.obj.a ⟶ (twPrep σ).obj X.obj.a :=
  have : IsIso X.obj.str := X.property
  inv X.obj.str

theorem str_strInvPrep (X : InvertibleAlgebra (twPrep σ)) (x : X.obj.a) :
    X.obj.str.hom ((strInvPrep X).hom x) = x :=
  have : IsIso X.obj.str := X.property
  ConcreteCategory.congr_hom (IsIso.inv_hom_id X.obj.str) x

theorem strInvPrep_str (X : InvertibleAlgebra (twPrep σ)) (x : X.obj.a) :
    (strInvPrep X).hom (X.obj.str.hom x) = x :=
  have : IsIso X.obj.str := X.property
  ConcreteCategory.congr_hom (IsIso.hom_inv_id X.obj.str) x

theorem twPrep_comm_baseChange (f : (InvertibleAlgebra.baseChange 2).obj X ⟶ Y) (y : X.obj.a) :
    Y.obj.str.hom (f.hom.f.hom y) = f.hom.f.hom (X.obj.str.hom (X.obj.str.hom y)) := by
  exact ConcreteCategory.congr_hom f.hom.h y

theorem twPrep_comm_restr (g : X ⟶ twRestrPrep.obj Y) (y : X.obj.a) :
    ((Y.obj.str.hom (g.hom.f.hom y).2, (g.hom.f.hom y).1) : Y.obj.a × Y.obj.a) =
      g.hom.f.hom (X.obj.str.hom y) := by
  exact ConcreteCategory.congr_hom g.hom.h y

/-- `f ↦ (x ↦ (f x, f (u⁻¹ x)))`. -/
def twToFunPrep (f : (InvertibleAlgebra.baseChange 2).obj X ⟶ Y) : X ⟶ twRestrPrep.obj Y :=
  ObjectProperty.homMk
    { f := ModuleCat.ofHom (X := X.obj.a) (Y := prodObjPrep Y)
        (LinearMap.prod f.hom.f.hom (strInvPrep X ≫ (twPrep σ).map f.hom.f).hom)
      h := ModuleCat.hom_ext (LinearMap.ext fun x => Prod.ext (by
        exact (twPrep_comm_baseChange f _).trans
          (congrArg (fun y => f.hom.f.hom (X.obj.str.hom y)) (str_strInvPrep X x))) (by
        exact (congrArg f.hom.f.hom (strInvPrep_str X x)).symm)) }

/-- `g ↦ pr₁ ∘ g`. -/
def twInvFunPrep (g : X ⟶ twRestrPrep.obj Y) : (InvertibleAlgebra.baseChange 2).obj X ⟶ Y :=
  ObjectProperty.homMk
    { f := ModuleCat.ofHom (X := X.obj.a) (Y := Y.obj.a)
        ((LinearMap.fst L Y.obj.a ((twPrep σ).obj Y.obj.a)).comp g.hom.f.hom)
      h := ModuleCat.hom_ext (LinearMap.ext fun x => by
        exact (congrArg Y.obj.str.hom (congrArg _root_.Prod.snd (twPrep_comm_restr g x))).trans
          (congrArg _root_.Prod.fst (twPrep_comm_restr g _))) }

theorem twPrep_right_inv_aux (g : X ⟶ twRestrPrep.obj Y) (x : X.obj.a) :
    (((g.hom.f.hom x).1, (g.hom.f.hom ((strInvPrep X).hom x)).1) : Y.obj.a × Y.obj.a) =
      g.hom.f.hom x := by
  have h := (twPrep_comm_restr g ((strInvPrep X).hom x)).trans
    (congrArg g.hom.f.hom (str_strInvPrep X x))
  exact Prod.ext rfl (congrArg _root_.Prod.snd h :)

/-- The adjunction's hom-equivalence. -/
def twHomEquivPrep (X : InvertibleAlgebra (twPrep σ)) (Y : InvertibleAlgebra (pow (twPrep σ) 2)) :
    ((InvertibleAlgebra.baseChange 2).obj X ⟶ Y) ≃ (X ⟶ twRestrPrep.obj Y) where
  toFun := twToFunPrep
  invFun := twInvFunPrep
  left_inv _ := rfl
  right_inv g := by
    refine InducedCategory.hom_ext (Endofunctor.Algebra.Hom.ext
      (ModuleCat.hom_ext (LinearMap.ext fun x => ?_)))
    exact twPrep_right_inv_aux g x

/-- A Weil restriction for `s = 2` on `L`-modules twisted by `σ`: Kottwitz's product model
`(B, w) ↦ (B × σB, (b₀, b₁) ↦ (w b₁, b₀))`, right adjoint to base change `(A, u) ↦ (A, u²)`. -/
def twWeilRestrictionTwoPrep (σ : L →+* L) : InvertibleAlgebra.WeilRestriction (twPrep σ) 2 where
  functor := twRestrPrep
  adj := Adjunction.mkOfHomEquiv
    { homEquiv := twHomEquivPrep
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

end

end CategoryTheory.Endofunctor.Sanity.WeilRestrictionPrep

namespace CategoryTheory.Endofunctor.Sanity

/-- Kottwitz's Weil restriction from `k_2` to `k_1` in its linear shadow over `𝔽̄₂`: on
`𝔽̄₂`-modules twisted by the Frobenius `σ : x ↦ x²` (`T = σ^r`, `r = 1`, a genuine twist since
`σ` moves the roots of `X² + X + 1`), the product model `(B, w) ↦ (B × σB, (b₀, b₁) ↦ (w b₁, b₀))`
with `s = 2`, right adjoint to base change `(A, u) ↦ (A, u ∘ σu)`.
Catalogue: nt-con-weil-restriction-of-scalars-4. -/
noncomputable def weilFrob2_prepWitness :
    InvertibleAlgebra.WeilRestriction
      (ModuleCat.restrictScalars.{0} (frobenius (AlgebraicClosure (ZMod 2)) 2)) 2 :=
  WeilRestrictionPrep.twWeilRestrictionTwoPrep _

end CategoryTheory.Endofunctor.Sanity

namespace AlgebraicGeometry.Sanity

open MonoidalCategory CartesianMonoidalCategory MonObj

/-- Characterisation: `Hom(A, A) → Hom(T_ℓ A, T_ℓ A)` sends the identity of `A` to the identity
of `T_ℓ A`. Catches the opposite sign convention `g ↦ -T_ℓ g`, which fails it on every `A` with
`T_ℓ A ≠ 0`. Catalogue: nt-con-tate-module-4. -/
theorem tateModuleHom_mk_id (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k]
    (A : Over (Spec (.of k))) [GrpObj A] [IsCommMonObj A] :
    tateModuleHom ℓ A A (HomGroup.mk (𝟙 A)) = LinearMap.id := by
  change tateModuleMap ℓ (𝟙 A) = LinearMap.id
  exact LinearMap.ext fun _ => Subtype.ext (funext fun _ => Category.comp_id _)

end AlgebraicGeometry.Sanity
