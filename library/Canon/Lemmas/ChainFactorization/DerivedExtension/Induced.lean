/-
Induced modules and their universal property.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.InducedComplex

/-!
# Induced modules

The complexes `inducedComplex f J M b` form a left module over `B` when the comparison maps of
`f` are invertible; the pairing of `g ⊗ x` and `g' ⊗ y` is
`(-1) ^ (|x| |g'|) μ⁻¹ ≫ (g ⊗ g') ⊗ x y`.

* `inducedModule`: the module.
* `inducedUnit`, `InducedUnder`, `inducedLift`: its universal property.
* `isPushforward_inducedModule`: with all morphisms among the relations it is the push-forward.
-/

universe w v u₂

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory GComplex
open scoped TensorProduct DirectSum

variable {R : Type w} [CommRing R] {A : Type v} [Category.{v} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u₂} [Category.{v} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]

/-- Scalar signs with exponents of the same parity agree. -/
theorem koszul_congr {m n : ℤ} (h : Even (m - n)) : koszul R m = koszul R n := by
  rw [koszul, koszul, (Int.negOnePow_eq_iff m n).2 h]

/-- Inverse comparison maps of a monoidal functor. -/
structure Splitting (f : DGSymmetricMonoidalFunctor R A B) where
  /-- The inverse of the comparison map. -/
  ν : ∀ a a' : A, f.obj (tensorObj a a') ⟶ tensorObj (f.obj a) (f.obj a')
  ν_mem : ∀ a a', closedDegZero B (ν a a')
  μ_ν : ∀ a a', f.μ a a' ≫ ν a a' = 𝟙 _
  ν_μ : ∀ a a', ν a a' ≫ f.μ a a' = 𝟙 _

variable {f : DGSymmetricMonoidalFunctor R A B} (s : Splitting f)

namespace Splitting

theorem natural {a a' c c' : A} (φ : a ⟶ a') (ψ : c ⟶ c') :
    s.ν a c ≫ tensorHom (f.map φ) (f.map ψ) = f.map (tensorHom φ ψ) ≫ s.ν a' c' := by
  calc s.ν a c ≫ tensorHom (f.map φ) (f.map ψ)
      = s.ν a c ≫ (tensorHom (f.map φ) (f.map ψ) ≫ f.μ a' c') ≫ s.ν a' c' := by
        rw [Category.assoc, s.μ_ν, Category.comp_id]
    _ = f.map (tensorHom φ ψ) ≫ s.ν a' c' := by
        rw [f.μ_natural, Category.assoc, ← Category.assoc, s.ν_μ, Category.id_comp]

theorem braiding (a a' : A) :
    s.ν a a' ≫ (DGSymmetricMonoidalCategory.braiding (f.obj a) (f.obj a')).hom =
      f.map (DGSymmetricMonoidalCategory.braiding a a').hom ≫ s.ν a' a := by
  calc s.ν a a' ≫ (DGSymmetricMonoidalCategory.braiding (f.obj a) (f.obj a')).hom
      = s.ν a a' ≫ ((DGSymmetricMonoidalCategory.braiding (f.obj a) (f.obj a')).hom ≫ f.μ a' a) ≫
          s.ν a' a := by rw [Category.assoc, s.μ_ν, Category.comp_id]
    _ = _ := by rw [f.symmetry, Category.assoc, ← Category.assoc, s.ν_μ, Category.id_comp]

/-- Tensoring with identities composes. -/
theorem tensorHom_comp_zero {X X' X'' Y Y' Y'' : B} {g : X ⟶ X'} (g' : X' ⟶ X'') (h : Y ⟶ Y')
    {h' : Y' ⟶ Y''} (hg : g ∈ homDeg X X' 0) :
    tensorHom g h ≫ tensorHom g' h' = tensorHom (g ≫ g') (h ≫ h') := by
  induction h' using DirectSum.Decomposition.inductionOn (ℳ := homDeg Y' Y'') with
  | zero => simp
  | homogeneous m => rw [tensorHom_comp g' h hg m.2, zero_mul, Int.negOnePow_zero, one_smul]
  | add k k' hk hk' => simp only [map_add, Preadditive.comp_add, hk, hk']

theorem associator (a a' a'' : A) :
    s.ν (tensorObj a a') a'' ≫ tensorHom (s.ν a a') (𝟙 (f.obj a'')) ≫
        (DGSymmetricMonoidalCategory.associator (f.obj a) (f.obj a') (f.obj a'')).hom =
      f.map (DGSymmetricMonoidalCategory.associator a a' a'').hom ≫
        s.ν a (tensorObj a' a'') ≫ tensorHom (𝟙 (f.obj a)) (s.ν a' a'') := by
  have h1 : tensorHom (f.μ a a') (𝟙 (f.obj a'')) ≫ tensorHom (s.ν a a') (𝟙 (f.obj a'')) =
      𝟙 _ := by
    rw [tensorHom_comp_zero _ _ (f.μ_mem a a').1, s.μ_ν, Category.comp_id, tensorHom_id]
  have h2 : tensorHom (𝟙 (f.obj a)) (f.μ a' a'') ≫ tensorHom (𝟙 (f.obj a)) (s.ν a' a'') =
      𝟙 _ := by
    rw [tensorHom_comp_zero _ _ (id_mem _), s.μ_ν, Category.comp_id, tensorHom_id]
  have h3 : tensorHom (s.ν a a') (𝟙 (f.obj a'')) ≫ tensorHom (f.μ a a') (𝟙 (f.obj a'')) =
      𝟙 _ := by
    rw [tensorHom_comp_zero _ _ (s.ν_mem a a').1, s.ν_μ, Category.comp_id, tensorHom_id]
  let X := s.ν (tensorObj a a') a'' ≫ tensorHom (s.ν a a') (𝟙 (f.obj a''))
  let Y := s.ν a (tensorObj a' a'') ≫ tensorHom (𝟙 (f.obj a)) (s.ν a' a'')
  have hX : X ≫ (tensorHom (f.μ a a') (𝟙 (f.obj a'')) ≫ f.μ (tensorObj a a') a'') = 𝟙 _ := by
    simp only [X, Category.assoc]
    rw [reassoc_of% h3, s.ν_μ]
  have hY : (tensorHom (𝟙 (f.obj a)) (f.μ a' a'') ≫ f.μ a (tensorObj a' a'')) ≫ Y = 𝟙 _ := by
    simp only [Y, Category.assoc]
    rw [← Category.assoc (f.μ a _) (s.ν a _), s.μ_ν, Category.id_comp, h2]
  calc _ = X ≫ ((DGSymmetricMonoidalCategory.associator _ _ _).hom ≫
          tensorHom (𝟙 (f.obj a)) (f.μ a' a'') ≫ f.μ a (tensorObj a' a'')) ≫ Y := by
        simp only [Category.assoc] at hY ⊢
        rw [hY, Category.comp_id, Category.assoc]
    _ = X ≫ (tensorHom (f.μ a a') (𝟙 (f.obj a'')) ≫ f.μ (tensorObj a a') a'' ≫
          f.map (DGSymmetricMonoidalCategory.associator a a' a'').hom) ≫ Y := by
        rw [f.associativity]
    _ = (X ≫ (tensorHom (f.μ a a') (𝟙 (f.obj a'')) ≫ f.μ (tensorObj a a') a'')) ≫
          f.map (DGSymmetricMonoidalCategory.associator a a' a'').hom ≫ Y := by
        simp only [Category.assoc]
    _ = _ := by rw [hX, Category.id_comp]

end Splitting

variable (J : RelMorphisms R A) (M : LeftModule.{w, v, v, v} R A)

/-- Composition respects the relations. -/
theorem inducedAct_rel {b b' : B} (ψ : b ⟶ b') {a a' : A} (φ : a ⟶ a') (hφ : φ ∈ J.gen a a')
    (g : f.obj a' ⟶ b) (x : M.obj a) :
    (inducedClass f J M b' a ∘ₗ Linear.rightComp R (f.obj a) ψ) (f.map φ ≫ g) x =
      (inducedClass f J M b' a' ∘ₗ Linear.rightComp R (f.obj a') ψ) g (M.act φ x) := by
  simp [inducedClass_rel f M b' (Submodule.subset_span hφ)]

/-- The action of a morphism of `B`. -/
def inducedAct (b b' : B) :
    (b ⟶ b') →ₗ[R] (inducedComplex f J M b).carrier →ₗ[R] (inducedComplex f J M b').carrier where
  toFun ψ := inducedDesc J M
    (fun a => inducedClass f J M b' a ∘ₗ Linear.rightComp R (f.obj a) ψ)
    (fun φ hφ g x => inducedAct_rel J M ψ φ hφ g x)
  map_add' ψ ψ' := inducedClass_ext J M fun a g x => by
    simp only [LinearMap.add_apply]
    rw [inducedDesc_class, inducedDesc_class, inducedDesc_class]
    simp
  map_smul' c ψ := inducedClass_ext J M fun a g x => by
    simp only [LinearMap.smul_apply, RingHom.id_apply]
    rw [inducedDesc_class, inducedDesc_class]
    simp

@[simp]
theorem inducedAct_class {b b' : B} (ψ : b ⟶ b') (a : A) (g : f.obj a ⟶ b) (x : M.obj a) :
    inducedAct J M b b' ψ (inducedClass f J M b a g x) = inducedClass f J M b' a (g ≫ ψ) x := by
  simp only [inducedAct, LinearMap.coe_mk, AddHom.coe_mk]
  rw [inducedDesc_class J M _ (fun φ hφ g x => inducedAct_rel J M ψ φ hφ g x)]
  simp

/-- The scaling that keeps the parts of even degree. -/
def evenPart (C : GComplex.{w, v} R) : C.carrier →ₗ[R] C.carrier :=
  C.scale fun n => if Even n then 1 else 0

/-- The scaling that keeps the parts of odd degree. -/
def oddPart (C : GComplex.{w, v} R) : C.carrier →ₗ[R] C.carrier :=
  C.scale fun n => if Even n then 0 else 1

/-- Extends `(g, g') ↦ ν ≫ (g ⊗ g')` and the pairing of `M` to classes, without the sign. -/
def pairBase (b b' : B) (a a' : A) :
    (f.obj a ⟶ b) →ₗ[R] (f.obj a' ⟶ b') →ₗ[R]
      M.obj a ⊗[R] M.obj a' →ₗ[R] (inducedComplex f J M (tensorObj b b')).carrier :=
  LinearMap.mk₂ R
    (fun g g' => inducedClass f J M _ (tensorObj a a') (s.ν a a' ≫ tensorHom g g') ∘ₗ M.μ a a')
    (fun g g' h => by simp [LinearMap.add_comp])
    (fun c g h => by simp [LinearMap.smul_comp])
    (fun g h h' => by simp [LinearMap.add_comp])
    (fun c g h => by simp [LinearMap.smul_comp])

/-- The signed pairing of two summands. -/
def pairSummand (b b' : B) (a a' : A) (g : f.obj a ⟶ b) :
    M.obj a →ₗ[R] (f.obj a' ⟶ b') →ₗ[R] M.obj a' →ₗ[R]
      (inducedComplex f J M (tensorObj b b')).carrier :=
  LinearMap.mk₂ R
    (fun x g' => (pairBase s J M b b' a a' g g') ∘ₗ
        TensorProduct.mk R _ _ (evenPart (ofFamily M.toComplexFamily a) x) +
      (pairBase s J M b b' a a' g ((GComplex.hom (f.obj a') b').sign g')) ∘ₗ
        TensorProduct.mk R _ _ (oddPart (ofFamily M.toComplexFamily a) x))
    (fun x x' g' => LinearMap.ext fun y => by
      simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_add]
      abel)
    (fun c x g' => LinearMap.ext fun y => by
      simp only [map_smul, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.comp_smul, smul_add])
    (fun x g' h' => LinearMap.ext fun y => by
      simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply]
      abel)
    (fun c x g' => LinearMap.ext fun y => by
      simp only [map_smul, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
        smul_add])

theorem pairSummand_apply {b b' : B} {a a' : A} (g : f.obj a ⟶ b) {g' : f.obj a' ⟶ b'} {q p' : ℤ}
    {x : M.obj a} (hx : x ∈ M.deg a q) (hg' : g' ∈ homDeg _ _ p') (y : M.obj a') :
    pairSummand s J M b b' a a' g x g' y = koszul R (q * p') •
      inducedClass f J M _ (tensorObj a a') (s.ν a a' ≫ tensorHom g g') (M.μ a a' (x ⊗ₜ y)) := by
  simp only [pairSummand, LinearMap.mk₂_apply, LinearMap.add_apply, LinearMap.comp_apply,
    evenPart, oddPart, scale_apply (ofFamily M.toComplexFamily a) _ hx,
    sign_apply (GComplex.hom (f.obj a') b') hg', pairBase, map_smul]
  by_cases h : Even q
  · rw [if_pos h, if_pos h, koszul_congr (m := q * p') (n := 0)
      (by simpa using h.mul_right p')]
    simp [koszul]
  · rw [if_neg h, if_neg h, koszul_congr (R := R) (m := q * p')
      (n := p') (by
        rw [Int.not_even_iff_odd] at h
        rw [show q * p' - p' = (q - 1) * p' by ring]
        exact (h.sub_odd odd_one).mul_right p')]
    simp

/-- The signed pairing respects the relations in the second factor. -/
theorem pairSummand_rel {b b' : B} {a a' c : A} (g : f.obj a ⟶ b) (x : M.obj a) (φ : a' ⟶ c)
    (hφ : φ ∈ J.gen a' c) (g' : f.obj c ⟶ b') (y : M.obj a') :
    pairSummand s J M b b' a a' g x (f.map φ ≫ g') y =
      pairSummand s J M b b' a c g x g' (M.act φ y) := by
  obtain ⟨r, hr⟩ := J.homogeneous φ hφ
  refine (ofFamily M.toComplexFamily a).induction (P := fun x =>
    pairSummand s J M b b' a a' g x (f.map φ ≫ g') y =
      pairSummand s J M b b' a c g x g' (M.act φ y)) (by simp) (fun {q x} hx => ?_)
    (fun x x' h h' => by simp only [map_add, LinearMap.add_apply, h, h']) x
  refine (GComplex.hom (f.obj c) b').induction (P := fun g' =>
    pairSummand s J M b b' a a' g x (f.map φ ≫ g') y =
      pairSummand s J M b b' a c g x g' (M.act φ y)) (by simp) (fun {p g'} hg' => ?_)
    (fun x x' h h' => by simp only [Preadditive.comp_add, map_add, LinearMap.add_apply, h, h']) g'
  rw [pairSummand_apply s J M g hx (comp_mem (f.map_mem hr) hg'),
    pairSummand_apply s J M g hx hg']
  have e : s.ν a a' ≫ tensorHom g (f.map φ ≫ g') =
      f.map (tensorHom (𝟙 a) φ) ≫ s.ν a c ≫ tensorHom g g' := by
    rw [← Category.assoc, ← s.natural, Category.assoc, f.map_id,
      Splitting.tensorHom_comp_zero _ _ (id_mem _), Category.id_comp]
  rw [e, inducedClass_rel f M _ (Submodule.subset_span (J.whisker_left a φ hφ))]
  have hμ := M.μ_act (φ := 𝟙 a) (ψ := φ) y hx hr
  rw [M.act_id] at hμ
  rw [hμ, negOnePow_smul (R := R), map_smul, smul_smul, ← koszul_add]
  congr 1
  exact koszul_congr ⟨0, by ring⟩

/-- The pairing with a fixed first factor. -/
def pairRightApply (b b' : B) (a : A) (g : f.obj a ⟶ b) (x : M.obj a) :
    (inducedComplex f J M b').carrier →ₗ[R] (inducedComplex f J M (tensorObj b b')).carrier :=
  inducedDesc J M (fun a' => pairSummand s J M b b' a a' g x)
    (fun φ hφ g' y => pairSummand_rel s J M g x φ hφ g' y)

@[simp]
theorem pairRightApply_class {b b' : B} (a : A) (g : f.obj a ⟶ b) (x : M.obj a) (a' : A)
    (g' : f.obj a' ⟶ b') (y : M.obj a') :
    pairRightApply s J M b b' a g x (inducedClass f J M b' a' g' y) =
      pairSummand s J M b b' a a' g x g' y :=
  inducedDesc_class J M _ (fun φ hφ g' y => pairSummand_rel s J M g x φ hφ g' y) a' g' y

/-- The pairing, linear in the second factor. -/
def pairRight (b b' : B) (a : A) :
    (f.obj a ⟶ b) →ₗ[R] M.obj a →ₗ[R] (inducedComplex f J M b').carrier →ₗ[R]
      (inducedComplex f J M (tensorObj b b')).carrier :=
  LinearMap.mk₂ R (pairRightApply s J M b b' a)
    (fun g g' x => inducedClass_ext J M fun a' g'' y => by
      simp only [LinearMap.add_apply, pairRightApply_class, pairSummand, LinearMap.mk₂_apply,
        map_add, LinearMap.comp_apply]
      abel)
    (fun c g x => inducedClass_ext J M fun a' g'' y => by
      simp only [LinearMap.smul_apply, pairRightApply_class, pairSummand, LinearMap.mk₂_apply,
        map_smul, LinearMap.add_apply, LinearMap.comp_apply, smul_add])
    (fun g x x' => inducedClass_ext J M fun a' g'' y => by
      simp only [LinearMap.add_apply, pairRightApply_class, map_add])
    (fun c g x => inducedClass_ext J M fun a' g'' y => by
      simp only [LinearMap.smul_apply, pairRightApply_class, map_smul])

theorem pairRight_class {b b' : B} {a a' : A} (g : f.obj a ⟶ b) {g' : f.obj a' ⟶ b'} {q p' : ℤ}
    {x : M.obj a} (hx : x ∈ M.deg a q) (hg' : g' ∈ homDeg _ _ p') (y : M.obj a') :
    pairRight s J M b b' a g x (inducedClass f J M b' a' g' y) = koszul R (q * p') •
      inducedClass f J M _ (tensorObj a a') (s.ν a a' ≫ tensorHom g g') (M.μ a a' (x ⊗ₜ y)) := by
  rw [pairRight, LinearMap.mk₂_apply, pairRightApply_class, pairSummand_apply s J M g hx hg']

/-- The pairing respects the relations in the first factor. -/
theorem pairRight_rel {b b' : B} {a c : A} (φ : a ⟶ c) (hφ : φ ∈ J.gen a c) (g : f.obj c ⟶ b)
    (x : M.obj a) :
    pairRight s J M b b' a (f.map φ ≫ g) x = pairRight s J M b b' c g (M.act φ x) := by
  obtain ⟨r, hr⟩ := J.homogeneous φ hφ
  refine inducedClass_ext J M fun a' g' y => ?_
  refine (ofFamily M.toComplexFamily a).induction (P := fun x =>
    pairRight s J M b b' a (f.map φ ≫ g) x (inducedClass f J M b' a' g' y) =
      pairRight s J M b b' c g (M.act φ x) (inducedClass f J M b' a' g' y)) (by simp)
    (fun {q x} hx => ?_) (fun x x' h h' => by simp only [map_add, LinearMap.add_apply, h, h']) x
  refine (GComplex.hom (f.obj a') b').induction (P := fun g' =>
    pairRight s J M b b' a (f.map φ ≫ g) x (inducedClass f J M b' a' g' y) =
      pairRight s J M b b' c g (M.act φ x) (inducedClass f J M b' a' g' y)) (by simp)
    (fun {p' g'} hg' => ?_)
    (fun x x' h h' => by simp only [map_add, LinearMap.add_apply, h, h']) g'
  rw [pairRight_class s J M _ hx hg', pairRight_class s J M _ (M.act_mem hr hx) hg']
  have hμ := M.μ_act (φ := φ) (ψ := 𝟙 a') y hx (id_mem a')
  rw [M.act_id, mul_zero, Int.negOnePow_zero, one_smul] at hμ
  have hcomp := tensorHom_comp g (𝟙 (f.obj a')) (f.map_mem hr) hg'
  rw [Category.id_comp] at hcomp
  have e : s.ν a a' ≫ tensorHom (f.map φ ≫ g) g' = koszul R (r * p') •
      (f.map (tensorHom φ (𝟙 a')) ≫ s.ν c a' ≫ tensorHom g g') := by
    rw [← Category.assoc, ← s.natural, Category.assoc, f.map_id, hcomp,
      negOnePow_smul (R := R), Linear.comp_smul, smul_smul, koszul_self, one_smul]
  rw [e, map_smul, LinearMap.smul_apply,
    inducedClass_rel f M _ (Submodule.subset_span (J.whisker_right a' φ hφ)), hμ, smul_smul,
    ← koszul_add]
  congr 1
  exact koszul_congr ⟨0, by ring⟩

/-- The pairing. -/
def inducedMul (b b' : B) :
    (inducedComplex f J M b).carrier →ₗ[R] (inducedComplex f J M b').carrier →ₗ[R]
      (inducedComplex f J M (tensorObj b b')).carrier :=
  inducedDesc J M (fun a => pairRight s J M b b' a)
    (fun φ hφ g x => pairRight_rel s J M φ hφ g x)

theorem inducedMul_class {b b' : B} {a a' : A} (g : f.obj a ⟶ b) {g' : f.obj a' ⟶ b'} {q p' : ℤ}
    {x : M.obj a} (hx : x ∈ M.deg a q) (hg' : g' ∈ homDeg _ _ p') (y : M.obj a') :
    inducedMul s J M b b' (inducedClass f J M b a g x) (inducedClass f J M b' a' g' y) =
      koszul R (q * p') • inducedClass f J M _ (tensorObj a a') (s.ν a a' ≫ tensorHom g g')
        (M.μ a a' (x ⊗ₜ y)) := by
  rw [inducedMul, inducedDesc_class J M _ (fun φ hφ g x => pairRight_rel s J M φ hφ g x),
    pairRight_class s J M g hx hg']

/-- The pairing is a chain map. -/
theorem d_inducedMul {b b' : B} {m : ℤ} {z : (inducedComplex f J M b).carrier}
    (hz : z ∈ (inducedComplex f J M b).deg m) (z' : (inducedComplex f J M b').carrier) :
    (inducedComplex f J M _).d (inducedMul s J M b b' z z') =
      inducedMul s J M b b' ((inducedComplex f J M b).d z) z' +
        koszul R m • inducedMul s J M b b' z ((inducedComplex f J M b').d z') := by
  refine inducedComplex_deg_le f J M b (S := LinearMap.eqLocus
    ((inducedComplex f J M _).d ∘ₗ (inducedMul s J M b b').flip z')
    ((inducedMul s J M b b').flip z' ∘ₗ (inducedComplex f J M b).d +
      koszul R m • (inducedMul s J M b b').flip ((inducedComplex f J M b').d z')))
    (fun {a p q g x} hg hx hpq => ?_) hz
  refine inducedClass_induction f J M b' (P := fun z' => (inducedComplex f J M _).d
      (inducedMul s J M b b' (inducedClass f J M b a g x) z') =
    inducedMul s J M b b' ((inducedComplex f J M b).d (inducedClass f J M b a g x)) z' +
      koszul R m • inducedMul s J M b b' (inducedClass f J M b a g x)
        ((inducedComplex f J M b').d z')) (by simp) (fun {a' p' q' g' y} hg' hy => ?_)
    (fun z z' h h' => by simp only [map_add, h, h', smul_add]; abel) z'
  have hν : ChainDGCategory.d _ _ (s.ν a a' ≫ tensorHom g g') =
      s.ν a a' ≫ ChainDGCategory.d _ _ (tensorHom g g') := by
    rw [d_comp _ (tensorHom_mem hg hg'), (s.ν_mem a a').2, Limits.zero_comp, smul_zero, add_zero]
  rw [inducedMul_class s J M g hx hg', map_smul,
    d_inducedClass f J M _ (comp_mem (s.ν_mem a a').1 (tensorHom_mem hg hg')), hν,
    d_tensorHom _ hg, M.d_μ _ hx, d_inducedClass f J M b hg, d_inducedClass f J M b' hg']
  simp only [negOnePow_smul (R := R), map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, Preadditive.comp_add, Linear.comp_smul,
    inducedMul_class s J M (ChainDGCategory.d _ _ g) hx hg',
    inducedMul_class s J M g (M.d_mem hx) hg',
    inducedMul_class s J M g hx (ChainDGCategory.d_mem hg'),
    inducedMul_class s J M g hx hg', smul_add, smul_smul]
  subst hpq
  simp only [zero_add, ← koszul_add]
  rw [koszul_congr (R := R) (m := q * p' + p) (n := p + q + (q * (p' - 1)))
      ⟨0, by ring⟩,
    koszul_congr (R := R) (m := q * p' + (p + p')) (n := p + (q - 1) * p')
      ⟨p', by ring⟩,
    koszul_congr (R := R) (m := q * p' + (p + p' + q)) (n := p + q + (p' + q * p'))
      ⟨0, by ring⟩]
  abel

/-- The pairing commutes with the actions. -/
theorem inducedMul_act {b b' c c' : B} {m r : ℤ} (φ : b ⟶ c) {ψ : b' ⟶ c'}
    {z : (inducedComplex f J M b).carrier} (z' : (inducedComplex f J M b').carrier)
    (hz : z ∈ (inducedComplex f J M b).deg m) (hψ : ψ ∈ homDeg b' c' r) :
    inducedMul s J M c c' (inducedAct J M b c φ z) (inducedAct J M b' c' ψ z') =
      koszul R (m * r) • inducedAct J M _ _ (tensorHom φ ψ) (inducedMul s J M b b' z z') := by
  refine inducedComplex_deg_le f J M b (S := LinearMap.eqLocus
    ((inducedMul s J M c c').flip (inducedAct J M b' c' ψ z') ∘ₗ inducedAct J M b c φ)
    (koszul R (m * r) • (inducedAct J M _ _ (tensorHom φ ψ) ∘ₗ (inducedMul s J M b b').flip z')))
    (fun {a p q g x} hg hx hpq => ?_) hz
  refine inducedClass_induction f J M b' (P := fun z' =>
      inducedMul s J M c c' (inducedAct J M b c φ (inducedClass f J M b a g x))
        (inducedAct J M b' c' ψ z') =
    koszul R (m * r) • inducedAct J M _ _ (tensorHom φ ψ)
      (inducedMul s J M b b' (inducedClass f J M b a g x) z')) (by simp)
    (fun {a' p' q' g' y} hg' hy => ?_) (fun z z' h h' => by simp only [map_add, h, h', smul_add]) z'
  rw [inducedAct_class, inducedAct_class, inducedMul_class s J M _ hx (comp_mem hg' hψ),
    inducedMul_class s J M g hx hg', map_smul, inducedAct_class, Category.assoc,
    tensorHom_comp φ g' hg hψ, negOnePow_smul (R := R), Linear.comp_smul, map_smul,
    LinearMap.smul_apply, smul_smul, smul_smul, ← koszul_add, ← koszul_add]
  subst hpq
  congr 1
  exact koszul_congr ⟨-(p * r), by ring⟩

/-- The pairing is associative. -/
theorem inducedMul_assoc {b b' b'' : B} (z : (inducedComplex f J M b).carrier)
    (z' : (inducedComplex f J M b').carrier) (z'' : (inducedComplex f J M b'').carrier) :
    inducedAct J M _ _ (associator b b' b'').hom
        (inducedMul s J M _ b'' (inducedMul s J M b b' z z') z'') =
      inducedMul s J M b _ z (inducedMul s J M b' b'' z' z'') := by
  refine inducedClass_induction f J M b (P := fun z =>
      inducedAct J M _ _ (associator b b' b'').hom
        (inducedMul s J M _ b'' (inducedMul s J M b b' z z') z'') =
      inducedMul s J M b _ z (inducedMul s J M b' b'' z' z''))
    (by simp) (fun {a p q g x} hg hx => ?_) (fun _ _ h h' => by simp [h, h']) z
  refine inducedClass_induction f J M b' (P := fun z' =>
      inducedAct J M _ _ (associator b b' b'').hom
        (inducedMul s J M _ b'' (inducedMul s J M b b' (inducedClass f J M b a g x) z') z'') =
      inducedMul s J M b _ (inducedClass f J M b a g x) (inducedMul s J M b' b'' z' z''))
    (by simp) (fun {a' p' q' g' y} hg' hy => ?_) (fun _ _ h h' => by simp [h, h']) z'
  refine inducedClass_induction f J M b'' (P := fun z'' =>
      inducedAct J M _ _ (associator b b' b'').hom (inducedMul s J M _ b''
        (inducedMul s J M b b' (inducedClass f J M b a g x) (inducedClass f J M b' a' g' y)) z'') =
      inducedMul s J M b _ (inducedClass f J M b a g x)
        (inducedMul s J M b' b'' (inducedClass f J M b' a' g' y) z''))
    (by simp) (fun {a'' p'' q'' g'' w} hg'' hw => ?_) (fun _ _ h h' => by simp [h, h']) z''
  rw [inducedMul_class s J M g hx hg', map_smul, LinearMap.smul_apply,
    inducedMul_class s J M _ (M.μ_mem hx hy) hg'', inducedMul_class s J M g' hy hg'']
  simp only [map_smul, inducedAct_class]
  rw [inducedMul_class s J M g hx (comp_mem (s.ν_mem a' a'').1 (tensorHom_mem hg' hg'')),
    smul_smul, smul_smul, ← koszul_add, ← koszul_add, zero_add]
  have e : (s.ν (tensorObj a a') a'' ≫ tensorHom (s.ν a a' ≫ tensorHom g g') g'') ≫
        (associator b b' b'').hom =
      f.map (associator a a' a'').hom ≫ s.ν a (tensorObj a' a'') ≫
        tensorHom g (s.ν a' a'' ≫ tensorHom g' g'') := by
    rw [show tensorHom (s.ν a a' ≫ tensorHom g g') g'' =
        tensorHom (s.ν a a') (𝟙 _) ≫ tensorHom (tensorHom g g') g'' by
      rw [Splitting.tensorHom_comp_zero _ _ (s.ν_mem a a').1, Category.id_comp],
      Category.assoc, Category.assoc, associator_naturality,
      ← Category.assoc (tensorHom _ _) (associator _ _ _).hom,
      ← Category.assoc (s.ν _ a''), s.associator]
    simp only [Category.assoc]
    rw [Splitting.tensorHom_comp_zero _ _ (id_mem _), Category.id_comp]
  rw [e, inducedClass_rel f M _ (Submodule.subset_span (J.associator_mem a a' a'')), M.μ_assoc]
  congr 1
  exact koszul_congr ⟨0, by ring⟩

/-- The pairing is commutative. -/
theorem inducedMul_braiding {b b' : B} {m n : ℤ} {z : (inducedComplex f J M b).carrier}
    {z' : (inducedComplex f J M b').carrier} (hz : z ∈ (inducedComplex f J M b).deg m)
    (hz' : z' ∈ (inducedComplex f J M b').deg n) :
    inducedAct J M _ _ (braiding b b').hom (inducedMul s J M b b' z z') =
      koszul R (m * n) • inducedMul s J M b' b z' z := by
  refine inducedComplex_deg_le f J M b (S := LinearMap.eqLocus
    (inducedAct J M _ _ (braiding b b').hom ∘ₗ (inducedMul s J M b b').flip z')
    (koszul R (m * n) • inducedMul s J M b' b z'))
    (fun {a p q g x} hg hx hpq => ?_) hz
  show inducedAct J M _ _ (braiding b b').hom (inducedMul s J M b b' (inducedClass f J M b a g x)
    z') = koszul R (m * n) • inducedMul s J M b' b z' (inducedClass f J M b a g x)
  refine inducedComplex_deg_le f J M b' (S := LinearMap.eqLocus
    (inducedAct J M _ _ (braiding b b').hom ∘ₗ inducedMul s J M b b' (inducedClass f J M b a g x))
    (koszul R (m * n) • (inducedMul s J M b' b).flip (inducedClass f J M b a g x)))
    (fun {a' p' q' g' y} hg' hy hpq' => ?_) hz'
  show inducedAct J M _ _ (braiding b b').hom (inducedMul s J M b b' (inducedClass f J M b a g x)
    (inducedClass f J M b' a' g' y)) = koszul R (m * n) •
    inducedMul s J M b' b (inducedClass f J M b' a' g' y) (inducedClass f J M b a g x)
  rw [inducedMul_class s J M g hx hg', inducedMul_class s J M g' hy hg, map_smul,
    inducedAct_class, Category.assoc, braiding_naturality hg hg', negOnePow_smul (R := R),
    Linear.comp_smul, ← Category.assoc, s.braiding, Category.assoc, map_smul,
    LinearMap.smul_apply,
    inducedClass_rel f M _ (Submodule.subset_span (J.braiding_mem a a')),
    M.μ_braiding hx hy, negOnePow_smul (R := R), map_smul, smul_smul, smul_smul, smul_smul,
    ← koszul_add, ← koszul_add, ← koszul_add]
  subst hpq hpq'
  congr 1
  exact koszul_congr ⟨-(p * q' + p * q' * 0) + 0 * q, by ring⟩

/-- The induced module. -/
def inducedModule : LeftModule.{w, v, u₂, v} R B where
  obj b := (inducedComplex f J M b).carrier
  deg b := (inducedComplex f J M b).deg
  decomposition b := (inducedComplex f J M b).decomposition
  d b := (inducedComplex f J M b).d
  d_mem h := (inducedComplex f J M _).d_mem h
  d_d x := (inducedComplex f J M _).d_d x
  act {b b'} := inducedAct J M b b'
  act_mem {b b' p q ψ z} hψ hz := by
    refine inducedComplex_deg_le f J M b
      (S := ((inducedComplex f J M b').deg (q + p)).comap (inducedAct J M b b' ψ))
      (fun {a i j g x} hg hx hij => ?_) hz
    rw [Submodule.mem_comap, inducedAct_class]
    exact inducedClass_mem f J M b' (comp_mem hg hψ) hx (by rw [← hij]; ring)
  d_act {b b' r ψ} z hψ := by
    refine inducedClass_induction f J M b (P := fun z => (inducedComplex f J M b').d
      (inducedAct J M b b' ψ z) = inducedAct J M b b' (ChainDGCategory.d b b' ψ) z +
        r.negOnePow • inducedAct J M b b' ψ ((inducedComplex f J M b).d z)) (by simp)
      (fun {a p q g x} hg hx => ?_) (fun z z' h h' => ?_) z
    · rw [inducedAct_class, d_inducedClass f J M b' (comp_mem hg hψ), d_inducedClass f J M b hg,
        d_comp _ hψ]
      simp only [negOnePow_smul (R := R), map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, inducedAct_class, koszul_add]
      module
    · simp only [map_add, h, h', smul_add]
      abel
  act_id {b} z := by
    refine LinearMap.congr_fun (f := inducedAct J M b b (𝟙 b)) (g := LinearMap.id)
      (inducedClass_ext J M fun a g x => ?_) z
    simp
  act_comp {b b' b''} ψ ψ' z := by
    refine LinearMap.congr_fun (f := inducedAct J M b b'' (ψ ≫ ψ'))
      (g := inducedAct J M b' b'' ψ' ∘ₗ inducedAct J M b b' ψ)
      (inducedClass_ext J M fun a g x => ?_) z
    simp [Category.assoc]
  μ b b' := TensorProduct.lift (inducedMul s J M b b')
  μ_mem {b b' m n z z'} hz hz' := by
    rw [TensorProduct.lift.tmul]
    refine inducedComplex_deg_le f J M b (S := Submodule.comap
      ((inducedMul s J M b b').flip z') ((inducedComplex f J M _).deg (m + n)))
      (fun {a p q g x} hg hx hpq => ?_) hz
    refine inducedComplex_deg_le f J M b' (S := Submodule.comap
      (inducedMul s J M b b' (inducedClass f J M b a g x)) ((inducedComplex f J M _).deg (m + n)))
      (fun {a' p' q' g' y} hg' hy hpq' => ?_) hz'
    rw [Submodule.mem_comap, inducedMul_class s J M g hx hg']
    exact Submodule.smul_mem _ _ (inducedClass_mem f J M _
      (comp_mem (s.ν_mem a a').1 (tensorHom_mem hg hg')) (M.μ_mem hx hy)
      (by rw [← hpq, ← hpq']; ring))
  d_μ z' hz := by
    simp only [TensorProduct.lift.tmul, negOnePow_smul (R := R)]
    exact d_inducedMul s J M hz z'
  μ_act {_ _ _ _ _ _} φ {_ _} z' hz hψ := by
    simp only [TensorProduct.lift.tmul, negOnePow_smul (R := R)]
    exact inducedMul_act s J M φ z' hz hψ
  μ_assoc z z' z'' := by
    simp only [TensorProduct.lift.tmul]
    exact inducedMul_assoc s J M z z' z''
  μ_braiding hz hz' := by
    simp only [TensorProduct.lift.tmul, negOnePow_smul (R := R)]
    exact inducedMul_braiding s J M hz hz'

/-- The unit, a map of complexes at each object. -/
def inducedUnit (a : A) : M.obj a →ₗ[R] (inducedComplex f J M (f.obj a)).carrier :=
  inducedClass f J M (f.obj a) a (𝟙 _)

theorem inducedClass_eq_act_unit {b : B} {a : A} (g : f.obj a ⟶ b) (x : M.obj a) :
    inducedClass f J M b a g x = inducedAct J M _ _ g (inducedUnit J M a x) := by
  simp [inducedUnit]

theorem inducedUnit_mem {a : A} {p : ℤ} {x : M.obj a} (hx : x ∈ M.deg a p) :
    inducedUnit (f := f) J M a x ∈ (inducedComplex f J M (f.obj a)).deg p :=
  inducedClass_mem f J M _ (id_mem _) hx (zero_add p)

theorem d_inducedUnit {a : A} (x : M.obj a) :
    inducedUnit (f := f) J M a (M.d a x) =
      (inducedComplex f J M (f.obj a)).d (inducedUnit J M a x) := by
  rw [inducedUnit, d_inducedClass f J M _ (id_mem _),
    show ChainDGCategory.d _ _ (𝟙 (f.obj a)) = 0 from (closedDegZero B).id_mem _ |>.2]
  simp [koszul]

theorem inducedUnit_act {a a' : A} {φ : a ⟶ a'} (hφ : φ ∈ Submodule.span R (J.gen a a'))
    (x : M.obj a) :
    inducedUnit (f := f) J M a' (M.act φ x) =
      inducedAct J M _ _ (f.map φ) (inducedUnit J M a x) := by
  rw [inducedUnit, inducedUnit, inducedAct_class, ← inducedClass_rel f M _ hφ, Category.id_comp,
    Category.comp_id]

theorem inducedUnit_μ {a a' : A} (x : M.obj a) (y : M.obj a') :
    inducedUnit J M _ (M.μ a a' (x ⊗ₜ y)) = inducedAct J M _ _ (f.μ a a')
      (inducedMul s J M _ _ (inducedUnit J M a x) (inducedUnit J M a' y)) := by
  refine (ofFamily M.toComplexFamily a).induction (P := fun x =>
    inducedUnit J M _ (M.μ a a' (x ⊗ₜ y)) = inducedAct J M _ _ (f.μ a a')
      (inducedMul s J M _ _ (inducedUnit J M a x) (inducedUnit J M a' y))) (by simp)
    (fun {q x} hx => ?_) (fun x x' h h' => by
      simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, h, h']) x
  simp only [inducedUnit]
  rw [inducedMul_class s J M _ hx (id_mem _), mul_zero, tensorHom_id, Category.comp_id, map_smul,
    inducedAct_class, s.ν_μ]
  simp [koszul]

/-- Maps of a module into a restricted module that are natural for the morphisms in `J`. -/
@[ext]
structure InducedUnder (N : LeftModule.{w, v, u₂, v} R B) where
  /-- The components. -/
  app : ∀ a : A, M.obj a →ₗ[R] N.obj (f.obj a)
  app_mem : ∀ {a : A} {p : ℤ} {x : M.obj a}, x ∈ M.deg a p → app a x ∈ N.deg (f.obj a) p
  d_app : ∀ {a : A} (x : M.obj a), app a (M.d a x) = N.d (f.obj a) (app a x)
  app_act : ∀ {a a' : A}, ∀ φ ∈ J.gen a a', ∀ x : M.obj a,
    app a' (M.act φ x) = N.act (f.map φ) (app a x)
  app_μ : ∀ {a a' : A} (x : M.obj a) (y : M.obj a'),
    app _ (M.μ a a' (x ⊗ₜ y)) = N.act (f.μ a a') (N.μ _ _ (app a x ⊗ₜ app a' y))

variable {N : LeftModule.{w, v, u₂, v} R B}

theorem InducedUnder.rel (u : InducedUnder (f := f) J M N) {b : B} {a a' : A} (φ : a ⟶ a')
    (hφ : φ ∈ J.gen a a') (g : f.obj a' ⟶ b) (x : M.obj a) :
    N.act.compl₂ (u.app a) (f.map φ ≫ g) x = N.act.compl₂ (u.app a') g (M.act φ x) := by
  simp [N.act_comp, u.app_act φ hφ]

/-- The components of the map out of the induced module. -/
def inducedLiftApp (u : InducedUnder (f := f) J M N) (b : B) :
    (inducedComplex f J M b).carrier →ₗ[R] N.obj b :=
  inducedDesc J M (fun a => N.act.compl₂ (u.app a)) (fun φ hφ g x => u.rel J M φ hφ g x)

@[simp]
theorem inducedLiftApp_class (u : InducedUnder (f := f) J M N) (b : B) (a : A) (g : f.obj a ⟶ b)
    (x : M.obj a) : inducedLiftApp J M u b (inducedClass f J M b a g x) = N.act g (u.app a x) :=
  inducedDesc_class J M _ (fun φ hφ g x => u.rel J M φ hφ g x) a g x

/-- The map out of the induced module. -/
def inducedLift (u : InducedUnder (f := f) J M N) : inducedModule s J M ⟶ N where
  app := inducedLiftApp J M u
  app_mem {b n z} hz := by
    refine inducedComplex_deg_le f J M b (S := (N.deg b n).comap (inducedLiftApp J M u b))
      (fun {a p q g x} hg hx hpq => ?_) hz
    rw [Submodule.mem_comap, inducedLiftApp_class, ← hpq, add_comm]
    exact N.act_mem hg (u.app_mem hx)
  d_app {b} z := by
    refine inducedClass_induction f J M b (P := fun z => inducedLiftApp J M u b
      ((inducedComplex f J M b).d z) = N.d b (inducedLiftApp J M u b z)) (by simp)
      (fun {a p q g x} hg hx => ?_) (fun z z' h h' => by simp only [map_add, h, h']) z
    rw [d_inducedClass f J M b hg, inducedLiftApp_class, N.d_act _ hg, map_add, map_smul,
      inducedLiftApp_class, inducedLiftApp_class, u.d_app, negOnePow_smul (R := R)]
  app_act {b b'} ψ z := by
    refine LinearMap.congr_fun (f := inducedLiftApp J M u b' ∘ₗ inducedAct J M b b' ψ)
      (g := N.act ψ ∘ₗ inducedLiftApp J M u b) (inducedClass_ext J M fun a g x => ?_) z
    simp [N.act_comp]
  app_μ {b b'} z z' := by
    suffices ∀ (z : (inducedComplex f J M b).carrier) (z' : (inducedComplex f J M b').carrier),
        inducedLiftApp J M u _ (inducedMul s J M b b' z z') =
          N.μ b b' (inducedLiftApp J M u b z ⊗ₜ inducedLiftApp J M u b' z') from this z z'
    intro z z'
    refine inducedClass_induction f J M b (P := fun z => inducedLiftApp J M u _
        (inducedMul s J M b b' z z') =
      N.μ b b' (inducedLiftApp J M u b z ⊗ₜ inducedLiftApp J M u b' z')) (by simp)
      (fun {a p q g x} hg hx => ?_) (fun _ _ h h' => by
        simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, h, h']) z
    refine inducedClass_induction f J M b' (P := fun z' => inducedLiftApp J M u _
        (inducedMul s J M b b' (inducedClass f J M b a g x) z') =
      N.μ b b' (inducedLiftApp J M u b (inducedClass f J M b a g x) ⊗ₜ
        inducedLiftApp J M u b' z')) (by simp)
      (fun {a' p' q' g' y} hg' hy => ?_) (fun _ _ h h' => by
        simp only [map_add, TensorProduct.tmul_add, h, h']) z'
    rw [inducedMul_class s J M g hx hg', map_smul, inducedLiftApp_class, inducedLiftApp_class,
      inducedLiftApp_class, u.app_μ, ← N.act_comp, ← Category.assoc, s.μ_ν, Category.id_comp,
      N.μ_act g _ (u.app_mem hx) hg',
      negOnePow_smul (R := R)]

/-- Morphisms out of the induced module agree if they agree on units. -/
theorem inducedModule_hom_ext {N : LeftModule.{w, v, u₂, v} R B} {α β : inducedModule s J M ⟶ N}
    (h : ∀ a x, LeftModule.Hom.app α (f.obj a) (inducedUnit J M a x) =
      LeftModule.Hom.app β (f.obj a) (inducedUnit J M a x)) : α = β := by
  refine LeftModule.Hom.ext (funext fun b => inducedClass_ext J M fun a g x => ?_)
  rw [inducedClass_eq_act_unit]
  exact (α.app_act g _).trans (((congrArg _ (h a x))).trans (β.app_act g _).symm)

theorem inducedLift_unit (u : InducedUnder (f := f) J M N) (a : A) (x : M.obj a) :
    LeftModule.Hom.app (inducedLift s J M u) (f.obj a) (inducedUnit J M a x) = u.app a x := by
  exact (inducedLiftApp_class J M u _ a _ x).trans (N.act_id _)

/-- The unit into the module induced along all morphisms. -/
def inducedEta : M ⟶ (restrict f).obj (inducedModule s (RelMorphisms.top R A) M) where
  app := inducedUnit (RelMorphisms.top R A) M
  app_mem h := inducedUnit_mem _ M h
  d_app x := d_inducedUnit _ M x
  app_act {a a'} φ x := inducedUnit_act (f := f) _ M
    (by rw [RelMorphisms.span_top]; exact Submodule.mem_top) x
  app_μ {a a'} x y := inducedUnit_μ s (RelMorphisms.top R A) M x y

/-- The module induced along all morphisms is the push-forward. -/
theorem isPushforward_inducedModule :
    IsPushforward f (N := M) (inducedModule s (RelMorphisms.top R A) M) (inducedEta s M) := by
  intro E
  refine ⟨fun α β h => inducedModule_hom_ext s _ M fun a x => ?_, fun α => ?_⟩
  · exact LinearMap.congr_fun (congrFun (congrArg LeftModule.Hom.app h) a) x
  · let u : InducedUnder (f := f) (RelMorphisms.top R A) M E :=
      { app := fun a => LeftModule.Hom.app α a
        app_mem := α.app_mem
        d_app := α.d_app
        app_act := fun φ _ x => α.app_act φ x
        app_μ := α.app_μ }
    exact ⟨inducedLift s _ M u, LeftModule.Hom.ext (funext fun a => LinearMap.ext fun x =>
      inducedLift_unit s _ M u a x)⟩

end ChainFactorization.DerivedExtension
