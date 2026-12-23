/-
The complexes underlying induced modules.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.GradedComplex

/-!
# The complexes of induced modules

For a monoidal dg functor `f : A ⟶ B`, a set `J` of morphisms of `A` and a left `A`-module `M`,
the complex at `b` is the sum over `a` of `B(f a, b) ⊗ M a` modulo `f φ ≫ g ⊗ x = g ⊗ φ x` for
`φ` in `J`.  With all morphisms in `J` this is the push-forward; with the symmetries of `A` in
`J` and `f` the identity it is the comonad of Costello's bar resolution.

* `RelMorphisms`: the sets `J` allowed.
* `inducedComplex`, `inducedClass`, `inducedDesc`: the complex, the classes of pairs and the maps
  out of it.
-/

universe w v u₁ u₂ v'

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory GComplex
open scoped TensorProduct DirectSum

variable {R : Type w} [CommRing R]

/-- The complex of morphisms between two objects. -/
@[reducible]
def GComplex.hom {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear R C] [ChainDGCategory R C]
    (X Y : C) : GComplex.{w, v} R where
  carrier := ModuleCat.of R (X ⟶ Y)
  deg := homDeg X Y
  decomposition := ChainDGCategory.decomposition X Y
  d := ChainDGCategory.d X Y
  d_mem h := ChainDGCategory.d_mem h
  d_d := ChainDGCategory.d_d

variable {A : Type v} [Category.{v} A] [Preadditive A] [Linear R A] [ChainDGCategory R A]
  [DGSymmetricMonoidalCategory R A] {B : Type u₂} [Category.{v} B] [Preadditive B] [Linear R B]
  [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]

variable (R A) in
/-- Homogeneous morphisms, stable under boundaries and whiskering, among them the associators and
braidings. -/
structure RelMorphisms where
  /-- The morphisms. -/
  gen : ∀ a a' : A, Set (a ⟶ a')
  homogeneous : ∀ {a a' : A}, ∀ φ ∈ gen a a', ∃ r, φ ∈ homDeg a a' r
  d_mem : ∀ {a a' : A}, ∀ φ ∈ gen a a',
    ChainDGCategory.d a a' φ ∈ Submodule.span R (gen a a')
  whisker_right : ∀ {a a' : A} (c : A), ∀ φ ∈ gen a a',
    tensorHom φ (𝟙 c) ∈ gen (tensorObj a c) (tensorObj a' c)
  whisker_left : ∀ {a a' : A} (c : A), ∀ φ ∈ gen a a',
    tensorHom (𝟙 c) φ ∈ gen (tensorObj c a) (tensorObj c a')
  associator_mem : ∀ a a' a'' : A, (associator a a' a'').hom ∈ gen _ _
  braiding_mem : ∀ a a' : A, (braiding a a').hom ∈ gen _ _

variable (R A) in
/-- All homogeneous morphisms. -/
def RelMorphisms.top : RelMorphisms R A where
  gen a a' := {φ | ∃ r, φ ∈ homDeg a a' r}
  homogeneous _ h := h
  d_mem _ := fun ⟨r, h⟩ => Submodule.subset_span ⟨r - 1, ChainDGCategory.d_mem h⟩
  whisker_right c _ := fun ⟨r, h⟩ => ⟨r + 0, tensorHom_mem h (id_mem c)⟩
  whisker_left c _ := fun ⟨r, h⟩ => ⟨0 + r, tensorHom_mem (id_mem c) h⟩
  associator_mem a a' a'' := ⟨0, (DGSymmetricMonoidalCategory.associator_mem a a' a'').1⟩
  braiding_mem a a' := ⟨0, (DGSymmetricMonoidalCategory.braiding_mem a a').1⟩

/-- All morphisms are combinations of homogeneous ones. -/
theorem RelMorphisms.span_top (a a' : A) :
    Submodule.span R ((RelMorphisms.top R A).gen a a') = ⊤ :=
  eq_top_iff.2 fun φ _ => DirectSum.Decomposition.inductionOn (homDeg a a') (zero_mem _)
    (fun m => Submodule.subset_span ⟨_, m.2⟩) (fun _ _ => add_mem) φ

/-- A monoidal functor is additive, as a linear map on morphisms. -/
abbrev mapLinear (f : DGSymmetricMonoidalFunctor R A B) (a a' : A) :
    (a ⟶ a') →ₗ[R] (f.obj a ⟶ f.obj a') :=
  LeftModule.restrictScalarsMonoidalMap f a a'

variable (f : DGSymmetricMonoidalFunctor R A B) (J : RelMorphisms R A)
  (M : LeftModule.{w, v, v, v} R A) (b : B)

/-- The summand at `a`. -/
@[reducible]
def inducedSummand (a : A) : GComplex.{w, v} R :=
  tensor (GComplex.hom (f.obj a) b) (ofFamily M.toComplexFamily a)

open scoped Classical in
/-- The sum of all summands. -/
@[reducible]
def inducedSum : GComplex.{w, v} R := GComplex.sum fun a => inducedSummand f M b a

open scoped Classical in
/-- A pair, in its summand. -/
def inducedPair (a : A) : (f.obj a ⟶ b) →ₗ[R] M.obj a →ₗ[R] (inducedSum f M b).carrier :=
  (TensorProduct.mk R (f.obj a ⟶ b) (M.obj a)).compr₂
    (DirectSum.lof R A (fun c => (inducedSummand f M b c).carrier) a)

/-- The relations. -/
def inducedRelators : Set (inducedSum f M b).carrier :=
  {t | ∃ (a a' : A) (φ : a ⟶ a') (r p q : ℤ) (g : f.obj a' ⟶ b) (x : M.obj a),
    φ ∈ J.gen a a' ∧ φ ∈ homDeg a a' r ∧ g ∈ homDeg _ _ p ∧ x ∈ M.deg a q ∧
      t = inducedPair f M b a (f.map φ ≫ g) x - inducedPair f M b a' g (M.act φ x)}

/-- The span of the relations. -/
def inducedRelations : Submodule R (inducedSum f M b).carrier :=
  Submodule.span R (inducedRelators f J M b)

variable {f M b}

theorem inducedPair_mem {a : A} {p q n : ℤ} {g : f.obj a ⟶ b} {x : M.obj a}
    (hg : g ∈ homDeg _ _ p) (hx : x ∈ M.deg a q) (h : p + q = n) :
    inducedPair f M b a g x ∈ (inducedSum f M b).deg n := by
  classical
  exact lof_mem (fun c => inducedSummand f M b c)
    (tmul_mem (GComplex.hom (f.obj a) b) (ofFamily M.toComplexFamily a) hg hx h)

theorem d_inducedPair {a : A} {p : ℤ} {g : f.obj a ⟶ b} (hg : g ∈ homDeg _ _ p) (x : M.obj a) :
    (inducedSum f M b).d (inducedPair f M b a g x) =
      inducedPair f M b a (ChainDGCategory.d _ _ g) x +
        koszul R p • inducedPair f M b a g (M.d a x) := by
  classical
  simp only [inducedPair, LinearMap.compr₂_apply, TensorProduct.mk_apply, DirectSum.lmap_lof,
    tensorDiff_tmul (GComplex.hom (f.obj a) b) (ofFamily M.toComplexFamily a) hg, map_add, map_smul]

variable {J} in
/-- The relations hold for all `g` and `x`, and linear combinations of morphisms in `J`. -/
theorem inducedPair_sub_mem {a a' : A} {φ : a ⟶ a'} (hφ : φ ∈ Submodule.span R (J.gen a a'))
    (g : f.obj a' ⟶ b) (x : M.obj a) :
    inducedPair f M b a (f.map φ ≫ g) x - inducedPair f M b a' g (M.act φ x) ∈
      inducedRelations f J M b := by
  induction hφ using Submodule.span_induction with
  | mem φ h =>
    obtain ⟨r, hr⟩ := J.homogeneous φ h
    refine (GComplex.hom (f.obj a') b).induction
      (P := fun g => inducedPair f M b a (f.map φ ≫ g) x -
        inducedPair f M b a' g (M.act φ x) ∈ inducedRelations f J M b) (by simp) (fun {p g} hg => ?_)
      (fun g g' hg hg' => ?_) g
    · refine (ofFamily M.toComplexFamily a).induction
        (P := fun x => inducedPair f M b a (f.map φ ≫ g) x -
          inducedPair f M b a' g (M.act φ x) ∈ inducedRelations f J M b) (by simp)
        (fun {q x} hx => Submodule.subset_span ⟨a, a', φ, r, p, q, g, x, h, hr, hg, hx, rfl⟩)
        (fun x x' hx hx' => ?_) x
      simp only [map_add, add_sub_add_comm]
      exact add_mem hx hx'
    · simp only [Preadditive.comp_add, map_add, LinearMap.add_apply, add_sub_add_comm]
      exact add_mem hg hg'
  | zero =>
    simp [show f.map (0 : a ⟶ a') = 0 from (mapLinear f a a').map_zero]
  | add φ φ' _ _ h h' =>
    simp only [f.map_add, Preadditive.add_comp, map_add, LinearMap.add_apply, add_sub_add_comm]
    exact add_mem h h'
  | smul c φ _ h =>
    simp only [f.map_smul, Linear.smul_comp, map_smul, LinearMap.smul_apply, ← smul_sub]
    exact Submodule.smul_mem _ c h

variable (f M b)

theorem inducedRelations_le_comap :
    inducedRelations f J M b ≤ (inducedRelations f J M b).comap (inducedSum f M b).d := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, a', φ, r, p, q, g, x, h, hr, hg, hx, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, map_sub,
    d_inducedPair (comp_mem (f.map_mem hr) hg), d_inducedPair hg, d_comp _ hg, ← f.map_d,
    M.d_act _ hr]
  have h₁ := inducedPair_sub_mem (f := f) (b := b) (J := J) (Submodule.subset_span h)
    (ChainDGCategory.d _ _ g) x
  have h₂ := inducedPair_sub_mem (f := f) (b := b) (J := J) (J.d_mem φ h) g x
  have h₃ := inducedPair_sub_mem (f := f) (b := b) (J := J) (Submodule.subset_span h) g (M.d a x)
  convert add_mem (add_mem h₁ (Submodule.smul_mem _ (koszul R p) h₂))
    (Submodule.smul_mem _ (koszul R p * koszul R r) h₃) using 1
  simp only [negOnePow_smul (R := R), map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    koszul_add, smul_add, smul_sub, smul_smul, mul_comm (koszul R r) (koszul R p)]
  abel

/-- The complex at `b` of the induced module. -/
def inducedComplex : GComplex.{w, v} R :=
  quot (inducedSum f M b) (inducedRelations f J M b) (inducedRelators f J M b) rfl
    (by
      rintro _ ⟨a, a', φ, r, p, q, g, x, h, hr, hg, hx, rfl⟩
      exact ⟨r + p + q, sub_mem (inducedPair_mem (comp_mem (f.map_mem hr) hg) hx rfl)
        (inducedPair_mem hg (M.act_mem hr hx) (by ring))⟩)
    (inducedRelations_le_comap f J M b)

/-- The class of a pair. -/
def inducedClass (a : A) : (f.obj a ⟶ b) →ₗ[R] M.obj a →ₗ[R] (inducedComplex f J M b).carrier :=
  (inducedPair f M b a).compr₂ (inducedRelations f J M b).mkQ

theorem inducedClass_mem {a : A} {p q n : ℤ} {g : f.obj a ⟶ b} {x : M.obj a}
    (hg : g ∈ homDeg _ _ p) (hx : x ∈ M.deg a q) (h : p + q = n) :
    inducedClass f J M b a g x ∈ (inducedComplex f J M b).deg n :=
  Submodule.mem_map_of_mem (f := (inducedRelations f J M b).mkQ) (inducedPair_mem hg hx h)

theorem d_inducedClass {a : A} {p : ℤ} {g : f.obj a ⟶ b} (hg : g ∈ homDeg _ _ p) (x : M.obj a) :
    (inducedComplex f J M b).d (inducedClass f J M b a g x) =
      inducedClass f J M b a (ChainDGCategory.d _ _ g) x +
        koszul R p • inducedClass f J M b a g (M.d a x) := by
  show (inducedRelations f J M b).mapQ _ _ (inducedRelations_le_comap f J M b)
    (Submodule.Quotient.mk (inducedPair f M b a g x)) = _
  rw [Submodule.mapQ_apply, d_inducedPair hg]
  rfl

variable {J} in
/-- The relation between classes. -/
theorem inducedClass_rel {a a' : A} {φ : a ⟶ a'} (hφ : φ ∈ Submodule.span R (J.gen a a'))
    (g : f.obj a' ⟶ b) (x : M.obj a) :
    inducedClass f J M b a (f.map φ ≫ g) x = inducedClass f J M b a' g (M.act φ x) :=
  (Submodule.Quotient.eq _).2 (inducedPair_sub_mem hφ g x)

/-- To prove a property of all elements, prove it for classes of homogeneous pairs. -/
theorem inducedClass_induction {P : (inducedComplex f J M b).carrier → Prop} (h₀ : P 0)
    (h : ∀ {a : A} {p q : ℤ} {g : f.obj a ⟶ b} {x : M.obj a},
      g ∈ homDeg _ _ p → x ∈ M.deg a q → P (inducedClass f J M b a g x))
    (hadd : ∀ z z', P z → P z' → P (z + z')) (z : (inducedComplex f J M b).carrier) : P z := by
  classical
  obtain ⟨t, rfl⟩ := (inducedRelations f J M b).mkQ_surjective z
  induction t using DirectSum.induction_on with
  | zero => rw [map_zero]; exact h₀
  | add s t hs ht => rw [map_add]; exact hadd _ _ hs ht
  | of a u =>
    refine GComplex.tensor_induction (GComplex.hom (f.obj a) b) (ofFamily M.toComplexFamily a)
      (P := fun u => P ((inducedRelations f J M b).mkQ (DirectSum.of _ a u)))
      (by rw [map_zero, map_zero]; exact h₀) (fun hg hx => h hg hx)
      (fun s t hs ht => by simp only [map_add]; exact hadd _ _ hs ht) u

/-- A submodule that contains the classes of pairs of total degree `n` contains all elements of
degree `n`. -/
theorem inducedComplex_deg_le {n : ℤ} {S : Submodule R (inducedComplex f J M b).carrier}
    (h : ∀ {a : A} {p q : ℤ} {g : f.obj a ⟶ b} {x : M.obj a},
      g ∈ homDeg _ _ p → x ∈ M.deg a q → p + q = n → inducedClass f J M b a g x ∈ S) :
    (inducedComplex f J M b).deg n ≤ S := by
  classical
  refine Submodule.map_le_iff_le_comap.2 (iSup_le fun a => Submodule.map_le_iff_le_comap.2
    (iSup_le fun p => Submodule.map₂_le.2 fun g hg x hx => ?_))
  exact h hg hx (by ring)

variable {f b}

/-- A family of bilinear maps that respects the relations gives a map out of the complex. -/
def inducedDesc {N : Type v'} [AddCommGroup N] [Module R N]
    (F : ∀ a, (f.obj a ⟶ b) →ₗ[R] M.obj a →ₗ[R] N)
    (hF : ∀ {a a' : A}, ∀ φ ∈ J.gen a a', ∀ g x, F a (f.map φ ≫ g) x = F a' g (M.act φ x)) :
    (inducedComplex f J M b).carrier →ₗ[R] N :=
  open scoped Classical in
  (inducedRelations f J M b).liftQ
    (DirectSum.toModule R A N fun a => TensorProduct.lift (F a))
    (Submodule.span_le.2 (by
      rintro _ ⟨a, a', φ, r, p, q, g, x, h, -, -, -, rfl⟩
      simp [inducedPair, hF φ h]))

theorem inducedDesc_class {N : Type v'} [AddCommGroup N] [Module R N]
    (F : ∀ a, (f.obj a ⟶ b) →ₗ[R] M.obj a →ₗ[R] N)
    (hF : ∀ {a a' : A}, ∀ φ ∈ J.gen a a', ∀ g x, F a (f.map φ ≫ g) x = F a' g (M.act φ x))
    (a : A) (g : f.obj a ⟶ b) (x : M.obj a) :
    inducedDesc J M F hF (inducedClass f J M b a g x) = F a g x := by
  classical
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  simp [inducedPair]

/-- Linear maps out of the complex that agree on classes agree. -/
theorem inducedClass_ext {N : Type v'} [AddCommMonoid N] [Module R N]
    {F G : (inducedComplex f J M b).carrier →ₗ[R] N}
    (h : ∀ a g x, F (inducedClass f J M b a g x) = G (inducedClass f J M b a g x)) : F = G :=
  LinearMap.ext fun z => inducedClass_induction f J M b (P := fun z => F z = G z) (by simp)
    (fun _ _ => h _ _ _) (fun z z' hz hz' => by simp [hz, hz']) z

end ChainFactorization.DerivedExtension
