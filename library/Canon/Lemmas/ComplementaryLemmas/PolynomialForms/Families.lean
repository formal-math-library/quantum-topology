import Canon.Lemmas.ComplementaryLemmas.PolynomialForms.Coefficients
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Polynomial forms with coefficients in a cosimplicial algebra

Let `B` be a cosimplicial commutative algebra over `K`. A compatible family gives, for every `a`, a
polynomial form on the `a`-simplex with coefficients in `Bᵃ`, such that for every map `θ : a ⟶ b`
the pullback of the form on the `b`-simplex is the form on the `a`-simplex with its coefficients
sent to `Bᵇ`. The families of bounded total degree form a commutative dg algebra over `K`. For the
algebra of functions on a simplicial set these are the forms of Sullivan on the simplicial set.
-/

universe u v

open CategoryTheory DerivedGeometry DerivedGeometry.PolynomialForm

noncomputable section

namespace ComplementaryLemmas.PolynomialForms

variable {K : Type v} [CommRing K] (B : SimplexCategory ⥤ CommAlgCat.{u} K)

/-- The families of forms, one on each simplex. -/
abbrev AllForms : Type u :=
  ∀ a : SimplexCategory, PolynomialForm (B.obj a) a.len

/-- The compatible families of forms of exterior degree `i` and total degree at most `p`. -/
def familyPiece (i p : ℕ) : Submodule K (AllForms B) where
  carrier := {ω | (∀ a, ω a ∈ form (B.obj a) a.len i ∧ ω a ∈ totalDegreeLE (B.obj a) a.len p) ∧
    ∀ ⦃a b : SimplexCategory⦄ (θ : a ⟶ b),
      pullback θ.toOrderHom (ω b) = mapCoeff (B.map θ).hom.toRingHom (ω a)}
  add_mem' {x y} hx hy := ⟨fun a => ⟨add_mem (hx.1 a).1 (hy.1 a).1, add_mem (hx.1 a).2 (hy.1 a).2⟩,
    fun a b θ => by simp only [Pi.add_apply, map_add, hx.2 θ, hy.2 θ]⟩
  zero_mem' := ⟨fun a => ⟨zero_mem _, zero_mem _⟩,
    fun a b θ => by simp only [Pi.zero_apply, map_zero]⟩
  smul_mem' c x hx := ⟨fun a => ⟨Submodule.smul_of_tower_mem _ c (hx.1 a).1,
      Submodule.smul_of_tower_mem _ c (hx.1 a).2⟩, fun a b θ => by
    rw [Pi.smul_apply, Pi.smul_apply, ← IsScalarTower.algebraMap_smul (B.obj b) c, map_smul,
      ← IsScalarTower.algebraMap_smul (B.obj a) c (x a), mapCoeff_smul, hx.2 θ]
    congr 1
    exact ((B.map θ).hom.commutes c).symm⟩

variable {B}

theorem familyPiece_mul {i j p q : ℕ} {x y : AllForms B} (hx : x ∈ familyPiece B i p)
    (hy : y ∈ familyPiece B j q) : x * y ∈ familyPiece B (i + j) (p + q) :=
  ⟨fun a => ⟨SetLike.GradedMul.mul_mem (A := fun i : ℕ =>
      ⋀[MvPolynomial (Fin a.len) (B.obj a)]^i (Fin a.len → MvPolynomial (Fin a.len) (B.obj a)))
      (hx.1 a).1 (hy.1 a).1, mul_mem_totalDegreeLE (hx.1 a).2 (hy.1 a).2⟩,
    fun a b θ => by simp only [Pi.mul_apply, map_mul, hx.2 θ, hy.2 θ]⟩

theorem familyPiece_one : 1 ∈ familyPiece B 0 0 :=
  ⟨fun a => ⟨SetLike.GradedOne.one_mem (A := fun i : ℕ =>
      ⋀[MvPolynomial (Fin a.len) (B.obj a)]^i (Fin a.len → MvPolynomial (Fin a.len) (B.obj a))),
      one_mem_totalDegreeLE⟩,
    fun a b θ => by simp only [Pi.one_apply, map_one]⟩

variable (B)

/-- The differential of a family of forms, taken on each simplex. -/
def allD : AllForms B →ₗ[K] AllForms B :=
  LinearMap.pi fun a => (d (k := B.obj a)).restrictScalars K ∘ₗ LinearMap.proj a

variable {B}

theorem familyPiece_d {i p : ℕ} {x : AllForms B} (hx : x ∈ familyPiece B i p) :
    allD B x ∈ familyPiece B (i + 1) p :=
  ⟨fun a => ⟨d_form (hx.1 a).1, d_mem_totalDegreeLE (hx.1 a).2⟩, fun a b θ => by
    change pullback θ.toOrderHom (d (x b)) = mapCoeff _ (d (x a))
    rw [pullback_d, hx.2 θ, mapCoeff_d]⟩

variable (B)

/-- The algebra of compatible families of forms: the sum of the pieces `familyPiece B i p`. -/
def families : Subalgebra K (AllForms B) :=
  (⨆ q : ℕ × ℕ, familyPiece B q.1 q.2).toSubalgebra
    (Submodule.mem_iSup_of_mem (0, 0) familyPiece_one) fun x y hx hy => by
      refine (show (⨆ q : ℕ × ℕ, familyPiece B q.1 q.2) * (⨆ q : ℕ × ℕ, familyPiece B q.1 q.2) ≤
          ⨆ q : ℕ × ℕ, familyPiece B q.1 q.2 from ?_) (Submodule.mul_mem_mul hx hy)
      rw [Submodule.iSup_mul]
      refine iSup_le fun q => ?_
      rw [Submodule.mul_iSup]
      exact iSup_le fun r => Submodule.mul_le.2 fun a ha b hb =>
        Submodule.mem_iSup_of_mem (q + r) (familyPiece_mul ha hb)

/-- A property of families of forms that holds for the pieces and is closed under sums holds for
all compatible families. -/
theorem families_induction {C : AllForms B → Prop} (h0 : C 0)
    (hpiece : ∀ i p x, x ∈ familyPiece B i p → C x)
    (hadd : ∀ x y, C x → C y → C (x + y)) {x : AllForms B} (hx : x ∈ families B) : C x :=
  Submodule.iSup_induction _ (motive := C) hx (fun q _ hx => hpiece q.1 q.2 _ hx) h0 hadd

/-- The families of forms of homological degree `n`, that is of exterior degree `-n`. -/
def familyDeg (n : ℤ) : Submodule K (families B) where
  carrier := {x | ∀ a, x.1 a ∈ deg (B.obj a) a.len n}
  add_mem' hx hy a := add_mem (hx a) (hy a)
  zero_mem' _ := zero_mem _
  smul_mem' c _ hx a := Submodule.smul_of_tower_mem _ c (hx a)

theorem mem_familyDeg_of_mem_familyPiece {i p : ℕ} {x : families B}
    (hx : x.1 ∈ familyPiece B i p) : x ∈ familyDeg B (-(i : ℤ)) := fun a => by
  rw [deg_neg]
  exact (hx.1 a).1

theorem isInternal_familyDeg : DirectSum.IsInternal (familyDeg B) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_) ?_
  · refine Submodule.disjoint_def.2 fun x hx hx' => Subtype.ext (funext fun a => ?_)
    have h : ∀ y : families B, y ∈ ⨆ (j) (_ : j ≠ n), familyDeg B j →
        y.1 a ∈ ⨆ (j) (_ : j ≠ n), deg (B.obj a) a.len j := fun y hy => by
      have hle : (⨆ (j) (_ : j ≠ n), familyDeg B j) ≤
          ((⨆ (j) (_ : j ≠ n), deg (B.obj a) a.len j).restrictScalars K).comap
            (LinearMap.proj a ∘ₗ (families B).val.toLinearMap) :=
        iSup₂_le fun j hj y hy => Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj (hy a))
      exact hle hy
    exact Submodule.disjoint_def.1 (isInternal_deg.submodule_iSupIndep n) _ (hx a) (h x hx')
  · refine Submodule.eq_top_iff'.2 fun ⟨x, hx⟩ => ?_
    have key : ∀ x, x ∈ families B → ∃ h : x ∈ families B, (⟨x, h⟩ : families B) ∈
        ⨆ n, familyDeg B n := fun x hx => by
      refine families_induction B (C := fun x => ∃ h : x ∈ families B, (⟨x, h⟩ : families B) ∈
        ⨆ n, familyDeg B n) ⟨zero_mem _, zero_mem _⟩ (fun i p x hx => ?_) (fun x y hx hy => ?_) hx
      · exact ⟨Submodule.mem_iSup_of_mem (i, p) hx, Submodule.mem_iSup_of_mem (-(i : ℤ))
          (mem_familyDeg_of_mem_familyPiece B hx)⟩
      · exact ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
    exact (key x hx).2

instance gradedAlgebraFamilyDeg : GradedAlgebra (familyDeg B) :=
  { toGradedMonoid :=
      { one_mem := fun _ => deg_one_mem
        mul_mem := fun _ _ _ _ hx hy a => deg_mul_mem (hx a) (hy a) }
    __ := (isInternal_familyDeg B).chooseDecomposition }

/-- The commutative dg algebra of compatible families of forms of bounded total degree, in
homological grading. -/
def formsAlgebra : CommDGAlgCat.{u} K where
  obj :=
    { carrier := families B
      deg := familyDeg B
      d := (allD B).restrict fun x hx => families_induction B (C := fun x => allD B x ∈ families B)
        (by rw [map_zero]; exact zero_mem _)
        (fun i p x hx => Submodule.mem_iSup_of_mem (i + 1, p) (familyPiece_d hx))
        (fun x y hx hy => by rw [map_add]; exact add_mem hx hy) hx
      d_mem := fun hx a => d_mem_deg (hx a)
      d_d := fun x => Subtype.ext (funext fun a => d_d (x.1 a))
      d_mul := fun y hx => Subtype.ext (funext fun a => d_mul_deg (y.1 a) (hx a)) }
  property := fun hx hy => Subtype.ext (funext fun a => deg_mul_comm (hx a) (hy a))

variable {B} {B' B'' : SimplexCategory ⥤ CommAlgCat.{u} K}

/-- The map on families of forms induced by a map of cosimplicial algebras, through the
coefficients. -/
def allMap (f : B ⟶ B') : AllForms B →ₐ[K] AllForms B' where
  toFun x a := mapCoeff (f.app a).hom.toRingHom (x a)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _
  commutes' c := funext fun a => by
    rw [Pi.algebraMap_apply, Pi.algebraMap_apply, IsScalarTower.algebraMap_apply K (B.obj a),
      mapCoeff_algebraMap',
      IsScalarTower.algebraMap_apply K (B'.obj a) (PolynomialForm (B'.obj a) a.len)]
    exact congrArg _ ((f.app a).hom.commutes c)

theorem comp_map (f : B ⟶ B') {a b : SimplexCategory} (θ : a ⟶ b) :
    (f.app b).hom.toRingHom.comp (B.map θ).hom.toRingHom =
      (B'.map θ).hom.toRingHom.comp (f.app a).hom.toRingHom :=
  RingHom.ext fun x => ConcreteCategory.congr_hom (f.naturality θ) x

theorem familyPiece_map (f : B ⟶ B') {i p : ℕ} {x : AllForms B} (hx : x ∈ familyPiece B i p) :
    allMap f x ∈ familyPiece B' i p :=
  ⟨fun a => ⟨mapCoeff_form _ (hx.1 a).1, mapCoeff_mem_totalDegreeLE _ (hx.1 a).2⟩, fun a b θ => by
    change pullback _ (mapCoeff _ (x b)) = mapCoeff _ (mapCoeff _ (x a))
    rw [← mapCoeff_pullback, hx.2 θ, ← mapCoeff_comp, ← mapCoeff_comp, comp_map]⟩

/-- The map of commutative dg algebras of forms induced by a map of cosimplicial algebras. -/
def formsMap (f : B ⟶ B') : formsAlgebra B ⟶ formsAlgebra B' :=
  ObjectProperty.homMk
    { toAlgHom := ((allMap f).comp (families B).val).codRestrict (families B') fun x =>
        families_induction B (C := fun x => allMap f x ∈ families B')
          (by rw [map_zero]; exact zero_mem _)
          (fun i p x hx => Submodule.mem_iSup_of_mem (i, p) (familyPiece_map f hx))
          (fun x y hx hy => by rw [map_add]; exact add_mem hx hy) x.2
      map_mem := fun hx a => mapCoeff_deg _ (hx a)
      map_d := fun x => Subtype.ext (funext fun a => mapCoeff_d _ (x.1 a)) }

/-- The forms with coefficients in a cosimplicial commutative algebra, as a functor to the
commutative dg algebras. -/
def cosimplicialForms : (SimplexCategory ⥤ CommAlgCat.{u} K) ⥤ CommDGAlgCat.{u} K where
  obj B := formsAlgebra B
  map f := formsMap f
  map_id _ := ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x =>
    Subtype.ext (funext fun a => congrArg (fun g : _ →+* _ => g (x.1 a)) mapCoeff_id)))
  map_comp f g := ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x =>
    Subtype.ext (funext fun a => mapCoeff_comp (g.app a).hom.toRingHom (f.app a).hom.toRingHom
      (x.1 a))))

end ComplementaryLemmas.PolynomialForms
