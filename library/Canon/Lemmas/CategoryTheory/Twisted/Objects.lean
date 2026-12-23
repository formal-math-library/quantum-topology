/-
Twisted complexes and the objects of which they consist.
-/
import Canon.Lemmas.CategoryTheory.Twisted.ComplexesInclusion
import Canon.Lemmas.CategoryTheory.Twisted.Pieces
import Canon.Lemmas.CategoryTheory.Twisted.Powers
import Canon.Lemmas.CategoryTheory.Twisted.QuasiFullyFaithful
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.Retract

/-!
# Twisted complexes and the objects of which they consist

The summands of a twisted complex are formal shifts of objects `T`.  What holds for morphisms from
the objects `T`, or to them, holds for their shifts.

## Main results

* `CategoryTheory.TwistedComplexes.isHomologyIso_leftComp_union`,
  `CategoryTheory.TwistedComplexes.isHomologyIso_rightComp_union`: unions of a closed morphism with
  a twisted complex, from those with the objects.
* `CategoryTheory.TwistedComplexes.isHomologyIso_map`: quasi-isomorphisms on morphisms extend to
  twisted complexes.
-/

universe t w v v' u u'

noncomputable section

namespace ChainFactorization

variable {R M N M' N' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N'] {dM : M →ₗ[R] M}
  {dN : N →ₗ[R] N} {dM' : M' →ₗ[R] M'} {dN' : N' →ₗ[R] N'} {f : M →ₗ[R] N} {f' : M' →ₗ[R] N'}

/-- Bijections that commute with the differentials up to a unit carry quasi-isomorphisms to
quasi-isomorphisms. -/
theorem IsHomologyIso.of_bijective_square (h : IsHomologyIso dM dN f) (c : Rˣ) {φ : M →ₗ[R] M'}
    {ψ : N →ₗ[R] N'} (hφ : Function.Bijective φ) (hψ : Function.Bijective ψ)
    (h₁ : φ ∘ₗ dM = ((c : R) • dM') ∘ₗ φ) (h₂ : ψ ∘ₗ dN = ((c : R) • dN') ∘ₗ ψ)
    (h₃ : f' ∘ₗ φ = ψ ∘ₗ f) : IsHomologyIso dM' dN' f' := by
  have comm : f' ∘ₗ ((c : R) • dM') = ((c : R) • dN') ∘ₗ f' := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := hφ.2 x
    rw [LinearMap.comp_apply, ← LinearMap.comp_apply _ φ, ← h₁, LinearMap.comp_apply,
      ← LinearMap.comp_apply f', h₃, LinearMap.comp_apply, ← LinearMap.comp_apply f, h.1,
      LinearMap.comp_apply, ← LinearMap.comp_apply ψ, h₂, LinearMap.comp_apply,
      ← LinearMap.comp_apply ψ, ← h₃]
    rfl
  have h' := AnnulusFreeness.isHomologyIso_smul c⁻¹ (IsHomologyIso.of_comp_right comm
    (.of_bijective h₁ hφ) (h₃ ▸ h.comp (.of_bijective h₂ hψ)))
  simpa [smul_smul] using h'

end ChainFactorization

namespace CategoryTheory

open ChainDGCategory ChainFactorization DGSymmetricMonoidalCategory

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C]

namespace ChainDGCategory

variable {S S' T T' : C} (σ : S ⟶ S') (τ : T ⟶ T')

omit [ChainDGCategory R C] in
/-- Composition on both sides. -/
def conj : (S' ⟶ T) →ₗ[R] (S ⟶ T') := Linear.leftComp R T' σ ∘ₗ Linear.rightComp R S' τ

omit [ChainDGCategory R C] in
theorem conj_apply (x : S' ⟶ T) : conj (R := R) σ τ x = σ ≫ x ≫ τ := rfl

omit [ChainDGCategory R C] in
theorem conj_bijective [IsIso σ] [IsIso τ] : Function.Bijective (conj (R := R) σ τ) :=
  ⟨fun _ _ h => (cancel_mono τ).1 ((cancel_epi σ).1 h),
    fun y => ⟨inv σ ≫ y ≫ inv τ, by simp [conj_apply]⟩⟩

variable (R) in
/-- The sign of a degree, as a unit. -/
def signUnit (q : ℤ) : Rˣ := Units.map (Int.castRingHom R).toMonoidHom q.negOnePow

variable {σ τ}

theorem conj_comp_d {q : ℤ} (hσ : d S S' σ = 0) (hτ : τ ∈ homDeg T T' q) (hτ' : d T T' τ = 0) :
    conj σ τ ∘ₗ d S' T = ((signUnit R q : R) • d S T') ∘ₗ conj σ τ := by
  refine LinearMap.ext fun x => ?_
  change σ ≫ d S' T x ≫ τ = ((q.negOnePow : ℤ) : R) • d S T' (σ ≫ x ≫ τ)
  induction x using hom_induction with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, Preadditive.add_comp, Preadditive.comp_add, hx, hy, smul_add]
  | homogeneous n x hx =>
    rw [d_comp σ (comp_mem hx hτ), d_comp x hτ, hσ, hτ', Limits.zero_comp, Limits.comp_zero,
      smul_zero, add_zero, zero_add, negOnePow_smul_cast, Linear.comp_units_smul, smul_smul,
      Int.units_mul_self, one_smul]

variable [DGSymmetricMonoidalCategory R C]

/-- The union with an isomorphism, which need not have degree `0`. -/
@[simps]
def whiskerIso (Y : C) (e : S ≅ T) : tensorObj Y S ≅ tensorObj Y T where
  hom := tensorHom (𝟙 Y) e.hom
  inv := tensorHom (𝟙 Y) e.inv
  hom_inv_id := by
    rw [tensorHom_comp_of_left _ _ _ (id_mem Y), e.hom_inv_id, Category.comp_id, tensorHom_id]
  inv_hom_id := by
    rw [tensorHom_comp_of_left _ _ _ (id_mem Y), e.inv_hom_id, Category.comp_id, tensorHom_id]

theorem d_whisker (Y : C) {g : S ⟶ T} (hg : d S T g = 0) : d _ _ (tensorHom (𝟙 Y) g) = 0 := by
  rw [d_tensorHom _ (id_mem Y), d_id, hg, map_zero, map_zero, LinearMap.zero_apply, smul_zero,
    add_zero]

theorem whisker_exchange {f : S ⟶ S'} (hf : f ∈ homDeg S S' 0) (g : T ⟶ T') :
    tensorHom f (𝟙 T) ≫ tensorHom (𝟙 S') g = tensorHom (𝟙 S) g ≫ tensorHom f (𝟙 T') := by
  rw [tensorHom_comp_of_left _ _ _ hf, tensorHom_comp_of_left _ _ _ (id_mem S)]
  simp only [Category.id_comp, Category.comp_id]

variable {U Y Z : C} {a : U ⟶ Y}

/-- The union of `a` with an object depends on the object up to closed isomorphisms of any degree
only. -/
theorem isHomologyIso_leftComp_of_iso (ha : a ∈ homDeg U Y 0) (e : S ≅ T) (he : d T S e.inv = 0)
    (h : IsHomologyIso (d (tensorObj Y S) Z) (d (tensorObj U S) Z)
      (Linear.leftComp R Z (tensorHom a (𝟙 S)))) :
    IsHomologyIso (d (tensorObj Y T) Z) (d (tensorObj U T) Z)
      (Linear.leftComp R Z (tensorHom a (𝟙 T))) := by
  refine h.of_bijective_square (signUnit R 0) (conj_bijective (whiskerIso Y e).inv (𝟙 Z))
    (conj_bijective (whiskerIso U e).inv (𝟙 Z)) (conj_comp_d (d_whisker Y he) (id_mem Z) (d_id Z))
    (conj_comp_d (d_whisker U he) (id_mem Z) (d_id Z)) (LinearMap.ext fun f => ?_)
  simp only [LinearMap.comp_apply, Linear.leftComp_apply, conj_apply, whiskerIso_inv,
    ← Category.assoc, whisker_exchange ha]

theorem isHomologyIso_rightComp_of_iso (ha : a ∈ homDeg U Y 0) {V V' : C} (e : V ≅ V')
    (he : d V' V e.inv = 0) (e' : S ≅ T) {q : ℤ} (hq : e'.hom ∈ homDeg S T q)
    (he' : d S T e'.hom = 0) (h : IsHomologyIso (d V (tensorObj U S)) (d V (tensorObj Y S))
      (Linear.rightComp R V (tensorHom a (𝟙 S)))) :
    IsHomologyIso (d V' (tensorObj U T)) (d V' (tensorObj Y T))
      (Linear.rightComp R V' (tensorHom a (𝟙 T))) := by
  have hm (W : C) : (whiskerIso W e').hom ∈ homDeg _ _ q := by
    simpa using tensorHom_mem (id_mem W) hq
  refine h.of_bijective_square (signUnit R q) (conj_bijective e.inv (whiskerIso U e').hom)
    (conj_bijective e.inv (whiskerIso Y e').hom) (conj_comp_d he (hm U) (d_whisker U he'))
    (conj_comp_d he (hm Y) (d_whisker Y he')) (LinearMap.ext fun f => ?_)
  simp only [LinearMap.comp_apply, Linear.rightComp_apply, conj_apply, whiskerIso_hom,
    Category.assoc, whisker_exchange ha]

end ChainDGCategory

namespace TwistedComplexes

variable [DGSymmetricMonoidalCategory R C]

/-- An object and its formal shifts, as twisted complexes. -/
def shiftIso (X : Shifted C) : (inclusion.{t} R C).obj X.obj ≅ Twisted.of R X :=
  ((Sums.inclusion R (Shifted C)).comp (Twisted.inclusion R _)).mapIso
    (X := ⟨X.obj, 0⟩) ⟨𝟙 X.obj, 𝟙 X.obj, Category.id_comp _, Category.id_comp _⟩

theorem shiftIso_hom_mem (X : Shifted C) : (shiftIso.{t} (R := R) X).hom ∈ homDeg _ _ X.shift :=
  ((Sums.inclusion R (Shifted C)).comp (Twisted.inclusion R _)).map_mem (X := ⟨X.obj, 0⟩) (Y := X)
    (f := 𝟙 X.obj) (Shifted.mem_homDeg (C := C) (id_mem X.obj) (by simp))

theorem d_shiftIso_hom (X : Shifted C) : d _ _ (shiftIso.{t} (R := R) X).hom = 0 := by
  let F := (Sums.inclusion.{t} R (Shifted C)).comp (Twisted.inclusion R _)
  have h : d (⟨X.obj, 0⟩ : Shifted C) X (𝟙 X.obj) = 0 :=
    (congrArg (((X.shift.negOnePow : ℤ) : R) • ·) (d_id X.obj)).trans (smul_zero _)
  exact (F.map_d (X := ⟨X.obj, 0⟩) (Y := X) (𝟙 X.obj)).symm.trans
    ((congrArg F.map h).trans (F.toFunctor.map_zero _ _))

theorem d_shiftIso_inv (X : Shifted C) : d _ _ (shiftIso.{t} (R := R) X).inv = 0 := by
  let F := (Sums.inclusion.{t} R (Shifted C)).comp (Twisted.inclusion R _)
  have h : d X (⟨X.obj, 0⟩ : Shifted C) (𝟙 X.obj) = 0 :=
    (congrArg ((((0 : ℤ).negOnePow : ℤ) : R) • ·) (d_id X.obj)).trans (smul_zero _)
  exact (F.map_d (X := X) (Y := ⟨X.obj, 0⟩) (𝟙 X.obj)).symm.trans
    ((congrArg F.map h).trans (F.toFunctor.map_zero _ _))

variable {U X Y Z W : TwistedComplexes.{t} R C} {r : X.obj.ι → ℕ} {s : W.obj.ι → ℕ}

/-- **Unions with objects, on the left.** If composition with the unions of `a` with the objects of
which `X` consists is a quasi-isomorphism on the morphisms to `Z`, so is composition with the union
of `a` with `X`. -/
theorem isHomologyIso_leftComp_union (hX : X.HasRank r) {a : U ⟶ Y} (ha : closedDegZero _ a)
    (h : ∀ i, IsHomologyIso (d (tensorObj Y ((inclusion R C).obj (X.obj.obj i).obj)) Z)
      (d (tensorObj U ((inclusion R C).obj (X.obj.obj i).obj)) Z)
        (Linear.leftComp R Z (tensorHom a (𝟙 _)))) :
    IsHomologyIso (d (tensorObj Y X) Z) (d (tensorObj U X) Z)
      (Linear.leftComp R Z (tensorHom a (𝟙 X))) :=
  Twisted.isHomologyIso_leftComp_union hX ha fun i =>
    isHomologyIso_leftComp_of_iso ha.1 (shiftIso (X.obj.obj i)) (d_shiftIso_inv _) (h i)

/-- **Unions with objects, on the right.** If composition with the unions of `a` with the objects of
which `X` consists is a quasi-isomorphism on the morphisms from the objects of which `W` consists,
composition with the union of `a` with `X` is one on the morphisms from `W`. -/
theorem isHomologyIso_rightComp_union (hW : W.HasRank s) (hX : X.HasRank r) {a : U ⟶ Y}
    (ha : closedDegZero _ a) (h : ∀ i j, IsHomologyIso
      (d ((inclusion R C).obj (W.obj.obj i).obj)
        (tensorObj U ((inclusion R C).obj (X.obj.obj j).obj)))
      (d ((inclusion R C).obj (W.obj.obj i).obj)
        (tensorObj Y ((inclusion R C).obj (X.obj.obj j).obj)))
      (Linear.rightComp R _ (tensorHom a (𝟙 _)))) :
    IsHomologyIso (d W (tensorObj U X)) (d W (tensorObj Y X))
      (Linear.rightComp R W (tensorHom a (𝟙 X))) :=
  Twisted.isHomologyIso_rightComp_union hW hX ha fun i j =>
    isHomologyIso_rightComp_of_iso ha.1 (shiftIso (W.obj.obj i)) (d_shiftIso_inv _)
      (shiftIso (X.obj.obj j)) (shiftIso_hom_mem _) (d_shiftIso_hom _) (h i j)

theorem hasRank_inclusion (T : C) (r : PUnit → ℕ) :
    Twisted.HasRank ((inclusion.{t} R C).obj T) r := fun _ _ _ => rfl

theorem exists_hasRank_power (hU : ∃ r, Twisted.HasRank U r) (hX : ∃ r, Twisted.HasRank X r) :
    ∀ n, ∃ r, Twisted.HasRank (power U n X) r
  | 0 => hX
  | n + 1 => by
    obtain ⟨s, hs⟩ := exists_hasRank_power hU hX n
    obtain ⟨r, hr⟩ := hU
    exact ⟨_, hr.tensor hs⟩

theorem isHomologyIso_inclusion (X Y : C) : IsHomologyIso (d X Y) (d _ _)
    (LeftModule.restrictScalarsMonoidalMap (inclusion.{t} R C) X Y) :=
  .of_bijective (LinearMap.ext (inclusion R C).map_d) (inclusion_bijective X Y)

/-- **Quasi-isomorphisms on morphisms extend to twisted complexes.** -/
theorem isHomologyIso_map {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D]
    [ChainDGCategory R D] [DGSymmetricMonoidalCategory R D] (F : DGSymmetricMonoidalFunctor R C D)
    (hW : W.HasRank s) (hX : X.HasRank r)
    (h : ∀ i j, IsHomologyIso (d (W.obj.obj i).obj (X.obj.obj j).obj) (d _ _)
      (LeftModule.restrictScalarsMonoidalMap F (W.obj.obj i).obj (X.obj.obj j).obj)) :
    IsHomologyIso (d W X) (d _ _) (LeftModule.restrictScalarsMonoidalMap (map F) W X) :=
  Twisted.isHomologyIso_map (Shifted.map F.toFunctor) hW hX fun i j =>
    AnnulusFreeness.isHomologyIso_smul (signUnit R (X.obj.obj j).shift) (h i j)

end TwistedComplexes

end CategoryTheory
