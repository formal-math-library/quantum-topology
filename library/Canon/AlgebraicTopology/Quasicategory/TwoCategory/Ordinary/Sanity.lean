import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Ordinary
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe w v u

open CategoryTheory Bicategory Simplicial

namespace CategoryTheory.SimplicialCategory.QuasiPseudofunctor

namespace OrdinarySanity

/-- The empty ∞-category, the nerve of the empty category. -/
abbrev emptyQCat : SSet.QCat.{u} := ⟨nerve (Discrete PEmpty.{u + 1}), inferInstance⟩

/-- The point, the nerve of the one-object discrete category. -/
abbrev pointQCat : SSet.QCat.{u} := ⟨nerve (Discrete PUnit.{u + 1}), inferInstance⟩

/-- The 1-morphism `∅ → pt` of `1-Cat`. -/
def emptyToPoint : emptyQCat.{u} ⟶ pointQCat.{u} :=
  ObjectProperty.homMk (nerveMap (Discrete.functor fun e : PEmpty.{u + 1} => e.elim))

/-- The identity functor of `1-Cat`. -/
abbrev idQCat : EnrichedFunctor SSet.{u} SSet.QCat.{u} SSet.QCat.{u} :=
  EnrichedFunctor.id SSet.{u} SSet.QCat.{u}

/-- There is no 1-morphism `pt → ∅`. -/
theorem isEmpty_hom_point_empty (g : pointQCat.{u} ⟶ emptyQCat.{u}) : False :=
  ((g.hom.app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ (⟨PUnit.unit⟩ : Discrete PUnit))).obj
    0).as.elim

end OrdinarySanity

open OrdinarySanity

/-- Non-instance: the identity functor of `1-Cat` is not right-adjointable, since the 1-morphism
`∅ → pt` has no right adjoint (there is no 1-morphism `pt → ∅`).
Catalogue: rt-def-right-left-adjointable-functor-categories-subcategories-func. -/
theorem not_isRightAdjointable_idQCat : ¬ IsRightAdjointable idQCat.{u} := by
  intro h
  obtain ⟨⟨⟨g, -⟩⟩⟩ := h emptyToPoint
  exact isEmpty_hom_point_empty g

/-- Non-instance: the identity functor of `1-Cat` is not left-adjointable, since the 1-morphism
`∅ → pt` has no left adjoint.
Catalogue: rt-def-right-left-adjointable-functor-categories-subcategories-func. -/
theorem not_isLeftAdjointable_idQCat : ¬ IsLeftAdjointable idQCat.{u} := by
  intro h
  obtain ⟨⟨⟨g, -⟩⟩⟩ := h emptyToPoint
  exact isEmpty_hom_point_empty g

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {D : Type w} [Category.{v} D] [SimplicialCategory D]

/-- Characterisation: `F` is right-adjointable as soon as every `F(α)` is the left half of an
adjunction `F(α) ⊣ r(α)` in `T^{ordn}`.
Catalogue: rt-def-right-left-adjointable-functor-categories-subcategories-func. -/
theorem isRightAdjointable_of_adjunction (G : EnrichedFunctor SSet.{v} C D)
    (r : ∀ ⦃x y : C⦄ (_ : x ⟶ y), @Quiver.Hom (HomotopyBicategory.{v} D) _ (G.obj y) (G.obj x))
    (adj : ∀ ⦃x y : C⦄ (α : x ⟶ y),
      @Bicategory.Adjunction (HomotopyBicategory.{v} D) _ (G.obj x) (G.obj y) (mapHom G α)
        (r α)) :
    IsRightAdjointable G :=
  fun _ _ α => Bicategory.IsLeftAdjoint.mk (adj α)

/-- Agreement: `F ∈ Funct(S, T)^{right-lax}_R` iff every `F(α)` lies in the 1-full subcategory
`D ⊂ T_{1-Cat}` of 1-morphisms admitting a left adjoint (`admitsLeftAdjoint`, Ch. 12, §4.3.1).
Catalogue: rt-def-right-left-adjointable-functor-categories-subcategories-func. -/
theorem mem_functRightLaxR_iff (G : EnrichedFunctor SSet.{v} C D) :
    G ∈ functRightLaxR C D ↔ ∀ ⦃x y : C⦄ (α : x ⟶ y), admitsLeftAdjoint D (mapHom G α) :=
  Iff.rfl

/-- The members of `Funct(S, T)^{right-lax}_R` are functors: they respect composition and
identities.
Catalogue: rt-def-right-left-adjointable-functor-categories-subcategories-func. -/
theorem mapHom_comp_of_mem {F} (_ : F ∈ functRightLaxR C D) {x y z : C} (α : x ⟶ y)
    (β : y ⟶ z) : mapHom F (α ≫ β) = mapHom F α ≫ mapHom F β :=
  (CoherentNerve.underlying F).map_comp α β

/-- Characterisation: `F ∈ Funct(S, T)^{left-lax}_L` as soon as every `F(α)` is the left half of
an adjunction `F(α) ⊣ r(α)` in `T^{ordn}` (⸢L⸣: the 1-morphisms are left adjoints).
Catalogue: rt-def-right-left-adjointable-functor-categories-subcategories-func. -/
theorem mem_functLeftLaxL_of_adjunction (G : EnrichedFunctor SSet.{v} C D)
    (r : ∀ ⦃x y : C⦄ (_ : x ⟶ y), @Quiver.Hom (HomotopyBicategory.{v} D) _ (G.obj y) (G.obj x))
    (adj : ∀ ⦃x y : C⦄ (α : x ⟶ y),
      @Bicategory.Adjunction (HomotopyBicategory.{v} D) _ (G.obj x) (G.obj y) (mapHom G α)
        (r α)) :
    G ∈ functLeftLaxL C D :=
  fun _ _ α => Bicategory.IsLeftAdjoint.mk (adj α)

/-- Non-instance: the identity functor of `1-Cat` is not in `Funct(S, T)^{right-lax}_R` (the
1-morphism `∅ → pt` is not a right adjoint).
Catalogue: rt-def-right-left-adjointable-functor-categories-subcategories-func. -/
theorem idQCat_notMem_functRightLaxR :
    idQCat.{u} ∉ functRightLaxR SSet.QCat.{u} SSet.QCat.{u} :=
  not_isLeftAdjointable_idQCat

/-- Non-instance: the identity functor of `1-Cat` is not in `Funct(S, T)^{left-lax}_L` (the
1-morphism `∅ → pt` is not a left adjoint).
Catalogue: rt-def-right-left-adjointable-functor-categories-subcategories-func. -/
theorem idQCat_notMem_functLeftLaxL :
    idQCat.{u} ∉ functLeftLaxL SSet.QCat.{u} SSet.QCat.{u} :=
  not_isRightAdjointable_idQCat

namespace OrdinarySanity

section

open MonoidalCategory CartesianMonoidalCategory

/-- `(id_d ⊗ id_d) ≫ comp = id_d`, as maps `𝟙 ⊗ 𝟙 ⟶ D(d, d)`. -/
theorem eId_tensorHom_eId_comp (d : D) :
    (eId SSet.{v} d ⊗ₘ eId SSet.{v} d) ≫ eComp SSet.{v} d d d =
      (λ_ (𝟙_ SSet.{v})).hom ≫ eId SSet.{v} d := by
  have h := e_id_comp (V := SSet.{v}) d d
  rw [← cancel_epi (λ_ (𝟙_ SSet.{v})).inv, Iso.inv_hom_id_assoc]
  simp only [MonoidalCategory.tensorHom_def]
  rw [Category.assoc, ← MonoidalCategory.whisker_exchange_assoc,
    ← MonoidalCategory.leftUnitor_inv_naturality_assoc, h, Category.comp_id]

/-- The constant simplicial functor respects identities. -/
theorem const_mapId_eq {x : C} (d : D) :
    eId SSet.{v} d = eId SSet.{v} x ≫ toUnit _ ≫ eId SSet.{v} d := by
  rw [← Category.assoc, toUnit_unique (eId SSet.{v} x ≫ toUnit _) (𝟙 _), Category.id_comp]

/-- The constant simplicial functor respects composition. -/
theorem const_mapComp_eq (x y z : C) (d : D) :
    sHomComp x y z ≫ toUnit _ ≫ eId SSet.{v} d =
      ((toUnit (sHom x y) ≫ eId SSet.{v} d) ⊗ₘ (toUnit (sHom y z) ≫ eId SSet.{v} d)) ≫
        sHomComp d d d := by
  rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]
  erw [eId_tensorHom_eId_comp]
  rw [← Category.assoc, ← Category.assoc]
  congr 1

variable (C) in
/-- The constant simplicial functor `C → D` at `d`, with all `F(α) = id_d`. -/
def const (d : D) : EnrichedFunctor SSet.{v} C D where
  obj _ := d
  map _ _ := toUnit _ ≫ eId SSet.{v} d
  map_id _ := (const_mapId_eq d).symm
  map_comp x y z := const_mapComp_eq x y z d

/-- Every `F(α)` of the constant functor at `d` is `id_d`. -/
theorem mapHom_const (d : D) {x y : C} (α : x ⟶ y) :
    mapHom (const C d) α = 𝟙 d :=
  (Equiv.symm_apply_eq (eHomEquiv SSet (X := d) (Y := d))).2
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eId SSet.{v} d)
      (toUnit_unique (eHomEquiv SSet α ≫ toUnit _) (𝟙 _))).trans
        ((Category.id_comp _).trans (eHomEquiv_id SSet d).symm)))

end

/-- The forward 1-morphism of an adjoint equivalence is a left adjoint. -/
theorem isLeftAdjoint_hom {B : Type*} [Bicategory B] {a b : B} (e : a ≌ b) :
    IsLeftAdjoint e.hom :=
  IsLeftAdjoint.mk ⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩

/-- The forward 1-morphism of an adjoint equivalence is a right adjoint (of `e.inv`,
through the reversed equivalence). -/
theorem isRightAdjoint_hom {B : Type*} [Bicategory B] {a b : B} (e : a ≌ b) :
    IsRightAdjoint e.hom :=
  let e' := Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm
  IsRightAdjoint.mk (f := e'.hom) ⟨e'.unit.hom, e'.counit.hom, e'.left_triangle_hom,
    e'.right_triangle_hom⟩

end OrdinarySanity

/-- Characterisation: a functor whose 1-morphisms `F(α)` are all equivalences in `T^{ordn}` is both
right- and left-adjointable.
Catalogue: rt-def-right-left-adjointable-functor-categories-subcategories-func. -/
theorem isRightAdjointable_and_isLeftAdjointable_of_equivalence (G : EnrichedFunctor SSet.{v} C D)
    (e : ∀ ⦃x y : C⦄ (_ : x ⟶ y),
      @Bicategory.Equivalence (HomotopyBicategory.{v} D) _ (G.obj x) (G.obj y))
    (he : ∀ ⦃x y : C⦄ (α : x ⟶ y), (e α).hom = mapHom G α) :
    IsRightAdjointable G ∧ IsLeftAdjointable G := by
  refine ⟨fun x y α => ?_, fun x y α => ?_⟩
  · rw [← he α]
    exact isLeftAdjoint_hom (e α)
  · rw [← he α]
    exact isRightAdjoint_hom (e α)

/-- Instance: the constant functor at `d` (every `F(α)` is `id_d`, an equivalence) is both left-
and right-adjointable, so it lies in `Funct(S, T)^{right-lax}_R` and in `Funct(S, T)^{left-lax}_L`.
Catalogue: rt-def-right-left-adjointable-functor-categories-subcategories-func. -/
theorem const_mem_functRightLaxR_inter_functLeftLaxL (d : D) :
    const C d ∈ functRightLaxR C D ∩ functLeftLaxL C D := by
  obtain ⟨hR, hL⟩ := isRightAdjointable_and_isLeftAdjointable_of_equivalence (const C d)
    (fun _ _ _ => Bicategory.Equivalence.id (B := HomotopyBicategory.{v} D) d)
    (fun _ _ α => (mapHom_const d α).symm)
  exact ⟨hL, hR⟩

/-- Instance: on `1-Cat`, where the identity functor is in neither subcategory, the constant
functor at the point is in both (its source has the non-invertible 1-morphism `∅ → pt`).
Catalogue: rt-def-right-left-adjointable-functor-categories-subcategories-func. -/
theorem constQCat_mem_functRightLaxR_inter_functLeftLaxL :
    const SSet.QCat.{u} pointQCat.{u} ∈
      functRightLaxR SSet.QCat.{u} SSet.QCat.{u} ∩ functLeftLaxL SSet.QCat.{u} SSet.QCat.{u} :=
  const_mem_functRightLaxR_inter_functLeftLaxL _

/-- Degenerate case: over an empty source every functor is adjointable on both sides, so both
subcategories are everything.
Catalogue: rt-def-right-left-adjointable-functor-categories-subcategories-func. -/
theorem functRightLaxR_eq_univ_and_functLeftLaxL_eq_univ [IsEmpty C] :
    functRightLaxR C D = Set.univ ∧ functLeftLaxL C D = Set.univ :=
  ⟨Set.eq_univ_of_forall fun _ x => isEmptyElim x,
    Set.eq_univ_of_forall fun _ x => isEmptyElim x⟩

end CategoryTheory.SimplicialCategory.QuasiPseudofunctor

namespace UnshearedPoissonAlgebra

variable {k : Type u} {A : Type v} [CommRing k] [CommRing A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

/-- Characterisation (weight `-2`): if all weights are non-negative, the bracket of elements of
weights `i`, `j` with `i + j ≤ 1` vanishes; e.g. weight-`0` elements Poisson-commute with
weight-`0` and weight-`1` elements.
Catalogue: rt-con-shifted-poisson-bracket-en-algebra. -/
theorem bracket_eq_zero_of_add_lt_two (P : UnshearedPoissonAlgebra k 𝒜)
    (hneg : ∀ m : ℤ, m < 0 → 𝒜 m = ⊥) {i j : ℤ} (hij : i + j < 2) {a b : A} (ha : a ∈ 𝒜 i)
    (hb : b ∈ 𝒜 j) : P.bracket a b = 0 := by
  have h := P.bracket_mem ha hb
  rwa [hneg _ (by omega), Submodule.mem_bot] at h

/-- Characterisation: the bracket with the unit vanishes, `{a, 1} = 0` (Leibniz rule).
Catalogue: rt-con-shifted-poisson-bracket-en-algebra. -/
theorem bracket_one (P : UnshearedPoissonAlgebra k 𝒜) (a : A) : P.bracket a 1 = 0 := by
  have h := P.leibniz a 1 1
  simpa using h

/-- Characterisation: the bracket is antisymmetric, `{a, b} = -{b, a}`.
Catalogue: rt-con-shifted-poisson-bracket-en-algebra. -/
theorem bracket_comm (P : UnshearedPoissonAlgebra k 𝒜) (a b : A) :
    P.bracket a b = -P.bracket b a := by
  have h := P.bracket_self (a + b)
  simp only [map_add, LinearMap.add_apply, P.bracket_self] at h
  linear_combination h

/-- Degenerate case: every weight-graded commutative algebra carries the zero Poisson bracket,
which has every weight.
Catalogue: rt-con-shifted-poisson-bracket-en-algebra. -/
theorem nonempty_of_zero_bracket : Nonempty (UnshearedPoissonAlgebra k 𝒜) :=
  ⟨{ bracket := 0
     bracket_self := by intros; rfl
     jacobi := fun _ _ _ => by simp
     leibniz := fun _ _ _ => by simp
     bracket_mem := fun _ _ => Submodule.zero_mem _ }⟩

end UnshearedPoissonAlgebra

