import Canon.CategoryTheory.Monoidal.Fusion.Lifting
import Mathlib.RingTheory.WittVector.Teichmuller

universe w v u v' u' v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅

namespace CategoryTheory

open MonoidalCategory Limits

section Nondegenerate

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [Linear k C] [LeftRigidCategory C]

/-- The zero multi-fusion category (every object zero) has no indecomposable parts, so it is
nondegenerate.
Catalogue: qt-def-nondegenerate-fusion-category. -/
theorem MonoidalCategory.isNondegenerate_of_forall_isZero (h : ∀ X : C, IsZero X) :
    IsNondegenerate k C := by
  intro p _ hp0 _
  exact absurd ((h (𝟙_ C)).eq_of_src p 0) hp0

/-- For a fusion category (`𝟙` nonzero, `End(𝟙)` with no idempotents but `0` and `1`),
nondegeneracy is the nonvanishing of the global dimension `dim C = Σ_V |V|²`.
Catalogue: qt-def-nondegenerate-fusion-category. -/
theorem MonoidalCategory.isNondegenerate_iff_of_unit (h1 : ¬ IsZero (𝟙_ C))
    (hidem : ∀ e : End (𝟙_ C), IsIdempotentElem e → e = 0 ∨ e = 1) :
    IsNondegenerate k C ↔ componentGlobalDim k (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) ≠ 0 := by
  have hne : (1 : End (𝟙_ C)) ≠ 0 := fun h => h1 (by rw [IsZero.iff_id_eq_zero]; exact h)
  have hprim : ∀ e : End (𝟙_ C), IsIdempotentElem e → e * 1 = e → e = 0 ∨ e = 1 :=
    fun e he _ => hidem e he
  have hone : ∀ q : End (𝟙_ C), IsIdempotentElem q → q ≠ 0 → q = 1 :=
    fun q hq hq0 => (hidem q hq).resolve_left hq0
  constructor
  · intro hC
    obtain ⟨q, hq, hq0, -, -, hd⟩ := hC 1 IsIdempotentElem.one hne hprim
    rw [hone q hq hq0] at hd
    exact hd
  · intro hd p hp hp0 _
    refine ⟨1, IsIdempotentElem.one, hne, hprim, ⟨𝟙_ C, ?_, h1⟩, hd⟩
    rw [hone p hp hp0]
    show TensorCat.componentSubcategory (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) (𝟙_ C)
    exact ⟨id_whiskerRight _ _, whiskerLeft_id _ _⟩

end Nondegenerate

section FusionCategoryOver

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C] [RigidCategory C]
  [HasFiniteBiproducts C]

/-- Over the zero ring every object of a fusion category is zero (all `H^k_{ij}` are zero).
Catalogue: qt-def-fusion-category-over-a-commutative-ring. -/
theorem FusionCategoryOver.isZero_of_subsingleton [Subsingleton R] (F : FusionCategoryOver R C)
    (A : C) : IsZero A := by
  have hX : ∀ i, IsZero (F.X i) := fun i => by
    rw [IsZero.iff_id_eq_zero]
    obtain ⟨c, hc⟩ := (F.bijective_smul_id i).2 (0 : F.X i ⟶ F.X i)
    have hc1 : c = 1 := Subsingleton.elim _ _
    simpa only [hc1, one_smul] using hc
  obtain ⟨n, f, ⟨e⟩⟩ := F.exists_iso_biproduct A
  refine IsZero.of_iso ?_ e
  rw [IsZero.iff_id_eq_zero]
  exact biproduct.hom_ext _ _ fun j => (hX (f j)).eq_of_tgt _ _

/-- Over a nonzero ring the unit object of a fusion category is not zero.
Catalogue: qt-def-fusion-category-over-a-commutative-ring. -/
theorem FusionCategoryOver.not_isZero_unit [Nontrivial R] (F : FusionCategoryOver R C) :
    ¬ IsZero (𝟙_ C) := by
  intro h
  obtain ⟨e⟩ := F.nonempty_iso_unit
  have hz : IsZero (F.X F.one) := h.of_iso e
  exact one_ne_zero ((F.bijective_smul_id F.one).1 (hz.eq_of_src _ _) : (1 : R) = 0)

/-- Over a nonzero ring distinct labels give non-isomorphic simple objects.
Catalogue: qt-def-fusion-category-over-a-commutative-ring. -/
theorem FusionCategoryOver.eq_of_iso [Nontrivial R] (F : FusionCategoryOver R C) {i j : F.ι}
    (e : F.X i ≅ F.X j) : i = j := by
  by_contra hij
  have := F.subsingleton_hom i j hij
  have h0 : 𝟙 (F.X i) = 0 := by
    rw [← e.hom_inv_id, Subsingleton.elim e.hom 0, zero_comp]
  refine one_ne_zero ((F.bijective_smul_id i).1 ?_ : (1 : R) = 0)
  show (1 : R) • 𝟙 (F.X i) = (0 : R) • 𝟙 (F.X i)
  rw [one_smul, zero_smul]
  exact h0

end FusionCategoryOver

section TensorFunctorOver

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [MonoidalCategory C] {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D]
  [MonoidalCategory D] {E : Type u₂} [Category.{v₂} E] [Preadditive E] [Linear R E]
  [MonoidalCategory E]

/-- A tensor functor sends the unit to an object isomorphic to the unit.
Catalogue: qt-def-tensor-functor-between-fusion-categories-over-a-commutative. -/
theorem TensorFunctorOver.nonempty_iso_unit (F : TensorFunctorOver R C D) :
    Nonempty (F.toFunctor.obj (𝟙_ C) ≅ 𝟙_ D) :=
  ⟨(Functor.Monoidal.εIso F.toFunctor).symm⟩

/-- The identity functor, and the composite of two tensor functors, are tensor functors over `R`.
Catalogue: qt-def-tensor-functor-between-fusion-categories-over-a-commutative. -/
theorem TensorFunctorOver.nonempty_id_and_comp (F : TensorFunctorOver R C D)
    (G : TensorFunctorOver R D E) :
    Nonempty (TensorFunctorOver R C C) ∧
      ∃ H : TensorFunctorOver R C E, H.toFunctor = F.toFunctor ⋙ G.toFunctor :=
  ⟨⟨⟨𝟭 C⟩⟩, ⟨⟨F.toFunctor ⋙ G.toFunctor⟩, rfl⟩⟩

/-- Between a fusion category over a nonzero ring and a nonzero target, a tensor functor kills no
simple object: `𝟙` is a summand of `X ⊗ Xᘁ`, so `F(X) = 0` would force `F(𝟙) ≅ 𝟙 = 0`.
Catalogue: qt-def-tensor-functor-between-fusion-categories-over-a-commutative. -/
theorem TensorFunctorOver.not_isZero_obj [Nontrivial R] [MonoidalPreadditive C]
    [MonoidalLinear R C] [RigidCategory C] [HasFiniteBiproducts C] [MonoidalPreadditive D]
    (Φ : FusionCategoryOver R C) (F : TensorFunctorOver R C D) (hD : ¬ IsZero (𝟙_ D))
    (i : Φ.ι) : ¬ IsZero (F.toFunctor.obj (Φ.X i)) := by
  intro hz
  set X := Φ.X i
  have hη : η_ X Xᘁ ≠ 0 := by
    intro h0
    have h := ExactPairing.evaluation_coevaluation (X := X) (Y := Xᘁ)
    rw [h0, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp] at h
    have hX : 𝟙 X = 0 := by
      have h' : (λ_ X).inv ≫ ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (ρ_ X).hom = 𝟙 X := by
        simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc]
      rw [← h', ← h, Limits.zero_comp, Limits.comp_zero]
    refine one_ne_zero ((Φ.bijective_smul_id i).1 ?_ : (1 : R) = 0)
    show (1 : R) • 𝟙 X = (0 : R) • 𝟙 X
    rw [one_smul, zero_smul]
    exact hX
  obtain ⟨n, f, ⟨e⟩⟩ := Φ.exists_iso_biproduct (X ⊗ Xᘁ)
  obtain ⟨u⟩ := Φ.nonempty_iso_unit
  obtain ⟨m, hm⟩ : ∃ m, f m = Φ.one := by
    by_contra hne
    simp only [not_exists] at hne
    refine hη ?_
    have h0 : η_ X Xᘁ ≫ e.hom = 0 := biproduct.hom_ext _ _ fun m => by
      have := Φ.subsingleton_hom Φ.one (f m) fun h => hne m h.symm
      rw [Limits.zero_comp, ← cancel_epi u.hom, Limits.comp_zero]
      exact Subsingleton.elim _ _
    rw [← Category.comp_id (η_ X Xᘁ), ← e.hom_inv_id, ← Category.assoc, h0, Limits.zero_comp]
  have hr : (u.inv ≫ eqToHom (congrArg Φ.X hm.symm) ≫
      biproduct.ι (fun m => Φ.X (f m)) m ≫ e.inv) ≫
      (e.hom ≫ biproduct.π (fun m => Φ.X (f m)) m ≫ eqToHom (congrArg Φ.X hm) ≫ u.hom) =
        𝟙 (𝟙_ C) := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self_assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.inv_hom_id]
  have hT : IsZero (F.toFunctor.obj (X ⊗ Xᘁ)) := by
    refine IsZero.of_iso ?_ (Functor.Monoidal.μIso F.toFunctor X Xᘁ).symm
    rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, hz.eq_of_src (𝟙 _) 0,
      MonoidalPreadditive.zero_whiskerRight]
  have h1 : IsZero (F.toFunctor.obj (𝟙_ C)) := by
    rw [IsZero.iff_id_eq_zero, ← F.toFunctor.map_id, ← hr, F.toFunctor.map_comp]
    rw [hT.eq_of_tgt (F.toFunctor.map _) 0, Limits.zero_comp]
  exact hD (h1.of_iso (Functor.Monoidal.εIso F.toFunctor))

end TensorFunctorOver

section WittVectorLift

variable {p : ℕ} [Fact p.Prime] {k : Type w} [Field k] [CharP k p] [PerfectRing k p]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear (WittVector p k) C']
  [MonoidalCategory C'] [MonoidalPreadditive C'] [MonoidalLinear (WittVector p k) C']
  [RigidCategory C'] [HasFiniteBiproducts C']
  {D' : Type u₃} [Category.{v₃} D'] [Preadditive D'] [Linear (WittVector p k) D']
  [MonoidalCategory D'] [MonoidalPreadditive D'] [MonoidalLinear (WittVector p k) D']
  [RigidCategory D'] [HasFiniteBiproducts D']

/-- The reduction of every simple object of a lifting is nonzero (`p` is not a unit of `W(k)`).
Catalogue: qt-def-lifting-to-characteristic-zero-witt-vectors. -/
theorem WittVectorLift.not_isZero_reduction_obj (L : WittVectorLift p k C C') (i : L.fusion.ι) :
    ¬ IsZero (L.reduction.obj (L.fusion.X i)) := by
  intro hz
  obtain ⟨g, hg⟩ := (L.map_eq_zero_iff (𝟙 (L.fusion.X i))).1
    (by rw [Functor.map_id]; exact hz.eq_of_src _ _)
  obtain ⟨c, rfl⟩ := (L.fusion.bijective_smul_id i).2 g
  have h1 : (1 : WittVector p k) = (p : WittVector p k) * c := by
    refine (L.fusion.bijective_smul_id i).1 ?_
    show (1 : WittVector p k) • 𝟙 _ = ((p : WittVector p k) * c) • 𝟙 _
    rw [one_smul, mul_smul]
    exact hg
  have h2 := congrArg WittVector.constantCoeff h1
  rw [map_one, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul] at h2
  exact one_ne_zero h2

/-- The base category of a lifting is nonzero: its unit is not a zero object.
Catalogue: qt-def-lifting-to-characteristic-zero-witt-vectors. -/
theorem WittVectorLift.not_isZero_unit (L : WittVectorLift p k C C') : ¬ IsZero (𝟙_ C) := by
  intro h
  obtain ⟨e⟩ := L.fusion.nonempty_iso_unit
  exact L.not_isZero_reduction_obj L.fusion.one
    (h.of_iso (L.reduction.mapIso e ≪≫ (Functor.Monoidal.εIso L.reduction).symm))

/-- The reduction is `k`-linear on Teichmüller representatives: `[a] • f ↦ a • f̄`.
Catalogue: qt-def-lifting-to-characteristic-zero-witt-vectors. -/
theorem WittVectorLift.map_teichmuller_smul (L : WittVectorLift p k C C') (a : k) {X Y : C'}
    (f : X ⟶ Y) :
    L.reduction.map (WittVector.teichmuller p a • f) = a • L.reduction.map f := by
  rw [L.map_smul, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]

/-- The identity tensor functor of `C` lifts, along any lifting `C̃` of `C`, to the identity of
`C̃`, with the unitors as the identification `red ∘ 𝟭 ≅ 𝟭 ∘ red`.
Catalogue: qt-def-lifting-to-characteristic-zero-witt-vectors. -/
theorem TensorFunctorOver.WittVectorLift.nonempty_id
    (L : CategoryTheory.WittVectorLift p k C C') :
    Nonempty ((⟨𝟭 C⟩ : TensorFunctorOver k C C).WittVectorLift L L) :=
  ⟨{ lift := ⟨𝟭 C'⟩
     iso := Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm
     isMonoidal := by
       dsimp only [Iso.trans_hom, Iso.symm_hom]
       infer_instance }⟩

/-- At the unit, the identification `red ∘ F̃ ≅ F ∘ red` is forced by the unit constraints.
Catalogue: qt-def-lifting-to-characteristic-zero-witt-vectors. -/
theorem TensorFunctorOver.WittVectorLift.iso_hom_app_unit {F : TensorFunctorOver k C D}
    {L : CategoryTheory.WittVectorLift p k C C'} {M : CategoryTheory.WittVectorLift p k D D'}
    (Φ : F.WittVectorLift L M) :
    Φ.iso.hom.app (𝟙_ C') = inv (Functor.LaxMonoidal.ε (Φ.lift.toFunctor ⋙ M.reduction)) ≫
      Functor.LaxMonoidal.ε (L.reduction ⋙ F.toFunctor) := by
  rw [← Φ.isMonoidal.unit, IsIso.inv_hom_id_assoc]

end WittVectorLift

section ModuleCategoryOver

open MonoidalLeftAction

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C] {M : Type u₂}
  [Category.{v₂} M] [Preadditive M] [Linear R M] [HasFiniteBiproducts M]
  [MonoidalLeftAction C M]

/-- Over the zero ring every object of a module category is zero.
Catalogue: qt-def-lifting-to-characteristic-zero-witt-vectors. -/
theorem ModuleCategoryOver.isZero_of_subsingleton [Subsingleton R]
    (K : ModuleCategoryOver R C M) (A : M) : IsZero A := by
  have hN : ∀ i, IsZero (K.N i) := fun i => by
    rw [IsZero.iff_id_eq_zero]
    obtain ⟨c, hc⟩ := (K.bijective_smul_id i).2 (0 : K.N i ⟶ K.N i)
    have hc1 : c = 1 := Subsingleton.elim _ _
    simpa only [hc1, one_smul] using hc
  obtain ⟨n, f, ⟨e⟩⟩ := K.exists_iso_biproduct A
  refine IsZero.of_iso ?_ e
  rw [IsZero.iff_id_eq_zero]
  exact biproduct.hom_ext _ _ fun j => (hN (f j)).eq_of_tgt _ _

/-- Over a nonzero ring distinct labels give non-isomorphic simple objects of a module category.
Catalogue: qt-def-lifting-to-characteristic-zero-witt-vectors. -/
theorem ModuleCategoryOver.eq_of_iso [Nontrivial R] (K : ModuleCategoryOver R C M) {i j : K.ι}
    (e : K.N i ≅ K.N j) : i = j := by
  by_contra hij
  have := K.subsingleton_hom i j hij
  have h0 : 𝟙 (K.N i) = 0 := by
    rw [← e.hom_inv_id, Subsingleton.elim e.hom 0, Limits.zero_comp]
  refine one_ne_zero ((K.bijective_smul_id i).1 ?_ : (1 : R) = 0)
  show (1 : R) • 𝟙 (K.N i) = (0 : R) • 𝟙 (K.N i)
  rw [one_smul, zero_smul]
  exact h0

/-- A fusion category over `R` is a module category over itself (the regular module category),
with its simple objects as simples; the action `⊗` is `R`-bilinear (`IsLinearLeftAction`).
Catalogue: qt-def-lifting-to-characteristic-zero-witt-vectors. -/
theorem FusionCategoryOver.nonempty_regularModule [RigidCategory C] [HasFiniteBiproducts C]
    (F : FusionCategoryOver R C) :
    ∃ K : ModuleCategoryOver R C C, K.ι = F.ι :=
  ⟨{ isLinearLeftAction :=
       { add_actionHomLeft := fun f g _ => MonoidalPreadditive.add_whiskerRight f g
         smul_actionHomLeft := fun c {_ _} f X => MonoidalLinear.smul_whiskerRight c f X
         actionHomRight_add := fun _ _ _ f g => MonoidalPreadditive.whiskerLeft_add f g
         actionHomRight_smul := fun c X _ _ f => MonoidalLinear.whiskerLeft_smul X c f }
     ι := F.ι
     N := F.X
     bijective_smul_id := F.bijective_smul_id
     subsingleton_hom := F.subsingleton_hom
     exists_iso_biproduct := F.exists_iso_biproduct }, rfl⟩

end ModuleCategoryOver

section ModuleLift

open MonoidalLeftAction

variable {p : ℕ} [Fact p.Prime] {k : Type w} [Field k] [CharP k p] [PerfectRing k p]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear (WittVector p k) C']
  [MonoidalCategory C'] [MonoidalPreadditive C'] [MonoidalLinear (WittVector p k) C']
  [RigidCategory C'] [HasFiniteBiproducts C']
  {M : Type u₄} [Category.{v₄} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {M' : Type u₅} [Category.{v₅} M'] [Preadditive M'] [Linear (WittVector p k) M']
  [HasFiniteBiproducts M'] [MonoidalLeftAction C' M']

/-- The reduction of every simple object of a lifted module category is nonzero.
Catalogue: qt-def-lifting-to-characteristic-zero-witt-vectors. -/
theorem ModuleCategoryOver.WittVectorLift.not_isZero_reduction_obj
    {L : CategoryTheory.WittVectorLift p k C C'} (Ψ : ModuleCategoryOver.WittVectorLift L M M')
    (i : Ψ.module.ι) : ¬ IsZero (Ψ.reduction.obj (Ψ.module.N i)) := by
  intro hz
  obtain ⟨g, hg⟩ := (Ψ.map_eq_zero_iff (𝟙 (Ψ.module.N i))).1
    (by rw [Functor.map_id]; exact hz.eq_of_src _ _)
  obtain ⟨c, rfl⟩ := (Ψ.module.bijective_smul_id i).2 g
  have h1 : (1 : WittVector p k) = (p : WittVector p k) * c := by
    refine (Ψ.module.bijective_smul_id i).1 ?_
    show (1 : WittVector p k) • 𝟙 _ = ((p : WittVector p k) * c) • 𝟙 _
    rw [one_smul, mul_smul]
    exact hg
  have h2 := congrArg WittVector.constantCoeff h1
  rw [map_one, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul] at h2
  exact one_ne_zero h2

/-- Every lifting `C̃` of `C` is a lifting of the regular module category `C` to the regular module
category `C̃`, the identification `red(X ⊗ N) ≅ red X ⊗ red N` being the monoidal structure of the
reduction.
Catalogue: qt-def-lifting-to-characteristic-zero-witt-vectors. -/
theorem ModuleCategoryOver.WittVectorLift.nonempty_regular
    (L : CategoryTheory.WittVectorLift p k C C') :
    Nonempty (ModuleCategoryOver.WittVectorLift L C C') := by
  obtain ⟨K, -⟩ := FusionCategoryOver.nonempty_regularModule L.fusion
  exact ⟨{ module := K
           reduction := L.reduction
           map_smul := L.map_smul
           map_eq_zero_iff := L.map_eq_zero_iff
           actionIso := fun X N => (Functor.Monoidal.μIso L.reduction X N).symm
           actionIso_hom_naturality_left := fun f N =>
             (Functor.OplaxMonoidal.δ_natural_left L.reduction f N).symm
           actionIso_hom_naturality_right := fun X {_ _} g =>
             (Functor.OplaxMonoidal.δ_natural_right L.reduction X g).symm
           actionIso_hom_assoc := fun X Y N =>
             Functor.OplaxMonoidal.associativity L.reduction X Y N
           actionIso_hom_unit := fun N =>
             (Functor.OplaxMonoidal.left_unitality_hom L.reduction N).symm }⟩

end ModuleLift

end CategoryTheory

