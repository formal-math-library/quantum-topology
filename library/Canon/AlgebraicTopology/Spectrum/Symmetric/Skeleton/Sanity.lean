import Canon.AlgebraicTopology.Spectrum.Symmetric.Skeleton

section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace SSet.SymmetricSpectrum.SkeletonSanity

/-- `𝟙 ∧ A = 𝟙`: the smash of the identity is the identity (not the zero map).
Catalogue: ht-con-pushout-product-3. -/
theorem smashWhiskerRight_id (X A : SymmetricSpectrum.{u}) [(bimorphisms X A).IsCorepresentable] :
    smashWhiskerRight (𝟙 X) A = 𝟙 (smash X A) := by
  apply (bimorphisms X A).corepresentableBy.homEquiv.injective
  refine (Equiv.apply_symm_apply _ _).trans ?_
  have hext : ∀ (β β' : Bimorphism X A (smash X A)), β.b = β'.b → β = β' := by
    intro β β' h
    cases β; cases β'; cases h; rfl
  refine hext _ _ (funext fun p => funext fun q => funext fun k => funext fun h => ?_)
  exact (congrArg (· ≫ (smashι X A).b p q k h) (id_whiskerRight (X.X p) (A.X q))).trans
    (Category.id_comp _)

/-- The pushout product `𝟙_X □ g` of an identity is an isomorphism.
Catalogue: ht-con-pushout-product-3. -/
theorem isIso_pushoutProduct_id (X : SymmetricSpectrum.{u}) {A B : SymmetricSpectrum.{u}}
    (g : A ⟶ B) [(bimorphisms X A).IsCorepresentable] [(bimorphisms X B).IsCorepresentable]
    [HasPushout (smashWhiskerRight (𝟙 X) A) (smashWhiskerLeft X g)] :
    IsIso (pushoutProduct (𝟙 X) g) := by
  have h1 : IsIso (smashWhiskerRight (𝟙 X) A) := by rw [smashWhiskerRight_id]; infer_instance
  have h2 : IsIso (smashWhiskerRight (𝟙 X) B) := by rw [smashWhiskerRight_id]; infer_instance
  have e : pushout.inr (smashWhiskerRight (𝟙 X) A) (smashWhiskerLeft X g) ≫
      pushoutProduct (𝟙 X) g = smashWhiskerRight (𝟙 X) B := pushout.inr_desc _ _ _
  have h3 : IsIso (pushout.inr (smashWhiskerRight (𝟙 X) A) (smashWhiskerLeft X g) ≫
      pushoutProduct (𝟙 X) g) := by
    rw [e]; exact h2
  exact IsIso.of_isIso_comp_left (pushout.inr (smashWhiskerRight (𝟙 X) A) (smashWhiskerLeft X g)) _

/-- `f □ g` restricted to `Y ∧ A` is `Y ∧ g`.
Catalogue: ht-con-pushout-product-3. -/
theorem inl_pushoutProduct {X Y A B : SymmetricSpectrum.{u}} (f : X ⟶ Y) (g : A ⟶ B)
    [(bimorphisms X A).IsCorepresentable] [(bimorphisms Y A).IsCorepresentable]
    [(bimorphisms X B).IsCorepresentable] [(bimorphisms Y B).IsCorepresentable]
    [HasPushout (smashWhiskerRight f A) (smashWhiskerLeft X g)] :
    pushout.inl _ _ ≫ pushoutProduct f g = smashWhiskerLeft Y g :=
  pushout.inl_desc _ _ _

/-- The one-point pointed `Σm`-simplicial set `∗`. -/
abbrev pointL (m : ℕ) : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m)))) := Under.mk (𝟙 _)

/-- `map_{Σm}(∗, X_{m+n})` is a point: the only simplex is the constant map.
Catalogue: ht-con-equivariant-function-spectrum. -/
theorem equivariantMap_point_const {m n : ℕ} {X : SymmetricSpectrum.{u}} {K : SSet.{u}}
    (H : EquivariantMap (pointL.{u} m) X n K) : H.app = toUnit _ ≫ X.base (m + n) :=
  (Category.id_comp _).symm.trans ((eq_whisker (id_whiskerRight _ K).symm _).trans H.base)

/-- From a `Σm`-object with trivial action, an equivariant map lands in the `Σm`-fixed points of
`X_{m+n}` (`Σm` acting through `γ ↦ γ + 1`).
Catalogue: ht-con-equivariant-function-spectrum. -/
theorem equivariantMap_fixed_of_trivial {m n : ℕ} {L : Under (𝟙_ (Action SSet.{u}
    (Equiv.Perm (Fin m))))} {X : SymmetricSpectrum.{u}} {K : SSet.{u}}
    (hρ : ∀ γ, L.right.ρ γ = 𝟙 L.right.V) (H : EquivariantMap L X n K) (γ : Equiv.Perm (Fin m)) :
    H.app ≫ (X.act (m + n) (Equiv.Perm.blockSum m n (γ, 1))).hom = H.app := by
  rw [← H.equivariant γ, hρ γ, id_whiskerRight, Category.id_comp]

/-- `m = 0`: every based map `L ∧ K₊ → X_n` is a simplex of `map_{Σ₀}(L, X_{0+n})`, so
`⊳⁰(L, X) = X^L`.
Catalogue: ht-con-equivariant-function-spectrum. -/
theorem equivariantMap_zero_exists {n : ℕ} (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin 0)))))
    (X : SymmetricSpectrum.{u}) {K : SSet.{u}} (φ : L.right.V ⊗ K ⟶ X.X (0 + n))
    (hφ : (L.hom.hom ▷ K) ≫ φ = toUnit _ ≫ X.base (0 + n)) :
    ∃ H : EquivariantMap L X n K, H.app = φ := by
  refine ⟨⟨φ, hφ, fun γ => ?_⟩, rfl⟩
  obtain rfl : γ = 1 := Subsingleton.elim _ _
  have h1 : L.right.ρ 1 = 𝟙 _ := map_one L.right.ρ
  have h2 : (X.act (0 + n) (Equiv.Perm.blockSum 0 n (1, 1))).hom = 𝟙 _ := by
    rw [show ((1 : Equiv.Perm (Fin 0)), (1 : Equiv.Perm (Fin n))) = 1 from rfl, map_one, map_one]
    try rfl
  rw [h1, h2, id_whiskerRight, Category.id_comp, Category.comp_id]

/-- Every level of `⊳^m(∗, X)` is a point.
Catalogue: ht-con-equivariant-function-spectrum. -/
theorem equivariantFunctionSpectrum_point_subsingleton {m : ℕ} {X : SymmetricSpectrum.{u}}
    (E : EquivariantFunctionSpectrum (pointL.{u} m) X) (n : ℕ) (j : SimplexCategoryᵒᵖ) :
    Subsingleton ((E.obj.X n).obj j) := by
  refine ⟨fun x y => ?_⟩
  have e : ∀ z, (E.level n).inv.app j ((E.level n).hom.app j z) = z := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (E.level n).hom_inv_id j) z
  have h : (E.level n).hom.app j x = (E.level n).hom.app j y :=
    EquivariantMap.ext ((equivariantMap_point_const _).trans (equivariantMap_point_const _).symm)
  exact (e x).symm.trans ((congrArg _ h).trans (e y))

/-- The vertices of `map_{Σm}(L, X_{m+n})` are exactly the based `Σm`-equivariant maps
`L → X_{m+n}` (`Σm` acting on `X_{m+n}` through `γ ↦ γ + 1`), by `φ ↦ φ(−, ∗)`.
Catalogue: ht-con-equivariant-function-spectrum. -/
theorem equivariantMapping_vertices {m : ℕ} (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m)))))
    (X : SymmetricSpectrum.{u}) (n : ℕ) :
    Nonempty ((equivariantMapping L X n).obj (Opposite.op ⦋0⦌) ≃
      {f : L.right.V ⟶ X.X (m + n) // L.hom.hom ≫ f = X.base (m + n) ∧
        ∀ γ, L.right.ρ γ ≫ f = f ≫ (X.act (m + n) (Equiv.Perm.blockSum m n (γ, 1))).hom}) := by
  let v : L.right.V ⟶ L.right.V ⊗ Δ[0] := lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _)
  have hv : fst _ _ ≫ v = 𝟙 _ := by
    ext
    simp only [v, Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
  refine ⟨{ toFun := fun H => ⟨v ≫ H.app, ?_, fun γ => ?_⟩
            invFun := fun f => ⟨fst _ _ ≫ f.1, ?_, fun γ => ?_⟩
            left_inv := fun H => EquivariantMap.ext ?_
            right_inv := fun f => Subtype.ext ?_ }⟩
  · have e : L.hom.hom ≫ v = lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
        (L.hom.hom ▷ Δ[0]) := by
      ext
      simp only [v, Category.assoc, lift_fst, Category.comp_id, lift_whiskerRight,
        Category.id_comp]
    rw [← Category.assoc, e, Category.assoc, H.base, comp_toUnit_assoc]
    exact Category.id_comp _
  · have e : L.right.ρ γ ≫ v = v ≫ (L.right.ρ γ ▷ Δ[0]) := by
      ext
      simp only [v, Category.assoc, lift_fst, Category.comp_id, lift_whiskerRight,
        Category.id_comp]
    rw [← Category.assoc, e, Category.assoc, H.equivariant, Category.assoc]
  · rw [whiskerRight_fst_assoc, f.2.1]
    exact congrArg (· ≫ X.base (m + n)) (toUnit_unique _ _)
  · rw [whiskerRight_fst_assoc, f.2.2 γ, Category.assoc]
  · change fst _ _ ≫ v ≫ H.app = H.app
    rw [reassoc_of% hv]
  · change v ≫ fst _ _ ≫ f.1 = f.1
    simp only [v, lift_fst_assoc, Category.id_comp]

/-- `map_{Σm}(∗, X_{m+n})` is a terminal simplicial set (a point).
Catalogue: ht-con-equivariant-function-spectrum. -/
theorem equivariantMapping_point_isTerminal (m : ℕ) (X : SymmetricSpectrum.{u}) (n : ℕ) :
    Nonempty (IsTerminal (equivariantMapping (pointL.{u} m) X n)) :=
  ⟨IsTerminal.ofUniqueHom (fun Y => toUnit Y ≫ equivariantMappingBase _ X n) fun _ _ =>
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => EquivariantMap.ext
      ((equivariantMap_point_const _).trans (equivariantMap_point_const _).symm))⟩

/-- The level `X_{m+n}` of a symmetric spectrum as a pointed `Σm`-simplicial set, `Σm`
acting through `γ ↦ γ + 1 = blockSum m n (γ, 1)`, pointed at `X.base (m + n)`.
Catalogue: ht-con-equivariant-function-spectrum. -/
noncomputable def restrictedLevel {m : ℕ} (X : SymmetricSpectrum.{0}) (n : ℕ) :
    Under (𝟙_ (Action SSet.{0} (Equiv.Perm (Fin m)))) :=
  Under.mk (Y := ⟨X.X (m + n), (Aut.toEnd _).comp ((X.act (m + n)).comp
      ((Equiv.Perm.blockSum m n).comp (MonoidHom.inl _ _)))⟩)
    ⟨X.base (m + n), fun _ => (Category.id_comp _).trans (X.act_base _ _).symm⟩

/-- Agreement with the library's `Map_G(X, Y)`: at universe `0`, `map_{Σm}(L, X_{m+n})` is
`PointedSSet.equivariantMappingSpace L X_{m+n}`, `Σm` acting on `X_{m+n}` through `γ ↦ γ + 1`.
Catalogue: ht-con-equivariant-function-spectrum. -/
theorem equivariantMapping_iso_equivariantMappingSpace {m : ℕ}
    (L : Under (𝟙_ (Action SSet.{0} (Equiv.Perm (Fin m))))) (X : SymmetricSpectrum.{0}) (n : ℕ) :
    Nonempty (equivariantMapping L X n ≅
      ((PointedSSet.equivariantMappingSpace L (restrictedLevel X n) : SSet.{0}))) :=
  ⟨NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun H => ⟨⟨H.app, H.base⟩, fun g => H.equivariant g⟩
      invFun := fun f => ⟨f.1.1, f.1.2, fun g => f.2 g⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) (fun _ => rfl)⟩

/-- The level isomorphisms of `E : ⊳^m(L, X)`, a morphism to
`equivariantFunctionSpectrum`.
Catalogue: ht-con-equivariant-function-spectrum. -/
def toEquivariantFunctionSpectrum {m : ℕ} {L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m))))}
    {X : SymmetricSpectrum.{u}} (E : EquivariantFunctionSpectrum L X) :
    E.obj ⟶ (equivariantFunctionSpectrum L X).obj where
  app n := (E.level n).hom
  base n := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun x =>
    EquivariantMap.ext (E.base n j x))
  act n τ := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun x =>
    EquivariantMap.ext (E.act n τ j x))
  σ n := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ =>
    EquivariantMap.ext (E.σ n j x t))

/-- The inverse level isomorphisms of `E : ⊳^m(L, X)`, a morphism of spectra.
Catalogue: ht-con-equivariant-function-spectrum. -/
def ofEquivariantFunctionSpectrum {m : ℕ} {L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m))))}
    {X : SymmetricSpectrum.{u}} (E : EquivariantFunctionSpectrum L X) :
    (equivariantFunctionSpectrum L X).obj ⟶ E.obj where
  app n := (E.level n).inv
  base n := by
    have h : E.obj.base n ≫ (E.level n).hom = equivariantMappingBase L X n :=
      (toEquivariantFunctionSpectrum E).base n
    change equivariantMappingBase L X n ≫ (E.level n).inv = E.obj.base n
    rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  act n τ := by
    have h : (E.obj.act n τ).hom ≫ (E.level n).hom =
        (E.level n).hom ≫ equivariantMappingAct L X n τ :=
      (toEquivariantFunctionSpectrum E).act n τ
    change equivariantMappingAct L X n τ ≫ (E.level n).inv = (E.level n).inv ≫ (E.obj.act n τ).hom
    rw [← cancel_mono (E.level n).hom, Category.assoc, Category.assoc, h, Iso.inv_hom_id,
      Category.comp_id, Iso.inv_hom_id_assoc]
  σ n := by
    have h : E.obj.σ n ≫ (E.level (n + 1)).hom =
        ((E.level n).hom ▷ Δ[1]) ≫ equivariantMappingσ L X n :=
      (toEquivariantFunctionSpectrum E).σ n
    change equivariantMappingσ L X n ≫ (E.level (n + 1)).inv = ((E.level n).inv ▷ Δ[1]) ≫ E.obj.σ n
    rw [← cancel_mono (E.level (n + 1)).hom, Category.assoc, Category.assoc, h,
      ← comp_whiskerRight_assoc]
    simp only [Iso.inv_hom_id, id_whiskerRight, Category.id_comp, Category.comp_id]

/-- Uniqueness: any two realisations of `⊳^m(L, X)` have isomorphic spectra (the level
isomorphisms respect basepoint, `Σn`-action and structure maps).
Catalogue: ht-con-equivariant-function-spectrum. -/
theorem equivariantFunctionSpectrum_unique {m : ℕ}
    {L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m))))} {X : SymmetricSpectrum.{u}}
    (E E' : EquivariantFunctionSpectrum L X) : Nonempty (E.obj ≅ E'.obj) :=
  ⟨{ hom := toEquivariantFunctionSpectrum E ≫ ofEquivariantFunctionSpectrum E'
     inv := toEquivariantFunctionSpectrum E' ≫ ofEquivariantFunctionSpectrum E
     hom_inv_id := Hom.ext (funext fun n =>
       ((E.level n ≪≫ (E'.level n).symm).hom_inv_id : _))
     inv_hom_id := Hom.ext (funext fun n =>
       ((E'.level n ≪≫ (E.level n).symm).hom_inv_id : _)) }⟩

/-- The morphism `E → ∗` to the trivial spectrum.
Catalogue: ht-con-equivariant-function-spectrum. -/
def toTrivial (E : SymmetricSpectrum.{u}) : E ⟶ trivial.{u} where
  app _ := toUnit _
  base _ := toUnit_unique _ _
  act _ _ := toUnit_unique _ _
  σ _ := toUnit_unique _ _

/-- `⊳^m(∗, X) ≅ ∗`: the equivariant function spectrum out of a point is trivial.
Catalogue: ht-con-equivariant-function-spectrum. -/
theorem equivariantFunctionSpectrum_point_iso_trivial {m : ℕ} {X : SymmetricSpectrum.{u}}
    (E : EquivariantFunctionSpectrum (pointL.{u} m) X) : Nonempty (E.obj ≅ trivial.{u}) :=
  ⟨{ hom := toTrivial E.obj
     inv := fromTrivial E.obj
     hom_inv_id := Hom.ext (funext fun n => NatTrans.ext (funext fun j =>
       ConcreteCategory.hom_ext _ _ fun _ =>
         (equivariantFunctionSpectrum_point_subsingleton E n j).elim _ _))
     inv_hom_id := Hom.ext (funext fun _ => toUnit_unique _ _) }⟩

/-- The degenerate case `L = ∗`: `⊳^m(∗, X)` realised by the trivial spectrum, every level the
point `map_{Σm}(∗, X_{m+n}) = ∗`.
Catalogue: ht-con-equivariant-function-spectrum. -/
def pointFunctionSpectrum (m : ℕ) (X : SymmetricSpectrum.{u}) :
    EquivariantFunctionSpectrum (pointL.{u} m) X where
  obj := trivial
  level n :=
    { hom := toUnit _ ≫ equivariantMappingBase _ X n
      inv := toUnit _
      hom_inv_id := toUnit_unique _ _
      inv_hom_id := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
        EquivariantMap.ext ((equivariantMap_point_const _).trans
          (equivariantMap_point_const _).symm)) }
  base _ _ _ := equivariantMap_point_const _
  act _ _ _ _ := by
    refine (equivariantMap_point_const _).trans (Eq.trans ?_
      (congrArg (· ≫ _) (equivariantMap_point_const _).symm))
    rw [Category.assoc, X.act_base]
  σ n _ _ _ := by
    refine (equivariantMap_point_const _).trans (Eq.trans ?_
      (congrArg (fun w => lift w _ ≫ X.σ (m + n)) (equivariantMap_point_const _).symm))
    rw [← lift_whiskerRight, Category.assoc, X.σ_base, comp_toUnit_assoc]
    rfl

/-- The structure map `σ_a : X_a ∧ S¹ → X_{a+1}` as a `Δ[1]`-simplex of
`map_{Σa}(X_a, X_{a+1})`; its `Σa`-equivariance is the `Σa × Σ1`-equivariance of `σ_a`.
Catalogue: ht-con-equivariant-function-spectrum. -/
def structureMapSimplex (X : SymmetricSpectrum.{u}) (a : ℕ) :
    EquivariantMap ((evaluation a).obj X) X 1 Δ[1] where
  app := X.σ a
  base := X.σ_base a
  equivariant γ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ =>
    X.equivariant a 1 γ 1 k x fun _ => t)

/-- The structure map `σ₂ : S² ∧ S¹ → S³` of the simplicial sphere spectrum `S`, as a
`Δ[1]`-simplex of `map_{Σ₂}(S², S_{2+1})` (`Σ₂` permuting the two circle coordinates of `S²` and
acting on `S³` through `γ ↦ γ + 1`).
See more: Schwede, Symmetric spectra, Example 3.32. -/
noncomputable def sphereStructureMap :
    EquivariantMap ((evaluation 2).obj sphereSpectrum.{u}) sphereSpectrum.{u} 1 Δ[1] :=
  structureMapSimplex sphereSpectrum.{u} 2

/-- The simplex `sphereStructureMap` is the structure map `σ₂` of `S`.
Catalogue: ht-con-equivariant-function-spectrum. -/
theorem sphereStructureMap_app : sphereStructureMap.{u}.app = sphereSpectrum.{u}.σ 2 := rfl

/-- The equivariant function spectrum into the sphere spectrum `S` out of `S²`, with its
`Σ₂`-action permuting coordinates; level `n` is `map_{Σ₂}(S², S^{2+n})`.
See more: Schwede, Symmetric spectra, Example 3.32. -/
noncomputable def sphereEquivariantFunctionSpectrum :
    EquivariantFunctionSpectrum ((evaluation 2).obj sphereSpectrum.{u}) sphereSpectrum.{u} :=
  equivariantFunctionSpectrum _ _

variable [HasPushouts SymmetricSpectrum.{u}] [∀ k, (evaluation.{u} k).IsRightAdjoint]

/-- `L₀X = (F^{-1}X)₀ = ∗`: the zeroth latching space is a point.
Catalogue: ht-con-skeletal-filtration-of-a-symmetric-spectrum. -/
theorem latchingObject_zero_subsingleton (X : SymmetricSpectrum.{u}) (j : SimplexCategoryᵒᵖ) :
    Subsingleton ((latchingObject X 0).right.V.obj j) :=
  ⟨fun _ _ => SSet.yonedaEquiv.symm.injective (toUnit_unique _ _)⟩

/-- `i_k ∘ j_k = i_{k-1}`.
Catalogue: ht-con-skeletal-filtration-of-a-symmetric-spectrum. -/
theorem skeletonMap_comp_skeletonι (X : SymmetricSpectrum.{u}) (k : ℕ) :
    skeletonMap X k ≫ skeletonι X k = (skeletonAux X k).2 :=
  pushout.inr_desc _ _ _

/-- `i_k` restricts on `G_kX_k` to the counit `η : G_kX_k → X`, adjoint to the identity of `X_k`.
Catalogue: ht-con-skeletal-filtration-of-a-symmetric-spectrum. -/
theorem inl_skeletonι (X : SymmetricSpectrum.{u}) (k : ℕ) :
    pushout.inl _ _ ≫ skeletonι X k = (Adjunction.ofIsRightAdjoint (evaluation k)).counit.app X :=
  pushout.inl_desc _ _ _

/-- Every skeleton inclusion `i_k : F^k∗ → ∗` of the trivial spectrum is an isomorphism.
Catalogue: ht-con-skeletal-filtration-of-a-symmetric-spectrum. -/
theorem isIso_skeletonι_trivial (k : ℕ) : IsIso (skeletonι trivial.{u} k) := by
  have key : ∀ k, IsIso (skeletonAux trivial.{u} k).2 := by
    intro k
    induction k with
    | zero =>
      show IsIso (fromTrivial trivial.{u})
      rw [show fromTrivial trivial.{u} = 𝟙 _ from rfl]
      infer_instance
    | succ k ih =>
      have h : IsIso (skeletonMap trivial.{u} k ≫ skeletonι trivial.{u} k) := by
        rw [skeletonMap_comp_skeletonι]; exact ih
      have h₁ : IsIso ((evaluation k).map (skeletonAux trivial.{u} k).2) := Functor.map_isIso _ _
      have h₂ : IsIso ((evaluation k).leftAdjoint.map ((evaluation k).map
        (skeletonAux trivial.{u} k).2)) := Functor.map_isIso _ _
      have : IsIso (skeletonMap trivial.{u} k) := pushout_inr_iso_of_left_iso _ _
      exact IsIso.of_isIso_comp_left (skeletonMap trivial.{u} k) (skeletonι trivial.{u} k)
  exact key (k + 1)

end SSet.SymmetricSpectrum.SkeletonSanity

end
