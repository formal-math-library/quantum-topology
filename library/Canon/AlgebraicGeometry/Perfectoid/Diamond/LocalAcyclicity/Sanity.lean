import Canon.AlgebraicGeometry.Perfectoid.Diamond.LocalAcyclicity

universe w u v u₂ v₂

open CategoryTheory Opposite Limits MonoidalCategory

namespace CategoryTheory.Functor

open Limits.CategoricalPullback

variable {C : Type u} [Category.{v} C]

/-- The first component of `eqToHom` in `𝟭 ⊡ 𝟭`. -/
theorem isoCat_eqToHom_fst {𝒞 : Type v} [Category.{v} 𝒞] {x y : (𝟭 𝒞) ⊡ (𝟭 𝒞)} (h : x = y) :
    (eqToHom h).fst = eqToHom (congrArg CategoricalPullback.fst h) := by
  subst h
  rfl

/-- The second component of `eqToHom` in `𝟭 ⊡ 𝟭`. -/
theorem isoCat_eqToHom_snd {𝒞 : Type v} [Category.{v} 𝒞] {x y : (𝟭 𝒞) ⊡ (𝟭 𝒞)} (h : x = y) :
    (eqToHom h).snd = eqToHom (congrArg CategoricalPullback.snd h) := by
  subst h
  rfl

/-- The identity isomorphisms `a ↦ (a, a, 𝟙)` of a category. -/
@[simps]
def isoCatRefl (𝒞 : Type v) [Category.{v} 𝒞] : 𝒞 ⥤ (𝟭 𝒞) ⊡ (𝟭 𝒞) where
  obj a := ⟨a, a, Iso.refl _⟩
  map φ := ⟨φ, φ, by simp only [Functor.id_obj, Functor.id_map, Iso.refl_hom,
    Category.comp_id, Category.id_comp]⟩

/-- A functor preserves identity isomorphisms. -/
theorem isoCatRefl_comp_isoCatMap {𝒞 𝒟 : Type v} [Category.{v} 𝒞] [Category.{v} 𝒟]
    (F : 𝒞 ⥤ 𝒟) : isoCatRefl 𝒞 ⋙ isoCatMap F = F ⋙ isoCatRefl 𝒟 := by
  fapply Functor.ext
  · intro a
    change (⟨F.obj a, F.obj a, F.mapIso (Iso.refl a)⟩ : (𝟭 𝒟) ⊡ (𝟭 𝒟)) = ⟨_, _, Iso.refl _⟩
    rw [Functor.mapIso_refl]
    rfl
  · intro a b φ
    apply CategoricalPullback.hom_ext <;>
    · simp only [Functor.comp_map, CategoricalPullback.comp_fst, CategoricalPullback.comp_snd,
        isoCat_eqToHom_fst, isoCat_eqToHom_snd]
      exact (by simp only [Category.comp_id, Category.id_comp, implies_true] :
        ∀ {A B : 𝒟} (k : A ⟶ B), k = 𝟙 A ≫ k ≫ 𝟙 B) _

/-- The identity isomorphisms `a ↦ (a, a, 𝟙)` of `S`. -/
def isosCatRefl (S : Cᵒᵖ ⥤ Cat.{v, v}) : S ⟶ S.isosCat where
  app T := (isoCatRefl (S.obj T)).toCatHom
  naturality _ _ h := Cat.ext (isoCatRefl_comp_isoCatMap (S.map h).toFunctor).symm

/-- The source of an isomorphism. -/
theorem isosCatEnds_fst (S : Cᵒᵖ ⥤ Cat.{v, v}) :
    S.isosCatEnds ≫ prod.fst = { app _ := (π₁ _ _).toCatHom } :=
  prod.lift_fst _ _

/-- The target of an isomorphism. -/
theorem isosCatEnds_snd (S : Cᵒᵖ ⥤ Cat.{v, v}) :
    S.isosCatEnds ≫ prod.snd = { app _ := (π₂ _ _).toCatHom } :=
  prod.lift_snd _ _

/-- The identity isomorphism of `a` has ends `(a, a)`. -/
@[reassoc (attr := simp)]
theorem isosCatRefl_isosCatEnds (S : Cᵒᵖ ⥤ Cat.{v, v}) :
    S.isosCatRefl ≫ S.isosCatEnds = prod.lift (𝟙 S) (𝟙 S) := by
  apply prod.hom_ext
  · rw [Category.assoc, isosCatEnds_fst, prod.lift_fst]
    rfl
  · rw [Category.assoc, isosCatEnds_snd, prod.lift_snd]
    rfl

/-- Over a discrete base (a diamond), an isomorphism has equal source and target. -/
theorem isosCatEnds_fst_eq_snd_of_discrete (S₀ : Cᵒᵖ ⥤ Type v) :
    (S₀ ⋙ typeToCat).isosCatEnds ≫ prod.fst = (S₀ ⋙ typeToCat).isosCatEnds ≫ prod.snd := by
  rw [isosCatEnds_fst, isosCatEnds_snd]
  refine NatTrans.ext (funext fun T => Cat.ext ?_)
  fapply Functor.ext
  · intro x
    exact Discrete.ext (Discrete.eq_of_hom x.iso.hom)
  · intro x y φ
    apply ULift.ext
    exact Subsingleton.elim _ _

/-- Over a discrete base every isomorphism is an identity. -/
theorem isosCatEnds_snd_isosCatRefl_of_discrete (S₀ : Cᵒᵖ ⥤ Type v) :
    (S₀ ⋙ typeToCat).isosCatEnds ≫ prod.snd ≫ (S₀ ⋙ typeToCat).isosCatRefl = 𝟙 _ := by
  rw [← Category.assoc, isosCatEnds_snd]
  refine NatTrans.ext (funext fun T => Cat.ext ?_)
  fapply Functor.ext
  · rintro ⟨a, b, α⟩
    obtain rfl : a = b := Discrete.ext (Discrete.eq_of_hom α.hom)
    obtain rfl : α = Iso.refl a := Iso.ext rfl
    rfl
  · intro x y φ
    apply CategoricalPullback.hom_ext <;>
    · apply ULift.ext
      exact Subsingleton.elim _ _

variable {X Y S : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ S) (g : Y ⟶ S)

/-- The isomorphism `f x ≅ g y` carried by a point of `X ×_S Y`. -/
noncomputable def fiberProductIso : fiberProduct f g ⟶ S.isosCat :=
  pullback.fst _ _

/-- The isomorphism of a point of `X ×_S Y` goes from `f x` to `g y`. -/
@[reassoc]
theorem fiberProductIso_isosCatEnds :
    fiberProductIso f g ≫ S.isosCatEnds =
      prod.lift (fiberProductFst f g ≫ f) (fiberProductSnd f g ≫ g) := by
  have h := pullback.condition (f := S.isosCatEnds) (g := prod.map f g)
  apply prod.hom_ext
  · rw [prod.lift_fst, fiberProductIso, h, Category.assoc, prod.map_fst, fiberProductFst,
      Category.assoc]
  · rw [prod.lift_snd, fiberProductIso, h, Category.assoc, prod.map_snd, fiberProductSnd,
      Category.assoc]

/-- A map into `X ×_S Y` from `a`, `b` and an isomorphism `c` from `f ∘ a` to `g ∘ b`. -/
noncomputable def fiberProductLift {Z : Cᵒᵖ ⥤ Cat.{v, v}} (a : Z ⟶ X) (b : Z ⟶ Y)
    (c : Z ⟶ S.isosCat) (hc : c ≫ S.isosCatEnds = prod.lift (a ≫ f) (b ≫ g)) :
    Z ⟶ fiberProduct f g :=
  pullback.lift c (prod.lift a b) (by rw [hc]; apply prod.hom_ext <;> simp only [prod.lift_map])

section Lift

variable {f g} {Z : Cᵒᵖ ⥤ Cat.{v, v}} (a : Z ⟶ X) (b : Z ⟶ Y) (c : Z ⟶ S.isosCat)
  (hc : c ≫ S.isosCatEnds = prod.lift (a ≫ f) (b ≫ g))

@[reassoc (attr := simp)]
theorem fiberProductLift_fst : fiberProductLift f g a b c hc ≫ fiberProductFst f g = a := by
  rw [fiberProductLift, fiberProductFst, pullback.lift_snd_assoc, prod.lift_fst]

@[reassoc (attr := simp)]
theorem fiberProductLift_snd : fiberProductLift f g a b c hc ≫ fiberProductSnd f g = b := by
  rw [fiberProductLift, fiberProductSnd, pullback.lift_snd_assoc, prod.lift_snd]

@[reassoc (attr := simp)]
theorem fiberProductLift_iso : fiberProductLift f g a b c hc ≫ fiberProductIso f g = c := by
  rw [fiberProductLift, fiberProductIso, pullback.lift_fst]

end Lift

/-- Maps into `X ×_S Y` agreeing on both projections and on the isomorphism are equal. -/
theorem fiberProduct_hom_ext {Z : Cᵒᵖ ⥤ Cat.{v, v}} {l l' : Z ⟶ fiberProduct f g}
    (h₁ : l ≫ fiberProductFst f g = l' ≫ fiberProductFst f g)
    (h₂ : l ≫ fiberProductSnd f g = l' ≫ fiberProductSnd f g)
    (h₃ : l ≫ fiberProductIso f g = l' ≫ fiberProductIso f g) : l = l' :=
  pullback.hom_ext h₃ (prod.hom_ext (by simpa only [fiberProductFst, Category.assoc] using h₁)
    (by simpa only [fiberProductSnd, Category.assoc] using h₂))

/-- Over a discrete base (a diamond) the 2-fibre product square commutes strictly.
Catalogue: nt-def-universally-locally-acyclic-ula-complex. -/
theorem fiberProduct_comm_of_discrete {S₀ : Cᵒᵖ ⥤ Type v} (f : X ⟶ S₀ ⋙ typeToCat)
    (g : Y ⟶ S₀ ⋙ typeToCat) : fiberProductFst f g ≫ f = fiberProductSnd f g ≫ g := by
  have h₁ := fiberProductIso_isosCatEnds f g =≫ prod.fst
  have h₂ := fiberProductIso_isosCatEnds f g =≫ prod.snd
  simp only [Category.assoc, prod.lift_fst, prod.lift_snd] at h₁ h₂
  rw [← h₁, ← h₂, isosCatEnds_fst_eq_snd_of_discrete]

/-- Universal property of the 2-fibre product: a pair `a : Z → X`, `b : Z → Y` with an
isomorphism `c` from `f ∘ a` to `g ∘ b` (not an equality) factors through `X ×_S Y`. Fails for the
strict pullback, which needs `f ∘ a = g ∘ b`.
Catalogue: nt-def-universally-locally-acyclic-ula-complex. -/
theorem exists_fiberProduct_lift {Z : Cᵒᵖ ⥤ Cat.{v, v}} (a : Z ⟶ X) (b : Z ⟶ Y)
    (c : Z ⟶ S.isosCat) (hc : c ≫ S.isosCatEnds = prod.lift (a ≫ f) (b ≫ g)) :
    ∃ l : Z ⟶ fiberProduct f g, l ≫ fiberProductFst f g = a ∧ l ≫ fiberProductSnd f g = b :=
  ⟨fiberProductLift f g a b c hc, by simp only [fiberProductLift_fst],
    by simp only [fiberProductLift_snd]⟩

/-- Over a discrete base the isomorphism of a point `(x, y, α)` of `X ×_S Y` is the
identity of `g y`. -/
theorem fiberProductIso_eq_of_discrete {S₀ : Cᵒᵖ ⥤ Type v} (f : X ⟶ S₀ ⋙ typeToCat)
    (g : Y ⟶ S₀ ⋙ typeToCat) :
    fiberProductIso f g = fiberProductSnd f g ≫ g ≫ (S₀ ⋙ typeToCat).isosCatRefl := by
  have h₂ := fiberProductIso_isosCatEnds f g =≫ prod.snd
  rw [Category.assoc, prod.lift_snd] at h₂
  conv_lhs => rw [← Category.comp_id (fiberProductIso f g),
    ← isosCatEnds_snd_isosCatRefl_of_discrete]
  rw [reassoc_of% h₂]

/-- Over a discrete base, the base change of `f` along the identity is `X`. -/
noncomputable def fiberProductIdIso {S₀ : Cᵒᵖ ⥤ Type v} (f : X ⟶ S₀ ⋙ typeToCat) :
    fiberProduct f (𝟙 (S₀ ⋙ typeToCat)) ≅ X where
  hom := fiberProductFst f (𝟙 _)
  inv := fiberProductLift f (𝟙 _) (𝟙 X) f (f ≫ (S₀ ⋙ typeToCat).isosCatRefl) (by
    rw [Category.assoc, isosCatRefl_isosCatEnds, prod.comp_lift, Category.comp_id,
      Category.id_comp])
  hom_inv_id := by
    apply fiberProduct_hom_ext
    · rw [Category.assoc, fiberProductLift_fst, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, fiberProductLift_snd, Category.id_comp, fiberProduct_comm_of_discrete,
        Category.comp_id]
    · rw [Category.assoc, fiberProductLift_iso, Category.id_comp, ← Category.assoc,
        fiberProduct_comm_of_discrete, fiberProductIso_eq_of_discrete, Category.assoc]
  inv_hom_id := fiberProductLift_fst ..

/-- For `k : Z → Y` into a discrete `Y` and `g : Y → S`, `X ×_S Z ≅ (X ×_S Y) ×_Y Z`. -/
noncomputable def fiberProductCompIso {Y₀ : Cᵒᵖ ⥤ Type v} {Z : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ S)
    (g : Y₀ ⋙ typeToCat ⟶ S) (k : Z ⟶ Y₀ ⋙ typeToCat) :
    fiberProduct f (k ≫ g) ≅ fiberProduct (fiberProductSnd f g) k where
  hom := fiberProductLift _ k
    (fiberProductLift f g (fiberProductFst f (k ≫ g)) (fiberProductSnd f (k ≫ g) ≫ k)
      (fiberProductIso f (k ≫ g)) (by rw [fiberProductIso_isosCatEnds, Category.assoc]))
    (fiberProductSnd f (k ≫ g)) (fiberProductSnd f (k ≫ g) ≫ k ≫ (Y₀ ⋙ typeToCat).isosCatRefl)
    (by rw [Category.assoc, Category.assoc, isosCatRefl_isosCatEnds, fiberProductLift_snd,
      ← Category.assoc, prod.comp_lift, Category.comp_id])
  inv := fiberProductLift f (k ≫ g) (fiberProductFst _ k ≫ fiberProductFst f g)
    (fiberProductSnd _ k) (fiberProductFst _ k ≫ fiberProductIso f g) (by
      simp only [Category.assoc]
      rw [fiberProductIso_isosCatEnds, prod.comp_lift,
        reassoc_of% (fiberProduct_comm_of_discrete (fiberProductSnd f g) k)])
  hom_inv_id := by
    apply fiberProduct_hom_ext
    · simp only [Category.assoc, Category.id_comp, fiberProductLift_fst,
        fiberProductLift_fst_assoc]
    · simp only [Category.assoc, Category.id_comp, fiberProductLift_snd]
    · simp only [Category.assoc, Category.id_comp, fiberProductLift_iso,
        fiberProductLift_fst_assoc]
  inv_hom_id := by
    apply fiberProduct_hom_ext
    · simp only [Category.assoc, Category.id_comp, fiberProductLift_fst]
      apply fiberProduct_hom_ext
      · simp only [Category.assoc, fiberProductLift_fst]
      · simp only [Category.assoc, fiberProductLift_snd, fiberProductLift_snd_assoc]
        exact (fiberProduct_comm_of_discrete _ k).symm
      · simp only [Category.assoc, fiberProductLift_iso]
    · simp only [Category.assoc, Category.id_comp, fiberProductLift_snd]
    · simp only [Category.assoc, Category.id_comp, fiberProductLift_iso,
        fiberProductLift_snd_assoc]
      exact (fiberProductIso_eq_of_discrete _ k).symm

end CategoryTheory.Functor

namespace AlgebraicGeometry.Perfectoid.PerfdData

variable {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, w} C} {sm : CohomologicalSmoothness C}
  {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂} [∀ X, Category.{v₂} (D X)] {T : P.SheafTheory sm D}

section Verdier

variable {X S : Cᵒᵖ ⥤ Cat.{v, v}} [MonoidalCategory (D X)] [MonoidalClosed (D X)]
  [MonoidalCategory (D S)] (lowerShriek : D X ⥤ D S) [lowerShriek.IsLeftAdjoint]

/-- `D_{X/S}(Λ) ≅ Rf^!Λ`: the dual of the unit is the relative dualizing complex.
Catalogue: nt-def-relative-verdier-duality. -/
theorem nonempty_relativeVerdierDual_unit_iso :
    Nonempty ((relativeVerdierDual (D := D) lowerShriek).obj (op (𝟙_ (D X))) ≅
      lowerShriek.rightAdjoint.obj (𝟙_ (D S))) :=
  ⟨(MonoidalClosed.unitNatIso.app _).symm⟩

/-- Duality adjunction: `Hom(B, D_{X/S}(A)) ≃ Hom(Rf_!(A ⊗ B), Λ)`.
Catalogue: nt-def-relative-verdier-duality. -/
theorem nonempty_hom_relativeVerdierDual_equiv (A B : D X) :
    Nonempty ((B ⟶ (relativeVerdierDual (D := D) lowerShriek).obj (op A)) ≃
      (lowerShriek.obj (A ⊗ B) ⟶ 𝟙_ (D S))) :=
  ⟨((ihom.adjunction A).homEquiv B _).symm.trans
    ((Adjunction.ofIsLeftAdjoint lowerShriek).homEquiv _ _).symm⟩

end Verdier

end AlgebraicGeometry.Perfectoid.PerfdData

namespace AlgebraicGeometry.Perfectoid.PerfdData.LocalAcyclicityData

namespace EmptySite

/-- The empty site: no perfectoid spaces at all. -/
def laEmptyData : PerfdData.{0, 0, 0} (Discrete PEmpty.{1}) where
  space := (Functor.const _).obj (TopCat.of PEmpty)
  ring := (Functor.const _).obj (CommRingCat.of PUnit)
  IsAffinoid _ := True
  openImmersion := ⊤
  isOpenEmbedding {X} := isEmptyElim X.as
  compactSpace {X} := isEmptyElim X.as
  exists_point {X} := isEmptyElim X.as

/-- Cohomological smoothness on the empty site: every map is smooth. -/
def laAllSmooth : CohomologicalSmoothness (Discrete PEmpty.{1}) where
  IsSmooth _ := True
  isSmooth_of_isIso _ := trivial
  isSmooth_comp _ _ _ _ := trivial
  isSmooth_pullback_snd _ _ _ := trivial

/-- The constant coefficient system `D X = ℤ` (discrete, multiplicative) on the empty site, with
every functor the identity. -/
def laConstSheafTheory :
    laEmptyData.SheafTheory laAllSmooth fun _ => Discrete (Multiplicative ℤ) where
  pullback _ := 𝟭 _
  pullbackId _ := Iso.refl _
  pullbackComp _ _ := (Functor.leftUnitor _).symm
  pushforward _ := 𝟭 _
  adj _ := Adjunction.id
  extZero _ _ := 𝟭 _
  extZeroAdj _ _ := Adjunction.id
  supported _ := (Functor.const _).obj (𝟭 _)
  supportedIso _ := (Functor.leftUnitor _).symm
  supported_map _ := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Iso.symm_hom, Adjunction.id_counit,
      Category.comp_id, Category.id_comp]
  shriek _ _ := 𝟭 _
  shriekComp _ _ _ _ _ _ _ := (Functor.leftUnitor _).symm

end EmptySite

end AlgebraicGeometry.Perfectoid.PerfdData.LocalAcyclicityData
