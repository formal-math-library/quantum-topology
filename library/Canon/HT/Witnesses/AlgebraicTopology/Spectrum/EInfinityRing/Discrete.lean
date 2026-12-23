import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Discrete
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.SingleHomology

universe u

open CategoryTheory Limits Pretriangulated

namespace HT.Witnesses.AlgebraicTopology.Spectrum.EInfinityRing.Discrete

noncomputable section

/-- `ℤ`-modules. -/
abbrev Zm := ModuleCat.{0} ℤ

/-- Cochain complexes of `ℤ`-modules. -/
abbrev Kx := CochainComplex Zm ℤ

/-- `π̂_k = H^{-k}`, read in abelian groups. -/
def naive (k : ℤ) : Kx ⥤ AddCommGrpCat.{0} :=
  HomologicalComplex.homologyFunctor Zm (ComplexShape.up ℤ) (-k) ⋙ forget₂ Zm AddCommGrpCat

instance (k : ℤ) : (naive k).Additive := by
  dsimp [naive]; infer_instance

/-- `H^{-k}(X[-1]) ≅ H^{-(1+k)}(X)`. -/
def naiveLoop (k : ℤ) : shiftFunctor Kx (-1 : ℤ) ⋙ naive k ≅ naive (1 + k) :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
    (CochainComplex.ShiftSequence.shiftIso Zm (-1) (-k) (-(1 + k)) (by ring)) _

/-- The shift adjunction `[1] ⊣ [-1]`. -/
def shiftAdj : shiftFunctor Kx (1 : ℤ) ⊣ shiftFunctor Kx (-1 : ℤ) :=
  (shiftEquiv Kx (1 : ℤ)).toAdjunction

/-- The integers as a `ℤ`-module. -/
abbrev Zint : Zm := ModuleCat.of ℤ ℤ

/-- The free spectrum `F_m Sⁿ = ℤ[n - m]`, i.e. `ℤ` in cohomological degree `m - n`. -/
def free (m n : ℕ) : Kx :=
  (HomologicalComplex.single Zm (ComplexShape.up ℤ) (-((n : ℤ) - m))).obj Zint

/-- The generator `1 ∈ H^{m-n}(ℤ[n - m]) ≅ ℤ`. -/
def freeGen (m n : ℕ) : (naive ((n : ℤ) - m)).obj (free m n) :=
  (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) (-((n : ℤ) - m)) Zint).inv
    (1 : ℤ)

/-- The class of a map `ℤ[n - m] → X`. -/
def freeClass (m n : ℕ) (X : Kx) (f : free m n ⟶ X) : (naive ((n : ℤ) - m)).obj X :=
  (naive ((n : ℤ) - m)).map f (freeGen m n)

theorem freeClass_surjective (m n : ℕ) (X : Kx) : Function.Surjective (freeClass m n X) := by
  intro x
  set d : ℤ := -((n : ℤ) - m)
  obtain ⟨c, rfl⟩ : ∃ c, X.homologyπ d c = x :=
    (ModuleCat.epi_iff_surjective (X.homologyπ d)).1 inferInstance x
  let g : Zint ⟶ X.cycles d := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ c)
  let φ : Zint ⟶ X.X d := g ≫ X.iCycles d
  have hφ : ∀ j, (ComplexShape.up ℤ).Rel d j → φ ≫ X.d d j = 0 := fun j _ => by
    simp [φ]
  refine ⟨HomologicalComplex.mkHomFromSingle φ hφ, ?_⟩
  have key : (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) d Zint).inv ≫
      HomologicalComplex.homologyMap (HomologicalComplex.mkHomFromSingle φ hφ) d =
        g ≫ X.homologyπ d := by
    rw [← HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ, Category.assoc,
      HomologicalComplex.homologyπ_naturality, ← Category.assoc]
    congr 1
    rw [← cancel_mono (X.iCycles d), Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles_assoc,
      HomologicalComplex.mkHomFromSingle_f, Iso.inv_hom_id_assoc]
  have := congrArg (fun h => h.hom (1 : ℤ)) key
  change ModuleCat.Hom.hom (HomologicalComplex.homologyMap
      (HomologicalComplex.mkHomFromSingle φ hφ) d)
    ((HomologicalComplex.singleObjHomologySelfIso _ d Zint).inv.hom 1) = (X.homologyπ d).hom c
  refine this.trans ?_
  rw [ModuleCat.hom_comp, LinearMap.comp_apply]
  congr 1
  exact LinearMap.toSpanSingleton_apply_one ℤ _ c

/-- The mapping cone `C(f)`, functorial on commutative squares. -/
def cone : Arrow Kx ⥤ Kx where
  obj f := CochainComplex.mappingCone f.hom
  map φ := CochainComplex.mappingCone.map _ _ φ.left φ.right φ.w.symm
  map_id f := CochainComplex.mappingCone.map_id f.hom
  map_comp φ ψ := CochainComplex.mappingCone.map_comp _ _ _ _ _ φ.w.symm _ _ ψ.w.symm

/-- `Y → C(f)`. -/
def coneIncl : Arrow.rightFunc ⟶ cone where
  app f := CochainComplex.mappingCone.inr f.hom
  naturality _ _ φ :=
    (CochainComplex.mappingCone.triangleMap _ _ φ.left φ.right φ.w.symm).comm₂.symm

/-- `C(f) → X[1]`. -/
def coneProj : cone ⟶ Arrow.leftFunc ⋙ shiftFunctor Kx (1 : ℤ) where
  app f := (CochainComplex.mappingCone.triangle f.hom).mor₃
  naturality _ _ φ :=
    (CochainComplex.mappingCone.triangleMap _ _ φ.left φ.right φ.w.symm).comm₃.symm

/-- `-1` as an automorphism. -/
def negOneIso {A : AddCommGrpCat.{0}} : A ≅ A where
  hom := -𝟙 A
  inv := -𝟙 A

theorem exact_neg₁ {A B E : AddCommGrpCat.{0}} (u : A ⟶ B) (v : B ⟶ E)
    (h : (ComposableArrows.mk₂ u v).Exact) : (ComposableArrows.mk₂ (-u) v).Exact :=
  ComposableArrows.exact_of_iso (ComposableArrows.isoMk₂ (f := ComposableArrows.mk₂ u v)
    (g := ComposableArrows.mk₂ (-u) v) negOneIso (Iso.refl _) (Iso.refl _)
    (by change u ≫ 𝟙 B = (-𝟙 A) ≫ (-u); simp)
    (by change v ≫ 𝟙 E = 𝟙 B ≫ v; simp)) h

theorem exact_neg₂ {A B E : AddCommGrpCat.{0}} (u : A ⟶ B) (v : B ⟶ E)
    (h : (ComposableArrows.mk₂ u v).Exact) : (ComposableArrows.mk₂ u (-v)).Exact :=
  ComposableArrows.exact_of_iso (ComposableArrows.isoMk₂ (f := ComposableArrows.mk₂ u v)
    (g := ComposableArrows.mk₂ u (-v)) (Iso.refl _) (Iso.refl _) negOneIso
    (by change u ≫ 𝟙 B = 𝟙 A ≫ u; simp)
    (by change v ≫ (-𝟙 E) = 𝟙 B ≫ (-v); simp)) h

section Derived

variable [HasDerivedCategory.{u} Zm]

theorem exact_of_tri (T : Triangle (DerivedCategory Zm)) (hT : T ∈ distTriang _)
    {X Y Z : Kx} (a : X ⟶ Y) (b : Y ⟶ Z) (e₁ : T.obj₁ ≅ DerivedCategory.Q.obj X)
    (e₂ : T.obj₂ ≅ DerivedCategory.Q.obj Y) (e₃ : T.obj₃ ≅ DerivedCategory.Q.obj Z)
    (h₁ : T.mor₁ ≫ e₂.hom = e₁.hom ≫ DerivedCategory.Q.map a)
    (h₂ : T.mor₂ ≫ e₃.hom = e₂.hom ≫ DerivedCategory.Q.map b) (n : ℤ) :
    (ComposableArrows.mk₂ ((naive n).map a) ((naive n).map b)).Exact := by
  have h := (DerivedCategory.HomologySequence.exact₂ T hT (-n)).map (forget₂ Zm AddCommGrpCat)
  rw [ShortComplex.exact_iff_exact_toComposableArrows] at h
  let α : ∀ {W : DerivedCategory Zm} {V : Kx}, (W ≅ DerivedCategory.Q.obj V) →
      ((forget₂ Zm AddCommGrpCat).obj ((DerivedCategory.homologyFunctor Zm (-n)).obj W) ≅
        (naive n).obj V) := fun e =>
    (forget₂ Zm AddCommGrpCat).mapIso ((DerivedCategory.homologyFunctor Zm (-n)).mapIso e ≪≫
      (DerivedCategory.homologyFunctorFactors Zm (-n)).app _)
  refine ComposableArrows.exact_of_iso (ComposableArrows.isoMk₂ (α e₁) (α e₂) (α e₃) ?_ ?_) h
  · change (forget₂ Zm AddCommGrpCat).map ((DerivedCategory.homologyFunctor Zm (-n)).map T.mor₁) ≫
        (forget₂ Zm AddCommGrpCat).map ((DerivedCategory.homologyFunctor Zm (-n)).map e₂.hom ≫
          (DerivedCategory.homologyFunctorFactors Zm (-n)).hom.app Y) =
      (forget₂ Zm AddCommGrpCat).map ((DerivedCategory.homologyFunctor Zm (-n)).map e₁.hom ≫
          (DerivedCategory.homologyFunctorFactors Zm (-n)).hom.app X) ≫
        (forget₂ Zm AddCommGrpCat).map
          ((HomologicalComplex.homologyFunctor Zm (ComplexShape.up ℤ) (-n)).map a)
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    rw [← Category.assoc, ← Functor.map_comp, h₁, Functor.map_comp, Category.assoc,
      Category.assoc]
    congr 1
    exact (DerivedCategory.homologyFunctorFactors Zm (-n)).hom.naturality a
  · change (forget₂ Zm AddCommGrpCat).map ((DerivedCategory.homologyFunctor Zm (-n)).map T.mor₂) ≫
        (forget₂ Zm AddCommGrpCat).map ((DerivedCategory.homologyFunctor Zm (-n)).map e₃.hom ≫
          (DerivedCategory.homologyFunctorFactors Zm (-n)).hom.app Z) =
      (forget₂ Zm AddCommGrpCat).map ((DerivedCategory.homologyFunctor Zm (-n)).map e₂.hom ≫
          (DerivedCategory.homologyFunctorFactors Zm (-n)).hom.app Y) ≫
        (forget₂ Zm AddCommGrpCat).map
          ((HomologicalComplex.homologyFunctor Zm (ComplexShape.up ℤ) (-n)).map b)
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    rw [← Category.assoc, ← Functor.map_comp, h₂, Functor.map_comp, Category.assoc,
      Category.assoc]
    congr 1
    exact (DerivedCategory.homologyFunctorFactors Zm (-n)).hom.naturality b

/-- The connecting map `C(f) → X[1]`. -/
abbrev δc {X Y : Kx} (f : X ⟶ Y) : CochainComplex.mappingCone f ⟶ X⟦(1 : ℤ)⟧ :=
  (CochainComplex.mappingCone.triangle f).mor₃

theorem cone_exact₁ {X Y : Kx} (f : X ⟶ Y) (n : ℤ) :
    (ComposableArrows.mk₂ ((naive n).map f)
      ((naive n).map (CochainComplex.mappingCone.inr f))).Exact :=
  exact_of_tri _ (DerivedCategory.mappingCone_triangle_distinguished f) f _ (Iso.refl _)
    (Iso.refl _) (Iso.refl _)
    (by show DerivedCategory.Q.map f ≫ 𝟙 _ = 𝟙 _ ≫ DerivedCategory.Q.map f; simp)
    (by
      show DerivedCategory.Q.map (CochainComplex.mappingCone.inr f) ≫ 𝟙 _ =
        𝟙 _ ≫ DerivedCategory.Q.map (CochainComplex.mappingCone.inr f)
      simp) n

theorem cone_exact₂ {X Y : Kx} (f : X ⟶ Y) (n : ℤ) :
    (ComposableArrows.mk₂ ((naive n).map (CochainComplex.mappingCone.inr f))
      ((naive n).map (δc f))).Exact :=
  exact_of_tri _ (rot_of_distTriang _ (DerivedCategory.mappingCone_triangle_distinguished f)) _ _
    (Iso.refl _) (Iso.refl _) ((DerivedCategory.Q.commShiftIso (1 : ℤ)).app X).symm
    (by
      show DerivedCategory.Q.map (CochainComplex.mappingCone.inr f) ≫ 𝟙 _ =
        𝟙 _ ≫ DerivedCategory.Q.map (CochainComplex.mappingCone.inr f)
      simp)
    (by
      show (DerivedCategory.Q.map (δc f) ≫ (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app X) ≫
        (DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app X = 𝟙 _ ≫ DerivedCategory.Q.map (δc f)
      simp) n

theorem cone_exact₃ {X Y : Kx} (f : X ⟶ Y) (n : ℤ) :
    (ComposableArrows.mk₂ ((naive n).map (δc f)) ((naive n).map (f⟦(1 : ℤ)⟧'))).Exact := by
  have := exact_of_tri _ (rot_of_distTriang _ (rot_of_distTriang _
    (DerivedCategory.mappingCone_triangle_distinguished f))) (δc f) (-(f⟦(1 : ℤ)⟧'))
    (Iso.refl _) ((DerivedCategory.Q.commShiftIso (1 : ℤ)).app X).symm
    ((DerivedCategory.Q.commShiftIso (1 : ℤ)).app Y).symm
    (by
      show (DerivedCategory.Q.map (δc f) ≫ (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app X) ≫
        (DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app X = 𝟙 _ ≫ DerivedCategory.Q.map (δc f)
      simp)
    (by
      show (-(DerivedCategory.Q.map f)⟦(1 : ℤ)⟧') ≫
          (DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app Y =
        (DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app X ≫
          DerivedCategory.Q.map (-(f⟦(1 : ℤ)⟧'))
      simp [Functor.map_neg]) n
  have h := exact_neg₂ _ _ this
  rwa [Functor.map_neg, neg_neg] at h

theorem cone_exact {X Y : Kx} (f : X ⟶ Y) (n : ℤ) :
    (ComposableArrows.mk₄ ((naive n).map f) ((naive n).map (CochainComplex.mappingCone.inr f))
      ((naive n).map (δc f)) ((naive n).map (f⟦(1 : ℤ)⟧'))).Exact :=
  ComposableArrows.exact_of_δ₀ (cone_exact₁ f n)
    (ComposableArrows.exact_of_δ₀ (cone_exact₂ f n) (cone_exact₃ f n))

end Derived

/-- The homotopy fibre `F(f) = C(f)[-1]`. -/
abbrev fiber : Arrow Kx ⥤ Kx := cone ⋙ shiftFunctor Kx (-1 : ℤ)

/-- `ΩY → F(f)`, minus `Ω` of `Y → C(f)` (the sign of Schwede's Proposition 2.17). -/
def fiberIncl : Arrow.rightFunc ⋙ shiftFunctor Kx (-1 : ℤ) ⟶ fiber :=
  -Functor.whiskerRight coneIncl (shiftFunctor Kx (-1 : ℤ))

/-- `F(f) = C(f)[-1] → X[1][-1] ≅ X`. -/
def fiberProj : fiber ⟶ Arrow.leftFunc :=
  Functor.whiskerRight coneProj (shiftFunctor Kx (-1 : ℤ)) ≫ (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft Arrow.leftFunc (shiftEquiv Kx (1 : ℤ)).unitIso.inv ≫
      (Functor.rightUnitor _).hom

/-- `X[1][-1] → X`. -/
def uinv (X : Kx) : (shiftFunctor Kx (-1 : ℤ)).obj ((shiftFunctor Kx (1 : ℤ)).obj X) ⟶ X :=
  (shiftEquiv Kx (1 : ℤ)).unitIso.inv.app X

theorem fiberProj_app {X Y : Kx} (f : X ⟶ Y) :
    fiberProj.app (Arrow.mk f) = (δc f)⟦(-1 : ℤ)⟧' ≫ uinv X := by
  simp [fiberProj, coneProj, uinv]; rfl

theorem fiberProj_app' (f : Arrow Kx) :
    fiberProj.app f = (shiftFunctor Kx (-1 : ℤ)).map (coneProj.app f) ≫ uinv f.left := by
  simp [fiberProj, uinv]; rfl

theorem unit_helper {A B : Kx}
    (g : A ⟶ (shiftFunctor Kx (-1 : ℤ)).obj ((shiftFunctor Kx (1 : ℤ)).obj B)) :
    g = (g ≫ uinv B) ≫ (shiftEquiv Kx (1 : ℤ)).unitIso.hom.app B := by
  rw [Category.assoc, uinv]
  exact (Category.comp_id g).symm.trans
    (congrArg (g ≫ ·) (Iso.inv_hom_id_app (shiftEquiv Kx (1 : ℤ)).unitIso B).symm)

theorem fiberIncl_app {X Y : Kx} (f : X ⟶ Y) : fiberIncl.app (Arrow.mk f) =
    -(CochainComplex.mappingCone.inr f)⟦(-1 : ℤ)⟧' := by
  simp [fiberIncl, coneIncl]; rfl

theorem sqProj {X Y : Kx} (f : X ⟶ Y) (k : ℤ) :
    (naive (1 + k)).map (δc f) ≫ (naiveLoop k).inv.app _ ≫ (naive k).map (uinv X) =
      (naiveLoop k).inv.app _ ≫ (naive k).map (fiberProj.app (Arrow.mk f)) := by
  rw [fiberProj_app]
  change (naive (1 + k)).map (δc f) ≫ (naiveLoop k).inv.app _ ≫ (naive k).map (uinv X) =
    (naiveLoop k).inv.app (CochainComplex.mappingCone f) ≫
      (naive k).map ((shiftFunctor Kx (-1 : ℤ)).map (δc f) ≫ uinv X)
  rw [Functor.map_comp, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (naive k).map (uinv X)) ((naiveLoop k).inv.naturality (δc f))

theorem sqIncl {X Y : Kx} (f : X ⟶ Y) (k : ℤ) :
    (-(naive (1 + k)).map (CochainComplex.mappingCone.inr f)) ≫ (naiveLoop k).inv.app _ =
      (naiveLoop k).inv.app Y ≫ (naive k).map (fiberIncl.app (Arrow.mk f)) := by
  rw [fiberIncl_app]
  change _ = (naiveLoop k).inv.app Y ≫
    (naive k).map (-(shiftFunctor Kx (-1 : ℤ)).map (CochainComplex.mappingCone.inr f))
  rw [Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg]
  exact congrArg Neg.neg ((naiveLoop k).inv.naturality (CochainComplex.mappingCone.inr f))

theorem sqShift {X Y : Kx} (f : X ⟶ Y) (k : ℤ) :
    (naive (1 + k)).map (f⟦(1 : ℤ)⟧') ≫ (naiveLoop k).inv.app _ ≫ (naive k).map (uinv Y) =
      ((naiveLoop k).inv.app _ ≫ (naive k).map (uinv X)) ≫ (naive k).map f := by
  rw [← Category.assoc, (naiveLoop k).inv.naturality (f⟦(1 : ℤ)⟧'), Category.assoc,
    Category.assoc]
  refine congrArg ((naiveLoop k).inv.app _ ≫ ·) ?_
  rw [Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (naive k).map ((shiftEquiv Kx (1 : ℤ)).unitIso.inv.naturality f)

/-- `H^{-k}(X) ≅ H^{-(1+k)}(X[1])`. -/
def shiftHomIso (k : ℤ) (X : Kx) : (naive (1 + k)).obj ((shiftFunctor Kx (1 : ℤ)).obj X) ≅
    (naive k).obj X :=
  ((naiveLoop k).app _).symm ≪≫ (naive k).mapIso ((shiftEquiv Kx (1 : ℤ)).unitIso.app X).symm

theorem fiber_exact {X Y : Kx} (f : X ⟶ Y) (k : ℤ) :
    (ComposableArrows.mk₄ ((naive (1 + k)).map (fiberProj.app (Arrow.mk f)))
      ((naive (1 + k)).map f)
      ((naiveLoop k).inv.app Y ≫ (naive k).map (fiberIncl.app (Arrow.mk f)))
      ((naive k).map (fiberProj.app (Arrow.mk f)))).Exact := by
  let _ := HasDerivedCategory.standard Zm
  have hA : (ComposableArrows.mk₂ ((naive (1 + k)).map (fiberProj.app (Arrow.mk f)))
      ((naive (1 + k)).map f)).Exact :=
    ComposableArrows.exact_of_iso (ComposableArrows.isoMk₂
      (f := ComposableArrows.mk₂ ((naive (1 + (1 + k))).map (δc f))
        ((naive (1 + (1 + k))).map (f⟦(1 : ℤ)⟧')))
      ((naiveLoop (1 + k)).app _).symm (shiftHomIso (1 + k) X) (shiftHomIso (1 + k) Y)
      (sqProj f (1 + k)) (sqShift f (1 + k))) (cone_exact₃ f _)
  have hB : (ComposableArrows.mk₂ ((naive (1 + k)).map f)
      ((naiveLoop k).inv.app Y ≫ (naive k).map (fiberIncl.app (Arrow.mk f)))).Exact :=
    ComposableArrows.exact_of_iso (ComposableArrows.isoMk₂
      (f := ComposableArrows.mk₂ ((naive (1 + k)).map f)
        (-(naive (1 + k)).map (CochainComplex.mappingCone.inr f)))
      (Iso.refl _) (Iso.refl _) ((naiveLoop k).app _).symm
      (by change (naive (1 + k)).map f ≫ 𝟙 _ = 𝟙 _ ≫ (naive (1 + k)).map f; simp)
      ((sqIncl f k).trans (Category.id_comp _).symm)) (exact_neg₂ _ _ (cone_exact₁ f _))
  have hC : (ComposableArrows.mk₂
      ((naiveLoop k).inv.app Y ≫ (naive k).map (fiberIncl.app (Arrow.mk f)))
      ((naive k).map (fiberProj.app (Arrow.mk f)))).Exact :=
    ComposableArrows.exact_of_iso (ComposableArrows.isoMk₂
      (f := ComposableArrows.mk₂ (-(naive (1 + k)).map (CochainComplex.mappingCone.inr f))
        ((naive (1 + k)).map (δc f)))
      (Iso.refl _) ((naiveLoop k).app _).symm (shiftHomIso k X)
      ((sqIncl f k).trans (Category.id_comp _).symm) (sqProj f k))
      (exact_neg₁ _ _ (cone_exact₂ f _))
  exact ComposableArrows.exact_of_δ₀ hA (ComposableArrows.exact_of_δ₀ hB hC)

theorem cone_map_quasiIso {f g : Arrow Kx} (φ : f ⟶ g) (h₁ : QuasiIso φ.left)
    (h₂ : QuasiIso φ.right) : QuasiIso (cone.map φ) := by
  let _ := HasDerivedCategory.standard Zm
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact isIso₃_of_isIso₁₂ (DerivedCategory.Q.mapTriangle.map
      (CochainComplex.mappingCone.triangleMap _ _ φ.left φ.right φ.w.symm))
    (DerivedCategory.mappingCone_triangle_distinguished _)
    (DerivedCategory.mappingCone_triangle_distinguished _)
    (by change IsIso (DerivedCategory.Q.map φ.left); infer_instance)
    (by change IsIso (DerivedCategory.Q.map φ.right); infer_instance)

/-- The `HZ`-module setting: cochain complexes of `ℤ`-modules, quasi-isomorphisms, `π̂_k = H^{-k}`,
`S¹ ∧ − = [1]`, `Ω = [-1]`, every complex an Ω-spectrum, `Q = 𝟭`, `F_m Sⁿ = ℤ[n - m]`, the
sphere `ℤ[0]`, mapping cones and fibres `C(f)[-1]`. -/
def chainSetting : SymmetricSpectrum.HomotopySetting.{0} Kx where
  naive := naive
  stableEquivalence := HomologicalComplex.quasiIso Zm (ComplexShape.up ℤ)
  IsOmegaSpectrum _ := True
  hasTwoOutOfThreeProperty := inferInstance
  stableEquivalence_of_isIso_naive f hf := by
    rw [HomologicalComplex.mem_quasiIso_iff, quasiIso_iff]
    intro i
    obtain ⟨j, rfl⟩ : ∃ j, i = -j := ⟨-i, by simp⟩
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have : IsIso ((forget₂ Zm AddCommGrpCat).map (HomologicalComplex.homologyMap f (-j))) :=
      hf j
    exact isIso_of_reflects_iso _ (forget₂ Zm AddCommGrpCat)
  Q := 𝟭 _
  η := 𝟙 _
  isOmegaSpectrum_Q _ := trivial
  stableEquivalence_η X := by
    rw [HomologicalComplex.mem_quasiIso_iff]
    change QuasiIso (𝟙 X)
    infer_instance
  stableEquivalence_Q _ hf := hf
  isIso_naive k _ _ f hf _ _ := by
    rw [HomologicalComplex.mem_quasiIso_iff] at hf
    change IsIso ((forget₂ Zm AddCommGrpCat).map (HomologicalComplex.homologyMap f (-k)))
    infer_instance
  susp := shiftFunctor Kx (1 : ℤ)
  loop := shiftFunctor Kx (-1 : ℤ)
  adj := shiftAdj
  stableEquivalence_susp f hf := by
    rw [HomologicalComplex.mem_quasiIso_iff] at hf ⊢
    exact (CochainComplex.quasiIso_shift_iff f 1).2 hf
  stableEquivalence_loop f hf := by
    rw [HomologicalComplex.mem_quasiIso_iff] at hf ⊢
    exact (CochainComplex.quasiIso_shift_iff f (-1)).2 hf
  stableEquivalence_unit X := by
    rw [HomologicalComplex.mem_quasiIso_iff]
    change QuasiIso ((shiftEquiv Kx (1 : ℤ)).unitIso.hom.app X)
    infer_instance
  isOmegaSpectrum_loop _ := trivial
  naiveSusp k := Functor.whiskerRight shiftAdj.unit (naive k) ≫ (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (shiftFunctor Kx (1 : ℤ)) (naiveLoop k).hom
  naiveLoop := naiveLoop
  naiveSusp_comp_naiveLoop_inv_app k X := by simp
  free := free
  freeClass := freeClass
  freeClass_comp m n X Y f g := by simp [freeClass]
  freeClass_surjective m n X _ := freeClass_surjective m n X
  sphere := free 0 0
  sphereIso := Iso.refl _
  fiber := fiber
  fiberIncl := fiberIncl
  fiberProj := fiberProj
  exact_naive_fiber k _ _ f := fiber_exact f k
  stableEquivalence_fiber_map φ h₁ h₂ := by
    rw [HomologicalComplex.mem_quasiIso_iff] at h₁ h₂ ⊢
    exact (CochainComplex.quasiIso_shift_iff _ (-1)).2 (cone_map_quasiIso φ h₁ h₂)
  isOmegaSpectrum_fiber _ _ := trivial
  cone := cone
  coneIncl := coneIncl
  coneProj := coneProj
  exact_naive_cone k _ _ f := by
    let _ := HasDerivedCategory.standard Zm
    exact cone_exact f k
  stableEquivalence_cone_map φ h₁ h₂ := by
    rw [HomologicalComplex.mem_quasiIso_iff] at h₁ h₂ ⊢
    exact cone_map_quasiIso φ h₁ h₂
  fiberToLoopCone := 𝟙 _
  stableEquivalence_fiberToLoopCone f := by
    rw [HomologicalComplex.mem_quasiIso_iff]
    change QuasiIso (𝟙 _)
    infer_instance
  map_fiberIncl_comp_fiberToLoopCone k f := by
    change (naive k).map (fiberIncl.app f ≫ 𝟙 _) =
      -(naive k).map ((shiftFunctor Kx (-1 : ℤ)).map (coneIncl.app f))
    simp [fiberIncl]
  map_fiberToLoopCone_comp_loop_map_coneProj k f := by
    change (naive k).map (𝟙 _ ≫ (shiftFunctor Kx (-1 : ℤ)).map (coneProj.app f)) =
      (naive k).map (fiberProj.app f ≫ shiftAdj.unit.app f.left)
    congr 1
    rw [fiberProj_app', Category.id_comp]
    exact unit_helper _

/-- Cochain complexes with morphisms lifted to `Type 1` (the homs of `D(ℤ)`). -/
abbrev Cx := ULiftHom.{1} Kx

/-- `Cx ⥤ Kx`. -/
abbrev dn : Cx ⥤ Kx := ULiftHom.down

/-- `Kx ⥤ Cx`. -/
abbrev up : Kx ⥤ Cx := ULiftHom.up

/-- A functor of `Kx` read on `Cx`. -/
abbrev lift (F : Kx ⥤ Kx) : Cx ⥤ Cx := dn ⋙ F ⋙ up

/-- The shift adjunction on `Cx`. -/
def ulAdj : lift (shiftFunctor Kx (1 : ℤ)) ⊣ lift (shiftFunctor Kx (-1 : ℤ)) :=
  Adjunction.mkOfUnitCounit
    { unit := { app X := ⟨shiftAdj.unit.app X.objDown⟩
                naturality _ _ f := ULift.ext _ _ (shiftAdj.unit.naturality f.down) }
      counit := { app X := ⟨shiftAdj.counit.app X.objDown⟩
                  naturality _ _ f := ULift.ext _ _ (shiftAdj.counit.naturality f.down) }
      left_triangle := by
        ext X
        exact ULift.ext _ _ (shiftAdj.left_triangle_components X.objDown)
      right_triangle := by
        ext X
        exact ULift.ext _ _ (shiftAdj.right_triangle_components X.objDown) }

/-- `Arrow Cx ⥤ Arrow Kx`. -/
abbrev dnArrow : Arrow Cx ⥤ Arrow Kx := dn.mapArrow

/-- The `HZ`-module setting of `chainSetting` on `Cx` (morphisms lifted to `Type 1`). -/
def ulSetting : SymmetricSpectrum.HomotopySetting.{0} Cx where
  naive k := dn ⋙ naive k
  stableEquivalence := chainSetting.stableEquivalence.inverseImage dn
  IsOmegaSpectrum _ := True
  hasTwoOutOfThreeProperty := by
    have : chainSetting.stableEquivalence.HasTwoOutOfThreeProperty :=
      chainSetting.hasTwoOutOfThreeProperty
    infer_instance
  stableEquivalence_of_isIso_naive f hf := chainSetting.stableEquivalence_of_isIso_naive f.down hf
  Q := 𝟭 _
  η := 𝟙 _
  isOmegaSpectrum_Q _ := trivial
  stableEquivalence_η X := chainSetting.stableEquivalence_η X.objDown
  stableEquivalence_Q _ hf := hf
  isIso_naive k _ _ f hf _ _ := chainSetting.isIso_naive k f.down hf trivial trivial
  susp := lift (shiftFunctor Kx (1 : ℤ))
  loop := lift (shiftFunctor Kx (-1 : ℤ))
  adj := ulAdj
  stableEquivalence_susp f hf := chainSetting.stableEquivalence_susp f.down hf
  stableEquivalence_loop f hf := chainSetting.stableEquivalence_loop f.down hf
  stableEquivalence_unit X := chainSetting.stableEquivalence_unit X.objDown
  isOmegaSpectrum_loop _ := trivial
  naiveSusp k := { app X := (chainSetting.naiveSusp k).app X.objDown
                   naturality _ _ f := (chainSetting.naiveSusp k).naturality f.down }
  naiveLoop k := NatIso.ofComponents (fun X => (naiveLoop k).app X.objDown)
    (fun f => (naiveLoop k).hom.naturality f.down)
  naiveSusp_comp_naiveLoop_inv_app k X := chainSetting.naiveSusp_comp_naiveLoop_inv_app k X.objDown
  free m n := up.obj (free m n)
  freeClass m n X f := freeClass m n X.objDown f.down
  freeClass_comp m n _ _ f g := chainSetting.freeClass_comp m n f.down g.down
  freeClass_surjective m n X _ := by
    intro x
    obtain ⟨f, hf⟩ := freeClass_surjective m n X.objDown x
    exact ⟨⟨f⟩, hf⟩
  sphere := up.obj (free 0 0)
  sphereIso := Iso.refl _
  fiber := dnArrow ⋙ fiber ⋙ up
  fiberIncl := { app f := ⟨fiberIncl.app (dnArrow.obj f)⟩
                 naturality _ _ φ := ULift.ext _ _ (fiberIncl.naturality (dnArrow.map φ)) }
  fiberProj := { app f := ⟨fiberProj.app (dnArrow.obj f)⟩
                 naturality _ _ φ := ULift.ext _ _ (fiberProj.naturality (dnArrow.map φ)) }
  exact_naive_fiber k _ _ f := chainSetting.exact_naive_fiber k f.down
  stableEquivalence_fiber_map φ h₁ h₂ :=
    chainSetting.stableEquivalence_fiber_map (dnArrow.map φ) h₁ h₂
  isOmegaSpectrum_fiber _ _ := trivial
  cone := dnArrow ⋙ cone ⋙ up
  coneIncl := { app f := ⟨coneIncl.app (dnArrow.obj f)⟩
                naturality _ _ φ := ULift.ext _ _ (coneIncl.naturality (dnArrow.map φ)) }
  coneProj := { app f := ⟨coneProj.app (dnArrow.obj f)⟩
                naturality _ _ φ := ULift.ext _ _ (coneProj.naturality (dnArrow.map φ)) }
  exact_naive_cone k _ _ f := chainSetting.exact_naive_cone k f.down
  stableEquivalence_cone_map φ h₁ h₂ :=
    chainSetting.stableEquivalence_cone_map (dnArrow.map φ) h₁ h₂
  fiberToLoopCone := 𝟙 _
  stableEquivalence_fiberToLoopCone f :=
    chainSetting.stableEquivalence_fiberToLoopCone (dnArrow.obj f)
  map_fiberIncl_comp_fiberToLoopCone k f :=
    chainSetting.map_fiberIncl_comp_fiberToLoopCone k (dnArrow.obj f)
  map_fiberToLoopCone_comp_loop_map_coneProj k f :=
    chainSetting.map_fiberToLoopCone_comp_loop_map_coneProj k (dnArrow.obj f)

attribute [local instance] HasDerivedCategory.standard

/-- `D(ℤ)`, Mathlib's derived category of `ℤ`-modules (morphisms in `Type 1`). -/
abbrev Dz := DerivedCategory Zm

/-- `L : Cx ⥤ D(ℤ)`, the localization at the quasi-isomorphisms. -/
abbrev Lz : Cx ⥤ Dz := dn ⋙ DerivedCategory.Q

instance : Lz.IsLocalization ulSetting.stableEquivalence :=
  Functor.IsLocalization.of_equivalence_source DerivedCategory.Q
    (HomologicalComplex.quasiIso Zm (ComplexShape.up ℤ)) Lz ulSetting.stableEquivalence
    ULiftHom.equiv (fun _ _ _ hf => MorphismProperty.le_isoClosure _ _ hf)
    (fun _ _ f hf => Localization.inverts DerivedCategory.Q
      (HomologicalComplex.quasiIso Zm (ComplexShape.up ℤ)) f.down hf)
    (Iso.refl _)

/-- `L ⋙ (H^{-n} ⋙ forget₂) ≅ π_n`. -/
def liftIsoAux (n : ℤ) :
    Lz ⋙ (DerivedCategory.homologyFunctor Zm (-n) ⋙ forget₂ Zm AddCommGrpCat) ≅
      ulSetting.trueHomotopy n :=
  Functor.associator dn DerivedCategory.Q _ ≪≫ Functor.isoWhiskerLeft dn
    ((Functor.associator DerivedCategory.Q (DerivedCategory.homologyFunctor Zm (-n))
      (forget₂ Zm AddCommGrpCat)).symm ≪≫ Functor.isoWhiskerRight
        (DerivedCategory.homologyFunctorFactors Zm (-n)) (forget₂ Zm AddCommGrpCat))

instance (n : ℤ) : Localization.Lifting Lz ulSetting.stableEquivalence (ulSetting.trueHomotopy n)
    (DerivedCategory.homologyFunctor Zm (-n) ⋙ forget₂ Zm AddCommGrpCat) := ⟨liftIsoAux n⟩

/-- On `D(ℤ)` the true homotopy group `π_n` is `H^{-n}`. -/
def homIso (n : ℤ) : ulSetting.trueHomotopyLift Lz n ≅
    DerivedCategory.homologyFunctor Zm (-n) ⋙ forget₂ Zm AddCommGrpCat :=
  Localization.liftNatIso Lz ulSetting.stableEquivalence (ulSetting.trueHomotopy n)
    (ulSetting.trueHomotopy n) _ _ (Iso.refl _)

theorem isZero_lift_single (M : Zm) (n : ℤ) (hn : n ≠ 0) :
    IsZero ((ulSetting.trueHomotopyLift Lz n).obj
      (DerivedCategory.Q.obj ((HomologicalComplex.single Zm (ComplexShape.up ℤ) 0).obj M))) :=
  ((homIso n).app _).isZero_iff.2 (Functor.map_isZero (forget₂ Zm AddCommGrpCat)
    (((DerivedCategory.homologyFunctorFactors Zm (-n)).app _).isZero_iff.2
      (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 M (-n)
        (by omega))))

theorem isZero_lift_singleFunctor (M : Zm) (n : ℤ) (hn : n ≠ 0) :
    IsZero ((ulSetting.trueHomotopyLift Lz n).obj ((DerivedCategory.singleFunctor Zm 0).obj M)) :=
  (isZero_lift_single M n hn).of_iso
    ((ulSetting.trueHomotopyLift Lz n).mapIso ((DerivedCategory.singleFunctorIsoCompQ Zm 0).app M))

theorem isZero_of_forget {M : Zm} (h : IsZero ((forget₂ Zm AddCommGrpCat).obj M)) : IsZero M := by
  rw [IsZero.iff_id_eq_zero] at h ⊢
  apply (forget₂ Zm AddCommGrpCat).map_injective
  rw [CategoryTheory.Functor.map_id, Functor.map_zero]
  exact h

/-- An abelian group as a `ℤ`-module. -/
def toZm : AddCommGrpCat.{0} ⥤ Zm where
  obj A := ModuleCat.of ℤ A
  map f := ModuleCat.ofHom f.hom.toIntLinearMap

/-- `toZm` is fully faithful. -/
def toZmFullyFaithful : toZm.FullyFaithful where
  preimage g := AddCommGrpCat.ofHom g.hom.toAddMonoidHom

/-- The Eilenberg–MacLane functor `A ↦ A[0]` into `D(ℤ)`. -/
def emH : AddCommGrpCat.{0} ⥤ Dz := toZm ⋙ DerivedCategory.singleFunctor Zm 0

/-- `emH` is fully faithful. -/
def emHFullyFaithful : emH.FullyFaithful :=
  toZmFullyFaithful.comp (Functor.FullyFaithful.ofFullyFaithful _)

/-- `toZm ⋙ forget₂ ≅ 𝟭`. -/
def toZmForget : toZm ⋙ forget₂ Zm AddCommGrpCat ≅ 𝟭 _ :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- `π₀(HA) ≅ A`. -/
def emPi0Iso : emH ⋙ ulSetting.trueHomotopyLift Lz 0 ≅ 𝟭 _ :=
  Functor.isoWhiskerLeft emH (homIso 0) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft toZm ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.singleFunctorCompHomologyFunctorIso Zm 0) _ ≪≫
      Functor.leftUnitor _) ≪≫ toZmForget

/-- **Model.** The Eilenberg–MacLane embedding `A ↦ HA = A[0]` of abelian groups into the
`HZ`-module setting `ulSetting` (cochain complexes of abelian groups, quasi-isomorphisms,
`π_n = H^{-n}`), whose homotopy category is Mathlib's `D(ℤ) ≃ Mod_{HZ}` (Shipley): fully
faithful, `π₀(HA) ≅ A`, `HA` discrete, and every discrete object (homology in degree `0` only)
is some `HA`. This is the `HZ`-module form of Lurie's convention (EC I, §Notation and
Terminology, p. 6, bullet 2), not the embedding into the sphere-spectrum `SHC`. -/
def emEmbedding : SymmetricSpectrum.HomotopySetting.EilenbergMacLaneEmbedding ulSetting Lz where
  H := emH
  full := emHFullyFaithful.full
  faithful := emHFullyFaithful.faithful
  pi0Iso := emPi0Iso
  isDiscrete A n hn := isZero_lift_singleFunctor _ n hn
  essImage X hX := by
    have hz : ∀ i : ℤ, i ≠ 0 → IsZero ((DerivedCategory.homologyFunctor Zm i).obj X) := by
      intro i hi
      obtain ⟨j, rfl⟩ : ∃ j, i = -j := ⟨-i, by simp⟩
      exact isZero_of_forget (((homIso j).app X).isZero_iff.1 (hX j (by omega)))
    have : X.IsGE 0 := (DerivedCategory.isGE_iff X 0).2 fun i hi => hz i (by omega)
    have : X.IsLE 0 := (DerivedCategory.isLE_iff X 0).2 fun i hi => hz i (by omega)
    obtain ⟨M, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X 0
    exact ⟨(forget₂ Zm AddCommGrpCat).obj M, ⟨(DerivedCategory.singleFunctor Zm 0).mapIso
      (AddEquiv.refl M).toIntLinearEquiv.toModuleIso ≪≫ e.symm⟩⟩

/-- `ℤ ≅ ULift ℤ` as `ℤ`-modules. -/
def zIso : Zint ≅ ModuleCat.of ℤ (ULift.{0} ℤ) :=
  (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.toModuleIso

/-- `φ_*(S⁰) = ℤ[0]`. -/
def sphereIsoD : Lz.obj ulSetting.sphere ≅
    (DerivedCategory.singleFunctor Zm 0).obj (ModuleCat.of ℤ (ULift.{0} ℤ)) :=
  ((DerivedCategory.singleFunctorIsoCompQ Zm 0).app Zint).symm ≪≫
    (DerivedCategory.singleFunctor Zm 0).mapIso zIso

/-- Degenerate `BaseChangeToDerivedCategory`: in the `HZ`-module setting `ulSetting`, whose
homotopy category is already `D(ℤ)`, the sphere is `ℤ[0] = HZ`, the Hurewicz map is the identity
and `φ_* = φ^* = 𝟭`: the base change along `HZ → HZ`, not along `S⁰ → HZ`. -/
def baseChangeDegenerate :
    SymmetricSpectrum.HomotopySetting.BaseChangeToDerivedCategory.{0, 1} ulSetting Lz where
  HZ := Lz.obj ulSetting.sphere
  φ := 𝟙 _
  isHurewiczMap := ⟨fun k hk => isZero_lift_single Zint k (by omega),
    fun _ _ => by simp only [Category.id_comp]; exact Function.bijective_id⟩
  F := 𝟭 _
  U := 𝟭 _
  adj := Adjunction.id
  homotopyIso n := Functor.leftUnitor _ ≪≫ homIso n
  unitIso := sphereIsoD.symm
  sphereIso := sphereIsoD
  unit_eq := by simp

universe w' v' u'

/-- If the sphere already has `π_k = 0` for `k > 0`, every Hurewicz map `S⁰ → H` is an
isomorphism: the sphere is its own zeroth Postnikov section. -/
theorem isIso_of_isHurewiczMap {C' : Type u'} [Category.{v'} C']
    {S : SymmetricSpectrum.HomotopySetting.{w'} C'} {D' : Type u'} [Category.{v'} D']
    {L : C' ⥤ D'} [L.IsLocalization S.stableEquivalence] {H : D'}
    {φ : L.obj S.sphere ⟶ H} (h : S.IsHurewiczMap L φ)
    (hS : ∀ k : ℤ, 0 < k → IsZero ((S.trueHomotopyLift L k).obj (L.obj S.sphere))) :
    IsIso φ := by
  obtain ⟨hH, hU⟩ := h
  obtain ⟨g, hg⟩ := (hU _ hS).2 (𝟙 _)
  refine ⟨g, hg, (hU _ hH).1 ?_⟩
  change φ ≫ g ≫ φ = φ ≫ 𝟙 H
  rw [reassoc_of% hg, Category.comp_id]

/-- In the `HZ`-module setting `ulSetting` every `BaseChangeToDerivedCategory` is degenerate:
its Hurewicz map `S⁰ = ℤ[0] → HZ` is an isomorphism. -/
theorem isIso_φ_ulSetting
    (B : SymmetricSpectrum.HomotopySetting.BaseChangeToDerivedCategory.{0, 1} ulSetting Lz) :
    IsIso B.φ :=
  isIso_of_isHurewiczMap B.isHurewiczMap fun k hk => isZero_lift_single Zint k (by omega)

end

open scoped Topology in
theorem exists_infiniteLoopSequence_of_flatStructure {P : Operad.EInfinityPair.{u}}
    {A : EInfinityRingSpace P} {M : A.RingSpaceHomotopyModule}
    (F : M.FlatStructure) [Nontrivial (F.N 0)] :
    ∃ Y : InfiniteLoopSequence.{u}, Nontrivial (π_ 2 (Y.space 2) (Y.base 2)) :=
  ⟨M.seq, (F.equiv 0).symm.nontrivial⟩

end HT.Witnesses.AlgebraicTopology.Spectrum.EInfinityRing.Discrete
