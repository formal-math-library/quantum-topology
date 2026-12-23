import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.CellClasses
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.PointComposites
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.SndCentral

/-!
# Classes into the regular algebra at an object

Let `p` be the point of an object `Y`, from the vector spaces, and `g` a 1-morphism from `Y` to
the vector spaces. A centred bimodule category from the composite of `g` and `p` to the regular
algebra of `Y` that is free of rank one over `g` is unique up to equivalence: the centring
determines the action of `p` and the action of `Y`.

* `BraidedDualizability.LevelOne.exists_hom_point`: the equivalence.
* `BraidedDualizability.LevelOne.eq_of_freeOutOfFst`: the 2-morphisms agree.
-/

universe w v u

namespace BraidedDualizability.LevelOne

open CategoryTheory MonoidalCategory PrTensor HigherCat HigherCat.NUpleSimplicialSpace

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod

open TwoCells (productAlg)

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
  CentralAlg.Composite.monoidal sectLMonoidal sectRMonoidal

variable {k : Type u} [Field k] {Y : BrTensCat k}

variable {g : CentralAlg Y (BrTensCat.vect k)} {p : CentralAlg (BrTensCat.vect k) Y}
  {E : CentralAlg Y Y} (c : CentralAlg.Composite g p E)

/-- The composite is the product of the category of `g` and `Y`. -/
theorem isCocontDense_composite_point
    (hp : TensDual.IsCocontDense k (p.right ⋙ Center.forget p.carrier)) :
    TensDual.IsCocontDense k
      ((𝟭 g.carrier).prod (p.right ⋙ Center.forget p.carrier) ⋙
        Functor.uncurry.obj c.balanced.functor) :=
  TensDual.isCocontDense_id.product hp (isDeligneKellyProduct_composite c)

section Inclusion

variable {B B' C D : Type*} [Category B] [MonoidalCategory B] [Category B'] [MonoidalCategory B']
  [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
  (F : B ⥤ C) [F.Monoidal] (G : B' ⥤ D) [G.Monoidal]

/-- Including the image of `b` into pairs is the pair of images of `(b, 𝟙)`. -/
noncomputable def inclLeftSectIso :
    F ⋙ Canon.inclLeft C D ≅ Prod.sectL B (𝟙_ B') ⋙ F.prod G :=
  NatIso.ofComponents (fun b => Iso.prod (Iso.refl (F.obj b)) (Functor.Monoidal.εIso G))
    (fun {b b'} f => Prod.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm) (by
      change 𝟙 _ ≫ ε G = ε G ≫ G.map (𝟙 _)
      rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]))

instance : NatTrans.IsMonoidal (inclLeftSectIso F G).hom where
  unit := by
    simp only [Functor.LaxMonoidal.comp_ε]
    refine Prod.hom_ext ?_ ?_
    · simp only [Functor.prod'_map, Functor.id_map, prod_comp, Functor.prod'_ε_fst, id_ε,
        Functor.prod'_ε_snd, Category.assoc, Functor.prod_map, Functor.prod_ε_fst,
        Functor.prod_ε_snd]
      change 𝟙 _ ≫ ε F ≫ 𝟙 _ = ε F ≫ F.map (𝟙 _)
      simp
    · simp only [Functor.prod'_map, Functor.id_map, prod_comp, Functor.prod'_ε_fst, id_ε,
        Functor.prod'_ε_snd, Category.assoc, Functor.prod_map, Functor.prod_ε_fst,
        Functor.prod_ε_snd]
      change 𝟙 _ ≫ 𝟙 _ ≫ ε G = ε G ≫ G.map (𝟙 _)
      simp
  tensor a b := by
    simp only [Functor.LaxMonoidal.comp_μ]
    refine Prod.hom_ext ?_ ?_
    · simp only [Functor.prod'_map, Functor.id_map, prod_comp, Functor.prod'_μ_fst, id_μ,
        Functor.prod'_μ_snd, Category.assoc, prodMonoidal_tensorHom,
        Functor.prod_map, Functor.prod_μ_fst, Functor.prod_μ_snd]
      change 𝟙 _ ≫ μ F a b ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ F a b ≫ F.map (𝟙 _)
      simp
    · simp only [Functor.prod'_map, Functor.id_map, prod_comp, Functor.prod'_μ_fst, id_μ,
        Functor.prod'_μ_snd, Category.assoc, prodMonoidal_tensorHom,
        Functor.prod_map, Functor.prod_μ_fst, Functor.prod_μ_snd]
      change (λ_ (𝟙_ D)).hom ≫ 𝟙 _ ≫ ε G =
        (ε G ⊗ₘ ε G) ≫ μ G (𝟙_ B') (𝟙_ B') ≫ G.map (λ_ (𝟙_ B')).hom
      rw [Category.id_comp, MonoidalCategory.tensorHom_def', Category.assoc,
        ← Functor.LaxMonoidal.left_unitality]
      exact (MonoidalCategory.leftUnitor_naturality (ε G)).symm

end Inclusion

/-- The left part of the composite is the left part of `g`, included. -/
noncomputable def pointFstIso :
    (g.left ⋙ Center.forget g.carrier) ⋙ fstInclusion c ≅
      Prod.sectL Y.carrier (𝟙_ Y.bop.carrier) ⋙ central E :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (inclLeftSectIso (g.left ⋙ Center.forget g.carrier) (p.right ⋙ Center.forget p.carrier))
      (Functor.uncurry.obj c.balanced.functor) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ c.centralIso

instance : NatTrans.IsMonoidal (pointFstIso c).hom := by
  have := c.centralIso_isMonoidal
  dsimp only [pointFstIso, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom]
  infer_instance

theorem pointFstIso_hom_app (y : Y.carrier) :
    (pointFstIso c).hom.app y =
      (Functor.uncurry.obj c.balanced.functor).map
          (𝟙 _ ×ₘ ε (p.right ⋙ Center.forget p.carrier)) ≫
        c.centralIso.hom.app (y, 𝟙_ Y.bop.carrier) :=
  (Category.id_comp _).trans (congrArg (_ ≫ ·) (Category.id_comp _))

/-- The half-braiding of the left part of `g` becomes the half-braiding of the composite. -/
theorem pointFstIso_halfBraiding (d : g.carrier) (y : Y.carrier) :
    (μ (fstInclusion c) (g.left.obj y).1 d ≫ (fstInclusion c).map ((g.left.obj y).2.β d).hom ≫
        δ (fstInclusion c) d (g.left.obj y).1) ≫
        (fstInclusion c).obj d ◁ (pointFstIso c).hom.app y =
      (pointFstIso c).hom.app y ▷ (fstInclusion c).obj d ≫
        ((E.functor.obj (y, 𝟙_ Y.bop.carrier)).2.β ((fstInclusion c).obj d)).hom := by
  let B := Functor.uncurry.obj c.balanced.functor
  let I := Canon.inclLeft g.carrier p.carrier
  let R := p.right ⋙ Center.forget p.carrier
  let ν : I.obj (g.left.obj y).1 ⟶ ((g.left.obj y).1, R.obj (𝟙_ Y.bop.carrier)) :=
    𝟙 _ ×ₘ ε R
  let β : ((g.left.obj y).1, R.obj (𝟙_ Y.bop.carrier)) ⊗ I.obj d ⟶
      I.obj d ⊗ ((g.left.obj y).1, R.obj (𝟙_ Y.bop.carrier)) :=
    ((g.left.obj y).2.β d).hom ×ₘ ((p.right.obj (𝟙_ Y.bop.carrier)).2.β (𝟙_ p.carrier)).hom
  have hγ : (μ I _ d ≫ I.map ((g.left.obj y).2.β d).hom ≫ δ I d _) ≫ I.obj d ◁ ν =
      ν ▷ I.obj d ≫ β := by
    refine Prod.hom_ext ?_ ?_
    · change ((μ I _ d).1 ≫ ((g.left.obj y).2.β d).hom ≫ (δ I d _).1) ≫ d ◁ 𝟙 _ =
        (𝟙 _) ▷ d ≫ ((g.left.obj y).2.β d).hom
      rw [Functor.prod'_μ_fst, Functor.prod'_δ_fst]
      erw [MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
      simp
    · change ((μ I _ d).2 ≫ 𝟙 _ ≫ (δ I d _).2) ≫ 𝟙_ p.carrier ◁ ε R =
        ε R ▷ 𝟙_ p.carrier ≫
          ((p.right.obj (𝟙_ Y.bop.carrier)).2.β (𝟙_ p.carrier)).hom
      rw [Functor.prod'_μ_snd, Functor.prod'_δ_snd, TensorCat.Center.β_unit_hom]
      change ((λ_ (𝟙_ p.carrier)).hom ≫ 𝟙 _ ≫ (λ_ (𝟙_ p.carrier)).inv) ≫ _ =
        ε R ▷ 𝟙_ p.carrier ≫ (ρ_ (R.obj (𝟙_ Y.bop.carrier))).hom ≫
          (λ_ (R.obj (𝟙_ Y.bop.carrier))).inv
      rw [MonoidalCategory.rightUnitor_naturality_assoc, Category.id_comp, Iso.hom_inv_id]
      refine (Category.id_comp _).trans ?_
      rw [MonoidalCategory.leftUnitor_inv_naturality, ← unitors_equal]
      exact (Iso.hom_inv_id_assoc _ _).symm
  rw [pointFstIso_hom_app]
  refine Eq.trans ?_ (map_halfBraiding B ν _ hγ
    (c.centralIso_halfBraiding (y, 𝟙_ Y.bop.carrier) d (𝟙_ p.carrier)))
  simp only [comp_μ, comp_δ, Functor.comp_map, Functor.map_comp, Category.assoc]
  rfl

/-- The first factor of the regular algebra is the identity. -/
noncomputable def regularFstIso :
    Prod.sectL Y.carrier (𝟙_ Y.bop.carrier) ⋙ CentralAlg.regular.centralFunctor Y ⋙
      Center.forget Y.carrier ≅ 𝟭 Y.carrier :=
  (Functor.associator _ _ _).symm ≪≫ (CentralAlg.Regular.canonical Y).leftFunctorIso

noncomputable instance : (CentralAlg.regular.centralFunctor Y).Monoidal :=
  (CentralAlg.regular Y).monoidal

instance : NatTrans.IsMonoidal (regularFstIso (Y := Y)).hom := by
  have h := (CentralAlg.Regular.canonical Y).leftFunctorIso_isMonoidal
  have : NatTrans.IsMonoidal (Functor.associator (Prod.sectL Y.carrier (𝟙_ Y.bop.carrier))
      (CentralAlg.regular.centralFunctor Y) (Center.forget Y.carrier)).symm.hom := by
    rw [Iso.symm_hom]
    infer_instance
  exact @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ this h

/-- The generators over the first factor are dense in the composite. -/
theorem isCocontDense_generators_point
    (hp : TensDual.IsCocontDense k (p.right ⋙ Center.forget p.carrier)) :
    TensDual.IsCocontDense k
      (generators (fstInclusion c) (central E) (Prod.sectR (𝟙_ Y.carrier) Y.bop.carrier)) := by
  let P := Functor.uncurry.obj c.balanced.functor
  let L := g.left ⋙ Center.forget g.carrier
  let R := p.right ⋙ Center.forget p.carrier
  let i : generators (fstInclusion c) (central E) (Prod.sectR (𝟙_ Y.carrier) Y.bop.carrier) ≅
      (𝟭 g.carrier).prod R ⋙ P :=
    NatIso.ofComponents
      (fun j => whiskerLeftIso ((fstInclusion c).obj j.1)
          (c.centralIso.app (𝟙_ Y.carrier, j.2)).symm ≪≫
        Functor.Monoidal.μIso P (j.1, 𝟙_ p.carrier) (L.obj (𝟙_ Y.carrier), R.obj j.2) ≪≫
        P.mapIso (Iso.prod (whiskerLeftIso j.1 (Functor.Monoidal.εIso L).symm ≪≫ ρ_ j.1)
          (λ_ (R.obj j.2))))
      fun {j j'} f => by
        change (P.map (f.1 ×ₘ 𝟙 (𝟙_ p.carrier)) ⊗ₘ (central E).map (𝟙 (𝟙_ Y.carrier) ×ₘ f.2)) ≫
            P.obj (j'.1, 𝟙_ p.carrier) ◁ c.centralIso.inv.app (𝟙_ Y.carrier, j'.2) ≫ μ P _ _ ≫
              P.map ((j'.1 ◁ η L ≫ (ρ_ j'.1).hom) ×ₘ (λ_ (R.obj j'.2)).hom) =
          (P.obj (j.1, 𝟙_ p.carrier) ◁ c.centralIso.inv.app (𝟙_ Y.carrier, j.2) ≫ μ P _ _ ≫
              P.map ((j.1 ◁ η L ≫ (ρ_ j.1).hom) ×ₘ (λ_ (R.obj j.2)).hom)) ≫
            P.map (f.1 ×ₘ R.map f.2)
        have n : (central E).map (𝟙 (𝟙_ Y.carrier) ×ₘ f.2) ≫
              c.centralIso.inv.app (𝟙_ Y.carrier, j'.2) =
            c.centralIso.inv.app (𝟙_ Y.carrier, j.2) ≫
              P.map (L.map (𝟙 (𝟙_ Y.carrier)) ×ₘ R.map f.2) :=
          c.centralIso.inv.naturality (𝟙 (𝟙_ Y.carrier) ×ₘ f.2)
        rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc, n,
          Category.comp_id, ← Category.id_comp (P.map (f.1 ×ₘ 𝟙 (𝟙_ p.carrier))),
          ← MonoidalCategory.tensorHom_comp_tensorHom_assoc, MonoidalCategory.id_tensorHom]
        change P.obj (j.1, 𝟙_ p.carrier) ◁ _ ≫
            (P.map (f.1 ×ₘ 𝟙 (𝟙_ p.carrier)) ⊗ₘ
              P.map (L.map (𝟙 (𝟙_ Y.carrier)) ×ₘ R.map f.2)) ≫
            μ P (j'.1, 𝟙_ p.carrier) (L.obj (𝟙_ Y.carrier), R.obj j'.2) ≫ P.map _ =
          (P.obj (j.1, 𝟙_ p.carrier) ◁ _ ≫
            μ P (j.1, 𝟙_ p.carrier) (L.obj (𝟙_ Y.carrier), R.obj j.2) ≫ P.map _) ≫ P.map _
        rw [μ_natural_assoc]
        simp only [Category.assoc, ← Functor.map_comp]
        refine congrArg (fun u => _ ≫ μ P _ _ ≫ P.map u) (Prod.hom_ext ?_ ?_)
        · change (f.1 ⊗ₘ L.map (𝟙 (𝟙_ Y.carrier))) ≫ j'.1 ◁ η L ≫ (ρ_ j'.1).hom =
            (j.1 ◁ η L ≫ (ρ_ j.1).hom) ≫ f.1
          rw [CategoryTheory.Functor.map_id, MonoidalCategory.tensorHom_id,
            ← MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.rightUnitor_naturality,
            Category.assoc]
        · change (𝟙 (𝟙_ p.carrier) ⊗ₘ R.map f.2) ≫ (λ_ (R.obj j'.2)).hom =
            (λ_ (R.obj j.2)).hom ≫ R.map f.2
          rw [MonoidalCategory.id_tensorHom, MonoidalCategory.leftUnitor_naturality]
  exact (isCocontDense_composite_point c hp).of_iso i.symm

/-- The first factor, as a functor on the category of the regular algebra. -/
noncomputable def regularSection :
    (CentralAlg.regular Y).carrier ⥤ Y.carrier × Y.bop.carrier :=
  Prod.sectL Y.carrier (𝟙_ Y.bop.carrier)

noncomputable instance : (regularSection (Y := Y)).Monoidal :=
  (inferInstance : (Prod.sectL Y.carrier (𝟙_ Y.bop.carrier)).Monoidal)

/-- The action of `Y` on `g`, as a functor on the category of the regular algebra. -/
noncomputable def regularPart (g : CentralAlg Y (BrTensCat.vect k)) :
    (CentralAlg.regular Y).carrier ⥤ g.carrier :=
  g.left ⋙ Center.forget g.carrier

noncomputable instance (g : CentralAlg Y (BrTensCat.vect k)) : (regularPart g).Monoidal :=
  (inferInstance : (g.left ⋙ Center.forget g.carrier).Monoidal)

/-- The comparison `pointFstIso` on the category of the regular algebra. -/
noncomputable def regularPointIso : regularPart g ⋙ fstInclusion c ≅ regularSection ⋙ central E :=
  pointFstIso c

instance : NatTrans.IsMonoidal (regularPointIso c).hom :=
  (inferInstance : NatTrans.IsMonoidal (pointFstIso c).hom)

/-- The comparison `regularFstIso` on the category of the regular algebra. -/
noncomputable def regularUnitIso :
    regularSection ⋙ central (CentralAlg.regular Y) ≅ 𝟭 (CentralAlg.regular Y).carrier :=
  regularFstIso

instance : NatTrans.IsMonoidal (regularUnitIso (Y := Y)).hom :=
  (inferInstance : NatTrans.IsMonoidal (regularFstIso (Y := Y)).hom)

/-- **Free bimodule categories to the regular algebra are equivalent.** -/
theorem exists_hom_point (hp : TensDual.IsCocontDense k (p.right ⋙ Center.forget p.carrier))
    (M N : CenteredBimod E (CentralAlg.regular Y)) (m : M.carrier)
    (n : N.carrier) [(throughGenerator (fstInclusion c) m).IsEquivalence]
    [(throughGenerator (fstInclusion c) n).IsEquivalence] :
    ∃ f : M ⟶ N, f.toHom.toBimoduleFunctor.toFunctor.IsEquivalence :=
  exists_hom_of_generators (isCocontinuousLinear_fstInclusion c)
    (U := regularPart g) regularSection
    (regularPointIso c) regularUnitIso (fun d y => ((g.left.obj y).2.β d).hom)
    (fun d y => pointFstIso_halfBraiding c d y)
    (V := Prod.sectR (𝟙_ Y.carrier) Y.bop.carrier)
    (fun p => ⟨p.1, p.2, ⟨Iso.prod (ρ_ _) (λ_ _)⟩⟩)
    (isCocontDense_generators_point c hp) M N m n

section Labels

open Reading

universe w₁ w₂ u'

variable {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation S A} {B : Type u'} [Bicategory.{w₁, w₂} B]
  {C₀ : Comparison P.complete B}

/-- **Cells into the identity free along the first factor over a point are unique.** -/
theorem eq_of_freeOutOfFst (hS : S.IsBrFus) {j : (oneLabels P).Bicat C₀} {W : BrTensCat k}
    (π : BrTensCat.Product (BrTensCat.vect k) j.val.1.bop W) {p : vectObj P C₀ ⟶ j}
    (hp : ((oneLabels P).label C₀ p).1 = productAlg π) {g : j ⟶ vectObj P C₀}
    {φ ψ : g ≫ p ⟶ 𝟙 j} (hφ : FreeOutOfFst φ) (hψ : FreeOutOfFst ψ) : φ = ψ := by
  obtain ⟨M, m, rfl, hm⟩ := hφ
  obtain ⟨N, n, rfl, hn⟩ := hψ
  let c := labelComposite g p
  have hd : TensDual.IsCocontDense k (((oneLabels P).label C₀ p).1.right ⋙
      Center.forget ((oneLabels P).label C₀ p).1.carrier) := by
    rw [hp]
    have := isEquivalence_right_productAlg π
    exact (BrDual.isCocontDense_equivalence_comp TensDual.isCocontDense_id
      ((productAlg π).right ⋙ Center.forget (productAlg π).carrier)).of_iso
        (Functor.rightUnitor _)
  have : (throughGenerator (fstInclusion c) m).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _
      (Functor.isoWhiskerRight (fstInclusionIso c).symm _) hm
  have : (throughGenerator (fstInclusion c) n).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _
      (Functor.isoWhiskerRight (fstInclusionIso c).symm _) hn
  exact congrArg ((oneLabels P).cell C₀)
    (twoClass_eq_of_hom hS P M N (exists_hom_point c hd M.1 N.1 m n))

end Labels

end BraidedDualizability.LevelOne
