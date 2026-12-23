import Canon.Lemmas.FurtherTheory.CentreAutoequivalence.Injective
import Canon.Lemmas.FurtherTheory.CentreAutoequivalence.Realisation
import Canon.Lemmas.FurtherTheory.CentreAutoequivalence.Realise
import Canon.Lemmas.TensorCat.CompositePostcomp
import Canon.Lemmas.TensorCat.Dual.CompositeExistence
import Canon.TensorCat.SurfaceDefects.Defect

/-!
# Surface defects and invertible bimodule categories

Let `C` and `D` be fusion categories over an algebraically closed field of characteristic zero. By a
theorem of Etingof, Nikshych and Ostrik every braided equivalence between their centres comes from
an invertible bimodule category. A surface defect is a fusion category with a presentation of its
centre, so any two surface defects between the same theories are identified by an invertible
bimodule category; the finer relation of equivalence allows only those of monoidal equivalences.

* `Checks.DefectBimodules.exists_invertible_turning`: the theorem for two fusion categories.
* `Checks.DefectBimodules.exists_invertible_identification`: the statement for surface defects.
-/

noncomputable section

namespace Checks.DefectBimodules

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open FurtherTheory.CentreAutoequivalence
open TensorCat.DrinfeldCenter (ofBraided ofReverseBraided forget)
open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe w v

variable {k : Type w} [Field k]

section Composite

variable {A B D : FinTensorCat.{w, v, v} k} {M : FinBimodCat k A B} {N : FinBimodCat k B D}
  {P : FinBimodCat k A D}

/-- If the centre acts fully faithfully on `N`, the unit is the universal translate of the identity
of `N`. -/
theorem isUniversalTranslate_unit
    (hN : ∀ {z z' : Center B.carrier} (η : N.actCenterObj z ⟶ N.actCenterObj z'),
      ∃! f : z ⟶ z', N.actCenterMap f = η) :
    FinBimodCat.IsUniversalTranslate.{w, v, v} (G := 𝟙 N) (G' := 𝟙 N)
      ((Bicategory.leftUnitor _).hom ≫ N.actCenterUnitIso.inv) := by
  intro Y t
  obtain ⟨φ, hφ, hu⟩ := hN ((Bicategory.leftUnitor _).inv ≫ t ≫ N.actCenterUnitIso.hom)
  have key (n : N.carrier) (x : Y.1 ⊙ₗ n ⟶ n) (g : Y.1 ⟶ 𝟙_ B.carrier) :
      g ⊵ₗ n = 𝟙 _ ≫ x ≫ (λₗ[B.carrier] n).inv ↔ g ⊵ₗ n ≫ 𝟙 _ ≫ (λₗ[B.carrier] n).hom = x := by
    rw [Category.id_comp, Category.id_comp, Iso.eq_comp_inv]
  exact ⟨φ, fun n => (key n (t.1.app n) φ.f).1 (congrArg (fun η => η.1.app n) hφ),
    fun ψ hψ => hu ψ (BimoduleFunctor.hom_ext (NatTrans.ext
      (funext fun n => (key n (t.1.app n) ψ.f).2 (hψ n))))⟩

/-- **The centre acts fully on a composite** of a bimodule category on which it acts fully with one
on which the middle centre acts fully faithfully. -/
theorem exists_actCenterMap_composite [IsAlgClosed k] [IsFusion k B.carrier]
    [IsSemisimple N.carrier] (c : FinBimodCat.Composite M N P)
    (hM : ∀ {z z' : Center A.carrier} (η : M.actCenterObj z ⟶ M.actCenterObj z'),
      ∃ f : z ⟶ z', M.actCenterMap f = η)
    (hN : ∀ {z z' : Center B.carrier} (η : N.actCenterObj z ⟶ N.actCenterObj z'),
      ∃! f : z ⟶ z', N.actCenterMap f = η)
    {z z' : Center A.carrier} (ζ : P.actCenterObj z ⟶ P.actCenterObj z') :
    ∃ f : z ⟶ z', P.actCenterMap f = ζ := by
  obtain ⟨α, hα, -⟩ := (c.isInducedIso_actCenter z).existsUnique_transform.{w, v, v}
    (c.isInducedIso_actCenter z') (isUniversalTranslate_unit hN) ζ
  obtain ⟨g, hg⟩ := hM (α ≫ Bicategory.whiskerLeft _ M.actCenterRightUnitIso.inv ≫
    (Bicategory.rightUnitor _).hom)
  have hg' (m : M.carrier) : g.f ⊵ₗ m = α.1.app m ≫ (ρᵣ[B.carrier] (z'.1 ⊙ₗ m)).hom :=
    (congrArg (fun η => η.1.app m) hg).trans
      (congrArg (α.1.app m ≫ ·) (Category.comp_id _))
  refine ⟨g, BimoduleFunctor.hom_ext (NatTrans.ext (funext fun p => ?_))⟩
  refine c.isRelativeDeligneProduct.eq_of_naturality P.isFiniteAbelian.abelian
    (P.actCenterObj z).isRightExactLinear (P.actCenterObj z').isRightExactLinear
    (a := fun q => g.f ⊵ₗ q) (b := fun q => ζ.1.app q)
    (fun f => MonoidalLeftAction.action_exchange g.f f) (fun f => ζ.1.naturality f)
    (fun m n => ?_) p
  refine (cancel_mono (c.actCenterComparison z' m n).hom).1 ?_
  refine (Functor.LaxLeftLinear.μₗ_naturality_left (c.functor.functor.flip.obj n) g.f m).trans ?_
  refine (congrArg (_ ≫ ·) ?_).trans (Iso.hom_inv_id_assoc (c.actCenterComparison z m n) _)
  refine Eq.trans ?_ (hα m n)
  refine (congrArg (fun f => (c.functor.functor.map f).app n) (hg' m)).trans ?_
  refine Eq.trans ?_ (congrArg (fun f => (c.functor.functor.map (α.1.app m)).app n ≫
    (c.functor.balancing (z'.1 ⊙ₗ m) (𝟙_ B.carrier) n).hom ≫
      (c.functor.functor.obj (z'.1 ⊙ₗ m)).map f) (Category.id_comp _).symm)
  exact (congrArg (fun f => NatTrans.app f n) (c.functor.functor.map_comp _ _)).trans
    (congrArg (_ ≫ ·) (c.functor.triangle (z'.1 ⊙ₗ m) n).symm)

end Composite

section Twist

variable {C D : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [Category* D]
  [MonoidalCategory D] [BraidedCategory D]

/-- The product of the two embeddings in the centre, the second one after a functor. -/
abbrev twistedProduct (α : D ⥤ C) : C × D ⥤ DrinfeldCenter C :=
  (ofBraided C).prod (α ⋙ ofReverseBraided C) ⋙ tensor (DrinfeldCenter C)

/-- This product is braided, for the reversed braiding of the second category. -/
theorem isProdBraided_twistedProduct (α : D ⥤ C) [α.Braided] :
    @IsProdBraided C _ _ _ D _ _ (reverseBraiding D) (DrinfeldCenter C) _ _ _
      (twistedProduct α) _ := by
  have h : ∀ X Y : D, μ (α ⋙ ofReverseBraided C) X Y ≫
      (α ⋙ ofReverseBraided C).map (β_ Y X).inv =
        (β_ ((α ⋙ ofReverseBraided C).obj X) ((α ⋙ ofReverseBraided C).obj Y)).hom ≫
          μ (α ⋙ ofReverseBraided C) Y X := by
    intro X Y
    have h1 : μ α X Y ≫ α.map (β_ Y X).inv = (β_ (α.obj Y) (α.obj X)).inv ≫ μ α Y X := by
      rw [Iso.eq_inv_comp, ← Functor.LaxBraided.braided_assoc, ← Functor.map_comp,
        Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
    have h2 := DrinfeldCenter.μ_comp_map_braiding_ofReverseBraided (α.obj X) (α.obj Y)
    rw [comp_μ, comp_μ, Category.assoc, Functor.comp_map, ← Functor.map_comp, h1,
      Functor.map_comp, ← Category.assoc, h2, Category.assoc]
    rfl
  exact @isProdBraided_prod_comp_tensor (DrinfeldCenter C) _ _ _ C _ _ _ D _ _ (reverseBraiding D)
    (ofBraided C) (α ⋙ ofReverseBraided C) inferInstance
    (@Functor.Braided.mk D _ _ (reverseBraiding D) (DrinfeldCenter C) _ _ _
      (α ⋙ ofReverseBraided C) inferInstance h)
    fun X Y => DrinfeldCenter.centralize_ofBraided_ofReverseBraided X (α.obj Y)

end Twist

variable [IsAlgClosed k] [CharZero k]

/-- A full monoidal functor from a fusion category of the dimension of the centre to the
bimodule endofunctors of a nonzero semisimple bimodule category is an equivalence. -/
theorem isEquivalence_of_full {C : FinTensorCat.{w, v, v} k} [IsFusion k C.carrier]
    (M : FinBimodCat k C C) [IsSemisimple M.carrier] (hM : ∃ m : M.carrier, ¬ IsZero m)
    [(M.leftCentreFunctor ⋙ forget M.oppositeEndCat).Full] :
    (M.leftCentreFunctor ⋙ forget M.oppositeEndCat).IsEquivalence := by
  have : IsFusion k (DrinfeldCenter C.carrier) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  let F := M.leftCentreFunctor ⋙ forget M.oppositeEndCat
  have hE : IsMultifusion k M.oppositeEndCat := M.isMultifusion_oppositeEndCat
  have hne : 𝟙 (𝟙_ M.oppositeEndCat) ≠ 0 := fun h =>
    hM.elim fun m hm => hm ((IsZero.iff_id_eq_zero m).2 (congrArg (fun η => η.1.app m) h))
  have : F.Faithful := faithful_of_isFusion k F hne
  have : IsFusion k M.oppositeEndCat :=
    { toIsMultifusion := hE
      unit_end := ⟨fun a b h => smul_left_injective k hne (by
          simpa only [Algebra.algebraMap_eq_smul_one, End.one_def] using h), fun f => by
        obtain ⟨g, hg⟩ := F.map_surjective (η F ≫ f ≫ ε F)
        obtain ⟨a, ha⟩ := (IsFusion.unit_end (k := k) (C := DrinfeldCenter C.carrier)).2 g
        refine ⟨a, ?_⟩
        have hf : f = ε F ≫ F.map g ≫ η F := by
          rw [hg, Category.assoc, Category.assoc, Functor.Monoidal.ε_η_assoc,
            Functor.Monoidal.ε_η, Category.comp_id]
        rw [Algebra.algebraMap_eq_smul_one, End.one_def] at ha ⊢
        rw [hf, ← ha, F.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp,
          Linear.comp_smul, Category.id_comp, Functor.Monoidal.ε_η]⟩ }
  have hC := IsFusion.isIndecomposable k C.carrier
  obtain ⟨hZ, hsq⟩ := M.FPdimCat_center_oppositeEndCat hC hC hM
  rw [DrinfeldCenter.FPdimCat_eq_sq k (C := M.oppositeEndCat), ← sq, sq_eq_sq₀
    (zero_le_one.trans (one_le_FPdimCat_of_isFusion k _))
    (zero_le_one.trans (one_le_FPdimCat_of_isFusion k _))] at hsq
  have : F.EssSurj := essSurj_of_FPdimCat_le k F hsq.le
  exact {}

/-- **Every braided equivalence between the centres of two fusion categories is realised by a
bimodule category**: its endofunctors are the central left actions, and acting by `α z` from the
left is acting by `z` from the right. -/
theorem exists_realisation {C D : FinTensorCat.{w, v, v} k} [IsFusion k C.carrier]
    [IsFusion k D.carrier] (α : DrinfeldCenter D.carrier ⥤ DrinfeldCenter C.carrier) [α.Braided]
    [α.Additive] [α.Linear k] [α.IsEquivalence] :
    ∃ M : FinBimodCat k C D, IsSemisimple M.carrier ∧ (∃ m : M.carrier, ¬ IsZero m) ∧
      (M.leftCentreFunctor ⋙ forget M.oppositeEndCat).IsEquivalence ∧
        ∃ φ : Turning M α, NatTrans.IsMonoidal φ.hom := by
  let Z := DrinfeldCenter C.carrier
  let Y := DrinfeldCenter D.carrier
  have hZf : IsFusion k Z := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have hZ : HasTrivialMugerCenter Z :=
    let _ := IsMultitensor.rigidCategory k C.carrier
    DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k inferInstance
  have hd : IsDeligneProduct k (twistedProduct α) :=
    (DrinfeldCenter.isDeligneProduct_ofBraided_ofReverseBraided_of_hasTrivialMugerCenter
      (k := k) hZ).prod_comp k (𝟭 Z) α
  have : IsSemisimple C.carrier := inferInstance
  have : IsSemisimple C.ulift.carrier := IsSemisimple.of_isEquivalence C.uliftUp
  have : IsSemisimple D.ulift.carrier := IsSemisimple.of_isEquivalence D.uliftUp
  have := D.ulift.isSemisimple_mop
  obtain ⟨A, ⟨P⟩⟩ := FinTensorCat.exists_product_of_isSemisimple C.ulift D.ulift.mop
  obtain ⟨M, hM, hm, Θ, _, _, _, _, τ, hτ, -⟩ := P.exists_compatible_equivalence
    (IsFusion.isIndecomposable k C.carrier) (IsFusion.isIndecomposable k D.carrier)
    (isProdBraided_twistedProduct α) hd
  let F := forget M.oppositeEndCat
  obtain ⟨e, he⟩ := exists_iso_fst (F := ofBraided Z) (G := α ⋙ ofReverseBraided Z)
    (F' := M.leftCentreFunctor) (G' := M.rightCentreFunctor) (T := forget Z ⋙ Θ)
    (T' := F) τ hτ
  obtain ⟨e', he'⟩ := exists_iso_snd (F := ofBraided Z) (G := α ⋙ ofReverseBraided Z)
    (F' := M.leftCentreFunctor) (G' := M.rightCentreFunctor) (T := forget Z ⋙ Θ)
    (T' := F) τ hτ
  let b := embeddingsIso Z
  let φ : α ⋙ M.leftCentreFunctor ⋙ F ≅ M.rightCentreFunctor ⋙ F :=
    Functor.isoWhiskerLeft α (e.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight b Θ ≪≫ Functor.associator _ _ _) ≪≫ (Functor.associator _ _ _).symm ≪≫
        e'
  have hφ : NatTrans.IsMonoidal φ.hom := inferInstanceAs (NatTrans.IsMonoidal
    (Functor.whiskerLeft α (e.inv ≫
      (Functor.associator (ofBraided Z) (forget Z) Θ).inv ≫
        Functor.whiskerRight b.hom Θ ≫
          (Functor.associator (ofReverseBraided Z) (forget Z) Θ).hom) ≫
      (Functor.associator α (ofReverseBraided Z) (forget Z ⋙ Θ)).inv ≫ e'.hom))
  refine ⟨M, hM, hm, ?_, φ, hφ⟩
  exact Functor.isEquivalence_of_iso (F := Θ) ((Functor.leftUnitor Θ).symm ≪≫ e)

variable {C D : FinTensorCat.{w, v, v} k} [IsFusion k C.carrier] [IsFusion k D.carrier]

/-- On the regular bimodule category the left action of the centre is an equivalence with the
bimodule endofunctors. -/
theorem isEquivalence_regular : ((FinBimodCat.regular C).leftCentreFunctor ⋙
    forget (FinBimodCat.regular C).oppositeEndCat).IsEquivalence := by
  have : IsSemisimple (FinBimodCat.regular C).carrier := inferInstanceAs (IsSemisimple C.carrier)
  have h : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
  have : ((FinBimodCat.regular C).leftCentreFunctor ⋙
      forget (FinBimodCat.regular C).oppositeEndCat).Full :=
    ⟨fun η => FinBimodCat.exists_actCenterMap_regular η⟩
  exact isEquivalence_of_full _ ⟨𝟙_ C.carrier, @Simple.not_isZero _ _ _ _ h⟩

/-- If `M` and `N` realise functors between the centres whose composite is the identity, their
composite is the regular bimodule category. -/
theorem nonempty_composite_regular {M : FinBimodCat k C D} {N : FinBimodCat k D C}
    (hM : IsSemisimple M.carrier) (hM' : ∃ m : M.carrier, ¬ IsZero m)
    (hML : (M.leftCentreFunctor ⋙ forget M.oppositeEndCat).IsEquivalence)
    (hN : IsSemisimple N.carrier) (hN' : ∃ n : N.carrier, ¬ IsZero n)
    (hNL : (N.leftCentreFunctor ⋙ forget N.oppositeEndCat).IsEquivalence)
    {α : DrinfeldCenter D.carrier ⥤ DrinfeldCenter C.carrier} [α.Monoidal]
    {β : DrinfeldCenter C.carrier ⥤ DrinfeldCenter D.carrier} [β.Monoidal]
    (φ : Turning M α) [NatTrans.IsMonoidal φ.hom] (ψ : Turning N β) [NatTrans.IsMonoidal ψ.hom]
    (i : 𝟭 (DrinfeldCenter C.carrier) ≅ β ⋙ α) [NatTrans.IsMonoidal i.hom] :
    Nonempty (FinBimodCat.Composite M N (FinBimodCat.regular C)) := by
  obtain ⟨P, ⟨c⟩⟩ := FinBimodCat.exists_composite'.{w, v, v} M N
  have hPs : IsSemisimple P.carrier :=
    IsRelativeDeligneProduct.isSemisimple_of_isMultifusion.{w, v, v} M.rightAction_bilinear
      N.leftAction_bilinear c.isRelativeDeligneProduct
  have hP := IsRelativeDeligneProduct.exists_not_isZero.{w, v, v}
    (IsFusion.isIndecomposable k D.carrier) M.rightAction_bilinear N.leftAction_bilinear
    c.isRelativeDeligneProduct hM' hN'
  have : (P.leftCentreFunctor ⋙ forget P.oppositeEndCat).Full :=
    ⟨fun η => exists_actCenterMap_composite c
      (fun η => (M.leftCentreFunctor ⋙ forget M.oppositeEndCat).map_surjective η)
      (fun η => by
        obtain ⟨f, hf⟩ := (N.leftCentreFunctor ⋙ forget N.oppositeEndCat).map_surjective η
        exact ⟨f, hf, fun g hg =>
          (N.leftCentreFunctor ⋙ forget N.oppositeEndCat).map_injective (hg.trans hf.symm)⟩) η⟩
  have hPL := isEquivalence_of_full P hP
  obtain ⟨θ, hθ⟩ := exists_monoidal_comp φ ψ c
  obtain ⟨θ', hθ'⟩ := exists_turning_of_iso i θ
  obtain ⟨ρ, hρ⟩ := exists_turning_regular C
  obtain ⟨F, hF⟩ := isEquivalent_of_turning_small hPs hP
    (inferInstanceAs (IsSemisimple C.carrier)) hPL isEquivalence_regular (𝟭 _) θ' (hφ := hθ') ρ
    (hψ := hρ)
  exact ⟨c.postcomp F hF⟩

/-- **Every braided equivalence `α` between the centres of two fusion categories comes from an
invertible bimodule category** `M`, with inverse `N`: acting on `M` by `α z` from the left is acting
by `z` from the right. -/
theorem exists_invertible_turning (α : DrinfeldCenter D.carrier ⥤ DrinfeldCenter C.carrier)
    [α.Braided] [α.Additive] [α.Linear k] [α.IsEquivalence] :
    ∃ (M : FinBimodCat k C D) (N : FinBimodCat k D C),
      Nonempty (FinBimodCat.Composite M N (FinBimodCat.regular C)) ∧
      Nonempty (FinBimodCat.Composite N M (FinBimodCat.regular D)) ∧
      ∃ φ : Turning M α, NatTrans.IsMonoidal φ.hom := by
  let E := α.asEquivalence
  let _ : E.functor.Braided := ‹α.Braided›
  let _ : E.inverse.Braided := inverseBraided E
  have hE : E.IsMonoidal := isMonoidal_inverseMonoidal E
  have : E.functor.Additive := ‹α.Additive›
  have : E.functor.Linear k := ‹α.Linear k›
  have : E.inverse.Additive := E.inverse_additive
  have : E.inverse.Linear k := E.inverseLinear (R := k)
  obtain ⟨M, h₁, h₂, h₃, φ, hφ⟩ := exists_realisation E.functor
  obtain ⟨N, h₁', h₂', h₃', ψ, hψ⟩ := exists_realisation E.inverse
  have : NatTrans.IsMonoidal E.counitIso.symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal E.counitIso.inv)
  have : NatTrans.IsMonoidal E.unitIso.hom := inferInstanceAs (NatTrans.IsMonoidal E.unit)
  exact ⟨M, N, nonempty_composite_regular h₁ h₂ h₃ h₁' h₂' h₃' φ ψ E.counitIso.symm,
    nonempty_composite_regular h₁' h₂' h₃' h₁ h₂ h₃ ψ φ E.unitIso, φ, hφ⟩

/-- **Any two surface defects are identified by an invertible bimodule category** over their fusion
categories: it has an inverse, and the left action through the trivialisation of the one is the
right action through that of the other. -/
theorem exists_invertible_identification {X Y : Type*} [Category.{v} X] [Preadditive X] [Linear k X]
    [MonoidalCategory X] [BraidedCategory X] [Category.{v} Y] [Preadditive Y] [Linear k Y]
    [MonoidalCategory Y] [BraidedCategory Y] (S T : SurfaceDefect.{w, v, v} k X Y) :
    ∃ (M : FinBimodCat k S.wall T.wall) (N : FinBimodCat k T.wall S.wall),
      Nonempty (FinBimodCat.Composite M N (FinBimodCat.regular S.wall)) ∧
      Nonempty (FinBimodCat.Composite N M (FinBimodCat.regular T.wall)) ∧
      ∃ e : S.functor ⋙ M.leftCentreFunctor ⋙ forget M.oppositeEndCat ≅
          T.functor ⋙ M.rightCentreFunctor ⋙ forget M.oppositeEndCat,
        NatTrans.IsMonoidal e.hom := by
  obtain ⟨P₀, L₀, hI, hS⟩ := S.isDeligneProduct
  obtain rfl := hI.preadditive_eq
  obtain rfl := hI.linear_eq
  obtain ⟨P₁, L₁, hI', hT⟩ := T.isDeligneProduct
  obtain rfl := hI'.preadditive_eq
  obtain rfl := hI'.linear_eq
  have := S.isFusion
  have := T.isFusion
  obtain ⟨Ψ, _, e, _, _, _, he⟩ := @IsDeligneProduct.exists_monoidal_equivalence k _ X _ _ _ Y _ _ _
    (DrinfeldCenter T.wall.carrier) _ _ _ T.functor _ _ _ (reverseBraiding Y) _ _ _ _
    (DrinfeldCenter S.wall.carrier) _ _ _ _ _ _ S.functor _ hT T.isProdBraided hS S.isProdBraided
  obtain ⟨M, N, hMN, hNM, φ, hφ⟩ := exists_invertible_turning Ψ
  let L := M.leftCentreFunctor ⋙ forget M.oppositeEndCat
  let χ : Ψ ⋙ L ≅ M.rightCentreFunctor ⋙ forget M.oppositeEndCat := φ
  have hχ : NatTrans.IsMonoidal χ.hom := hφ
  exact ⟨M, N, hMN, hNM, Functor.isoWhiskerRight e.symm L ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft T.functor χ, inferInstanceAs (NatTrans.IsMonoidal
      (Functor.whiskerRight e.inv L ≫ (Functor.associator T.functor Ψ L).hom ≫
        Functor.whiskerLeft T.functor χ.hom))⟩

end Checks.DefectBimodules
