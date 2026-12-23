import Canon.Algebra.Homology.TensorProduct
import Canon.Algebra.Module.GradedModule.TensorHom
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

open CategoryTheory Limits
open scoped MonoidalCategory TensorProduct

universe u

namespace ChainComplex

variable {R : Type u} [CommRing R]

noncomputable def homCochainComplex (X : ChainComplex (ModuleCat.{u} R) ℤ) (M : ModuleCat.{u} R) :
    CochainComplex (ModuleCat.{u} R) ℤ where
  X q := ModuleCat.of R (X.X q →ₗ[R] M)
  d p q := ModuleCat.ofHom ((p.negOnePow : ℤ) • LinearMap.lcomp R M (X.d q p).hom)
  shape p q h := by
    rw [X.shape q p h]
    exact ModuleCat.hom_ext (LinearMap.ext fun f => LinearMap.ext fun x => by
      simp only [ModuleCat.hom_zero, ConcreteCategory.hom_ofHom, LinearMap.smul_apply,
        LinearMap.lcomp_apply, LinearMap.zero_apply, map_zero, smul_zero])
  d_comp_d' i j k _ _ := ModuleCat.hom_ext (LinearMap.ext fun f => LinearMap.ext fun x => by
    have h := congrArg (fun φ => φ.hom x) (X.d_comp_d k j i)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at h
    simp only [ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
      LinearMap.coe_smul, Function.comp_apply, Pi.smul_apply, LinearMap.map_smul_of_tower,
      LinearMap.smul_apply, LinearMap.lcomp_apply, h, map_zero, smul_zero, ModuleCat.hom_zero,
      LinearMap.zero_apply])

noncomputable abbrev dualCochainComplex (X : ChainComplex (ModuleCat.{u} R) ℤ) :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  X.homCochainComplex (ModuleCat.of R R)

noncomputable def homCochainComplexMap (X : ChainComplex (ModuleCat.{u} R) ℤ)
    {M N : ModuleCat.{u} R} (g : M ⟶ N) : X.homCochainComplex M ⟶ X.homCochainComplex N where
  f q := ModuleCat.ofHom (LinearMap.llcomp R (X.X q) M N g.hom)
  comm' p q _ := ModuleCat.hom_ext (LinearMap.ext fun f => LinearMap.ext fun x => by
    exact (map_zsmul g.hom (p.negOnePow : ℤ)
      ((show X.X p →ₗ[R] M from f) ((X.d q p).hom x))).symm)

noncomputable def homCochainComplexPrecomp {X X' : ChainComplex (ModuleCat.{u} R) ℤ} (φ : X ⟶ X')
    (M : ModuleCat.{u} R) : X'.homCochainComplex M ⟶ X.homCochainComplex M where
  f q := ModuleCat.ofHom (LinearMap.lcomp R M (φ.f q).hom)
  comm' p q _ := ModuleCat.hom_ext (LinearMap.ext fun f => LinearMap.ext fun x => by
    have h := congrArg (fun ψ => ψ.hom x) (φ.comm q p)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact congrArg (fun y => (p.negOnePow : ℤ) • (show X'.X p →ₗ[R] M from f) y) h.symm)

end ChainComplex

namespace HomologicalComplex

variable {R : Type u} [CommRing R] {ι : Type*} [AddCommMonoid ι] [DecidableEq ι]
  {c : ComplexShape ι} [c.TensorSigns] (X Y : HomologicalComplex (ModuleCat.{u} R) c)
  [HasTensor X Y]

noncomputable def cyclesTensorCycles (p q n : ι) (h : p + q = n) :
    X.cycles p ⊗ Y.cycles q ⟶ (tensorObj X Y).cycles n :=
  (tensorObj X Y).liftCycles ((X.iCycles p ⊗ₘ Y.iCycles q) ≫ ιTensorObj X Y p q n h) _ rfl (by
    have h₁ : (X.iCycles p ⊗ₘ Y.iCycles q) ≫
        mapBifunctor.d₁ X Y (MonoidalCategory.curriedTensor _) c p q (c.next n) = 0 := by
      by_cases hp : c.Rel p (c.next p)
      · rw [mapBifunctor.d₁_eq' X Y _ c hp, Linear.comp_units_smul,
          MonoidalCategory.curriedTensor_map_app,
          MonoidalCategory.tensorHom_comp_whiskerRight_assoc, iCycles_d,
          MonoidalPreadditive.zero_tensor, zero_comp, smul_zero]
      · rw [mapBifunctor.d₁_eq_zero X Y _ c _ _ _ hp, comp_zero]
    have h₂ : (X.iCycles p ⊗ₘ Y.iCycles q) ≫
        mapBifunctor.d₂ X Y (MonoidalCategory.curriedTensor _) c p q (c.next n) = 0 := by
      by_cases hq : c.Rel q (c.next q)
      · rw [mapBifunctor.d₂_eq' X Y _ c p hq, Linear.comp_units_smul,
          MonoidalCategory.curriedTensor_obj_map,
          MonoidalCategory.tensorHom_comp_whiskerLeft_assoc, iCycles_d,
          MonoidalPreadditive.tensor_zero, zero_comp, smul_zero]
      · rw [mapBifunctor.d₂_eq_zero X Y _ c _ _ _ hq, comp_zero]
    simp only [Category.assoc, mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁,
      mapBifunctor.ι_D₂, h₁, h₂, add_zero])

noncomputable def kunnethPair (p q n : ι) (h : p + q = n) :
    X.homology p ⊗ Y.homology q ⟶ (tensorObj X Y).homology n :=
  have hk₁ : ∀ p', (X.toCycles p' p ▷ Y.cycles q) ≫ cyclesTensorCycles X Y p q n h ≫
      (tensorObj X Y).homologyπ n = 0 := by
    intro p'
    by_cases hp : c.Rel p' p
    · have hd₂ : (X.X p' ◁ Y.iCycles q) ≫
          mapBifunctor.d₂ X Y (MonoidalCategory.curriedTensor _) c p' q n = 0 := by
        by_cases hq : c.Rel q (c.next q)
        · rw [mapBifunctor.d₂_eq' X Y _ c p' hq, Linear.comp_units_smul,
            MonoidalCategory.curriedTensor_obj_map, ← MonoidalCategory.whiskerLeft_comp_assoc,
            iCycles_d, MonoidalPreadditive.whiskerLeft_zero, zero_comp, smul_zero]
        · rw [mapBifunctor.d₂_eq_zero X Y _ c _ _ _ hq, comp_zero]
      rw [← Category.assoc, cyclesTensorCycles, comp_liftCycles]
      exact (tensorObj X Y).liftCycles_homologyπ_eq_zero_of_boundary _ _ rfl
        (ComplexShape.ε₁ c c c (p', q) • ((X.X p' ◁ Y.iCycles q) ≫
          ιTensorObj X Y p' q (p' + q) rfl)) (by
        simp only [MonoidalCategory.whiskerRight_comp_tensorHom_assoc, toCycles_i,
          Linear.units_smul_comp, Category.assoc, mapBifunctor.d_eq, Preadditive.comp_add,
          mapBifunctor.ι_D₁, mapBifunctor.ι_D₂, hd₂, smul_zero, add_zero,
          mapBifunctor.d₁_eq X Y _ c hp q n h,
          Linear.comp_units_smul, MonoidalCategory.curriedTensor_map_app, smul_smul,
          Int.units_mul_self, one_smul, ← MonoidalCategory.tensorHom_def'_assoc])
    · rw [X.toCycles_eq_zero hp, MonoidalPreadditive.zero_whiskerRight, zero_comp]
  have hk₂ : ∀ q', (X.cycles p ◁ Y.toCycles q' q) ≫ cyclesTensorCycles X Y p q n h ≫
      (tensorObj X Y).homologyπ n = 0 := by
    intro q'
    by_cases hq : c.Rel q' q
    · have hd₁ : (X.iCycles p ▷ Y.X q') ≫
          mapBifunctor.d₁ X Y (MonoidalCategory.curriedTensor _) c p q' n = 0 := by
        by_cases hp : c.Rel p (c.next p)
        · rw [mapBifunctor.d₁_eq' X Y _ c hp, Linear.comp_units_smul,
            MonoidalCategory.curriedTensor_map_app, ← MonoidalCategory.comp_whiskerRight_assoc,
            iCycles_d, MonoidalPreadditive.zero_whiskerRight, zero_comp, smul_zero]
        · rw [mapBifunctor.d₁_eq_zero X Y _ c _ _ _ hp, comp_zero]
      rw [← Category.assoc, cyclesTensorCycles, comp_liftCycles]
      exact (tensorObj X Y).liftCycles_homologyπ_eq_zero_of_boundary _ _ rfl
        (ComplexShape.ε₂ c c c (p, q') • ((X.iCycles p ▷ Y.X q') ≫
          ιTensorObj X Y p q' (p + q') rfl)) (by
        simp only [MonoidalCategory.whiskerLeft_comp_tensorHom_assoc, toCycles_i,
          Linear.units_smul_comp, Category.assoc, mapBifunctor.d_eq, Preadditive.comp_add,
          mapBifunctor.ι_D₁, mapBifunctor.ι_D₂, hd₁, smul_zero, zero_add,
          mapBifunctor.d₂_eq X Y _ c p hq n h,
          Linear.comp_units_smul, MonoidalCategory.curriedTensor_obj_map, smul_smul,
          Int.units_mul_self, one_smul, ← MonoidalCategory.tensorHom_def_assoc])
    · rw [Y.toCycles_eq_zero hq, MonoidalPreadditive.whiskerLeft_zero, zero_comp]
  let hs₂ := isColimitCoforkMapOfIsColimit (MonoidalCategory.tensorLeft (X.cycles p)) _
    (Y.homologyIsCokernel (c.prev q) q rfl)
  let φ₁ := Cofork.IsColimit.desc hs₂
    (cyclesTensorCycles X Y p q n h ≫ (tensorObj X Y).homologyπ n)
      (by rw [Functor.map_zero, zero_comp]; exact hk₂ _)
  have fac₁ : (X.cycles p ◁ Y.homologyπ q) ≫ φ₁ =
      cyclesTensorCycles X Y p q n h ≫ (tensorObj X Y).homologyπ n :=
    Cofork.IsColimit.π_desc' hs₂ _ _
  Cofork.IsColimit.desc (isColimitCoforkMapOfIsColimit
    (MonoidalCategory.tensorRight (Y.homology q)) _ (X.homologyIsCokernel (c.prev p) p rfl)) φ₁
    (by
      rw [Functor.map_zero, zero_comp, ← cancel_epi
        ((MonoidalCategory.tensorLeft (X.X (c.prev p))).map (Y.homologyπ q)), comp_zero]
      exact (MonoidalCategory.whisker_exchange_assoc (X.toCycles (c.prev p) p) (Y.homologyπ q)
        φ₁).trans ((congrArg (fun t => X.toCycles (c.prev p) p ▷ Y.cycles q ≫ t) fac₁).trans
          (hk₁ _)))

noncomputable def kunnethMap (n : ι) :
    GradedModule.Tensor R (fun p => X.homology p) (fun q => Y.homology q) n →ₗ[R]
      (tensorObj X Y).homology n :=
  DirectSum.toModule R _ _ fun pq => (kunnethPair X Y pq.1.1 pq.1.2 n pq.2).hom

end HomologicalComplex

namespace CochainComplex

variable {R : Type u} [CommRing R]

noncomputable abbrev kunnethMap (Y Y' : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    GradedModule.Tensor R (fun p => Y.homology p) (fun q => Y'.homology q) n →ₗ[R]
      (HomologicalComplex.tensorObj Y Y').homology n :=
  HomologicalComplex.kunnethMap Y Y' n

end CochainComplex

namespace ChainComplex

open HomologicalComplex

variable {R : Type u} [CommRing R] (X X' : ChainComplex (ModuleCat.{u} R) ℤ)
  (M M' : ModuleCat.{u} R)

noncomputable def tensorObjProj (p q n : ℤ) (h : p + q = n) :
    (tensorObj X X').X n ⟶ X.X p ⊗ X'.X q :=
  mapBifunctorDesc fun i j hij => if hi : i = p then
    (X.XIsoOfEq hi).hom ⊗ₘ (X'.XIsoOfEq (show j = q by change i + j = n at hij; omega)).hom
  else 0

noncomputable def homTensorHom :
    tensorObj (X.homCochainComplex M) (X'.homCochainComplex M') ⟶
      homCochainComplex (tensorObj X X') (M ⊗ M') where
  f n := mapBifunctorDesc fun p q h => ModuleCat.ofHom
    (((p * q).negOnePow : ℤ) • (LinearMap.lcomp R (M ⊗ M' : ModuleCat.{u} R)
      (tensorObjProj X X' p q n h).hom ∘ₗ
        TensorProduct.homTensorHomMap (RingHom.id R) (X.X p) (X'.X q) M M'))
  comm' i j hij := by
    change i + 1 = j at hij
    have hπ : ∀ (p q n : ℤ) (h : p + q = n) (x : X.X p) (x' : X'.X q),
        (tensorObjProj X X' p q n h).hom ((ιTensorObj X X' p q n h).hom (x ⊗ₜ[R] x')) =
          x ⊗ₜ[R] x' := fun p q n h x x' => by
      have e := congrArg (fun φ => φ.hom (x ⊗ₜ[R] x')) (ι_mapBifunctorDesc
        (F := MonoidalCategory.curriedTensor _) (K₁ := X) (K₂ := X') (c := ComplexShape.down ℤ)
        (j := n) (fun i j hij => if hi : i = p then (X.XIsoOfEq hi).hom ⊗ₘ
          (X'.XIsoOfEq (show j = q by change i + j = n at hij; omega)).hom else 0) p q h)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, dif_pos rfl, XIsoOfEq_rfl,
        Iso.refl_hom, MonoidalCategory.id_tensorHom_id] at e
      exact e
    have hπ' : ∀ (p q i j n : ℤ) (h : p + q = n) (h' : i + j = n) (_ : i ≠ p) (x : X.X i)
        (x' : X'.X j),
        (tensorObjProj X X' p q n h).hom ((ιTensorObj X X' i j n h').hom (x ⊗ₜ[R] x')) = 0 :=
      fun p q i j n h h' hi x x' => by
        have e := congrArg (fun φ => φ.hom (x ⊗ₜ[R] x')) (ι_mapBifunctorDesc
          (F := MonoidalCategory.curriedTensor _) (K₁ := X) (K₂ := X') (c := ComplexShape.down ℤ)
          (j := n) (fun i j hij => if hi : i = p then (X.XIsoOfEq hi).hom ⊗ₘ
            (X'.XIsoOfEq (show j = q by change i + j = n at hij; omega)).hom else 0) i j h')
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, dif_neg hi, ModuleCat.hom_zero,
          LinearMap.zero_apply] at e
        exact e
    have hω : ∀ (n p q : ℤ) (h : p + q = n) (f : X.X p →ₗ[R] M) (f' : X'.X q →ₗ[R] M') y,
        DFunLike.coe (F := (tensorObj X X').X n →ₗ[R] (M ⊗ M' : ModuleCat.{u} R))
          ((mapBifunctorDesc fun p q h => ModuleCat.ofHom
            (((p * q).negOnePow : ℤ) • (LinearMap.lcomp R (M ⊗ M' : ModuleCat.{u} R)
              (tensorObjProj X X' p q n h).hom ∘ₗ
                TensorProduct.homTensorHomMap (RingHom.id R) (X.X p) (X'.X q) M M')) :
            (tensorObj (X.homCochainComplex M) (X'.homCochainComplex M')).X n ⟶
              (homCochainComplex (tensorObj X X') (M ⊗ M')).X n).hom
            ((ιTensorObj (X.homCochainComplex M) (X'.homCochainComplex M') p q n h).hom
              (f ⊗ₜ[R] f'))) y =
        ((p * q).negOnePow : ℤ) • TensorProduct.map (R := R) (M := X.X p) (N := X'.X q)
          (M₂ := M) (N₂ := M') f f' ((tensorObjProj X X' p q n h).hom y) :=
      fun n p q h f f' y => by
        have e := congrArg (fun φ => φ.hom (f ⊗ₜ[R] f')) (ι_mapBifunctorDesc
          (F := MonoidalCategory.curriedTensor _) (K₁ := X.homCochainComplex M)
          (K₂ := X'.homCochainComplex M') (c := ComplexShape.up ℤ) (j := n)
          (fun p q h => ModuleCat.ofHom (((p * q).negOnePow : ℤ) •
            (LinearMap.lcomp R (M ⊗ M' : ModuleCat.{u} R) (tensorObjProj X X' p q n h).hom ∘ₗ
              TensorProduct.homTensorHomMap (RingHom.id R) (X.X p) (X'.X q) M M'))) p q h)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
        exact (congrArg (fun (g : (homCochainComplex (tensorObj X X') (M ⊗ M')).X n) =>
          DFunLike.coe (F := (tensorObj X X').X n →ₗ[R] (M ⊗ M' : ModuleCat.{u} R)) g y) e).trans
            rfl
    have key : ∀ g₁ g₂ : (tensorObj X X').X j →ₗ[R] (M ⊗ M' : ModuleCat.{u} R),
        (∀ a b (hab : a + b = j) (x : X.X a) (x' : X'.X b),
          g₁ ((ιTensorObj X X' a b j hab).hom (x ⊗ₜ x')) =
            g₂ ((ιTensorObj X X' a b j hab).hom (x ⊗ₜ x'))) → g₁ = g₂ := fun g₁ g₂ hg =>
      congrArg ModuleCat.Hom.hom (mapBifunctor.hom_ext (f := ModuleCat.ofHom g₁)
        (g := ModuleCat.ofHom g₂) fun a b hab =>
          ModuleCat.MonoidalCategory.tensor_ext fun x x' => hg a b hab x x')
    have hdH : ∀ (g : (homCochainComplex (tensorObj X X') (M ⊗ M')).X i) z,
        DFunLike.coe (F := (tensorObj X X').X j →ₗ[R] (M ⊗ M' : ModuleCat.{u} R))
          (((homCochainComplex (tensorObj X X') (M ⊗ M')).d i j).hom g) z =
        (i.negOnePow : ℤ) • DFunLike.coe (F := (tensorObj X X').X i →ₗ[R]
          (M ⊗ M' : ModuleCat.{u} R)) g (((tensorObj X X').d j i).hom z) := fun _ _ => rfl
    have hdX : ∀ (K : ChainComplex (ModuleCat.{u} R) ℤ) (N : ModuleCat.{u} R) (k : ℤ)
        (g : (K.homCochainComplex N).X k) z,
        DFunLike.coe (F := K.X (k + 1) →ₗ[R] N) (((K.homCochainComplex N).d k (k + 1)).hom g) z =
          (k.negOnePow : ℤ) • DFunLike.coe (F := K.X k →ₗ[R] N) g ((K.d (k + 1) k).hom z) :=
      fun _ _ _ _ _ => rfl
    apply mapBifunctor.hom_ext
    intro p q hpq
    change p + q = i at hpq
    subst hpq hij
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro f f'
    change X.X p →ₗ[R] M at f
    change X'.X q →ₗ[R] M' at f'
    apply key
    intro a b hab x x'
    change a + b = p + q + 1 at hab
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    have hιd : ∀ {c : ComplexShape ℤ} [c.TensorSigns] (K L : HomologicalComplex (ModuleCat.{u} R) c)
        (a b n n' : ℤ) (h : a + b = n) t,
        ((tensorObj K L).d n n').hom ((ιTensorObj K L a b n h).hom t) =
          (mapBifunctor.d₁ K L (MonoidalCategory.curriedTensor _) c a b n').hom t +
            (mapBifunctor.d₂ K L (MonoidalCategory.curriedTensor _) c a b n').hom t := by
      intro c _ K L a b n n' h t
      exact congrArg (fun φ => φ.hom t) (show ιTensorObj K L a b n h ≫ (tensorObj K L).d n n' =
        _ from by rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁,
          mapBifunctor.ι_D₂])
    have hXd₁ : ∀ (a a' b : ℤ) (ha : a' + 1 = a) (h' : a' + b = p + q) (x : X.X a) (x' : X'.X b),
        (mapBifunctor.d₁ X X' (MonoidalCategory.curriedTensor _) _ a b (p + q)).hom (x ⊗ₜ x') =
          (ιTensorObj X X' a' b (p + q) h').hom ((X.d a a').hom x ⊗ₜ x') := by
      intro a a' b ha h' x x'
      rw [mapBifunctor.d₁_eq X X' _ _ (show (ComplexShape.down ℤ).Rel a a' from ha) b _ h',
        show ComplexShape.ε₁ (ComplexShape.down ℤ) (ComplexShape.down ℤ) (ComplexShape.down ℤ)
          (a, b) = 1 from rfl, one_smul]
      rfl
    have hXd₂ : ∀ (a b b' : ℤ) (hb : b' + 1 = b) (h' : a + b' = p + q) (x : X.X a) (x' : X'.X b),
        (mapBifunctor.d₂ X X' (MonoidalCategory.curriedTensor _) _ a b (p + q)).hom (x ⊗ₜ x') =
          (a.negOnePow : ℤ) • (ιTensorObj X X' a b' (p + q) h').hom (x ⊗ₜ (X'.d b b').hom x') := by
      intro a b b' hb h' x x'
      rw [mapBifunctor.d₂_eq X X' _ _ a (show (ComplexShape.down ℤ).Rel b b' from hb) _ h']
      rfl
    have hYd₁ : (mapBifunctor.d₁ (X.homCochainComplex M) (X'.homCochainComplex M')
        (MonoidalCategory.curriedTensor _) _ p q (p + q + 1)).hom (f ⊗ₜ f') =
          (ιTensorObj (X.homCochainComplex M) (X'.homCochainComplex M') (p + 1) q (p + q + 1)
            (by omega)).hom (((X.homCochainComplex M).d p (p + 1)).hom f ⊗ₜ f') := by
      rw [mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl) q _
        (by change p + 1 + q = p + q + 1; omega),
        show ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          (p, q) = 1 from rfl, one_smul]
      rfl
    have hYd₂ : (mapBifunctor.d₂ (X.homCochainComplex M) (X'.homCochainComplex M')
        (MonoidalCategory.curriedTensor _) _ p q (p + q + 1)).hom (f ⊗ₜ f') =
          (p.negOnePow : ℤ) • (ιTensorObj (X.homCochainComplex M) (X'.homCochainComplex M') p
            (q + 1) (p + q + 1) (by omega)).hom
              (f ⊗ₜ ((X'.homCochainComplex M').d q (q + 1)).hom f') := by
      rw [mapBifunctor.d₂_eq _ _ _ _ p (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl) _
        (by change p + (q + 1) = p + q + 1; omega)]
      rfl
    have hωadd : ∀ (φ : (tensorObj (X.homCochainComplex M) (X'.homCochainComplex M')).X
        (p + q + 1) ⟶ (homCochainComplex (tensorObj X X') (M ⊗ M')).X (p + q + 1)) u v z,
        DFunLike.coe (F := (tensorObj X X').X (p + q + 1) →ₗ[R] (M ⊗ M' : ModuleCat.{u} R))
          (φ.hom (u + v)) z =
        DFunLike.coe (F := (tensorObj X X').X (p + q + 1) →ₗ[R] (M ⊗ M' : ModuleCat.{u} R))
          (φ.hom u) z +
        DFunLike.coe (F := (tensorObj X X').X (p + q + 1) →ₗ[R] (M ⊗ M' : ModuleCat.{u} R))
          (φ.hom v) z := by
      intro φ u v z
      rw [map_add]
      rfl
    have hωsmul : ∀ (φ : (tensorObj (X.homCochainComplex M) (X'.homCochainComplex M')).X
        (p + q + 1) ⟶ (homCochainComplex (tensorObj X X') (M ⊗ M')).X (p + q + 1)) (k : ℤ) v z,
        DFunLike.coe (F := (tensorObj X X').X (p + q + 1) →ₗ[R] (M ⊗ M' : ModuleCat.{u} R))
          (φ.hom (k • v)) z =
        k • DFunLike.coe (F := (tensorObj X X').X (p + q + 1) →ₗ[R] (M ⊗ M' : ModuleCat.{u} R))
          (φ.hom v) z := by
      intro φ k v z
      rw [map_zsmul]
      rfl
    rw [hdH, hω, hιd, hιd, hYd₁, hYd₂, hωadd, hωsmul,
      hω (p + q + 1) (p + 1) q _ (((X.homCochainComplex M).d p (p + 1)).hom f) f',
      hω (p + q + 1) p (q + 1) _ f (((X'.homCochainComplex M').d q (q + 1)).hom f')]
    by_cases ha : a = p + 1
    · subst ha
      have hb' : b = q := by omega
      subst b
      rw [hXd₁ (p + 1) p q rfl rfl x x', hXd₂ (p + 1) q (q - 1) (by omega) (by omega) x x',
        map_add, map_zsmul, hπ,
        hπ' p q (p + 1) (q - 1) _ _ _ (by omega), smul_zero, add_zero,
        hπ,
        hπ' p (q + 1) (p + 1) q _ _ _ (by omega), TensorProduct.map_tmul,
        TensorProduct.map_tmul (((X.homCochainComplex M).d p (p + 1)).hom f) f' x x',
        hdX X M p f x, ← TensorProduct.smul_tmul']
      simp only [map_zero, smul_zero, add_zero, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
      congr 3
      ring
    by_cases hb : a = p
    · subst a
      have hb' : b = q + 1 := by omega
      subst b
      rw [hXd₁ p (p - 1) (q + 1) (by omega) (by omega) x x', hXd₂ p (q + 1) q rfl rfl x x',
        map_add, map_zsmul, hπ' p q (p - 1) (q + 1) _ _ _ (by omega),
        zero_add, hπ, map_zsmul,
        hπ' (p + 1) q p (q + 1) _ _ _ (by omega), hπ,
        TensorProduct.map_tmul,
        TensorProduct.map_tmul f (((X'.homCochainComplex M').d q (q + 1)).hom f') x x',
        hdX X' M' q f' x', TensorProduct.tmul_smul]
      simp only [map_zero, smul_zero, zero_add, smul_smul, ← Units.val_mul,
        ← Int.negOnePow_add]
      congr 3
      ring
    rw [hXd₁ a (a - 1) b (by omega) (by omega) x x', hXd₂ a b (b - 1) (by omega) (by omega) x x',
      map_add, map_zsmul, hπ' p q (a - 1) b _ _ _ (by omega),
      hπ' p q a (b - 1) _ _ _ (by omega),
      hπ' (p + 1) q a b _ _ _ ha,
      hπ' p (q + 1) a b _ _ _ hb]
    simp only [map_zero, smul_zero, add_zero]

noncomputable def crossProduct (X X' : ChainComplex (ModuleCat.{u} R) ℤ) (M M' : ModuleCat.{u} R)
    (n : ℤ) :
    GradedModule.Tensor R (fun p => (X.homCochainComplex M).homology p)
        (fun q => (X'.homCochainComplex M').homology q) n →ₗ[R]
      (homCochainComplex (tensorObj X X') (M ⊗ M')).homology n :=
  (homologyMap (homTensorHom X X' M M') n).hom ∘ₗ kunnethMap _ _ n

noncomputable def crossProductAlgebra (X X' : ChainComplex (ModuleCat.{u} R) ℤ) (A : Type u)
    [CommRing A] [Algebra R A] (n : ℤ) :
    GradedModule.Tensor R (fun p => (X.homCochainComplex (ModuleCat.of R A)).homology p)
        (fun q => (X'.homCochainComplex (ModuleCat.of R A)).homology q) n →ₗ[R]
      (homCochainComplex (tensorObj X X') (ModuleCat.of R A)).homology n :=
  (homologyMap (homCochainComplexMap (tensorObj X X')
    (ModuleCat.ofHom (LinearMap.mul' R A))) n).hom ∘ₗ
      crossProduct X X' (ModuleCat.of R A) (ModuleCat.of R A) n

end ChainComplex
