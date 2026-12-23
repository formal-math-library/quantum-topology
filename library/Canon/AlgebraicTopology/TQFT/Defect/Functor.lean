import Canon.AlgebraicTopology.TQFT.Defect.Bordism
import Canon.CategoryTheory.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

open Set CategoryTheory MonoidalCategory Limits

noncomputable section

universe u u' v' w

def OrientedStratification.relabel {L L' : ℕ → Type u} {E M : Type*} [AddCommGroup E]
    [Module ℝ E] (h : ∀ j, L j → L' j) (s : OrientedStratification L E M) :
    OrientedStratification L' E M :=
  ⟨fun x => ⟨(s.label x).1, h _ (s.label x).2⟩, s.orient⟩

namespace DefectData

def IsHom : {n : ℕ} → (D D' : DefectData.{u} n) → (∀ j, D.labels j → D'.labels j) → Prop
  | 0, _, _, _ => True
  | n + 1, D, D', h => IsHom D.boundary D'.boundary (fun j => h (j + 1)) ∧
      ∀ x ε S, (defectLevel n).IsRep D.boundary (D.adjacencyMap x ε) S →
        (defectLevel n).IsRep D'.boundary (D'.adjacencyMap (h 0 x) ε)
          (S.relabel (L' := (defectLevel n).labels D'.boundary) fun j => h (j + 1))

def Hom {n : ℕ} (D D' : DefectData.{u} n) : Type u :=
  {h : ∀ j, D.labels j → D'.labels j // IsHom D D' h}

instance instCategory {n : ℕ} : Category.{u} (DefectData.{u} n) where
  Hom := Hom
  id D := ⟨fun _ => id, by
    induction n with
    | zero => trivial
    | succ n ih => exact And.intro (ih _) fun _ _ _ hS => hS⟩
  comp f g := ⟨fun j => g.1 j ∘ f.1 j, by
    obtain ⟨f, hf⟩ := f
    obtain ⟨g, hg⟩ := g
    induction n with
    | zero => trivial
    | succ n ih =>
      exact And.intro (ih _ hf.1 _ hg.1) fun x ε S hS => hg.2 _ ε _ (hf.2 x ε S hS)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def IsTensorProduct {n : ℕ} {D D' : DefectData.{u} n} (c : BinaryFan D D') : Prop :=
  Nonempty (IsLimit c)

def IsTensorUnit {n : ℕ} (U : DefectData.{u} n) : Prop := Nonempty (IsTerminal U)

end DefectData

structure DefectBordismFamily (n : ℕ) where
  Bord : DefectData.{u} (n + 1) → Type u'
  [category : ∀ D, Category.{v'} (Bord D)]
  [monoidal : ∀ D, MonoidalCategory (Bord D)]
  [symmetric : ∀ D, SymmetricCategory (Bord D)]
  [rigid : ∀ D, RigidCategory (Bord D)]
  map : ∀ {D D'}, (D ⟶ D') → Bord D ⥤ Bord D'
  [braided : ∀ {D D'} (h : D ⟶ D'), (map h).Braided]
  mapId : ∀ D, map (𝟙 D) ≅ 𝟭 (Bord D)
  mapComp : ∀ {D D' D''} (h : D ⟶ D') (g : D' ⟶ D''), map (h ≫ g) ≅ map h ⋙ map g
  isMonoidal_mapId : ∀ D, NatTrans.IsMonoidal (mapId D).hom
  isMonoidal_mapComp : ∀ {D D' D''} (h : D ⟶ D') (g : D' ⟶ D''),
    NatTrans.IsMonoidal (mapComp h g).hom
  mapId_app : ∀ D Y, ∃ e, (mapId D).hom.app Y = eqToHom e
  mapComp_app : ∀ {D D' D''} (h : D ⟶ D') (g : D' ⟶ D'') Y,
    ∃ e, (mapComp h g).hom.app Y = eqToHom e
attribute [instance] DefectBordismFamily.category DefectBordismFamily.monoidal
  DefectBordismFamily.symmetric DefectBordismFamily.rigid DefectBordismFamily.braided
  DefectBordismFamily.isMonoidal_mapId DefectBordismFamily.isMonoidal_mapComp

variable {n : ℕ}

def DefectBordismFamily.pairingAlongFan (B : DefectBordismFamily.{u, u', v'} n)
    {D D' : DefectData (n + 1)} (c : BinaryFan D D') : B.Bord c.pt ⥤ B.Bord D × B.Bord D' :=
  (B.map (D' := D) c.fst).prod' (B.map (D' := D') c.snd)

def DefectBordismFamily.projection (B : DefectBordismFamily.{u, u', v'} n)
    {D D' : DefectData (n + 1)} (c : BinaryFan D D') (_hc : DefectData.IsTensorProduct c) :
    B.Bord c.pt ⥤ B.Bord D × B.Bord D' :=
  B.pairingAlongFan c

scoped instance DefectBordismFamily.braidedCategoryProd {C : Type*} {C' : Type*} [Category C]
    [MonoidalCategory C] [BraidedCategory C] [Category C'] [MonoidalCategory C']
    [BraidedCategory C'] : BraidedCategory (C × C') where
  braiding X Y := Iso.prod (β_ X.1 Y.1) (β_ X.2 Y.2)
  braiding_naturality_right _ _ _ _ := Prod.ext (BraidedCategory.braiding_naturality_right _ _)
    (BraidedCategory.braiding_naturality_right _ _)
  braiding_naturality_left _ _ := Prod.ext (BraidedCategory.braiding_naturality_left _ _)
    (BraidedCategory.braiding_naturality_left _ _)
  hexagon_forward _ _ _ := Prod.ext (BraidedCategory.hexagon_forward _ _ _)
    (BraidedCategory.hexagon_forward _ _ _)
  hexagon_reverse _ _ _ := Prod.ext (BraidedCategory.hexagon_reverse _ _ _)
    (BraidedCategory.hexagon_reverse _ _ _)

scoped instance DefectBordismFamily.symmetricCategoryProd {C : Type*} {C' : Type*} [Category C]
    [MonoidalCategory C] [SymmetricCategory C] [Category C'] [MonoidalCategory C']
    [SymmetricCategory C'] : SymmetricCategory (C × C') where
  symmetry _ _ := Prod.ext (SymmetricCategory.symmetry _ _) (SymmetricCategory.symmetry _ _)

instance DefectBordismFamily.instMonoidalProjection (B : DefectBordismFamily.{u, u', v'} n)
    {D D' : DefectData (n + 1)} (c : BinaryFan D D') (hc : DefectData.IsTensorProduct c) :
    (B.projection c hc).Monoidal :=
  letI : (B.map (D' := D) c.fst).Monoidal := (B.braided _).toMonoidal
  letI : (B.map (D' := D') c.snd).Monoidal := (B.braided _).toMonoidal
  Functor.Monoidal.prod' _ _

def CategoryTheory.Functor.IsBraidedMonoidal {C D : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] [Category D] [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D)
    [F.Monoidal] : Prop :=
  ∀ X Y : C, Functor.LaxMonoidal.μ F X Y ≫ F.map (β_ X Y).hom =
    (β_ (F.obj X) (F.obj Y)).hom ≫ Functor.LaxMonoidal.μ F Y X

open DefectBordismFamily in
theorem DefectBordismFamily.projection_isBraidedMonoidal (B : DefectBordismFamily.{u, u', v'} n)
    {D D' : DefectData (n + 1)} (c : BinaryFan D D') (hc : DefectData.IsTensorProduct c) :
    (B.projection c hc).IsBraidedMonoidal := by
  intro X Y
  let _ : (B.map (D' := D) c.fst).Monoidal := (B.braided _).toMonoidal
  let _ : (B.map (D' := D') c.snd).Monoidal := (B.braided _).toMonoidal
  refine Prod.ext ?_ ?_
  · dsimp only [DefectBordismFamily.projection, DefectBordismFamily.pairingAlongFan,
      DefectBordismFamily.instMonoidalProjection]
    rw [prod_comp_fst, prod_comp_fst, Functor.prod'_μ_fst, Functor.prod'_μ_fst]
    simp only [Functor.prod'_map]
    exact Functor.LaxBraided.braided (self := (B.braided c.fst).toLaxBraided) X Y
  · dsimp only [DefectBordismFamily.projection, DefectBordismFamily.pairingAlongFan,
      DefectBordismFamily.instMonoidalProjection]
    rw [prod_comp_snd, prod_comp_snd, Functor.prod'_μ_snd, Functor.prod'_μ_snd]
    simp only [Functor.prod'_map]
    exact Functor.LaxBraided.braided (self := (B.braided c.snd).toLaxBraided) X Y

structure DefectTQFT (B : DefectBordismFamily.{u, u', v'} n) (k : Type w) [Field k] where
  data : DefectData.{u} (n + 1)
  toFunctor : B.Bord data ⥤ ModuleCat.{w} k
  [monoidal : toFunctor.Monoidal]
  isBraided : toFunctor.IsBraidedMonoidal
attribute [instance] DefectTQFT.monoidal

namespace DefectTQFT

variable {B : DefectBordismFamily.{u, u', v'} n} {k : Type w} [Field k]

structure Hom (Z Z' : DefectTQFT B k) where
  base : Z.data ⟶ Z'.data
  fiber : Z.toFunctor ⟶ B.map base ⋙ Z'.toFunctor
  [isMonoidal : NatTrans.IsMonoidal fiber]
attribute [instance] Hom.isMonoidal

instance instCategory : Category (DefectTQFT B k) where
  Hom := Hom
  id Z := { base := 𝟙 Z.data
            fiber := Z.toFunctor.leftUnitor.inv ≫ Functor.whiskerRight (B.mapId _).inv _ }
  comp f g := { base := f.base ≫ g.base
                fiber := f.fiber ≫ Functor.whiskerLeft (B.map f.base) g.fiber ≫
                  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (B.mapComp _ _).inv _ }
  id_comp {Z Z'} f := by
    obtain ⟨base, fiber, _⟩ := f
    change Hom.mk (𝟙 Z.data ≫ base) _ = Hom.mk base fiber
    congr 1
    refine NatTrans.ext (funext fun Y => ?_)
    obtain ⟨e₁, h₁⟩ := B.mapId_app Z.data Y
    obtain ⟨e₂, h₂⟩ := B.mapComp_app (𝟙 Z.data) base Y
    have hi₁ : (B.mapId Z.data).inv.app Y = eqToHom e₁.symm := by
      rw [← cancel_epi ((B.mapId Z.data).hom.app Y), Iso.hom_inv_id_app, h₁, eqToHom_trans,
        eqToHom_refl]
    have hi₂ : (B.mapComp (𝟙 Z.data) base).inv.app Y = eqToHom e₂.symm := by
      rw [← cancel_epi ((B.mapComp (𝟙 Z.data) base).hom.app Y), Iso.hom_inv_id_app, h₂,
        eqToHom_trans, eqToHom_refl]
    have n₁ := fiber.naturality (eqToHom e₁.symm)
    change (𝟙 _ ≫ Z.toFunctor.map ((B.mapId Z.data).inv.app Y)) ≫ fiber.app _ ≫ 𝟙 _ ≫
      Z'.toFunctor.map ((B.mapComp (𝟙 Z.data) base).inv.app Y) = fiber.app Y
    rw [hi₁, hi₂]
    have n₂ := n₁ =≫ Z'.toFunctor.map (eqToHom e₂.symm)
    simp only [Category.assoc, Functor.comp_map, eqToHom_map, eqToHom_trans] at n₂
    simp only [Category.id_comp, eqToHom_map]
    rw [n₂]
    exact Category.comp_id _
  comp_id {Z Z'} f := by
    obtain ⟨base, fiber, _⟩ := f
    change Hom.mk (base ≫ 𝟙 Z'.data) _ = Hom.mk base fiber
    congr 1
    refine NatTrans.ext (funext fun Y => ?_)
    obtain ⟨e₁, h₁⟩ := B.mapId_app Z'.data ((B.map base).obj Y)
    obtain ⟨e₂, h₂⟩ := B.mapComp_app base (𝟙 Z'.data) Y
    have hi₁ : (B.mapId Z'.data).inv.app ((B.map base).obj Y) = eqToHom e₁.symm := by
      rw [← cancel_epi ((B.mapId Z'.data).hom.app _), Iso.hom_inv_id_app, h₁, eqToHom_trans,
        eqToHom_refl]
    have hi₂ : (B.mapComp base (𝟙 Z'.data)).inv.app Y = eqToHom e₂.symm := by
      rw [← cancel_epi ((B.mapComp base (𝟙 Z'.data)).hom.app Y), Iso.hom_inv_id_app, h₂,
        eqToHom_trans, eqToHom_refl]
    change fiber.app Y ≫ (𝟙 _ ≫ Z'.toFunctor.map ((B.mapId Z'.data).inv.app _)) ≫ 𝟙 _ ≫
      Z'.toFunctor.map ((B.mapComp base (𝟙 Z'.data)).inv.app Y) = fiber.app Y
    rw [hi₁, hi₂]
    simp only [Category.id_comp, eqToHom_map, eqToHom_trans]
    exact Category.comp_id _
  assoc {Z Z' Z'' Z'''} f g h := by
    obtain ⟨fb, ff, _⟩ := f
    obtain ⟨gb, gf, _⟩ := g
    obtain ⟨hb, hf, _⟩ := h
    change Hom.mk ((fb ≫ gb) ≫ hb) _ = Hom.mk (fb ≫ gb ≫ hb) _
    congr 1
    refine NatTrans.ext (funext fun Y => ?_)
    obtain ⟨e₁, h₁⟩ := B.mapComp_app fb gb Y
    obtain ⟨e₂, h₂⟩ := B.mapComp_app (fb ≫ gb) hb Y
    obtain ⟨e₃, h₃⟩ := B.mapComp_app gb hb ((B.map fb).obj Y)
    obtain ⟨e₄, h₄⟩ := B.mapComp_app fb (gb ≫ hb) Y
    have hi₁ : (B.mapComp fb gb).inv.app Y = eqToHom e₁.symm := by
      rw [← cancel_epi ((B.mapComp fb gb).hom.app Y), Iso.hom_inv_id_app, h₁, eqToHom_trans,
        eqToHom_refl]
    have hi₂ : (B.mapComp (fb ≫ gb) hb).inv.app Y = eqToHom e₂.symm := by
      rw [← cancel_epi ((B.mapComp (fb ≫ gb) hb).hom.app Y), Iso.hom_inv_id_app, h₂,
        eqToHom_trans, eqToHom_refl]
    have hi₃ : (B.mapComp gb hb).inv.app ((B.map fb).obj Y) = eqToHom e₃.symm := by
      rw [← cancel_epi ((B.mapComp gb hb).hom.app _), Iso.hom_inv_id_app, h₃,
        eqToHom_trans, eqToHom_refl]
    have hi₄ : (B.mapComp fb (gb ≫ hb)).inv.app Y = eqToHom e₄.symm := by
      rw [← cancel_epi ((B.mapComp fb (gb ≫ hb)).hom.app Y), Iso.hom_inv_id_app, h₄,
        eqToHom_trans, eqToHom_refl]
    change (ff.app Y ≫ gf.app _ ≫ 𝟙 _ ≫ Z''.toFunctor.map ((B.mapComp fb gb).inv.app Y)) ≫
        hf.app _ ≫ 𝟙 _ ≫ Z'''.toFunctor.map ((B.mapComp (fb ≫ gb) hb).inv.app Y) =
      ff.app Y ≫ (gf.app _ ≫ hf.app _ ≫ 𝟙 _ ≫
        Z'''.toFunctor.map ((B.mapComp gb hb).inv.app ((B.map fb).obj Y))) ≫ 𝟙 _ ≫
        Z'''.toFunctor.map ((B.mapComp fb (gb ≫ hb)).inv.app Y)
    rw [hi₁, hi₂, hi₃, hi₄]
    have n₁ := hf.naturality (eqToHom e₁.symm)
    simp only [Functor.comp_map, eqToHom_map] at n₁
    simp only [Category.id_comp, Category.assoc, eqToHom_map]
    rw [reassoc_of% n₁]
    simp only [eqToHom_trans]

abbrev tensorFunctor (Z Z' : DefectTQFT B k) (c : BinaryFan Z.data Z'.data) :
    B.Bord c.pt ⥤ ModuleCat.{w} k :=
  (B.map (D' := Z.data) c.fst ⋙ Z.toFunctor).prod' (B.map (D' := Z'.data) c.snd ⋙ Z'.toFunctor) ⋙
    tensor (ModuleCat.{w} k)

instance instMonoidalTensorFunctor (Z Z' : DefectTQFT B k) (c : BinaryFan Z.data Z'.data) :
    (tensorFunctor Z Z' c).Monoidal := by
  letI : (B.map (D' := Z.data) c.fst).Monoidal := (B.braided _).toMonoidal
  letI : (B.map (D' := Z'.data) c.snd).Monoidal := (B.braided _).toMonoidal
  unfold tensorFunctor
  infer_instance

def tensor (Z Z' : DefectTQFT B k) (c : BinaryFan Z.data Z'.data)
    (_hc : DefectData.IsTensorProduct c) : DefectTQFT B k :=
  { data := c.pt, toFunctor := tensorFunctor Z Z' c, isBraided := by
      have hβ : ∀ A A' X X' : ModuleCat.{w} k,
          tensorμ A A' X X' ≫ ((β_ A X).hom ⊗ₘ (β_ A' X').hom) =
            (β_ (A ⊗ A') (X ⊗ X')).hom ≫ tensorμ X X' A A' := by
        intro A A' X X'
        apply ModuleCat.MonoidalCategory.tensor_ext
        intro ab xy
        induction ab using TensorProduct.induction_on with
        | zero => simp only [ModuleCat.hom_comp, TensorProduct.zero_tmul, map_zero]
        | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
        | tmul a b =>
          induction xy using TensorProduct.induction_on with
          | zero => simp only [ModuleCat.hom_comp, TensorProduct.tmul_zero, map_zero]
          | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
          | tmul x y => rfl
      let _ : (B.map (D' := Z.data) c.fst).Monoidal := (B.braided _).toMonoidal
      let _ : (B.map (D' := Z'.data) c.snd).Monoidal := (B.braided _).toMonoidal
      have key : ∀ (W : DefectTQFT B k) (D : DefectData (n + 1)) (F : B.Bord D ⥤ B.Bord W.data)
          [F.Monoidal], F.IsBraidedMonoidal → ∀ X Y : B.Bord D,
          Functor.LaxMonoidal.μ W.toFunctor _ _ ≫ W.toFunctor.map (Functor.LaxMonoidal.μ F X Y)
            ≫ W.toFunctor.map (F.map (β_ X Y).hom) =
          (β_ _ _).hom ≫ Functor.LaxMonoidal.μ W.toFunctor _ _ ≫
            W.toFunctor.map (Functor.LaxMonoidal.μ F Y X) := by
        intro W D F _ hh X Y
        rw [← W.toFunctor.map_comp, hh X Y, W.toFunctor.map_comp, ← Category.assoc, W.isBraided,
          Category.assoc]
      have h₁ : (B.map (D' := Z.data) c.fst).IsBraidedMonoidal := fun X Y =>
        Functor.LaxBraided.braided (self := (B.braided c.fst).toLaxBraided) X Y
      have h₂ : (B.map (D' := Z'.data) c.snd).IsBraidedMonoidal := fun X Y =>
        Functor.LaxBraided.braided (self := (B.braided c.snd).toLaxBraided) X Y
      intro X Y
      dsimp only [tensorFunctor, instMonoidalTensorFunctor]
      simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_map, Functor.prod'_map, tensor_map,
        Category.assoc, tensor_μ, Functor.prod'_μ_fst, Functor.prod'_μ_snd, Functor.prod'_obj,
        Functor.comp_obj, tensor_obj]
      rw [tensorHom_comp_tensorHom]
      simp only [Category.assoc]
      rw [key Z _ _ h₁, key Z' _ _ h₂, ← tensorHom_comp_tensorHom, ← Category.assoc, hβ]
      simp only [Category.assoc] }

def trivial (D : DefectData.{u} (n + 1)) : DefectTQFT B k :=
  letI : ((Functor.const (B.Bord D)).obj (𝟙_ (ModuleCat.{w} k))).Monoidal :=
    Functor.CoreMonoidal.toMonoidal
      { εIso := Iso.refl _
        μIso := fun _ _ => λ_ _
        associativity := by intros; dsimp; monoidal
        left_unitality := by intros; dsimp; monoidal
        right_unitality := by intros; dsimp; monoidal }
  { data := D, toFunctor := (Functor.const _).obj (𝟙_ _), isBraided := fun _ _ => by
      change (λ_ (𝟙_ (ModuleCat.{w} k))).hom ≫ 𝟙 _ = (β_ (𝟙_ _) (𝟙_ _)).hom ≫ (λ_ _).hom
      rw [braiding_leftUnitor, Category.comp_id, unitors_equal] }

def unit (U : DefectData.{u} (n + 1)) (_hU : U.IsTensorUnit) : DefectTQFT B k :=
  trivial U

def Equivalent (Z Z' : DefectTQFT B k) : Prop := Nonempty (Z ⟶ Z') ∧ Nonempty (Z' ⟶ Z)

def IsInvertible (Z : DefectTQFT B k) : Prop :=
  ∃ (Z' : DefectTQFT B k) (c : BinaryFan Z.data Z'.data) (hc : DefectData.IsTensorProduct c)
    (U : DefectData (n + 1)) (_ : U.IsTensorUnit)
    (f : tensor Z Z' c hc ⟶ trivial U) (g : trivial U ⟶ tensor Z Z' c hc),
    f ≫ g = 𝟙 _ ∧ g ≫ f = 𝟙 _

end DefectTQFT

def singularEulerChar (X : Type) [TopologicalSpace X] : ℤ :=
  GradedObject.eulerChar (ComplexShape.down ℕ) fun i =>
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) i).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)

namespace ClosedOrientedManifold.Cobordism

variable {Y₀ Y₁ : ClosedOrientedManifold.{0} n}

def symmEulerChar (W : Cobordism Y₀ Y₁) : ℤ :=
  2 * singularEulerChar W.W - singularEulerChar (range W.inclIn ∪ range W.inclOut : Set W.W)

end ClosedOrientedManifold.Cobordism
