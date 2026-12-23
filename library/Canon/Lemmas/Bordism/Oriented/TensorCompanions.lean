/-
The disjoint union on the companion system of the oriented bordism bicategory.
-/
import Canon.Lemmas.Bordism.Oriented.Companions
import Canon.Lemmas.Bicategory.Companions.Tensor
import Canon.Bordism.TensorFunctor
import Canon.Lemmas.Bordism.Oriented.SumCores

/-!
# Disjoint unions of companions and squares

The disjoint union of two cylinders read through diffeomorphisms is the cylinder read through the
disjoint union of the diffeomorphisms, and disjoint unions of squares are squares.  With these
the companion system of the bordism bicategory is compatible with its tensor product.

## Main definitions

* `Oriented.CobBicat.tensorCompanions m`: the companion system with its tensor product.
-/

open scoped ContDiff
open CategoryTheory Bicategory
open Set Function
open Manifold (collarTwist)
open scoped CategoryTheory.Prod

namespace Oriented

noncomputable section

open BordismB BordismB.TwoBordism

namespace CobBicat

variable {m : ℕ} {X X' X'' Y Y' Y'' : CobBicat m}

theorem Tight.sum_refl (X Y : CobBicat m) :
    (Tight.refl X).sum (Tight.refl Y) = Tight.refl (X.sum Y) :=
  ClosedOrientedManifold.OrientedDiffeo.ext fun x => by rcases x with x | x <;> rfl

theorem Tight.sum_trans (φ : Tight X X') (φ' : Tight X' X'') (ψ : Tight Y Y')
    (ψ' : Tight Y' Y'') :
    Tight.sum (φ.trans φ') (ψ.trans ψ') = (φ.sum ψ).trans (φ'.sum ψ') :=
  ClosedOrientedManifold.OrientedDiffeo.ext fun x => by rcases x with x | x <;> rfl

/-- Equal diffeomorphisms give the same cylinder. -/
def companionCast {φ φ' : Tight X Y} (h : φ = φ') :
    CollarDiffeo (BordismB.ofDiffeo φ.1 φ.2) (BordismB.ofDiffeo φ'.1 φ'.2) :=
  h ▸ CollarDiffeo.refl (BordismB.ofDiffeo φ.1 φ.2)

theorem companionCast_apply {φ φ' : Tight X Y} (h : φ = φ')
    (x : (BordismB.cylinder X).carrier) : companionCast h x = x := by
  subst h
  rfl

theorem eqToHom_companion {φ φ' : Tight X Y} (h : φ = φ') :
    eqToHom (congrArg companion h) = (mapCyl (X := X) (Y := Y) (companionCast h)).hom := by
  subst h
  exact (Class.ofDiffeo_refl (BordismB.ofDiffeo φ.1 φ.2)).symm

/-- The disjoint union of two bordisms relabelled at the outgoing ends is the relabelled
disjoint union. -/
def sumRelabelOut (f : X ⟶ Y) (g : X' ⟶ Y') {Z Z' : CobBicat m} (ψ : Tight Y Z)
    (ψ' : Tight Y' Z') :
    CollarDiffeo ((BordismB.readOut f ψ).sum (BordismB.readOut g ψ'))
      (BordismB.readOut (f.sum g) (ψ.sum ψ')) :=
  ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _,
    ⟨1, one_pos, fun ⟨_, x⟩ _ => by rcases x with x | x <;> rfl⟩,
    ⟨1, one_pos, fun ⟨_, x⟩ _ => by rcases x with x | x <;> rfl⟩⟩

/-- The disjoint union of two bordisms relabelled at the incoming ends is the relabelled
disjoint union. -/
def sumRelabelIn (f : X ⟶ Y) (g : X' ⟶ Y') {W W' : CobBicat m} (φ : Tight W X)
    (φ' : Tight W' X') :
    CollarDiffeo ((BordismB.readIn f φ).sum (BordismB.readIn g φ'))
      (BordismB.readIn (f.sum g) (φ.sum φ')) :=
  ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _,
    ⟨1, one_pos, fun ⟨_, x⟩ _ => by rcases x with x | x <;> rfl⟩,
    ⟨1, one_pos, fun ⟨_, x⟩ _ => by rcases x with x | x <;> rfl⟩⟩

/-- Composing with a companion on the right, as the class of one isomorphism. -/
theorem outUnit_hom_eq_mapCyl (ψ : Tight Y Y') (f : X ⟶ Y) :
    (outUnit ψ f).hom =
      (mapCyl (X := X) (Y := Y') ((rightUnitDiffeo f 1 one_pos).relabelOut ψ)).hom :=
  rfl

/-- Composing with a companion on the left, as the class of one isomorphism. -/
theorem inUnit_hom_eq_mapCyl (φ : Tight X' X) (g : X ⟶ Y) :
    (inUnit φ g).hom = (mapCyl (X := X') (Y := Y)
      ((glueDiffeo (companionDiffeo φ) (CollarDiffeo.refl g)).trans
        ((leftUnitDiffeo g 1 one_pos).relabelIn φ))).hom :=
  (congrArg (fun a => a ≫ (mapCyl (X := X') (Y := Y)
    ((leftUnitDiffeo g 1 one_pos).relabelIn φ)).hom)
      (mapCyl_whiskerRight (companionDiffeo φ) g)).trans (mapCyl_trans_hom _ _)

/-- Composing with a companion on the right commutes with disjoint unions. -/
theorem sum_outUnit {Z Z' : CobBicat m} (ψ : Tight Y Z) (ψ' : Tight Y' Z') (f : X ⟶ Y)
    (g : X' ⟶ Y') :
    (tensorMapComp f (companion ψ) g (companion ψ')).hom ≫
        homSum f g ◁ (companionSum ψ ψ').hom ≫
        (outUnit (ψ.sum ψ') (homSum f g)).hom =
      Class.sum (outUnit ψ f).hom (outUnit ψ' g).hom ≫
        (mapCyl (X := X.sum X') (Y := Z.sum Z') (sumRelabelOut f g ψ ψ')).hom := by
  rw [companionSum_eq_mapCyl]
  have e : (outUnit (ψ.sum ψ') (homSum f g)).hom =
      (mapCyl (X := X.sum X') (Y := Z.sum Z')
        ((((glueDiffeo (CollarDiffeo.refl (f.sum g)) (cylinderSumIso Y Y').symm).trans
          (sumGlueDiffeo f g (BordismB.cylinder Y) (BordismB.cylinder Y'))).trans
            ((rightUnitDiffeo f 1 one_pos).sum (rightUnitDiffeo g 1 one_pos))).relabelOut
              (ψ.sum ψ'))).hom :=
    (outUnit_hom (ψ.sum ψ') (homSum f g)).trans ((congrArg (fun η => Class.relabelOut η (ψ.sum ψ'))
      (ofDiffeo_sum_rightUnitDiffeo f g)).trans
      (Class.relabelOut_ofDiffeo _ _))
  refine (congrArg₂ (fun a b => (mapCyl (X := X.sum X') (Y := Z.sum Z')
    (sumGlueDiffeo f g (companion ψ) (companion ψ')).symm).hom ≫ a ≫ b)
      (mapCyl_whiskerLeft _ (companionSumDiffeo ψ ψ')) e).trans ?_
  refine ((congrArg (fun t => _ ≫ t) (mapCyl_trans_hom (X := X.sum X') (Y := Z.sum Z') _ _)).trans
    (mapCyl_trans_hom (X := X.sum X') (Y := Z.sum Z') _ _)).trans ?_
  refine Eq.trans ?_ ((congrArg (fun t =>
      CategoryStruct.comp (obj := X.sum X' ⟶ Z.sum Z') t _)
          ((congrArg₂ Class.sum (outUnit_hom_eq_mapCyl ψ f)
    (outUnit_hom_eq_mapCyl ψ' g)).trans (Class.sum_ofDiffeo _ _))).trans
        (mapCyl_trans_hom (X := X.sum X') (Y := Z.sum Z') _ _)).symm
  refine congrArg Iso.hom (mapCyl_congr fun x => ?_)
  obtain ⟨y, rfl⟩ : ∃ y, sumGlueDiffeo f g (companion ψ) (companion ψ') y = x :=
    (sumGlueDiffeo f g (companion ψ) (companion ψ')).toDiffeomorph.surjective x
  rw [CollarDiffeo.trans_apply, CollarDiffeo.symm_apply_apply]
  change ((rightUnitDiffeo f 1 one_pos).sum (rightUnitDiffeo g 1 one_pos))
    (sumGlueDiffeo f g (BordismB.cylinder Y) (BordismB.cylinder Y')
      (glueDiffeo (CollarDiffeo.refl (f.sum g)) (cylinderSumIso Y Y').symm
        (glueDiffeo (CollarDiffeo.refl (f.sum g)) (companionSumDiffeo ψ ψ') _))) = _
  rcases glue_cases (f.sum g) ((companion ψ).sum (companion ψ')) y with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · refine (congrArg _ (congrArg _ (congrArg _
      (glueDiffeo_glueL _ (companionSumDiffeo ψ ψ') w)))).trans ?_
    refine (congrArg _ (congrArg _ (glueDiffeo_glueL _ (cylinderSumIso Y Y').symm w))).trans ?_
    rcases w with w | w
    · exact (congrArg _ (sumGlueDiffeo_glueL_inl f g _ _ w)).trans
        (congrArg _ (sumGlueDiffeo_glueL_inl f g (companion ψ) (companion ψ') w)).symm
    · exact (congrArg _ (sumGlueDiffeo_glueL_inr f g _ _ w)).trans
        (congrArg _ (sumGlueDiffeo_glueL_inr f g (companion ψ) (companion ψ') w)).symm
  · refine (congrArg _ (congrArg _ (congrArg _
      (glueDiffeo_glueR _ (companionSumDiffeo ψ ψ') w)))).trans ?_
    refine (congrArg _ (congrArg _ (glueDiffeo_glueR _ (cylinderSumIso Y Y').symm _))).trans ?_
    refine (congrArg _ (congrArg _ (congrArg _
      ((cylinderSumIso Y Y').symm_apply_apply w)))).trans ?_
    rcases w with w | w
    · exact (congrArg _ (sumGlueDiffeo_glueR_inl f g (BordismB.cylinder Y)
      (BordismB.cylinder Y') w)).trans
        (congrArg _ (sumGlueDiffeo_glueR_inl f g (companion ψ) (companion ψ') w)).symm
    · exact (congrArg _ (sumGlueDiffeo_glueR_inr f g (BordismB.cylinder Y)
      (BordismB.cylinder Y') w)).trans
        (congrArg _ (sumGlueDiffeo_glueR_inr f g (companion ψ) (companion ψ') w)).symm

/-- Composing with a companion on the left commutes with disjoint unions. -/
theorem sum_inUnit {W W' : CobBicat m} (φ : Tight W X) (φ' : Tight W' X') (f : X ⟶ Y)
    (g : X' ⟶ Y') :
    (tensorMapComp (companion φ) f (companion φ') g).hom ≫
        (companionSum φ φ').hom ▷ homSum f g ≫
        (inUnit (φ.sum φ') (homSum f g)).hom =
      Class.sum (inUnit φ f).hom (inUnit φ' g).hom ≫
        (mapCyl (X := W.sum W') (Y := Y.sum Y') (sumRelabelIn f g φ φ')).hom := by
  rw [companionSum_eq_mapCyl]
  have e : (inUnit (φ.sum φ') (homSum f g)).hom =
      (mapCyl (X := W.sum W') (Y := Y.sum Y')
        ((glueDiffeo (companionDiffeo (φ.sum φ')) (CollarDiffeo.refl (f.sum g))).trans
          ((((glueDiffeo (cylinderSumIso X X').symm (CollarDiffeo.refl (f.sum g))).trans
          (sumGlueDiffeo (BordismB.cylinder X) (BordismB.cylinder X') f g)).trans
            ((leftUnitDiffeo f 1 one_pos).sum (leftUnitDiffeo g 1 one_pos))).relabelIn
              (φ.sum φ')))).hom :=
    (inUnit_hom (φ.sum φ') (homSum f g)).trans ((congrArg₂ (fun a b => a ≫ b)
      (mapCyl_whiskerRight (companionDiffeo (φ.sum φ')) (homSum f g))
      ((congrArg (fun η => Class.relabelIn η (φ.sum φ'))
        (ofDiffeo_sum_leftUnitDiffeo f g)).trans
        (Class.relabelIn_ofDiffeo _ _))).trans
            (mapCyl_trans_hom (X := W.sum W') (Y := Y.sum Y') _ _))
  refine (congrArg₂ (fun a b => (mapCyl (X := W.sum W') (Y := Y.sum Y')
    (sumGlueDiffeo (companion φ) (companion φ') f g).symm).hom ≫ a ≫ b)
      (mapCyl_whiskerRight (companionSumDiffeo φ φ') _) e).trans ?_
  refine ((congrArg (fun t => _ ≫ t) (mapCyl_trans_hom (X := W.sum W') (Y := Y.sum Y') _ _)).trans
    (mapCyl_trans_hom (X := W.sum W') (Y := Y.sum Y') _ _)).trans ?_
  refine Eq.trans ?_ ((congrArg (fun t =>
      CategoryStruct.comp (obj := W.sum W' ⟶ Y.sum Y') t _)
          ((congrArg₂ Class.sum (inUnit_hom_eq_mapCyl φ f)
    (inUnit_hom_eq_mapCyl φ' g)).trans (Class.sum_ofDiffeo _ _))).trans
        (mapCyl_trans_hom (X := W.sum W') (Y := Y.sum Y') _ _)).symm
  refine congrArg Iso.hom (mapCyl_congr fun x => ?_)
  obtain ⟨y, rfl⟩ : ∃ y, sumGlueDiffeo (companion φ) (companion φ') f g y = x :=
    (sumGlueDiffeo (companion φ) (companion φ') f g).toDiffeomorph.surjective x
  rw [CollarDiffeo.trans_apply, CollarDiffeo.symm_apply_apply]
  change ((leftUnitDiffeo f 1 one_pos).sum (leftUnitDiffeo g 1 one_pos))
    (sumGlueDiffeo (BordismB.cylinder X) (BordismB.cylinder X') f g
      (glueDiffeo (cylinderSumIso X X').symm (CollarDiffeo.refl (f.sum g))
        (glueDiffeo (companionDiffeo (φ.sum φ')) (CollarDiffeo.refl (f.sum g))
          (glueDiffeo (companionSumDiffeo φ φ') (CollarDiffeo.refl (f.sum g)) _)))) = _
  rcases glue_cases ((companion φ).sum (companion φ')) (f.sum g) y with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · refine (congrArg _ (congrArg _ (congrArg _ (congrArg _
      (glueDiffeo_glueL (companionSumDiffeo φ φ') _ w))))).trans ?_
    refine (congrArg _ (congrArg _ (congrArg _
      (glueDiffeo_glueL (companionDiffeo (φ.sum φ')) _ _)))).trans ?_
    refine (congrArg _ (congrArg _ (glueDiffeo_glueL (cylinderSumIso X X').symm _ _))).trans ?_
    rcases w with w | w
    · have c : (cylinderSumIso X X').symm (companionDiffeo (φ.sum φ')
          (companionSumDiffeo φ φ' (Sum.inl w))) = Sum.inl (companionDiffeo φ w) :=
        ((cylinderSumIso X X').toDiffeomorph.symm_apply_eq).2 rfl
      refine (congrArg _ (congrArg _ (congrArg _ c))).trans ?_
      refine (congrArg _ (sumGlueDiffeo_glueL_inl _ _ f g _)).trans ?_
      refine Eq.trans ?_ (congrArg _
        (sumGlueDiffeo_glueL_inl (companion φ) (companion φ') f g w)).symm
      exact congrArg Sum.inl (congrArg _ (glueDiffeo_glueL (companionDiffeo φ) _ w)).symm
    · have c : (cylinderSumIso X X').symm (companionDiffeo (φ.sum φ')
          (companionSumDiffeo φ φ' (Sum.inr w))) = Sum.inr (companionDiffeo φ' w) :=
        ((cylinderSumIso X X').toDiffeomorph.symm_apply_eq).2 rfl
      refine (congrArg _ (congrArg _ (congrArg _ c))).trans ?_
      refine (congrArg _ (sumGlueDiffeo_glueL_inr _ _ f g _)).trans ?_
      refine Eq.trans ?_ (congrArg _
        (sumGlueDiffeo_glueL_inr (companion φ) (companion φ') f g w)).symm
      exact congrArg Sum.inr (congrArg _ (glueDiffeo_glueL (companionDiffeo φ') _ w)).symm
  · refine (congrArg _ (congrArg _ (congrArg _ (congrArg _
      (glueDiffeo_glueR (companionSumDiffeo φ φ') _ w))))).trans ?_
    refine (congrArg _ (congrArg _ (congrArg _
      (glueDiffeo_glueR (companionDiffeo (φ.sum φ')) _ _)))).trans ?_
    refine (congrArg _ (congrArg _ (glueDiffeo_glueR (cylinderSumIso X X').symm _ _))).trans ?_
    rcases w with w | w
    · refine (congrArg _ (sumGlueDiffeo_glueR_inl _ _ f g _)).trans ?_
      refine Eq.trans ?_ (congrArg _
        (sumGlueDiffeo_glueR_inl (companion φ) (companion φ') f g w)).symm
      exact congrArg Sum.inl (congrArg (leftUnitDiffeo f 1 one_pos)
        (glueDiffeo_glueR (companionDiffeo φ) (CollarDiffeo.refl f) w)).symm
    · refine (congrArg _ (sumGlueDiffeo_glueR_inr _ _ f g _)).trans ?_
      refine Eq.trans ?_ (congrArg _
        (sumGlueDiffeo_glueR_inr (companion φ) (companion φ') f g w)).symm
      exact congrArg Sum.inr (congrArg (leftUnitDiffeo g 1 one_pos)
        (glueDiffeo_glueR (companionDiffeo φ') (CollarDiffeo.refl g) w)).symm

/-- The companions of composites and disjoint unions are compatible. -/
theorem companionSum_comp (φ : Tight X X') (φ' : Tight X' X'') (ψ : Tight Y Y')
    (ψ' : Tight Y' Y'') :
    (tensorMapComp (companion φ) (companion φ') (companion ψ) (companion ψ')).hom ≫
        (companionSum φ ψ).hom ▷ homSum (companion φ') (companion ψ') ≫
        companion (φ.sum ψ) ◁ (companionSum φ' ψ').hom ≫
        (companionComp (φ.sum ψ) (φ'.sum ψ')).hom =
      Class.sum (companionComp φ φ').hom (companionComp ψ ψ').hom ≫
        (companionSum (φ.trans φ') (ψ.trans ψ')).hom ≫
        eqToHom (congrArg companion (Tight.sum_trans φ φ' ψ ψ')) := by
  simp only [companionComp_eq_outUnit]
  refine (congrArg (fun t => _ ≫ t) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (outUnit (φ'.sum ψ') (companion (φ.sum ψ))).hom) (whisker_exchange
      (companionSum φ ψ).hom (companionSum φ' ψ').hom).symm).trans ((Category.assoc _ _ _).trans
        (congrArg (fun t => _ ≫ t)
          (outUnit_natural (φ'.sum ψ') (companionSum φ ψ).hom)))))).trans ?_
  refine ((congrArg (fun t => _ ≫ t) (Category.assoc _ _ _).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (sum_outUnit φ' ψ' (companion φ) (companion ψ))))).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (fun t => _ ≫ t) ?_)
  rw [companionSum_eq_mapCyl φ ψ, companionSum_eq_mapCyl (φ.trans φ') (ψ.trans ψ')]
  refine (congrArg (fun t => _ ≫ t) (relOut_mapCyl (X := X.sum Y) (Y := X'.sum Y')
      (Y' := X''.sum Y'') _ _)).trans ((mapCyl_trans_hom (X := X.sum Y) (Y := X''.sum Y'') _
      _).trans ?_)
  refine Eq.trans ?_ ((congrArg (fun t => _ ≫ t)
    (eqToHom_companion (Tight.sum_trans φ φ' ψ ψ'))).trans
        (mapCyl_trans_hom (X := X.sum Y) (Y := X''.sum Y'') _ _)).symm
  exact congrArg Iso.hom (mapCyl_congr fun x => (companionCast_apply _ _).symm)

/-- Two cells side by side, in terms of their parts. -/
theorem paste_sum {B : Type*} [Bicategory B] {a b c a' : B} {F : a ⟶ b} {G : b ⟶ c}
    {GS : b ⟶ c} {CS : a ⟶ a'} {H : a' ⟶ c} {C : a ⟶ a'} {r r' s s' u v : a ⟶ c}
    {T : u ≅ F ≫ GS} {T' : v ≅ C ≫ H} {S : GS ≅ G} {S' : C ≅ CS} {O : F ≫ G ≅ r'}
    {I : CS ≫ H ≅ s'} {P : r' ⟶ s'} {O₀ : u ⟶ r} {oc : r ⟶ r'} {I₀ : v ⟶ s} {ic : s ⟶ s'}
    {P₀ : r ⟶ s} {J₀ : s ⟶ v} {OP : u ⟶ s} {all : u ⟶ v}
    (hO : T.hom ≫ F ◁ S.hom ≫ O.hom = O₀ ≫ oc)
    (hI : T'.hom ≫ S'.hom ▷ H ≫ I.hom = I₀ ≫ ic) (hP : P₀ ≫ ic = oc ≫ P)
    (hOP : OP = O₀ ≫ P₀) (hall : all = OP ≫ J₀) (hJ : J₀ ≫ I₀ = 𝟙 s) :
    F ◁ S.hom ≫ O.hom ≫ P ≫ I.inv = T.inv ≫ all ≫ T'.hom ≫ S'.hom ▷ H := by
  rw [← cancel_mono I.hom, ← cancel_epi T.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
  rw [reassoc_of% hO, hI, hall, hOP]
  simp only [Category.assoc]
  rw [reassoc_of% hJ, hP]

/-- The disjoint union of two maps over diffeomorphisms lies over their disjoint unions. -/
theorem isCellMap_sum {Z Z' W W' : CobBicat m} {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Z ⟶ W}
    {g' : Z' ⟶ W'} {φ : Tight X X'} {ψ : Tight Y Y'} {φ' : Tight Z Z'} {ψ' : Tight W W'}
    {p : BordismB.carrier f → BordismB.carrier f'} {q : BordismB.carrier g → BordismB.carrier g'}
    (hp : IsCellMap φ ψ p) (hq : IsCellMap φ' ψ' q) :
    IsCellMap (f := homSum f g)
      (g := homSum f' g') (φ.sum φ') (ψ.sum ψ') (Sum.map p q) :=
  isCellMap_collarDiffeo (φ := φ.sum φ') (ψ := ψ.sum ψ')
    (f := homSum f g)
    (g := homSum f' g')
    (((sumRelabelOut f g ψ ψ').symm.trans ((squareDiffeo hp).sum (squareDiffeo hq))).trans
      (sumRelabelIn f' g' φ φ')) fun x => by
        rcases x with x | x
        · exact congrArg Sum.inl (squareDiffeo_apply hp x)
        · exact congrArg Sum.inr (squareDiffeo_apply hq x)

/-- Disjoint unions of cells are cells. -/
theorem cell_sum {Z Z' W W' : CobBicat m} {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Z ⟶ W}
    {g' : Z' ⟶ W'} {φ : Tight X X'} {ψ : Tight Y Y'} {φ' : Tight Z Z'} {ψ' : Tight W W'}
    {p : BordismB.carrier f → BordismB.carrier f'} {q : BordismB.carrier g → BordismB.carrier g'}
    (hp : IsCellMap φ ψ p) (hq : IsCellMap φ' ψ' q) :
    homSum f g ◁ (companionSum ψ ψ').hom ≫
        (cell (φ.sum φ') (ψ.sum ψ') (squareDiffeo (isCellMap_sum hp hq))).hom =
      (tensorMapComp f (companion ψ) g (companion ψ')).inv ≫
        Class.sum (cell φ ψ (squareDiffeo hp)).hom (cell φ' ψ' (squareDiffeo hq)).hom ≫
        (tensorMapComp (companion φ) f' (companion φ') g').hom ≫
        (companionSum φ φ').hom ▷ homSum f' g' := by
  have eP : Class.sum (mapCyl (X := X) (Y := Y') (squareDiffeo hp)).hom
      (mapCyl (X := Z) (Y := W') (squareDiffeo hq)).hom ≫
        (mapCyl (X := X.sum Z) (Y := Y'.sum W') (sumRelabelIn f' g' φ φ')).hom =
      (mapCyl (X := X.sum Z) (Y := Y'.sum W') (sumRelabelOut f g ψ ψ')).hom ≫
        (mapCyl (X := X.sum Z) (Y := Y'.sum W') (squareDiffeo (isCellMap_sum hp hq))).hom := by
    refine ((congrArg (· ≫ _) (Class.sum_ofDiffeo _ _)).trans
        (mapCyl_trans_hom (X := X.sum Z) (Y := Y'.sum W') _ _)).trans
      (Eq.trans (congrArg Iso.hom (mapCyl_congr fun x => ?_))
          (mapCyl_trans_hom (X := X.sum Z) (Y := Y'.sum W') _ _).symm)
    refine Eq.trans ?_ (squareDiffeo_apply (isCellMap_sum hp hq) x).symm
    rcases x with x | x
    · exact congrArg Sum.inl (squareDiffeo_apply hp x)
    · exact congrArg Sum.inr (squareDiffeo_apply hq x)
  exact paste_sum (B := CobBicat m) (a := X.sum Z) (c := Y'.sum W')
    (r := homSum ((relOut ψ).obj f) ((relOut ψ').obj g))
    (s := homSum ((relIn φ).obj f') ((relIn φ').obj g'))
    (T := tensorMapComp f (companion ψ) g (companion ψ'))
    (T' := tensorMapComp (companion φ) f' (companion φ') g')
    (O₀ := Class.sum (outUnit ψ f).hom (outUnit ψ' g).hom)
    (I₀ := Class.sum (inUnit φ f').hom (inUnit φ' g').hom)
    (J₀ := Class.sum (inUnit φ f').inv (inUnit φ' g').inv)
    (sum_outUnit ψ ψ' f g) (sum_inUnit φ φ' f' g') eP rfl
    (((congrArg₂ Class.sum (Category.assoc (outUnit ψ f).hom _ (inUnit φ f').inv).symm
      (Category.assoc (outUnit ψ' g).hom _ (inUnit φ' g').inv).symm).trans
        (Class.sum_vcomp _ _ _ _)).trans (congrArg
            (fun t => Class.vcomp t (Class.sum (inUnit φ f').inv (inUnit φ' g').inv))
          (Class.sum_vcomp _ _ _ _)))
    ((Class.sum_vcomp _ _ _ _).symm.trans ((congrArg₂ Class.sum (inUnit φ f').inv_hom_id
      (inUnit φ' g').inv_hom_id).trans (Class.sum_id_id _ _)))

/-- The companion system of the bordism bicategory with the disjoint union. -/
def tensorCompanions (m : ℕ) : TensorCompanions.{0, 0} (CobBicat m) where
  toCompanions := companions m
  tensor := CobBicat.tensor m
  sumTight := Tight.sum
  sumTight_refl := Tight.sum_refl
  sumTight_trans := Tight.sum_trans
  sumIso := companionSum
  sumIso_id a b := by
    refine Eq.trans ?_ (congrArg (fun t => _ ≫ Iso.hom t ≫ _)
      (companionSum_eq_mapCyl (Tight.refl a) (Tight.refl b))).symm
    refine (Category.comp_id _).trans ?_
    refine Eq.trans ?_ ((congrArg (· ≫ _) (Class.sum_id_id (BordismB.cylinder a)
      (BordismB.cylinder b))).trans (Category.id_comp _)).symm
    refine Eq.trans ?_ ((congrArg (fun t => _ ≫ t)
      (eqToHom_companion (Tight.sum_refl a b))).trans (mapCyl_trans_hom _ _)).symm
    refine (tensorMapId_hom a b).trans ?_
    exact congrArg Iso.hom (mapCyl_congr (X := a.sum b) (Y := a.sum b) (p := cylinderSumIso a b)
      fun x => (companionCast_apply (Tight.sum_refl a b) _).symm)
  sumIso_comp := companionSum_comp
  sumCore p q := Sum.map p q
  isOver_sumCore := isCellMap_sum
  cell_sumCore := cell_sum

end CobBicat

end

end Oriented
