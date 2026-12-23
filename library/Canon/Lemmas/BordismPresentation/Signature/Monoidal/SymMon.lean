/-
The symmetric monoidal data with bounding manifolds.
-/
import Canon.Lemmas.Bordism.Oriented.SymmetricCompanions
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.Families
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.ZeroWeightCells

/-!
# The symmetric monoidal data with bounding manifolds

The families of regroupings, removals of empty summands and exchanges satisfy the pentagon,
triangle and hexagon equations, as their maps of surfaces and of bounding surfaces do, and they
are canonical on companions as those of oriented bordisms are.

## Main definitions

* `BordismPresentation.Signature.symMonData hF`: the data.
-/

open CategoryTheory Bicategory BordismB BordismB.CSig
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Signature

variable {O : Operations} {hO : OperationLaws O} {T : CompanionData O}
  {P : ∀ ⦃A B : Obj⦄ ⦃f g : CSig.Hom A B⦄, TwoClass f g → Prop}
  {hP : IsClosedCompanion O T P} {hS : SumLaws O} (hF : IsClosedFamilies hO hP hS)
  {a a' b b' c c' : SigCat hO}

/-- The marking of a companion is structural. -/
theorem isStructuralIso_markedCompanion (φ : (companions hP).Tight a b) :
    IsStructuralIso P ((Companions.markedCompanion (companions hP) φ).iso) :=
  .refl hP.toIsClosedStructural _

/-- The class of the marking of a disjoint union. -/
theorem baseCell_markedTensor (f : a ⟶ a') (g : b ⟶ b')
    {mf : (companions hP).Marked f} {mg : (companions hP).Marked g}
    {u : baseHom f ⟶ baseHom (companionHom T mf.tight)}
    {v : baseHom g ⟶ baseHom (companionHom T mg.tight)}
    (hu : baseCell mf.iso.hom = u) (hv : baseCell mg.iso.hom = v) :
    baseCell ((TensorCompanions.markedTensor (tensorCompanions hP hS) f g (mf := mf)
        (mg := mg)).iso.hom) =
      (Oriented.CobBicat.tensor 1).map₂ (a := (base a, base b)) (b := (base a', base b'))
          (f := baseHom f ×ₘ baseHom g)
          (g := baseHom (companionHom T mf.tight) ×ₘ baseHom (companionHom T mg.tight))
          (u ×ₘ v) ≫
        (Oriented.CobBicat.companionSum (baseTight mf.tight) (baseTight mg.tight)).hom := by
  subst hu hv
  exact (baseCell_comp _ _).trans (congrArg₂ (fun x y => x ≫ y) (baseCell_map₂ hP hS _)
    (baseCell_sumCell_hom hP hS mf.tight mg.tight))

/-- The class of the marking of a composite. -/
theorem baseCell_markedComp (f : a ⟶ b) (g : b ⟶ c) {mf : (companions hP).Marked f}
    {mg : (companions hP).Marked g} {u : baseHom f ⟶ baseHom (companionHom T mf.tight)}
    {v : baseHom g ⟶ baseHom (companionHom T mg.tight)}
    (hu : baseCell mf.iso.hom = u) (hv : baseCell mg.iso.hom = v) :
    baseCell ((Companions.markedComp (companions hP) f g (mf := mf) (mg := mg)).iso.hom) =
      u ▷ baseHom g ≫ baseHom (companionHom T mf.tight) ◁ v ≫
        (Oriented.CobBicat.companionComp (baseTight mf.tight) (baseTight mg.tight)).hom := by
  subst hu hv
  exact (baseCell_comp _ _).trans (congrArg₂ (fun x y => x ≫ y) (baseCell_whiskerRight _ g)
    ((baseCell_comp _ _).trans (congrArg₂ (fun x y => x ≫ y) (baseCell_whiskerLeft _ _)
      (baseCell_compCell_hom hP mf.tight mg.tight))))

/-- A square between 1-morphisms with structural markings is canonical when it is so below. -/
theorem isCanonical_overCell (hS : SumLaws O) {f : a ⟶ b} {g : a' ⟶ b'}
    {mf : (companions hP).Marked f}
    {mg : (companions hP).Marked g} {φ : (companions hP).Tight a a'}
    {ψ : (companions hP).Tight b b'} {p : (baseHom f).carrier → (baseHom g).carrier}
    (h : IsOverMap T P φ ψ p) (hf : IsStructuralIso P mf.iso) (hg : IsStructuralIso P mg.iso)
    {u : baseHom f ⟶ baseHom (companionHom T mf.tight)}
    {v : baseHom g ⟶ baseHom (companionHom T mg.tight)}
    (hu : baseCell mf.iso.hom = u) (hv : baseCell mg.iso.hom = v)
    (e : (companions hP).trans mf.tight ψ = (companions hP).trans φ mg.tight)
    (hc : ((Oriented.CobBicat.companions 1).cell (baseTight φ) (baseTight ψ) p h.choose).hom ≫
        𝟙 (baseHom (companionHom T φ)) ▷ baseHom g ≫
          baseHom (companionHom T φ) ◁ v ≫
          (Oriented.CobBicat.companionComp (baseTight φ) (baseTight mg.tight)).hom =
      (u ▷ baseHom (companionHom T ψ) ≫
          baseHom (companionHom T mf.tight) ◁ 𝟙 (baseHom (companionHom T ψ)) ≫
          (Oriented.CobBicat.companionComp (baseTight mf.tight) (baseTight ψ)).hom) ≫
        eqToHom (congrArg baseHom (congrArg (companions hP).companion e))) :
    @Companions.IsCanonical _ _ (companions hP) _ _ (f ≫ (companions hP).companion ψ)
      ((companions hP).companion φ ≫ g)
      (Companions.markedComp (companions hP) f ((companions hP).companion ψ)
        (mf := mf) (mg := Companions.markedCompanion (companions hP) ψ))
      (Companions.markedComp (companions hP) ((companions hP).companion φ) g
        (mf := Companions.markedCompanion (companions hP) φ) (mg := mg))
      ((companions hP).cell φ ψ p h).hom := by
  have s := hP.toIsClosedStructural
  subst hu hv
  refine ⟨⟨e, IsStructuralIso.hom_ext s
    (IsStructuralIso.trans s (isStructuralIso_overCell hP h)
      (isStructuralIso_markedComp hP hS (mf := Companions.markedCompanion (companions hP) φ)
        (mg := mg) (isStructuralIso_markedCompanion φ) hg)).1
    (IsStructuralIso.trans s
      (isStructuralIso_markedComp hP hS (mf := mf)
        (mg := Companions.markedCompanion (companions hP) ψ) hf
        (isStructuralIso_markedCompanion ψ))
      (.eqToIso s (congrArg (companions hP).companion e))).1 ?_⟩⟩
  exact ((baseCell_comp _ _).trans (congrArg₂ (fun x y => x ≫ y) (baseCell_overCell hP h)
    (baseCell_markedComp ((companions hP).companion φ) g
      (mf := Companions.markedCompanion (companions hP) φ) (mg := mg) (baseCell_id _) rfl))).trans
    (hc.trans ((baseCell_comp _ _).trans (congrArg₂ (fun x y => x ≫ y)
      (baseCell_markedComp f ((companions hP).companion ψ) (mf := mf)
        (mg := Companions.markedCompanion (companions hP) ψ) rfl (baseCell_id _))
      (baseCell_eqToHom _))).symm)

/-- The symmetric monoidal data: the empty object and the canonical diffeomorphisms of disjoint
unions. -/
def symMonData : SymMonCompanions (tensorCompanions hP hS (hO := hO)) where
  unit := unitObj hO
  assoc := assocEquiv hF
  left := leftEquiv hF
  right := rightEquiv hF
  assoc_hom_canonical φ ψ χ := by
    refine isCanonical_overCell hS (hP := hP) _
      (isStructuralIso_markedTensor hP hS (isStructuralIso_markedTensor hP hS
        (isStructuralIso_markedCompanion φ) (isStructuralIso_markedCompanion ψ))
        (isStructuralIso_markedCompanion χ))
      (isStructuralIso_markedTensor hP hS (isStructuralIso_markedCompanion φ)
        (isStructuralIso_markedTensor hP hS (isStructuralIso_markedCompanion ψ)
          (isStructuralIso_markedCompanion χ)))
      (baseCell_markedTensor _ _ (baseCell_markedTensor _ _ (baseCell_id _) (baseCell_id _))
        (baseCell_id _))
      (baseCell_markedTensor _ _ (baseCell_id _)
        (baseCell_markedTensor _ _ (baseCell_id _) (baseCell_id _)))
      (TightMap.ext fun x => by rcases x with (x | x) | x <;> rfl) ?_
    exact (Oriented.CobBicat.assoc_canonical (baseTight φ) (baseTight ψ)
      (baseTight χ)).out.choose_spec
  assoc_inv_canonical φ ψ χ := by
    refine isCanonical_overCell hS (hP := hP) _
      (isStructuralIso_markedTensor hP hS (isStructuralIso_markedCompanion φ)
        (isStructuralIso_markedTensor hP hS (isStructuralIso_markedCompanion ψ)
          (isStructuralIso_markedCompanion χ)))
      (isStructuralIso_markedTensor hP hS (isStructuralIso_markedTensor hP hS
        (isStructuralIso_markedCompanion φ) (isStructuralIso_markedCompanion ψ))
        (isStructuralIso_markedCompanion χ))
      (baseCell_markedTensor _ _ (baseCell_id _)
        (baseCell_markedTensor _ _ (baseCell_id _) (baseCell_id _)))
      (baseCell_markedTensor _ _ (baseCell_markedTensor _ _ (baseCell_id _) (baseCell_id _))
        (baseCell_id _))
      (TightMap.ext fun x => by rcases x with x | x | x <;> rfl) ?_
    exact (Oriented.CobBicat.assocInv_canonical (baseTight φ) (baseTight ψ)
      (baseTight χ)).out.choose_spec
  pentagon_app _ _ _ _ := TightMap.ext fun x => by rcases x with ((x | x) | x) | x <;> rfl
  left_triangle_app _ _ := TightMap.ext fun x => by
    rcases x with (x | x) | x
    · exact (TightMap.isEmpty_bounding_empty.false x).elim
    · rfl
    · rfl
  middle_triangle_app _ _ := TightMap.ext fun x => by
    rcases x with (x | x) | x
    · rfl
    · exact (TightMap.isEmpty_bounding_empty.false x).elim
    · rfl
  right_triangle_app _ _ := TightMap.ext fun x => by
    rcases x with (x | x) | x
    · rfl
    · rfl
    · exact (TightMap.isEmpty_bounding_empty.false x).elim
  pentagon_core _ _ _ _ := funext fun x => by rcases x with ((x | x) | x) | x <;> rfl
  left_triangle_core _ _ := funext fun x => by
    rcases x with (x | x) | x
    · exact ((BordismB.isEmpty_cylinder_empty 1).false x).elim
    · rfl
    · rfl
  middle_triangle_core _ _ := funext fun x => by
    rcases x with (x | x) | x
    · rfl
    · exact ((BordismB.isEmpty_cylinder_empty 1).false x).elim
    · rfl
  right_triangle_core _ _ := funext fun x => by
    rcases x with (x | x) | x
    · rfl
    · rfl
    · exact ((BordismB.isEmpty_cylinder_empty 1).false x).elim
  braid := braidEquiv hF
  braid_canonical φ ψ := by
    refine isCanonical_overCell hS (hP := hP) _
      (isStructuralIso_markedTensor hP hS (isStructuralIso_markedCompanion φ)
        (isStructuralIso_markedCompanion ψ))
      (isStructuralIso_markedTensor hP hS (isStructuralIso_markedCompanion ψ)
        (isStructuralIso_markedCompanion φ))
      (baseCell_markedTensor _ _ (baseCell_id _) (baseCell_id _))
      (baseCell_markedTensor _ _ (baseCell_id _) (baseCell_id _))
      (TightMap.ext fun x => by rcases x with x | x <;> rfl) ?_
    exact (Oriented.CobBicat.braid_canonical (baseTight φ) (baseTight ψ)).out.choose_spec
  symm_app _ _ := TightMap.ext fun x => by rcases x with x | x <;> rfl
  symm_core _ _ := funext fun x => by rcases x with x | x <;> rfl
  hexR_app _ _ _ := TightMap.ext fun x => by rcases x with (x | x) | x <;> rfl
  hexS_app _ _ _ := TightMap.ext fun x => by rcases x with x | x | x <;> rfl
  hexR_core _ _ _ := funext fun x => by rcases x with (x | x) | x <;> rfl
  hexS_core _ _ _ := funext fun x => by rcases x with x | x | x <;> rfl

end BordismPresentation.Signature

end
