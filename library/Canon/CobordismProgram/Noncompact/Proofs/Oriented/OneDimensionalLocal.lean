import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Reindex
import Canon.Lemmas.HigherCat.VertexPowerSegal
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Adjoint

/-!
# Local maps read at last index zero

Restriction of diagrams in two directions to the last index zero has a right adjoint: the power
by the vertices of the last index.  It takes targets in one direction to targets in two, as
completeness is no part of the definition of a target.  So the restriction of a local map to the
last index zero is local.

## Main definitions

* `CobordismProgram.Oriented.vertexExtension`: the powers by the vertices of the last index.
* `CobordismProgram.Oriented.vertexExtensionAdjunction`: the adjunction.

## Main results

* `CobordismProgram.Oriented.isTarget_vertexExtension`: the powers of a target are a target.
* `CobordismProgram.Oriented.isLocal_whiskerLeft_appendLast`: local maps restrict to local maps.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismLow
open CobordismLow.Slices (appendLast forgetLast forgetAppendIso appendLastAdjunction)

noncomputable section

namespace CobordismProgram.Oriented

/-- The last entry of an index in two directions. -/
abbrev lastEntry : Local.Index 2 ⥤ SimplexCategoryᵒᵖ :=
  CategoryTheory.Prod.snd _ _ ⋙ (Pi.eval (fun _ : Fin 2 ↦ SimplexCategory) 1).op

/-- Diagrams in one direction to the powers by the vertices of the last index. -/
def vertexExtension : Local.Diagram 1 ⥤ Local.Diagram 2 where
  obj A := Functor.prod' lastEntry (forgetLast ⋙ A) ⋙ Functor.uncurry.obj vertexPower
  map {A B} p := Functor.whiskerRight
    (NatTrans.prod' (𝟙 lastEntry) (Functor.whiskerLeft forgetLast p))
    (Functor.uncurry.obj vertexPower)
  map_id A := by
    ext d L x
    rfl
  map_comp p q := by
    ext d L x
    rfl

/-- An index with its last direction at one of the vertices. -/
def vertexArrow (d : Local.Index 2) (j : Fin ((d.2.unop 1).len + 1)) :
    d ⟶ appendLast.obj (forgetLast.obj d) :=
  Prod.mkHom (𝟙 d.1) (Quiver.Hom.op (Fin.cases
    (motive := fun i ↦ (appendZeroFunctor 1 1).obj ((initFunctor 1).obj d.2.unop) i ⟶ d.2.unop i)
    (𝟙 (d.2.unop 0)) (fun i ↦ Fin.cases
      (motive := fun i ↦
        (appendZeroFunctor 1 1).obj ((initFunctor 1).obj d.2.unop) i.succ ⟶ d.2.unop i.succ)
      (SimplexCategory.const ⦋0⦌ (d.2.unop 1) j) (fun i ↦ i.elim0) i)))

/-- Moving a vertex along a map of indices. -/
theorem vertexArrow_natural {d d' : Local.Index 2} (f : d ⟶ d')
    (j : Fin ((d'.2.unop 1).len + 1)) :
    f ≫ vertexArrow d' j =
      vertexArrow d ((f.2.unop 1).toOrderHom j) ≫ (forgetLast ⋙ appendLast).map f := by
  refine Prod.ext ((Category.comp_id f.1).trans (Category.id_comp f.1).symm)
    (Quiver.Hom.unop_inj (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))
  · exact (Category.id_comp (f.2.unop 0)).trans (Category.comp_id (f.2.unop 0)).symm
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))

/-- A vertex of the index zero is the identity. -/
theorem vertexArrow_appendLast (e : Local.Index 1) :
    vertexArrow (appendLast.obj e) (0 : Fin 1) ≫ appendLast.map (forgetAppendIso.hom.app e) =
      𝟙 (appendLast.obj e) := by
  refine Prod.ext (Category.id_comp (𝟙 e.1))
    (Quiver.Hom.unop_inj (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))
  · exact Category.id_comp (𝟙 (e.2.unop 0))
  · exact SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))

/-- The arrows to the vertices, read with the last index forgotten, are the identity. -/
theorem forgetLast_vertexArrow (d : Local.Index 2) (j : Fin ((d.2.unop 1).len + 1)) :
    forgetLast.map (vertexArrow d j) ≫ forgetAppendIso.hom.app (forgetLast.obj d) =
      𝟙 (forgetLast.obj d) := by
  refine Prod.ext (Category.id_comp (𝟙 d.1))
    (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact Category.id_comp (𝟙 (d.2.unop 0))

/-- **Restriction to the last index zero is left adjoint to the powers by vertices.** -/
def vertexExtensionAdjunction :
    (Functor.whiskeringLeft (Local.Index 1) (Local.Index 2) SSet.{0}).obj appendLast ⊣
      vertexExtension :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun X ↦
            { app := fun d ↦ HigherCat.vertexPower.lift (lastEntry.obj d)
                fun j ↦ X.map (vertexArrow d j)
              naturality := fun d d' f ↦ by
                refine HigherCat.vertexPower.hom_ext fun j ↦ ?_
                refine ((X.map_comp f (vertexArrow d' j)).symm.trans
                  ((congrArg X.map (vertexArrow_natural f j)).trans (X.map_comp _ _))).trans ?_
                rfl }
          naturality := fun X Y p ↦ by
            ext d L x
            funext j
            exact congrArg (fun φ ↦ φ.app L x) (p.naturality (vertexArrow d j)).symm }
      counit :=
        { app := fun A ↦
            { app := fun e ↦ HigherCat.vertexPower.π (lastEntry.obj (appendLast.obj e))
                (A.obj (forgetLast.obj (appendLast.obj e))) (0 : Fin 1) ≫
                  A.map (forgetAppendIso.hom.app e)
              naturality := fun e e' f ↦ by
                ext L x
                exact congrArg (fun φ ↦ φ.app L (x (0 : Fin 1)))
                  ((A.map_comp _ _).symm.trans
                    ((congrArg A.map (forgetAppendIso.hom.naturality f)).trans
                      (A.map_comp _ _))) }
          naturality := fun A B p ↦ by
            ext e L x
            exact congrArg (fun φ ↦ φ.app L (x (0 : Fin 1)))
              (p.naturality (forgetAppendIso.hom.app e)).symm }
      left_triangle := by
        ext X e L x
        exact congrArg (fun φ ↦ φ.app L x) ((X.map_comp _ _).symm.trans
          ((congrArg X.map (vertexArrow_appendLast e)).trans (X.map_id _)))
      right_triangle := by
        ext A d L x
        funext j
        exact congrArg (fun φ ↦ φ.app L (x j)) ((A.map_comp _ _).symm.trans
          ((congrArg A.map (forgetLast_vertexArrow d j)).trans (A.map_id _))) }

variable (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)

/-- The powers of a target in one direction, as a `Γ`-object in bisimplicial spaces. -/
abbrev vertexTarget : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2 :=
  Functor.curry.obj (vertexExtension.obj (Functor.uncurry.obj D))

/-- A slice in the first direction, with the last entry forgotten. -/
def initSliceZero (k : Fin 2 → SimplexCategory) :
    sliceFunctor 0 k ⋙ initFunctor 1 ≅ sliceFunctor (0 : Fin 1) fun _ ↦ k 0 :=
  NatIso.ofComponents (fun a ↦ Pi.isoMk fun j ↦ match j with | 0 => Iso.refl a) fun f ↦
    funext fun j ↦ match j with | 0 => (Category.comp_id f).trans (Category.id_comp f).symm

/-- A slice in the last direction, with the last entry forgotten. -/
def initSliceOne (k : Fin 2 → SimplexCategory) :
    sliceFunctor 1 k ⋙ initFunctor 1 ≅ (Functor.const _).obj fun _ ↦ k 0 :=
  NatIso.ofComponents (fun _ ↦ Pi.isoMk fun j ↦ match j with | 0 => Iso.refl (k 0)) fun _ ↦
    funext fun j ↦ match j with | 0 => rfl

/-- The levels of the powers at a label are the powers of the levels at that label. -/
def sliceZeroIso (m : ℕ) (k : Fin 2 → SimplexCategory) :
    NUpleSimplicialSpace.slice ((vertexTarget D).obj (m : SegalGamma)) 0 k ≅
      NUpleSimplicialSpace.slice (D.obj (m : SegalGamma)) 0 (fun _ ↦ k 0) ⋙
        HigherCat.vertexPower.obj (op (k 1)) :=
  NatIso.ofComponents (fun a ↦ (HigherCat.vertexPower.obj (op (k 1))).mapIso
    ((D.obj (m : SegalGamma)).mapIso ((initSliceZero k).app a.unop).symm.op)) fun {a b} f ↦ by
    ext L x
    funext j
    have e := congrArg Quiver.Hom.op ((initSliceZero k).inv.naturality f.unop)
    exact congrArg (fun φ ↦ φ.app L (x j))
      ((congrArg (· ≫ _) ((congrArg (· ≫ _)
        (NatTrans.congr_app (D.map_id (m : SegalGamma)) _)).trans
        (Category.id_comp _))).trans (((D.obj (m : SegalGamma)).map_comp _ _).symm.trans
          ((congrArg (D.obj (m : SegalGamma)).map e.symm).trans
            ((D.obj (m : SegalGamma)).map_comp _ _))))

/-- In the last direction the powers are those of one level. -/
def sliceOneIso (m : ℕ) (k : Fin 2 → SimplexCategory) :
    NUpleSimplicialSpace.slice ((vertexTarget D).obj (m : SegalGamma)) 1 k ≅
      HigherCat.vertexPower.flip.obj ((D.obj (m : SegalGamma)).obj (op fun _ ↦ k 0)) :=
  NatIso.ofComponents (fun a ↦ (HigherCat.vertexPower.obj a).mapIso
    ((D.obj (m : SegalGamma)).mapIso ((initSliceOne k).app a.unop).symm.op)) fun {a b} f ↦ by
    ext L x
    funext j
    have e := congrArg Quiver.Hom.op ((initSliceOne k).inv.naturality f.unop)
    exact congrArg (fun φ ↦ φ.app L (x (f.unop.toOrderHom j)))
      ((congrArg (· ≫ _) ((congrArg (· ≫ _)
        (NatTrans.congr_app (D.map_id (m : SegalGamma)) _)).trans
        (Category.id_comp _))).trans (((D.obj (m : SegalGamma)).map_comp _ _).symm.trans
          ((congrArg (D.obj (m : SegalGamma)).map e.symm).trans
            (congrArg (fun g ↦ (D.obj (m : SegalGamma)).map (Quiver.Hom.op g))
              (Category.id_comp _)))))

variable {D}

/-- Powers by vertices of maps into a product form a map into the product of the powers. -/
theorem isWeakEquivalence_pi_lift_vertexPower (b : SimplexCategoryᵒᵖ) {m : ℕ} {A : SSet.{0}}
    {B : Fin m → SSet.{0}} [SSet.KanComplex A] [∀ β, SSet.KanComplex (B β)] (f : ∀ β, A ⟶ B β)
    (hf : HigherCat.IsWeakEquivalence (Limits.Pi.lift f)) :
    HigherCat.IsWeakEquivalence
      (Limits.Pi.lift fun β ↦ (HigherCat.vertexPower.obj b).map (f β)) := by
  have := HigherCat.kanComplex_pi B
  let ω : (HigherCat.vertexPower.obj b).obj (∏ᶜ B) ⟶
      ∏ᶜ fun β ↦ (HigherCat.vertexPower.obj b).obj (B β) :=
    Limits.Pi.lift fun β ↦ (HigherCat.vertexPower.obj b).map (Limits.Pi.π B β)
  have : IsIso ω := by
    refine ⟨HigherCat.vertexPower.lift b fun v ↦
      Limits.Pi.map fun β ↦ HigherCat.vertexPower.π b (B β) v, ?_, ?_⟩
    · refine HigherCat.vertexPower.hom_ext fun v ↦ Limits.Pi.hom_ext _ _ fun β ↦ ?_
      simp [ω, HigherCat.vertexPower.lift_π, HigherCat.vertexPower.map_π]
    · refine Limits.Pi.hom_ext _ _ fun β ↦ HigherCat.vertexPower.hom_ext fun v ↦ ?_
      simp [ω, HigherCat.vertexPower.map_π]
      rw [← Category.assoc, HigherCat.vertexPower.lift_π, Limits.Pi.map_π]
  have e : (HigherCat.vertexPower.obj b).map (Limits.Pi.lift f) ≫ ω =
      Limits.Pi.lift fun β ↦ (HigherCat.vertexPower.obj b).map (f β) := by
    refine Limits.Pi.hom_ext _ _ fun β ↦ ?_
    simp [ω, ← Functor.map_comp]
  rw [← e]
  exact (hf.vertexPower_map b).comp (HigherCat.isWeakEquivalence_of_isIso ω)

/-- **The powers of a target in one direction are a target in two.** -/
theorem isTarget_vertexExtension (hD : Local.IsTarget D) :
    Local.IsTarget (vertexTarget D) where
  kan d := @kanComplex_vertexPower _ _ (hD.kan (forgetLast.obj d))
  special m k := by
    refine Eq.subst (motive := fun g ↦ HigherCat.IsWeakEquivalence (Limits.Pi.lift g))
      (funext fun β ↦ ?_) (@isWeakEquivalence_pi_lift_vertexPower (op (k.unop 1)) m
        ((D.obj (m : SegalGamma)).obj ((initFunctor 1).op.obj k))
        (fun _ ↦ (D.obj (1 : ℕ)).obj ((initFunctor 1).op.obj k))
        (hD.kan ((m : SegalGamma), _)) (fun _ ↦ hD.kan (((1 : ℕ) : SegalGamma), _))
        (fun β ↦ (D.map (SegalGamma.segalMorphism m β)).app ((initFunctor 1).op.obj k))
        (hD.special m ((initFunctor 1).op.obj k)))
    ext L x
    funext j
    exact congrArg (fun φ : (D.obj (m : SegalGamma)).obj ((initFunctor 1).op.obj k) ⟶
        (D.obj (1 : ℕ)).obj ((initFunctor 1).op.obj k) ↦ φ.app L (x j))
      ((congrArg ((D.map (SegalGamma.segalMorphism m β)).app ((initFunctor 1).op.obj k) ≫ ·)
        ((D.obj ((1 : ℕ) : SegalGamma)).map_id _)).trans (Category.comp_id _)).symm
  segal m i k := by
    fin_cases i
    · exact (isSegalSpace_comp_vertexPower_obj (hD.segal m 0 fun _ ↦ k 0) (op (k 1))).of_iso
        (sliceZeroIso D m k).symm
    · exact (@isSegalSpace_vertexPower_flip_obj _ (hD.kan ((m : SegalGamma), _))).of_iso
        (sliceOneIso D m k).symm

/-- **Local maps restrict to local maps at last index zero.** -/
theorem isLocal_whiskerLeft_appendLast {X Y : Local.Diagram 2} {u : X ⟶ Y}
    (hu : Local.IsLocal u) : Local.IsLocal (Functor.whiskerLeft appendLast u) := by
  refine Local.isLocal_iff.2 fun D hD ↦ ?_
  have hT := isTarget_vertexExtension hD
  let M : Local.Diagram 1 := Local.model D
  have hM : Canon.IsInjectivelyFibrant M := Local.isInjectivelyFibrant_model hD
  let V : Local.Diagram 2 := vertexExtension.obj M
  have hV : Canon.IsInjectivelyFibrant V :=
    Canon.IsInjectivelyFibrant.of_adjunction vertexExtensionAdjunction hM
  let ι : Functor.uncurry.obj (vertexTarget D) ⟶ V :=
    (Functor.currying.counitIso.app (vertexExtension.obj (Functor.uncurry.obj D))).hom ≫
      vertexExtension.map (Canon.InjectiveReplacement.unit (Functor.uncurry.obj D))
  have hι : Canon.IsLevelwiseWeakEquivalence ι := fun d ↦ by
    refine (Canon.IsWeakEquivalence.of_isIso _).comp ?_
    exact (Bridge.isWeakEquivalence_iff _).2
      (@HigherCat.IsWeakEquivalence.vertexPower_map _ _ (lastEntry.obj d)
        (hD.kan _) (Canon.IsInjectivelyFibrant.kanComplex_obj hM _) _
        ((Bridge.isWeakEquivalence_iff _).1
          (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ (forgetLast.obj d))))
  have hRV : Canon.IsInjectivelyFibrant (Canon.InjectiveReplacement.obj V) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant
      (Canon.IsInjectivelyFibrant.kanComplex_obj hV)
  have hpost : ∀ {A B : Local.Diagram 2} (g : A ⟶ B), Canon.IsLevelwiseWeakEquivalence g →
      Canon.IsInjectivelyFibrant A → Canon.IsInjectivelyFibrant B →
      (Canon.IsWeakEquivalence (Canon.mapSpace.precomp u A) ↔
        Canon.IsWeakEquivalence (Canon.mapSpace.precomp u B)) := fun {A B} g hg hA hB ↦ by
    have hY := Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise hg hA hB Y
    have hX := Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise hg hA hB X
    have e : Canon.mapSpace.precomp u A ≫ Canon.mapSpace.postcomp X g =
        Canon.mapSpace.postcomp Y g ≫ Canon.mapSpace.precomp u B :=
      rfl
    rw [← Canon.IsWeakEquivalence.comp_iff_left hX, e, Canon.IsWeakEquivalence.comp_iff_right hY]
  have h₁ := (hpost (Canon.InjectiveReplacement.map ι)
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_map hι)
    (Local.isInjectivelyFibrant_model hT) hRV).1 (hu.isWeakEquivalence hT)
  have h₂ := (hpost (Canon.InjectiveReplacement.unit V)
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit V) hV hRV).2 h₁
  let adj := vertexExtensionAdjunction
  have e : Canon.mapSpace.precomp u V ≫ (Canon.mapSpace.adjointIso adj X M).hom =
      (Canon.mapSpace.adjointIso adj Y M).hom ≫
        Canon.mapSpace.precomp (Functor.whiskerLeft appendLast u) M :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
      adj.homEquiv_naturality_left_symm _ φ
  refine (Canon.IsWeakEquivalence.comp_iff_right
    (Canon.IsWeakEquivalence.of_isIso (Canon.mapSpace.adjointIso adj Y M).hom)).1 ?_
  rw [← e]
  exact h₂.comp (Canon.IsWeakEquivalence.of_isIso _)

end CobordismProgram.Oriented
