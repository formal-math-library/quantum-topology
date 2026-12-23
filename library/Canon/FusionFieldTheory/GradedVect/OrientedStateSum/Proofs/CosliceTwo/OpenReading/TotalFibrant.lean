/-
Total simplicial spaces are injectively fibrant.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfaceFibration
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ExactBase
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointInvariance

/-!
# Total simplicial spaces are injectively fibrant

A map into the diagram of total simplicial spaces is one map to the replacement from its values at
the joins, so the diagram is injectively fibrant.  At one label a map into the total simplicial
space is one map into the diagram from one copy of its source for each map out of the label, so
total simplicial spaces are injectively fibrant, and with them the surfaces.

## Main results

* `FusionFieldTheory.Codiagonal.isInjectivelyFibrant_diagram`: **the diagram is fibrant.**
* `FusionFieldTheory.Codiagonal.isInjectivelyFibrant_total`: **total spaces are fibrant.**
* `FusionFieldTheory.CosliceTwo.isInjectivelyFibrant_surfaces`: **surfaces are fibrant.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismLow.Local (IsTarget)

noncomputable section

namespace FusionFieldTheory.Codiagonal

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **The diagram of total simplicial spaces is injectively fibrant.** -/
theorem isInjectivelyFibrant_diagram (hC : IsTarget C) :
    Canon.IsInjectivelyFibrant (diagram C) := by
  intro A B i hi hw u
  have := hi
  have : Mono (Functor.whiskerLeft joinIndex i) :=
    have : ∀ d, Mono ((Functor.whiskerLeft joinIndex i).app d) := fun d ↦
      (inferInstance : Mono (i.app (joinIndex.obj d)))
    NatTrans.mono_of_mono_app _
  obtain ⟨v, hv⟩ := CobordismLow.Local.isInjectivelyFibrant_model hC
    (Functor.whiskerLeft joinIndex i) inferInstance (fun d ↦ hw _)
    (Functor.whiskerLeft joinIndex u ≫ joinRestrict C)
  refine ⟨joinTranspose v, ?_⟩
  rw [comp_joinTranspose, hv, ← eq_joinTranspose]

/-- A number as a label. -/
abbrev lineLabel (r : ℕ) : SegalGamma := r

variable {r : ℕ} {A B : SimplicialObject SSet.{0}}

variable (r) in
/-- A simplicial space at one label, copied along the maps out of the label. -/
def lineExtension (A : SimplicialObject SSet.{0}) :
    SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  (CategoryTheory.Prod.fst _ _ ⋙ coyoneda.obj (op (lineLabel r)) ⋙ discrete) ⊗
    (CategoryTheory.Prod.snd _ _ ⋙ (Pi.eval (fun _ : Fin 1 ↦ SimplexCategory) 0).op ⋙ A)

variable (r) in
/-- The extension of a map of simplicial spaces. -/
def lineExtensionMap (i : A ⟶ B) : lineExtension r A ⟶ lineExtension r B :=
  𝟙 _ ⊗ₘ Functor.whiskerLeft (CategoryTheory.Prod.snd _ _)
    (Functor.whiskerLeft (Pi.eval (fun _ : Fin 1 ↦ SimplexCategory) 0).op i)

/-- Extensions of monomorphisms are monomorphisms. -/
theorem mono_lineExtensionMap (i : A ⟶ B) [Mono i] : Mono (lineExtensionMap r i) := by
  suffices h : ∀ d l, Mono (((lineExtensionMap r i).app d).app l) from
    have : ∀ d, Mono ((lineExtensionMap r i).app d) := fun d ↦
      have := h d
      NatTrans.mono_of_mono_app _
    NatTrans.mono_of_mono_app _
  intro d l
  refine (mono_iff_injective _).2 fun x y h ↦ Prod.ext ?_ ?_
  · exact congrArg (fun z ↦ z.1) h
  · exact (mono_iff_injective _).1 (inferInstance : Mono ((i.app _).app l))
      (congrArg (fun z ↦ z.2) h)

/-- A map out of a label and an index as a map out of the line of the index. -/
def lineExtensionPoint (x : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ)
    (h : lineLabel r ⟶ x.1) : lineIndex r (x.2.unop 0) ⟶ x :=
  (h, (lineIso.hom.app x.2.unop).op)

/-- An element of an extension. -/
def lineElem {x : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (h : lineLabel r ⟶ x.1) (a : (A.obj (op (x.2.unop 0))).obj l) :
    ((lineExtension r A).obj x).obj l :=
  (h, a)

/-- The map out of the label of an element of an extension. -/
abbrev lineElemHom {x : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : ((lineExtension r A).obj x).obj l) : lineLabel r ⟶ x.1 :=
  z.1

/-- A map into a total simplicial space as a map into the diagram. -/
def lineAdjunct (u : A ⟶ total C r) : lineExtension r A ⟶ diagram C where
  app x :=
    { app := fun l ↦ ↾fun z ↦ ((diagram C).map (lineExtensionPoint x (lineElemHom z))).app l
        ((u.app (op (x.2.unop 0))).app l z.2)
      naturality := fun l l' t ↦ by
        ext ⟨h, a⟩
        exact (congrArg (((diagram C).map (lineExtensionPoint x
            (lineElemHom (r := r) (A := A) (x := x) (h, a)))).app l')
          (NatTrans.naturality_apply (u.app _) t a)).trans (NatTrans.naturality_apply _ t _) }
  naturality x y e := by
    refine SSet.hom_ext fun l ↦ ?_
    ext z
    obtain ⟨h, a, rfl⟩ : ∃ h a, z = lineElem h a := ⟨z.1, z.2, rfl⟩
    change ((diagram C).map (lineExtensionPoint y (h ≫ e.1))).app l
        ((u.app (op (y.2.unop 0))).app l ((A.map (e.2.unop 0).op).app l a)) = _
    refine (congrArg (((diagram C).map (lineExtensionPoint y (h ≫ e.1))).app l)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (u.naturality (e.2.unop 0).op) l) a)).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app ((diagram C).map_comp
      (lineMap r (e.2.unop 0)) (lineExtensionPoint y (h ≫ e.1))) l) _).symm.trans ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app ((diagram C).map_comp
      (lineExtensionPoint x h) e) l) _)
    exact congrArg (fun v ↦ ((diagram C).map v).app l _) (Prod.ext (Category.id_comp _)
      (Quiver.Hom.unop_inj (lineIso.hom.naturality e.2.unop).symm))

/-- A map into the diagram, at one label. -/
def lineRestrict (v : lineExtension r B ⟶ diagram C) : B ⟶ total C r where
  app n :=
    { app := fun l ↦ ↾fun b ↦ (v.app (lineIndex r n.unop)).app l (lineElem (x := lineIndex r n.unop) (𝟙 _) b)
      naturality := fun l l' t ↦ by
        ext b
        exact NatTrans.naturality_apply (v.app (lineIndex r n.unop)) t
          (lineElem (x := lineIndex r n.unop) (𝟙 _) b) }
  naturality n m φ := by
    refine SSet.hom_ext fun l ↦ ?_
    ext b
    refine Eq.trans ?_
      (ConcreteCategory.congr_hom (NatTrans.congr_app (v.naturality (lineMap r φ.unop)) l) (lineElem (x := lineIndex r n.unop) (𝟙 _) b))
    exact congrArg ((v.app (lineIndex r m.unop)).app l) (Prod.ext (Category.id_comp _).symm rfl)

/-- **Total simplicial spaces are injectively fibrant.** -/
theorem isInjectivelyFibrant_total (hC : IsTarget C) :
    Canon.IsInjectivelyFibrant (total C r) := by
  intro A B i hi hw u
  have := hi
  have := mono_lineExtensionMap (r := r) i
  obtain ⟨v, hv⟩ := isInjectivelyFibrant_diagram hC (lineExtensionMap r i) inferInstance
    (fun _ ↦ Canon.IsWeakEquivalence.tensorHom (Canon.IsWeakEquivalence.id _) (hw _))
    (lineAdjunct u)
  refine ⟨lineRestrict v, NatTrans.ext (funext fun n ↦ SSet.hom_ext fun l ↦ ?_)⟩
  ext a
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hv
    (lineIndex r n.unop)) l) (lineElem (x := lineIndex r n.unop) (𝟙 _) a)).trans ?_
  have e : lineExtensionPoint (lineIndex r n.unop) (𝟙 _) = 𝟙 (lineIndex r n.unop) :=
    Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ rfl))
  exact (congrArg (fun w ↦ ((diagram C).map w).app l _) e).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((diagram C).map_id _) l) _)

end FusionFieldTheory.Codiagonal

namespace FusionFieldTheory.CosliceTwo

/-- **The surfaces at a point are injectively fibrant.** -/
theorem isInjectivelyFibrant_surfaces {Z : Canon.GammaSpace.{0} 3} {m : ℕ}
    (hZ : ∀ n, IsTarget ((levels Z).obj n))
    (z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌) :
    Canon.IsInjectivelyFibrant (surfaces Z m z) :=
  have h₀ := Codiagonal.isInjectivelyFibrant_total (r := m) (hZ (op ⦋0⦌))
  have hU : Canon.IsInjectivelyFibrant (𝟙_ (SimplicialObject SSet.{0})) := fun _ B _ _ _ _ ↦
    ⟨CartesianMonoidalCategory.toUnit B, CartesianMonoidalCategory.toUnit_unique _ _⟩
  isInjectivelyFibrant_hoPullbackFunctor
    (Codiagonal.isInjectivelyFibrant_total (hZ (op ⦋1⦌))) hU
    (Canon.isInjectivelyFibrant_tensor h₀ h₀)

end FusionFieldTheory.CosliceTwo
