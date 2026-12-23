/-
Colimit cocones of sections with equivalent maps.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Agree.Total
import Canon.Bridge.Proofs.InfinityCat.Rectification.LargeSections
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.CollageStage
import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance

/-!
# Sections with equivalent maps into the relative nerve

A map over finite pointed sets from a cylinder into the relative nerve gives at every vertex a
homotopy between the slice cocones of the sections of its two ends.  So sections whose maps are
equivalent over finite pointed sets have colimit cocones at the same vertices.

## Main results

* `InfinityCat.Rectification.sectionOfMap_mapOfSection_val`
* `InfinityCat.Rectification.isColimitCylinder_sliceCocone_iff_of_areNaturallyEquivalentOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open Canon (SegalGamma)
open Canon.RelativeExtension

namespace InfinityCat.Rectification

noncomputable section

variable {X : SSet.{u}} {π : X ⟶ NFin.{u}} {G : FinPtd.{u} ⥤ SSet.{u}}

/-- Simplices over an object with equal simplices and compatible arrows are equal. -/
theorem mk_congr_eqToHom {c : SegalGamma} {m : SimplexCategoryᵒᵖ} {y y' : X.obj m} (e : y = y')
    (φ' : (baseChain (π ≫ toSegalNerve) y').obj (Fin.last m.unop.len) ⟶ c) {a : SegalGamma}
    (h : (baseChain (π ≫ toSegalNerve) y).obj (Fin.last m.unop.len) = a) (h') :
    Canon.RelativeExtension.mk (π ≫ toSegalNerve) y (eqToHom h ≫ eqToHom h' ≫ φ') =
      Canon.RelativeExtension.mk (π ≫ toSegalNerve) y' φ' := by
  subst e h
  rw [eqToHom_refl, Category.id_comp, Category.id_comp]

/-- The section of the map of a section has its values. -/
theorem sectionOfMap_mapOfSection_val
    (Φ : PartialSection (π ≫ toSegalNerve) (FinPtd.ofSegal.{u} ⋙ G) fun {_} _ => True)
    {c : SegalGamma} {m : SimplexCategoryᵒᵖ}
    (x : (over (π ≫ toSegalNerve) c : SSet.{u}).obj m) :
    (sectionOfMap (mapOfSection Φ) (mapOfSection_base Φ)).val c x trivial =
      Φ.val c x trivial := by
  obtain ⟨σ, φ, rfl⟩ : ∃ σ φ, x = Canon.RelativeExtension.mk (π ≫ toSegalNerve) σ φ :=
    ⟨_, _, eq_mk x⟩
  refine (PartialSection.ofMapVal_mk (W := ⊤) ((⊤ : X.Subcomplex).ι ≫ mapOfSection Φ ≫
    (segalReindexIso G).inv) (base_comp_segalReindexIso_inv _ (mapOfSection_base Φ)) σ φ
    (Set.mem_univ σ)).trans ?_
  obtain ⟨m⟩ := m
  induction m using SimplexCategory.rec with | _ d => ?_
  let j : Fin (d + 1) := Fin.last d
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((FinPtd.ofSegal.{u} ⋙ G).map_comp _ φ) (op ⦋d⦌)) (Φ.toMapFibre σ j)).symm.trans ?_
  refine (Φ.val_push _ _ trivial).symm.trans (Φ.val_congr ?_ _ trivial)
  rw [overMap_mk]
  refine mk_congr_eqToHom ?_ φ _ _
  exact (congrArg (fun k => X.map k σ) (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ rfl)))).trans (X.map_id_apply _ σ)

variable (π) in
/-- A simplex over an object with a simplex of the interval, over the object. -/
def cylinderOver (c : SegalGamma) :
    (over (π ≫ toSegalNerve) c : SSet.{u}) ⊗ Δ[1] ⟶
      over ((fst X Δ[1] ≫ π) ≫ toSegalNerve) c where
  app m := ↾fun z => (⟨((under z.1, z.2), z.1.1.2), z.1.2⟩ :
    (over ((fst X Δ[1] ≫ π) ≫ toSegalNerve) c : SSet.{u}).obj m)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

variable {H : X ⊗ Δ[1] ⟶ Canon.relativeNerve G}
  (hH : H ≫ relativeNerveBase G = fst _ _ ≫ π)

/-- The values of the section of a map from a cylinder on an end are those of the section of the
end. -/
theorem val_cylinderOver_const {f : X ⟶ Canon.relativeNerve G}
    (hf : f ≫ relativeNerveBase G = π) (i : Fin 2) {c : SegalGamma} {m : SimplexCategoryᵒᵖ}
    (y : (over (π ≫ toSegalNerve) c : SSet.{u}).obj m)
    (hfH : H.app m (under y, stdSimplex.const 1 i m) = f.app m (under y)) :
    (sectionOfMap H hH).val c ((cylinderOver π c).app m (y, stdSimplex.const 1 i m)) trivial =
      (sectionOfMap f hf).val c y trivial :=
  congrArg (((FinPtd.ofSegal.{u} ⋙ G).map (lastHom y)).app m)
    (Canon.RelativeNerve.lastValue_congr (congrArg ((segalReindexIso G).inv.app m) hfH) _ _)

include hH in
/-- An invertible transformation over finite pointed sets in the relative nerve gives an
equivalence between the values of the section at the ends. -/
theorem isEquivalenceEdge_val_cylinderOver (hHi : IsInvertibleTransformation H)
    (hF : ∀ i, SSet.Quasicategory (G.obj i)) {c : SegalGamma}
    (y : (over (π ≫ toSegalNerve) c : SSet.{u}) _⦋0⦌) :
    IsEquivalenceEdge_o (Edge.mk' ((sectionOfMap H hH).val c ((cylinderOver π c).app (op ⦋1⦌)
      ((over (π ≫ toSegalNerve) c : SSet.{u}).σ 0 y, stdSimplex.objMk₁ 1)) trivial)) := by
  have := quasicategory_relativeNerve_finPtd G hF
  have := Canon.RelativeNerve.quasicategory_relativeNerve (FinPtd.ofSegal.{u} ⋙ G) fun _ => hF _
  let σ : X _⦋1⦌ := X.σ 0 (under y)
  let t : (Canon.relativeNerve (FinPtd.ofSegal.{u} ⋙ G)) _⦋1⦌ :=
    (segalReindexIso G).inv.app _ (H.app _ (σ, stdSimplex.objMk₁ 1))
  have hb : t.base = (Functor.const _).obj ((baseChain (π ≫ toSegalNerve) (under y)).obj 0) := by
    have e : t.base = baseChain (π ≫ toSegalNerve) σ :=
      congrArg (fun k : X ⊗ Δ[1] ⟶ NFin.{u} =>
        (k.app (op ⦋1⦌) (σ, stdSimplex.objMk₁ 1) : ComposableArrows FinPtd.{u} 1) ⋙
          FinPtd.toSegal) hH
    refine e.trans ((baseChain_map _ (SimplexCategory.σ 0).op (under y)).trans ?_)
    exact CategoryTheory.Functor.hext (fun a =>
      congrArg (baseChain (π ≫ toSegalNerve) (under y)).obj (Subsingleton.elim (α := Fin 1) _ 0))
      fun a a' f => map_heq_map _ (Subsingleton.elim (α := Fin 1) _ 0)
        (Subsingleton.elim (α := Fin 1) _ 0) _ (𝟙 0) |>.trans
          (heq_of_eq ((baseChain (π ≫ toSegalNerve) (under y)).map_id 0))
  have ht : Canon.RelativeNerve.IsCocartesianEdge t :=
    (Canon.RelativeNerve.isEquivalenceEdge_iff_isCocartesianEdge t hb).1
      (isEquivalenceEdge_mk'_app
        ((isInvertibleTransformation_iff_edges H).1 hHi (under y)) (segalReindexIso G).inv)
  exact isEquivalenceEdge_mk'_app
    ((Canon.RelativeNerve.isEquivalenceEdge_lastValue_iff t _).2 ht) _

variable {P : X _⦋0⦌ → Prop}

/-- The slice cocones of sections with equivalent maps are colimit cocones at the same
vertices. -/
theorem isColimitCylinder_sliceCocone_iff_of_areNaturallyEquivalentOver
    (hF : ∀ i, SSet.Quasicategory (G.obj i)) {f f' : X ⟶ Canon.relativeNerve G}
    (hf : f ≫ relativeNerveBase G = π) (hf' : f' ≫ relativeNerveBase G = π)
    (e : AreNaturallyEquivalentOver (relativeNerveBase G) f f') (x : X _⦋0⦌) {c : SegalGamma}
    (g : vertexObj (π ≫ toSegalNerve) x ⟶ c) :
    IsColimitCylinder (sliceCocone _ (P := P) (sectionOfMap f hf) x g)
        (vertexValue _ (sectionOfMap f hf) x g) ↔
      IsColimitCylinder (sliceCocone _ (P := P) (sectionOfMap f' hf') x g)
        (vertexValue _ (sectionOfMap f' hf') x g) := by
  obtain ⟨H, h₀, h₁, hH, hHi⟩ := e.exists_invertibleTransformation
  rw [hf] at hH
  have : SSet.Quasicategory ((FinPtd.ofSegal.{u} ⋙ G).obj c) := hF _
  let value : (over (π ≫ toSegalNerve) c : SSet.{u}) ⊗ Δ[1] ⟶
      (FinPtd.ofSegal.{u} ⋙ G).obj c :=
    (sectionOfMap H hH).lift _ (cylinderOver π c) fun _ _ => trivial
  have hend₀ : ∀ {m : SimplexCategoryᵒᵖ} (y : (over (π ≫ toSegalNerve) c : SSet.{u}).obj m),
      value.app m (y, stdSimplex.const 1 0 m) = (sectionOfMap f hf).val c y trivial :=
    fun {m} y => val_cylinderOver_const hH hf 0 y
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ m) (under y))
  have hend₁ : ∀ {m : SimplexCategoryᵒᵖ} (y : (over (π ≫ toSegalNerve) c : SSet.{u}).obj m),
      value.app m (y, stdSimplex.const 1 1 m) = (sectionOfMap f' hf').val c y trivial :=
    fun {m} y => val_cylinderOver_const hH hf' 1 y
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ m) (under y))
  let L : Homotopy (sliceCocone _ (P := P) (sectionOfMap f hf) x g)
      (sliceCocone _ (P := P) (sectionOfMap f' hf') x g) :=
    Homotopy.ofCylinder (sliceCylinder (π ≫ toSegalNerve) g ▷ Δ[1] ≫ value)
      (NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun z => hend₀ _))
      (NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun z => hend₁ _))
  let point : (over (π ≫ toSegalNerve) c : SSet.{u}) _⦋0⦌ :=
    Canon.RelativeExtension.mk (π ≫ toSegalNerve) x g
  let t : ((FinPtd.ofSegal.{u} ⋙ G).obj c) _⦋1⦌ :=
    value.app _ ((over (π ≫ toSegalNerve) c : SSet.{u}).σ 0 point, stdSimplex.objMk₁ 1)
  have hδ : ∀ i j : Fin 2, (∀ a : Fin 1, i.succAbove a = j) →
      ((FinPtd.ofSegal.{u} ⋙ G).obj c).δ i t =
        value.app _ (point, stdSimplex.const 1 j _) := fun i j hij => by
    refine (δ_naturality_apply value i _).symm.trans (congrArg (value.app _) (Prod.ext ?_ ?_))
    · fin_cases i
      · exact δ_comp_σ_self_apply (S := (over (π ≫ toSegalNerve) c : SSet.{u})) (i := (0 : Fin 1))
          point
      · exact δ_comp_σ_succ_apply (S := (over (π ≫ toSegalNerve) c : SSet.{u})) (i := (0 : Fin 1))
          point
    · obtain rfl := hij 0
      exact stdSimplex.obj₀Equiv.injective (by fin_cases i <;> rfl)
  let ed : Edge (vertexValue _ (sectionOfMap f hf) x g) (vertexValue _ (sectionOfMap f' hf') x g) :=
    Edge.mk t ((hδ 1 0 (by decide)).trans (hend₀ point))
      ((hδ 0 1 (by decide)).trans (hend₁ point))
  refine IsColimitCylinder.iff_of_homotopy L ?_ ed ?_ ?_
  · refine (isInvertibleTransformation_iff_isInvertible L).1
      ((isInvertibleTransformation_iff_edges L.h).2 fun z => ?_)
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
      (isEquivalenceEdge_val_cylinderOver hH hHi hF
        ((sliceCylinder (π ≫ toSegalNerve) g).app _ z))
    exact congrArg (fun w => value.app _ (w, stdSimplex.objMk₁ 1))
      (σ_naturality_apply (sliceCylinder (π ≫ toSegalNerve) g) 0 z).symm
  · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) rfl
      (isEquivalenceEdge_val_cylinderOver hH hHi hF point)
  · show SSet.ι₁ ▷ Δ[1] ≫ sliceCylinder (π ≫ toSegalNerve) g ▷ Δ[1] ≫ value =
      snd _ _ ≫ yonedaEquiv.symm t
    have hs : SSet.ι₁ ≫ sliceCylinder (π ≫ toSegalNerve) g (P := P) = SSet.const point := by
      refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun σ => ?_)
      refine Eq.trans ?_ (congrArg ((over (π ≫ toSegalNerve) c : SSet.{u}).map
        (SimplexCategory.const m.unop ⦋0⦌ 0).op) (map_last_extendOver g σ))
      refine Eq.trans ?_ ((over (π ≫ toSegalNerve) c : SSet.{u}).map_comp_apply _ _ _)
      refine congrArg (fun θ => (over (π ≫ toSegalNerve) c : SSet.{u}).map θ
        (extendOver (π ≫ toSegalNerve) g σ)) (Quiver.Hom.unop_inj ?_)
      ext i : 3
      show (if (1 : Fin 2) = 0 then i.castSucc else Fin.last _) = Fin.last _
      exact if_neg (by decide)
    rw [← comp_whiskerRight_assoc, hs]
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
    show value.app n _ = ((FinPtd.ofSegal.{u} ⋙ G).obj c).map (stdSimplex.objEquiv z.2).op t
    refine Eq.trans ?_ (NatTrans.naturality_apply value (stdSimplex.objEquiv z.2).op _)
    refine congrArg (value.app n) (Prod.ext ?_ ?_)
    · refine Eq.trans ?_ ((over (π ≫ toSegalNerve) c : SSet.{u}).map_comp_apply _ _ point)
      exact congrArg (fun k => (over (π ≫ toSegalNerve) c : SSet.{u}).map k point)
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
    · exact SSet.stdSimplex.ext _ _ fun a => by
        show stdSimplex.asOrderHom z.2 a = stdSimplex.asOrderHom
          (stdSimplex.objMk₁ (n := 1) 1 : (Δ[1] : SSet.{u}) _⦋1⦌) (stdSimplex.asOrderHom z.2 a)
        generalize stdSimplex.asOrderHom z.2 a = w
        fin_cases w <;> rfl

end

end InfinityCat.Rectification
