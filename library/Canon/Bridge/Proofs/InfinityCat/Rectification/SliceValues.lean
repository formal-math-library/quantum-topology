/-
The slice cocone of a section over the identity of the vertex.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Properties.FatSlice
import Canon.Bridge.Proofs.InfinityCat.Rectification.Diagram
import Canon.Bridge.Proofs.InfinityCat.Rectification.LargeSections
import Canon.Bridge.Proofs.InfinityCat.SliceCoCartesian

/-!
# Slice cocones over the identity of the vertex

Let a map into the simplices with slice sections lie over finite pointed sets.  On the simplices
over the identity in the slice over a vertex, the evaluation at the identity of the cocone of its
section is the collapsing cylinder followed by the value of the map.

## Main results

* `InfinityCat.Rectification.evalId_map_fibre`
* `InfinityCat.Rectification.sliceCocone_evalFibre`
* `InfinityCat.Rectification.vertexValue_evalFibre`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open Canon (SegalGamma)
open Canon.RelativeExtension

namespace InfinityCat.Rectification

noncomputable section

variable {I : Type u} [Category.{0} I] {C : SSet.{u}} {p : C ⟶ nerve I}

/-- A simplex with a slice section over a constant chain has the component at its last vertex
with its value as evaluation. -/
theorem evalId_map_fibre {k : ℕ} (s : SectionSimplex p k) {j : I}
    (hb : s.base = (Functor.const _).obj j) :
    (evalId p j).app (op ⦋k⦌) (((straighten p).map
      (eqToHom (Functor.congr_obj hb (Fin.last k)))).app (op ⦋k⦌) (s.fibre (Fin.last k))) =
      s.value := by
  obtain ⟨b, sect, hs⟩ := s
  obtain rfl : b = (Functor.const _).obj j := hb
  refine congrArg (sect.app (op ⦋k⦌)) (Subtype.ext (Prod.ext ?_ ?_))
  · exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))
  refine CategoryTheory.Functor.ext (fun l => ?_) fun l l' g => ?_
  · exact congrArg Arrow.mk ((Category.id_comp _).trans (Category.id_comp _))
  · refine Arrow.hom_ext _ _ ?_ ?_
    · refine Eq.trans ?_ (congrArg₂ (fun a c => a ≫ _ ≫ c)
        (arrow_eqToHom_left _) (arrow_eqToHom_left _)).symm
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · refine Eq.trans ?_ (congrArg₂ (fun a c => a ≫ _ ≫ c)
        (arrow_eqToHom_right _) (arrow_eqToHom_right _)).symm
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Transports of the values of a diagram compose. -/
theorem map_eqToHom_app {J : Type*} [Category J] (F : J ⥤ SSet.{u}) {i j l : J} (h : i = j)
    (h' : j = l) {m : SimplexCategoryᵒᵖ} (z : (F.obj i).obj m) :
    (F.map (eqToHom h')).app m ((F.map (eqToHom h)).app m z) =
      (F.map (eqToHom (h.trans h'))).app m z := by
  subst h h'
  simp

variable {X V : SSet.{u}} {q : V ⟶ NFin.{u}} {π : X ⟶ NFin.{u}} {P : X _⦋0⦌ → Prop}
  (b : X ⟶ elements q)
  (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π)

/-- A simplex with constant chain has an identity as every arrow of its chain. -/
theorem exists_baseChain_map_eq_eqToHom {m : SimplexCategoryᵒᵖ} {σ : X.obj m} {j : FinPtd.{u}}
    (hσ : π.app m σ = (Functor.const _).obj j) {i l : Fin (m.unop.len + 1)} (f : i ⟶ l) :
    ∃ h, (baseChain (π ≫ toSegalNerve) σ).map f = eqToHom h :=
  ⟨congrArg FinPtd.toSegal.obj ((Functor.congr_obj hσ i).trans (Functor.congr_obj hσ l).symm), by
    show FinPtd.toSegal.map ((π.app m σ : ComposableArrows FinPtd.{u} _).map f) = _
    rw [Functor.congr_hom hσ f]
    simp [eqToHom_map]; rfl⟩

include hb in
/-- The section of a map, at a simplex over the object of a constant chain with a transport as
last arrow, evaluates to the value of the map. -/
theorem sectionOfMap_evalId {c : SegalGamma} {m : SimplexCategoryᵒᵖ}
    (y : (over (π ≫ toSegalNerve) c : SSet.{u}).obj m)
    (hy : π.app m (under y) = (Functor.const _).obj (FinPtd.ofSegal.{u}.obj c))
    (hh : ∃ h, lastHom y = eqToHom h) :
    (evalId q (FinPtd.ofSegal.{u}.obj c)).app m ((sectionOfMap _ hb).val c y trivial) =
      (b ≫ elementsToTotal q).app m (under y) := by
  obtain ⟨h, hh⟩ := hh
  obtain ⟨m⟩ := m
  induction m using SimplexCategory.rec with | _ d => ?_
  have hbase : (b.app (op ⦋d⦌) (under y)).base =
      (Functor.const _).obj (FinPtd.ofSegal.{u}.obj c) :=
    Eq.trans (congrArg (fun k : X ⟶ NFin.{u} => k.app (op ⦋d⦌) (under y)) hb) hy
  refine Eq.trans ?_ (evalId_map_fibre (b.app (op ⦋d⦌) (under y)) hbase)
  refine congrArg ((evalId q _).app _) ?_
  refine (congrArg (fun φ => ((FinPtd.ofSegal.{u} ⋙ straighten q).map φ).app _
    (Canon.RelativeNerve.lastValue _ _)) hh).trans ?_
  refine (map_eqToHom_app (FinPtd.ofSegal.{u} ⋙ straighten q) _ h _).trans ?_
  rw [Functor.comp_map, eqToHom_map FinPtd.ofSegal]
  rfl

variable (π P) in
/-- The simplices over the identity in the slice over a vertex on the vertices with a property. -/
abbrev idPart (x : X _⦋0⦌) : (slice P x : SSet.{u}).Subcomplex :=
  fibre (slicePart π x P) (overVertex.idVertex (π.app _ x))

/-- A simplex over the identity of a vertex has constant chain. -/
theorem app_idPart {x : X _⦋0⦌} {m : SimplexCategoryᵒᵖ} (σ : (idPart π P x : SSet.{u}).obj m) :
    π.app _ σ.1.1.1 = (Functor.const _).obj
      (FinPtd.ofSegal.{u}.obj (vertexObj (π ≫ toSegalNerve) x)) := by
  obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 σ.2
  refine (congrArg Subtype.val hθ).symm.trans ?_
  refine ((NFin.{u}).map_comp_apply _ _ _).symm.trans ?_
  have e : (π.app _ x : ComposableArrows FinPtd.{u} 0) = (Functor.const _).obj
      (FinPtd.ofSegal.{u}.obj (vertexObj (π ≫ toSegalNerve) x)) := ComposableArrows.ext₀ rfl
  rw [e]
  rfl

include hb in
/-- Over the identity, the cocone of the section of a map evaluates to the collapsing cylinder
followed by the value of the map. -/
theorem sliceCocone_evalFibre (x : X _⦋0⦌) :
    ((idPart π P x).ι ▷ Δ[1] ≫
        sliceCocone (π ≫ toSegalNerve) (P := P) (sectionOfMap _ hb) x (𝟙 _)) ≫
      evalFibre q (FinPtd.ofSegal.{u}.obj (vertexObj (π ≫ toSegalNerve) x)) ≫
      (fibre q (nerveEquiv.symm _)).ι =
    (idPart π P x).ι ▷ Δ[1] ≫ (slice P x).ι ▷ Δ[1] ≫ altSliceOver.slimCocone x ≫ b ≫
      elementsToTotal q := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨σ, t⟩ => ?_
  let g := (overVertex.collapseMap m.unop (stdSimplex.objEquiv t)).op
  let y := (over (π ≫ toSegalNerve) _ : SSet.{u}).map g
    (extendOver (π ≫ toSegalNerve) (𝟙 _) σ.1)
  have hu : under y = (altSliceOver.slimCocone x).app m (σ.1.1, t) := by
    refine Eq.trans ?_ (X.map_comp_apply _ _ _)
    refine congrArg (fun k => X.map k σ.1.1.1) (Quiver.Hom.unop_inj ?_)
    ext i : 3
    exact (overVertex.collapseExtend_castSucc _ i).symm
  have hy : π.app m (under y) = (Functor.const _).obj
      (FinPtd.ofSegal.{u}.obj (vertexObj (π ≫ toSegalNerve) x)) :=
    (NatTrans.naturality_apply π g _).trans
      ((congrArg ((NFin.{u}).map g) (app_idPart σ)).trans rfl)
  have hh : ∃ h, lastHom y = eqToHom h := by
    obtain ⟨h, hm⟩ := exists_baseChain_map_eq_eqToHom (app_idPart σ)
      (homOfLE (Fin.le_last (g.unop.toOrderHom (Fin.last m.unop.len))))
    refine ⟨?_, ?_⟩
    · exact (Functor.congr_obj (baseChain_map _ g _) _).trans (h.trans (last_obj _ σ.1))
    rw [lastHom_map]
    refine (congrArg (fun k => restrictHom (π ≫ toSegalNerve) g σ.1.1.1 ≫ k)
      (lastHom_mk _ _)).trans ?_
    rw [restrictHom]
    erw [hm]
    exact (congrArg₂ (· ≫ ·) (eqToHom_trans _ _) (Category.comp_id _)).trans (eqToHom_trans _ _)
  refine (sectionOfMap_evalId b hb y hy hh).trans ?_
  exact congrArg ((b ≫ elementsToTotal q).app m) hu

include hb in
/-- At the identity, the value of the section of a map at a vertex evaluates to the value of the
map. -/
theorem vertexValue_evalFibre (x : X _⦋0⦌) :
    ((evalFibre q (FinPtd.ofSegal.{u}.obj (vertexObj (π ≫ toSegalNerve) x))).app _
      (vertexValue (π ≫ toSegalNerve) (sectionOfMap _ hb) x (𝟙 _))).1 =
      (b ≫ elementsToTotal q).app _ x :=
  sectionOfMap_evalId b hb (Canon.RelativeExtension.mk _ x (𝟙 _)) (ComposableArrows.ext₀ rfl)
    ⟨rfl, lastHom_mk x _⟩

end

end InfinityCat.Rectification
