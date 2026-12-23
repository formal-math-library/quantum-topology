/-
The levels of a corepresented map as a diagram of points.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.CechLevels
import Canon.Lemmas.InfinityCat.MarkedDescent.ContravariantNerveInitial

/-!
# The diagram of the initial tuples

The chosen initial tuples over the nonempty finite sets form a diagram in the target of the map,
indexed by all maps of finite sets; its edges are the images of edges from initial tuples, so
its values under a map to the nerve of a category are the levels.

## Main results

* `DerivedGeometry.tuplePower.exists_levelSection`
* `DerivedGeometry.tuplePower.levelFunctor_map_levelSection`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open InfinityCat (IsStronglyInitial relativeContravariantNerve)
open InfinityCat.relativeContravariantNerve (inclusion desc)
open InfinityCat.NerveEdge

noncomputable section

namespace DerivedGeometry.tuplePower

/-- Nonempty finite sets, in the universe of the points. -/
abbrev SmallIndex : Type (u + 1) :=
  AsSmall.{u + 1} Index

section

variable {U Y : SSet.{u + 1}} (f : U ⟶ Y)

/-- The fibre powers over the nonempty finite sets. -/
def powers : SmallIndex.{u}ᵒᵖ ⥤ SSet.{u + 1} :=
  (AsSmall.down ⋙ ObjectProperty.ι _).op ⋙ tuplePower f

/-- The common images of the tuples. -/
def powersImage : powers f ⟶ (Functor.const _).obj Y where
  app _ := (image f).app _
  naturality _ _ φ := (image f).naturality ((AsSmall.down ⋙ ObjectProperty.ι _).op.map φ)

variable {f}

/-- The components of an edge of the relative nerve over a map, starting and ending at included
vertices, form an edge into the restricted end. -/
private theorem exists_edge_of_chain {S T : SmallIndex.{u}} (φ : S ⟶ T)
    (s : InfinityCat.ContravariantNerveSimplex (powers f) ⦋1⦌)
    (hs : s.chain = ComposableArrows.mk₁ φ) {x : ((powers f).obj (op S)) _⦋0⦌}
    {y : ((powers f).obj (op T)) _⦋0⦌}
    (h₁ : (relativeContravariantNerve (powers f)).δ 1 s = (inclusion (powers f) S).app _ x)
    (h₀ : (relativeContravariantNerve (powers f)).δ 0 s = (inclusion (powers f) T).app _ y) :
    ∃ l : Edge x (((powers f).map φ.op).app _ y),
      (desc (powersImage f)).app _ s = ((powersImage f).app (op S)).app _ l.edge := by
  obtain ⟨chain, family, compat⟩ := s
  subst hs
  have value : ∀ {R : SmallIndex.{u}} (z : ((powers f).obj (op R)) _⦋0⦌) (i : Fin 2)
      (t : InfinityCat.ContravariantNerveSimplex (powers f) ⦋0⦌)
      (_ : t = (inclusion (powers f) R).app _ z), HEq (t.family ⦋0⦌ (𝟙 _)) z := by
    rintro R z i t rfl
    exact heq_of_eq (Functor.map_id_apply ((powers f).obj (op R)) _ z)
  have hy : family ⦋0⦌ (SimplexCategory.δ 0) = y := eq_of_heq
    ((congr_arg_heq (family ⦋0⦌) (Category.id_comp (SimplexCategory.δ (0 : Fin 2))).symm).trans
      (value y 1 _ h₀))
  have hx : family ⦋0⦌ (SimplexCategory.δ 1) = x := eq_of_heq
    ((congr_arg_heq (family ⦋0⦌) (Category.id_comp (SimplexCategory.δ (1 : Fin 2))).symm).trans
      (value x 0 _ h₁))
  refine ⟨Edge.mk (family ⦋1⦌ (𝟙 _)) ?_ ?_, rfl⟩
  · refine Eq.trans ?_ hx
    refine Eq.trans (compat ⦋1⦌ ⦋0⦌ (SimplexCategory.δ 1) (𝟙 _)).symm ?_
    exact eq_of_heq ((heq_of_eq (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((powers f).map_id (op S)) (op ⦋0⦌)) _)).trans
        (congr_arg_heq (family ⦋0⦌) (Category.comp_id (SimplexCategory.δ (1 : Fin 2)))))
  · refine Eq.trans (compat ⦋1⦌ ⦋0⦌ (SimplexCategory.δ 0) (𝟙 _)).symm ?_
    refine congrArg (((powers f).map φ.op).app _) (Eq.trans ?_ hy)
    exact eq_of_heq (congr_arg_heq (family ⦋0⦌) (Category.comp_id (SimplexCategory.δ (0 : Fin 2))))

/-- **The diagram of the initial tuples.**  Its edge at a map is the image of an edge from the
initial tuple to the restricted one. -/
theorem exists_levelSection (c : ∀ S : Index, ((tuplePower f).obj (op S.1)) _⦋0⦌)
    (hc : ∀ S, IsStronglyInitial (c S)) :
    ∃ L : nerve SmallIndex.{u} ⟶ Y,
      (∀ S : SmallIndex.{u}, L.app (op ⦋0⦌) (nerveEquiv.symm S) =
        ((image f).app (op (AsSmall.down.obj S).1)).app _ (c (AsSmall.down.obj S))) ∧
      ∀ {S T : SmallIndex.{u}} (φ : S ⟶ T),
        ∃ l : Edge (c (AsSmall.down.obj S)) (((tuplePower f).map
            (AsSmall.down.map φ).hom.op).app _ (c (AsSmall.down.obj T))),
          L.app (op ⦋1⦌) (ComposableArrows.mk₁ φ) =
            ((image f).app (op (AsSmall.down.obj S).1)).app _ l.edge := by
  let P := powers f
  let x : ∀ S : SmallIndex.{u}, (P.obj (op S)) _⦋0⦌ := fun S => c (AsSmall.down.obj S)
  let m : (nerve SmallIndex.{u}) _⦋0⦌ → (relativeContravariantNerve P) _⦋0⦌ := fun a =>
    (relativeContravariantNerve.inclusion P (nerveEquiv a)).app _ (x (nerveEquiv a))
  obtain ⟨σ, hσ, hσm⟩ := InfinityCat.IsInitialOver.exists_section
    (π := relativeContravariantNerve.proj P) m (fun a => nerveEquiv.injective rfl) fun a =>
      relativeContravariantNerve.isInitialOver_proj _ fun {j} h => by
        obtain rfl : nerveEquiv a = j := h
        rw [relativeContravariantNerve.firstValue_inclusion _ _ rfl, eqToHom_refl, op_id, P.map_id]
        exact hc _
  refine ⟨σ ≫ relativeContravariantNerve.desc (powersImage f), fun S => ?_, fun {S T} φ => ?_⟩
  · change (relativeContravariantNerve.desc (powersImage f)).app _ (σ.app _ _) = _
    exact (congrArg ((desc (powersImage f)).app (op ⦋0⦌))
      (hσm (nerveEquiv.symm S))).trans (ConcreteCategory.congr_hom (NatTrans.congr_app
        (relativeContravariantNerve.inclusion_desc (powersImage f) S) (op ⦋0⦌)) (x S))
  · have hS : (relativeContravariantNerve P).δ 1 (σ.app _ (ComposableArrows.mk₁ φ)) =
        (relativeContravariantNerve.inclusion P S).app _ (x S) :=
      (δ_naturality_apply σ 1 (ComposableArrows.mk₁ φ)).symm.trans
        ((congrArg (σ.app (op ⦋0⦌)) (nerve.homEquiv.symm φ :
          Edge (nerveEquiv.symm S) (nerveEquiv.symm T)).src_eq).trans (hσm (nerveEquiv.symm S)))
    have hT : (relativeContravariantNerve P).δ 0 (σ.app _ (ComposableArrows.mk₁ φ)) =
        (relativeContravariantNerve.inclusion P T).app _ (x T) :=
      (δ_naturality_apply σ 0 (ComposableArrows.mk₁ φ)).symm.trans
        ((congrArg (σ.app (op ⦋0⦌)) (nerve.homEquiv.symm φ :
          Edge (nerveEquiv.symm S) (nerveEquiv.symm T)).tgt_eq).trans (hσm (nerveEquiv.symm T)))
    have hch := ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋1⦌))
      (ComposableArrows.mk₁ φ : (nerve SmallIndex.{u}) _⦋1⦌)
    exact exists_edge_of_chain φ (σ.app _ (ComposableArrows.mk₁ φ))
      hch hS hT

end

variable {C : Type (u + 1)} [Category.{u} C] {A U Y : SSet.{u + 1}} {f : U ⟶ Y} (q : Y ⟶ A)
  (F : A ⟶ nerve C) {c : ∀ S : Index, ((tuplePower f).obj (op S.1)) _⦋0⦌}
  (hc : ∀ S, IsStronglyInitial (c S)) (L : nerve SmallIndex.{u} ⟶ Y)

include hc in
/-- The values at the edges of the diagram of initial tuples are the levels. -/
theorem levelFunctor_map_levelSection
    (hL : ∀ S : SmallIndex.{u}, L.app (op ⦋0⦌) (nerveEquiv.symm S) =
      ((image f).app (op (AsSmall.down.obj S).1)).app _ (c (AsSmall.down.obj S)))
    {S T : SmallIndex.{u}} (φ : S ⟶ T)
    (l : Edge (c (AsSmall.down.obj S)) (((tuplePower f).map
      (AsSmall.down.map φ).hom.op).app _ (c (AsSmall.down.obj T))))
    (hl : L.app (op ⦋1⦌) (ComposableArrows.mk₁ φ) =
      ((image f).app (op (AsSmall.down.obj S).1)).app _ l.edge) :
    (levelFunctor q F hc).map (AsSmall.down.map φ) =
      eqToHom (congrArg (fun y => obj (F.app _ (q.app _ y))) (hL S).symm) ≫
        hom (((nerve.homEquiv.symm φ : Edge (nerveEquiv.symm S) (nerveEquiv.symm T)).map L).map
          (q ≫ F)) ≫
        eqToHom (congrArg (fun y => obj (F.app _ (q.app _ y))) (hL T)) :=
  (levelFunctor_map_eq q F hc _ l).trans (hom_congr _ _
    (congrArg (fun y => F.app _ (q.app _ y)) (hL S).symm)
    (congrArg (fun y => F.app _ (q.app _ y)) (hL T).symm)
    (congrArg (fun y => F.app _ (q.app _ y)) hl.symm))

end DerivedGeometry.tuplePower
