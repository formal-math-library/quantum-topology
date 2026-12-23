/-
The comparisons of drawn codes read on the states of tangle diagrams without ends.
-/
import Canon.Bridge.Proofs.BarNatan.Bracket
import Canon.Bridge.Proofs.ClarkMorrisonWalker.CodeComplex
import Canon.Bridge.Proofs.Export.LinkHom.PlainSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ChangeRingDegree
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Isomorphisms
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.FormalComparison

/-!
# Comparisons at the states of a tangle diagram without ends

A comparison of the formal bracket of the code of a diagram with its disoriented complex gives,
along the renaming of the states and smoothings, isomorphisms from the seamless circles of the
smoothings to the disoriented smoothings of the states that carry the edges of the cube to the
signed saddles, both ways of degree zero.

## Main results

* `Export.stateComparisonIso`: the isomorphism at a state;
* `Export.plainHomRead_comp_stateComparisonIso`: it carries edges to edges;
* `Export.stateComparisonIso_mem_ofDegree`: both directions have degree zero.
-/

noncomputable section

open CategoryTheory
open ClarkMorrisonWalker (DisCob homEquivOfRelabellings DisorientedSmoothing)
open BarNatan (OrientedTangleDiagram Cob3l cubeEdge toUndotted)
open Canon.ClarkMorrisonWalker (dottedMap plainFunctor FormalComparison UndottedDisorientedCob)

attribute [local instance] ClarkMorrisonWalker.DisorientedSmoothing.circleFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sourceFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sinkFintype

namespace Export

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The identification of morphisms keeps identities. -/
theorem homEquivOfRelabellings_id {S : DisorientedSmoothing}
    {S' : Canon.ClarkMorrisonWalker.DisorientedSmoothing}
    (α : Canon.ClarkMorrisonWalker.Relabelling S.toOther S') :
    homEquivOfRelabellings R ω α α (𝟙 _) = 𝟙 _ := by
  refine (ClarkMorrisonWalker.homEquivOfRelabellings_apply α α _).trans ?_
  exact (congrArg (fun z => ClarkMorrisonWalker.otherClass _ ≫ z ≫ ClarkMorrisonWalker.otherClass _)
    ((ClarkMorrisonWalker.toOtherDisCob R ω).map_id _)).trans
      ((congrArg (ClarkMorrisonWalker.otherClass _ ≫ ·) (Category.id_comp _)).trans
        (ClarkMorrisonWalker.otherClass_lower_upper α))

/-- Combinations of undotted surfaces of one Euler characteristic have that degree. -/
theorem dottedMap_mem_span_degree {X Y : UndottedDisorientedCob R ω} {n : ℤ} {x : X ⟶ Y}
    (hx : x ∈ UndottedDisorientedCob.ofEulerChar R ω n X Y) :
    dottedMap x ∈ Submodule.span R {z | ∃ f : Canon.ClarkMorrisonWalker.DisorientedSurface
      X.smoothing Y.smoothing, f.degree = n ∧
        z = Canon.ClarkMorrisonWalker.DisorientedLocalCob.ofSurface f} := by
  induction hx using Submodule.span_induction with
  | zero => rw [Canon.ClarkMorrisonWalker.dottedMap_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [Canon.ClarkMorrisonWalker.dottedMap_add]; exact add_mem ha hb
  | smul c a _ ha =>
    rw [Canon.ClarkMorrisonWalker.dottedMap_smul]; exact Submodule.smul_mem _ c ha
  | mem a ha =>
    obtain ⟨f, hf, hχ, rfl⟩ := ha
    refine Submodule.subset_span ⟨f, ?_, rfl⟩
    unfold Canon.ClarkMorrisonWalker.DisorientedSurface.degree
    rw [Multiset.map_congr rfl hf, hχ]
    simp

variable (X : OrientedTangleDiagram []) {hD : X.linkTangle.IsPlanar}
  (κ : FormalComparison (D := X.toCode.1.toLinkDiagram X.toCode.2) (plainFunctor R ω) hD)

/-- The smoothing of a state, seamless, as that of the drawn code. -/
def plainStateIso (hD : X.linkTangle.IsPlanar) (s : X.State) :=
  (plainFunctor R ω).mapIso ((Canon.BarNatan.UndottedCob.changeRing (Int.castRingHom R) 0).mapIso
    (X.smoothingIso hD s))

/-- The isomorphism of a comparison at a state of the diagram, forwards. -/
def stateComparisonHom (s : X.State) :
    (DisCob.of (DisorientedSmoothing.ofCircles (X.smoothing s).Loop) : DisCob R ω) ⟶
      DisCob.of (X.toCode.1.disorientedSmoothing X.toCode.2 s) :=
  (homEquivOfRelabellings R ω (plainRelabelling (X.smoothing s))
    (X.toCode.1.codeRelabelling X.toCode.2 (X.toCode.1.mem_stateFinset s))).symm
      (dottedMap ((plainStateIso X hD s).hom ≫ (κ.iso (X.stateSet s)).hom))

/-- The isomorphism of a comparison at a state of the diagram, backwards. -/
def stateComparisonInv (s : X.State) :
    (DisCob.of (X.toCode.1.disorientedSmoothing X.toCode.2 s) : DisCob R ω) ⟶
      DisCob.of (DisorientedSmoothing.ofCircles (X.smoothing s).Loop) :=
  (homEquivOfRelabellings R ω (X.toCode.1.codeRelabelling X.toCode.2
    (X.toCode.1.mem_stateFinset s)) (plainRelabelling (X.smoothing s))).symm
      (dottedMap ((κ.iso (X.stateSet s)).inv ≫ (plainStateIso X hD s).inv))

theorem homEquiv_stateComparisonHom (s : X.State) :
    homEquivOfRelabellings R ω (plainRelabelling (X.smoothing s))
        (X.toCode.1.codeRelabelling X.toCode.2 (X.toCode.1.mem_stateFinset s))
        (stateComparisonHom X κ s) =
      dottedMap ((plainStateIso X hD s).hom ≫ (κ.iso (X.stateSet s)).hom) :=
  LinearEquiv.apply_symm_apply _ _

theorem homEquiv_stateComparisonInv (s : X.State) :
    homEquivOfRelabellings R ω (X.toCode.1.codeRelabelling X.toCode.2
        (X.toCode.1.mem_stateFinset s)) (plainRelabelling (X.smoothing s))
        (stateComparisonInv X κ s) =
      dottedMap ((κ.iso (X.stateSet s)).inv ≫ (plainStateIso X hD s).inv) :=
  LinearEquiv.apply_symm_apply _ _

/-- **The isomorphism of a comparison at a state of the diagram.** -/
def stateComparisonIso (s : X.State) :
    (DisCob.of (DisorientedSmoothing.ofCircles (X.smoothing s).Loop) : DisCob R ω) ≅
      DisCob.of (X.toCode.1.disorientedSmoothing X.toCode.2 s) where
  hom := stateComparisonHom X κ s
  inv := stateComparisonInv X κ s
  hom_inv_id := by
    refine (homEquivOfRelabellings R ω (plainRelabelling (X.smoothing s))
      (plainRelabelling (X.smoothing s))).injective ?_
    rw [ClarkMorrisonWalker.homEquivOfRelabellings_comp _
      (X.toCode.1.codeRelabelling X.toCode.2 (X.toCode.1.mem_stateFinset s)),
      homEquiv_stateComparisonHom, homEquiv_stateComparisonInv, homEquivOfRelabellings_id]
    exact ((Canon.ClarkMorrisonWalker.dottedMap_comp _ _).symm.trans
      (congrArg dottedMap ((plainStateIso X hD s ≪≫ κ.iso (X.stateSet s)).hom_inv_id))).trans
        ((UndottedDisorientedCob.toDotted R ω).map_id _)
  inv_hom_id := by
    refine (homEquivOfRelabellings R ω
      (X.toCode.1.codeRelabelling X.toCode.2 (X.toCode.1.mem_stateFinset s))
      (X.toCode.1.codeRelabelling X.toCode.2 (X.toCode.1.mem_stateFinset s))).injective ?_
    rw [ClarkMorrisonWalker.homEquivOfRelabellings_comp _ (plainRelabelling (X.smoothing s)),
      homEquiv_stateComparisonHom, homEquiv_stateComparisonInv, homEquivOfRelabellings_id]
    exact ((Canon.ClarkMorrisonWalker.dottedMap_comp _ _).symm.trans
      (congrArg dottedMap ((plainStateIso X hD s ≪≫ κ.iso (X.stateSet s)).inv_hom_id))).trans
        ((UndottedDisorientedCob.toDotted R ω).map_id _)

/-- The edge of the cube, seamless and over `R`, between the drawn states. -/
theorem plain_map_edge_comp_plainStateIso (s t : X.State) :
    (plainFunctor R ω).map ((Canon.BarNatan.UndottedCob.changeRing (Int.castRingHom R) 0).map
        (toUndotted.map ((Cob3l.quotient 0).map
          (cubeEdge X.cubeFreeMap Fin.instLinearOrder s t)))) ≫ (plainStateIso X hD t).hom =
      (plainStateIso X hD s).hom ≫ (plainFunctor R ω).map
        (Canon.UnorientedVirtualTangleDiagram.edgeEntry R hD (X.stateSet s) (X.stateSet t)) := by
  refine Eq.trans ?_ (congrArg (fun z => (plainStateIso X hD s).hom ≫ (plainFunctor R ω).map z)
    (Canon.UnorientedVirtualTangleDiagram.changeRing_edgeEntry (Int.castRingHom R) hD
      (X.stateSet s) (X.stateSet t)))
  refine (Functor.map_comp _ _ _).symm.trans (Eq.trans ?_ (Functor.map_comp _ _ _))
  refine congrArg (plainFunctor R ω).map ?_
  refine (Functor.map_comp _ _ _).symm.trans (Eq.trans ?_ (Functor.map_comp _ _ _))
  exact congrArg _ (OrientedTangleDiagram.smoothingIso_hom_comp_edgeEntry hD s t).symm

/-- **The isomorphisms carry the edges of the cube to the signed saddles.** -/
theorem plainHomRead_comp_stateComparisonIso (s t : X.State) :
    plainHomRead R ω ((Cob3l.quotient 0).map
        (cubeEdge X.cubeFreeMap Fin.instLinearOrder s t)) ≫ (stateComparisonIso X κ t).hom =
      (stateComparisonIso X κ s).hom ≫ X.toCode.1.edgeMap X.toCode.2 R ω s t := by
  refine (homEquivOfRelabellings R ω (plainRelabelling (X.smoothing s))
    (X.toCode.1.codeRelabelling X.toCode.2 (X.toCode.1.mem_stateFinset t))).injective ?_
  refine (ClarkMorrisonWalker.homEquivOfRelabellings_comp _ (plainRelabelling (X.smoothing t))
    _ _ _).trans (Eq.trans ?_ (ClarkMorrisonWalker.homEquivOfRelabellings_comp _
      (X.toCode.1.codeRelabelling X.toCode.2 (X.toCode.1.mem_stateFinset s)) _ _ _).symm)
  refine (congrArg₂ (· ≫ ·) (homEquiv_plainHomRead _)
    (homEquiv_stateComparisonHom X κ t)).trans (Eq.trans ?_ (congrArg₂ (· ≫ ·)
      (homEquiv_stateComparisonHom X κ s) (X.toCode.1.codeHom_edgeMap X.toCode.2 s t)).symm)
  refine (Canon.ClarkMorrisonWalker.dottedMap_comp _ _).symm.trans (Eq.trans ?_
    (Canon.ClarkMorrisonWalker.dottedMap_comp _ _))
  refine congrArg dottedMap ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (plain_map_edge_comp_plainStateIso X (hD := hD) s t)).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (κ.map_edge (X.stateSet s) (X.stateSet t))

/-- Both directions of the renaming of a state have Euler characteristic zero. -/
theorem plainStateIso_mem (hD : X.linkTangle.IsPlanar) (s : X.State) :
    (plainStateIso (R := R) (ω := ω) X hD s).hom ∈
        UndottedDisorientedCob.ofEulerChar R ω 0 _ _ ∧
      (plainStateIso (R := R) (ω := ω) X hD s).inv ∈
        UndottedDisorientedCob.ofEulerChar R ω 0 _ _ :=
  ⟨Canon.ClarkMorrisonWalker.plainFunctor_map_mem_ofEulerChar
      (Canon.BarNatan.UndottedCob.changeRing_map_mem_homDegree _
        (Canon.BarNatan.relabelIso_mem_homDegree _ _).1),
    Canon.ClarkMorrisonWalker.plainFunctor_map_mem_ofEulerChar
      (Canon.BarNatan.UndottedCob.changeRing_map_mem_homDegree _
        (Canon.BarNatan.relabelIso_mem_homDegree _ _).2)⟩

/-- **Both directions have degree zero.** -/
theorem stateComparisonIso_mem_ofDegree (s : X.State) :
    (stateComparisonIso X κ s).hom ∈ DisCob.ofDegree R ω 0 _ _ ∧
      (stateComparisonIso X κ s).inv ∈ DisCob.ofDegree R ω 0 _ _ := by
  have key : ∀ {S T : DisorientedSmoothing} {S' T' : UndottedDisorientedCob R ω}
      (α : Canon.ClarkMorrisonWalker.Relabelling S.toOther S'.smoothing)
      (β : Canon.ClarkMorrisonWalker.Relabelling T.toOther T'.smoothing) {x : S' ⟶ T'},
      x ∈ UndottedDisorientedCob.ofEulerChar R ω 0 S' T' →
      (homEquivOfRelabellings R ω α β).symm (dottedMap x) ∈ DisCob.ofDegree R ω 0 S T := by
    intro S T S' T' α β x hx
    have h := dottedMap_mem_span_degree hx
    rw [← ClarkMorrisonWalker.map_ofDegree_homEquivOfRelabellings α β] at h
    obtain ⟨y, hy, e⟩ := h
    rw [← e]
    exact Set.mem_of_eq_of_mem ((homEquivOfRelabellings R ω α β).symm_apply_apply y) hy
  refine ⟨key (S' := (plainFunctor R ω).obj _) (T' := ⟨_, _⟩) _ _ ?_,
    key (S' := ⟨_, _⟩) (T' := (plainFunctor R ω).obj _) _ _ ?_⟩
  · exact zero_add (0 : ℤ) ▸ Canon.ClarkMorrisonWalker.comp_mem_ofEulerChar
      (plainStateIso_mem X hD s).1 (κ.hom_mem _)
  · exact zero_add (0 : ℤ) ▸ Canon.ClarkMorrisonWalker.comp_mem_ofEulerChar
      (κ.inv_mem _) (plainStateIso_mem X hD s).2

end Export

end
