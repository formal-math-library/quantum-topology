import Canon.Lemmas.BarNatan.CircleContraction
import Canon.Lemmas.BarNatan.BracketOperation
import Canon.Lemmas.BarNatan.GradedCube
import Canon.Lemmas.BarNatan.LabelCobordism
import Canon.Lemmas.BarNatan.OverState
import Canon.Lemmas.BarNatan.ReidemeisterThreeModel

/-!
# Models of the smoothings of a tangle diagram

To compute with the cobordisms between the smoothings of a tangle diagram, every smoothing is
replaced by a *model*: a smoothing with the same arcs and as many loops, whose loops are
numbered.  `BarNatan.TangleDiagram.IsModel T V` says that `V u` is a model of the smoothing of
the diagram `T`, its odd strands being over, in the state `u`.  Then the smoothing of `T` in a
state `s` is isomorphic in `Cob3l` to the model `V (T.overState s)`
(`BarNatan.TangleDiagram.IsModel.vertexIso`), by an isomorphism that is homogeneous of degree
`0` and commutes with the cobordisms along the edges of the cube
(`BarNatan.TangleDiagram.IsModel.vertexIso_naturality`) and with the cobordisms made of disks
(`BarNatan.TangleDiagram.IsModel.vertexIso_disks`).
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ}

section Disks

variable {O₁ O₂ O₁' O₂' : Smoothing k}

/-- The first boundary point on a circle depends on the arcs of the two smoothings only. -/
theorem Smoothing.circleStart_congr (a : O₁.Iso O₁') (b : O₂.Iso O₂') (i : Fin k) :
    O₁'.circleStart O₂' i = O₁.circleStart O₂ i :=
  congrArg (List.find? · (List.finRange k)) (funext fun j => decide_eq_decide.2
    (sameCircle_iff_of_iso a b i j))

/-- Renaming the loops of the two ends of the cobordism in which every circle bounds a
component of its own gives the cobordism of the same kind. -/
theorem Cobordism.transport_disksOfGenus (a : O₁.Iso O₁') (b : O₂.Iso O₂') (g : ℕ) :
    (Cobordism.disksOfGenus O₁ O₂ g).transport a b = Cobordism.disksOfGenus O₁' O₂' g := by
  refine Cobordism.ext' (fun x y => ?_) (fun x => ?_) rfl
  · rw [Cobordism.transport_rel]
    change O₁.circleLabel O₂ _ = O₁.circleLabel O₂ _ ↔ O₁'.circleLabel O₂' x = O₁'.circleLabel O₂' y
    rcases x with i | l | l <;> rcases y with j | m | m <;>
      simp [Smoothing.circleLabel, Smoothing.circleStart_congr a b]
  · rw [Cobordism.transport_genus]
    rcases x with i | l | l <;> rfl

/-- The cobordisms made of disks commute with the renamings of the loops. -/
theorem Cob3l.homMk_ofIso_comp_disks (a : O₁.Iso O₁') (b : O₂.Iso O₂') :
    Cob3l.homMk (Cobordism.ofIso a) ≫ Cob3l.homMk (Cobordism.disks O₁' O₂') =
      Cob3l.homMk (Cobordism.disks O₁ O₂) ≫ Cob3l.homMk (Cobordism.ofIso b) := by
  rw [Cob3l.homMk_comp, Cob3l.homMk_comp]
  exact congrArg Cob3l.homMk (Cobordism.ofIso_comp_eq_comp_ofIso a b _ _
    (Cobordism.transport_disksOfGenus a b 0).symm)

/-- The cobordisms made of disks commute with the morphisms given by equalities of
smoothings. -/
theorem Cob3l.homMk_disks_comp_eqToHom (h₁ : O₁ = O₁') (h₂ : O₂ = O₂') :
    Cob3l.homMk (Cobordism.disks O₁ O₂) ≫ eqToHom (congrArg Cob3l.of h₂) =
      eqToHom (congrArg Cob3l.of h₁) ≫ Cob3l.homMk (Cobordism.disks O₁' O₂') := by
  subst h₁ h₂
  simp

end Disks

namespace TangleDiagram

variable (T : TangleDiagram k)

/-- The smoothings `V u` are models of the smoothings of the tangle diagram `T` with its odd
strands over: in every state they have the same arcs and the same number of loops. -/
def IsModel (V : T.State → Smoothing k) : Prop :=
  ∀ u : T.State,
    (∀ q, (T.arcs.smoothing fun c => crossingSmoothing true (u c)).pair q = (V u).pair q) ∧
    Fintype.card (T.arcs.smoothing fun c => crossingSmoothing true (u c)).Loop =
      Fintype.card (V u).Loop

namespace IsModel

variable {T} {V : T.State → Smoothing k} (hV : T.IsModel V)

/-- The renaming of the loops of a smoothing of the diagram to those of its model. -/
noncomputable def iso (u : T.State) :
    (T.arcs.smoothing fun c => crossingSmoothing true (u c)).Iso (V u) :=
  Smoothing.Iso.ofCard (hV u).1 (hV u).2

/-- The cobordism between two models that corresponds to the cobordism between the smoothings
of the diagram: the loops of its ends are renamed. -/
noncomputable def cob (u u' : T.State) : Cobordism (V u) (V u') :=
  (T.arcs.map fun c => crossingCob true (u c) (u' c)).transport (hV.iso u) (hV.iso u')

/-- The isomorphism of `Cob3l` from a smoothing of the diagram to its model. -/
noncomputable def vertexIso (s : T.State) :
    Cob3l.of (T.smoothing s) ≅ Cob3l.of (V (T.overState s)) :=
  eqToIso (congrArg Cob3l.of (T.smoothing_eq_overState s)) ≪≫
    Cob3l.isoMk (Cobordism.ofIso (hV.iso (T.overState s)))
      (Cobordism.ofIso (hV.iso (T.overState s)).symm)
      (Cobordism.ofIso_comp_ofIso_symm _) (Cobordism.ofIso_symm_comp_ofIso _)

/-- The isomorphism from a smoothing of the diagram to its model is the renaming of the
loops. -/
theorem vertexIso_hom (s : T.State) :
    (hV.vertexIso s).hom = eqToHom (congrArg Cob3l.of (T.smoothing_eq_overState s)) ≫
      Cob3l.homMk (Cobordism.ofIso (hV.iso (T.overState s))) := by
  unfold vertexIso
  rw [Iso.trans_hom, eqToIso.hom, Cob3l.isoMk_hom]

/-- The isomorphisms to the models commute with the cobordisms between the states. -/
theorem vertexIso_naturality (s s' : T.State) :
    T.cubeEdgeMap s s' ≫ (hV.vertexIso s').hom =
      (hV.vertexIso s).hom ≫ Cob3l.homMk (hV.cob (T.overState s) (T.overState s')) := by
  have h1 := T.cubeEdgeMap_comp_eqToHom s s'
  have h2 : (Cobordism.ofIso (hV.iso (T.overState s))).comp
      (hV.cob (T.overState s) (T.overState s')) =
      (T.arcs.map fun c => crossingCob true (T.overState s c) (T.overState s' c)).comp
        (Cobordism.ofIso (hV.iso (T.overState s'))) :=
    Cobordism.ofIso_comp_eq_comp_ofIso (hV.iso (T.overState s)) (hV.iso (T.overState s')) _ _ rfl
  rw [vertexIso_hom, vertexIso_hom, ← Category.assoc, h1, Category.assoc, Category.assoc,
    Cob3l.homMk_comp, Cob3l.homMk_comp, h2]

/-- The inverse of the isomorphism from a smoothing of the diagram to its model is the inverse
renaming of the loops. -/
theorem vertexIso_inv (s : T.State) :
    (hV.vertexIso s).inv = Cob3l.homMk (Cobordism.ofIso (hV.iso (T.overState s)).symm) ≫
      eqToHom (congrArg Cob3l.of (T.smoothing_eq_overState s).symm) := by
  unfold vertexIso
  rw [Iso.trans_inv, eqToIso.inv]
  rfl

/-- The isomorphism from a smoothing of the diagram to its model is homogeneous of degree `0`
in both directions. -/
theorem vertexIso_mem_homogeneous (s : T.State) :
    (hV.vertexIso s).hom ∈ Cob3l.homogeneous (T.smoothing s) (V (T.overState s)) 0 ∧
      (hV.vertexIso s).inv ∈ Cob3l.homogeneous (V (T.overState s)) (T.smoothing s) 0 := by
  have h1 := Cob3l.comp_mem_homogeneous
    (Cob3l.eqToHom_mem_homogeneous (T.smoothing_eq_overState s))
    (Cob3l.homMk_mem_homogeneous (Cobordism.ofIso (hV.iso (T.overState s))))
  have h2 := Cob3l.comp_mem_homogeneous
    (Cob3l.homMk_mem_homogeneous (Cobordism.ofIso (hV.iso (T.overState s)).symm))
    (Cob3l.eqToHom_mem_homogeneous (T.smoothing_eq_overState s).symm)
  rw [Cobordism.degree_ofIso, add_zero] at h1 h2
  rw [vertexIso_hom, vertexIso_inv]
  exact ⟨h1, h2⟩

/-- The isomorphisms to the models commute with the cobordisms made of disks, between the
smoothings of two diagrams. -/
theorem vertexIso_disks {T' : TangleDiagram k} {V' : T'.State → Smoothing k}
    (hV' : T'.IsModel V') (s : T.State) (t : T'.State) :
    Cob3l.homMk (Cobordism.disks (T.smoothing s) (T'.smoothing t)) ≫ (hV'.vertexIso t).hom =
      (hV.vertexIso s).hom ≫
        Cob3l.homMk (Cobordism.disks (V (T.overState s)) (V' (T'.overState t))) := by
  rw [vertexIso_hom, vertexIso_hom, ← Category.assoc,
    Cob3l.homMk_disks_comp_eqToHom (T.smoothing_eq_overState s) (T'.smoothing_eq_overState t),
    Category.assoc, Category.assoc, Cob3l.homMk_ofIso_comp_disks]

end IsModel

end TangleDiagram

end BarNatan
