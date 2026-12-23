/-
Tracks of transformations along coCartesian edges, and cylinders with a parameter.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.Transformations
import Canon.HomologyTheories.Proofs.Parametrised.Restriction
import Canon.Lemmas.InfinityCat.CoCartesianFactor
import Canon.Lemmas.InfinityCat.LocalizationExistence

/-!
# Transformations along coCartesian edges

A transformation over a nerve, constant on the base, between maps that send an edge to
coCartesian edges is invertible at the target of the edge if it is invertible at the source.
A cylinder on a map gives one on its products with a parameter.

See more: Lurie, *Higher topos theory*, Proposition 2.4.1.7.

## Main results

* `FieldTheoryResults.DefectTriple.withParameter`: the cylinder with a parameter.
* `FieldTheoryResults.DefectTriple.cylinderEdge`: a track as an edge between the ends.
* `FieldTheoryResults.DefectTriple.track_withParameter`: its tracks.
* `FieldTheoryResults.DefectTriple.isEquivalenceEdge_track_of_isCoCartesianEdge`: the propagation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat HomologyTheories

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {A B C X : SSet.{u}}

/-- A cylinder on `A` in `B`, with a parameter carried along. -/
def withParameter (H : A ⊗ Δ[1] ⟶ B) (C : SSet.{u}) : (A ⊗ C) ⊗ Δ[1] ⟶ B ⊗ C :=
  lift (lift (fst _ _ ≫ fst A C) (snd _ _) ≫ H) (fst _ _ ≫ snd A C)

/-- The start of a cylinder with a parameter. -/
theorem ι₀_withParameter (H : A ⊗ Δ[1] ⟶ B) (C : SSet.{u}) :
    ι₀ ≫ withParameter H C = (ι₀ ≫ H) ▷ C :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- The end of a cylinder with a parameter. -/
theorem ι₁_withParameter (H : A ⊗ Δ[1] ⟶ B) (C : SSet.{u}) :
    ι₁ ≫ withParameter H C = (ι₁ ≫ H) ▷ C :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- A cylinder with a parameter lies over what the cylinder lies over. -/
theorem withParameter_fst {S : SSet.{u}} (H : A ⊗ Δ[1] ⟶ B) (C : SSet.{u}) {p : A ⟶ S}
    {p' : B ⟶ S} (h : H ≫ p' = fst A Δ[1] ≫ p) :
    withParameter H C ≫ fst B C ≫ p' = fst _ _ ≫ fst A C ≫ p := by
  rw [withParameter, lift_fst_assoc, Category.assoc, h, lift_fst_assoc, Category.assoc]

/-- The tracks of a transformation precomposed with a map. -/
theorem track_whiskerRight_comp (j : A ⟶ B) (h : B ⊗ Δ[1] ⟶ X) (a : A _⦋0⦌) :
    track (j ▷ Δ[1] ≫ h) a = track h (j.app _ a) :=
  congrArg (h.app _) (Prod.ext (σ_naturality_apply j 0 a) rfl)

/-- A track as an edge between the values at the two ends. -/
def cylinderEdge (h : A ⊗ Δ[1] ⟶ X) (a : A _⦋0⦌) :
    Edge ((ι₀ ≫ h).app _ a) ((ι₁ ≫ h).app _ a) :=
  Edge.mk (track h a)
    ((δ_naturality_apply h 1 _).symm.trans (congrArg (h.app _)
      (Prod.ext (δ_comp_σ_succ_apply (i := (0 : Fin 1)) a) (stdSimplex.obj₀Equiv.injective rfl))))
    ((δ_naturality_apply h 0 _).symm.trans (congrArg (h.app _)
      (Prod.ext (δ_comp_σ_self_apply (i := (0 : Fin 1)) a) (stdSimplex.obj₀Equiv.injective rfl))))

/-- A map applied to an edge with a constant parameter is its member applied to the edge. -/
theorem app_atVertex (f : A ⊗ C ⟶ X) (c : C _⦋0⦌) (e : A _⦋1⦌) :
    f.app _ ((e, C.σ 0 c) : (A ⊗ C) _⦋1⦌) = (atVertex c ≫ f).app _ e :=
  congrArg (fun y : C _⦋1⦌ ↦ f.app (op ⦋1⦌) (e, y))
    (congrArg (fun g : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ C.map g.op c) (Subsingleton.elim _ _))

/-- The tracks of a cylinder with a parameter followed by a map. -/
theorem track_withParameter (H : A ⊗ Δ[1] ⟶ B) (f : B ⊗ C ⟶ X) (a : A _⦋0⦌) (c : C _⦋0⦌) :
    track (withParameter H C ≫ f) ((a, c) : (A ⊗ C) _⦋0⦌) =
      (atVertex c ≫ f).app _ (track H a) :=
  app_atVertex f c (track H a)

/-- A map applied to the edge of a track of a cylinder with a parameter. -/
theorem app_cylinderEdge_withParameter (H : A ⊗ Δ[1] ⟶ B) (f : B ⊗ C ⟶ X) (a : A _⦋0⦌)
    (c : C _⦋0⦌) :
    f.app _ (cylinderEdge (withParameter H C) ((a, c) : (A ⊗ C) _⦋0⦌)).edge =
      (atVertex c ≫ f).app _ (track H a) :=
  track_withParameter H f a c

/-- Invertibility propagates along an edge that both ends of a transformation, constant on the
base, send to coCartesian edges. -/
theorem isEquivalenceEdge_track_of_isCoCartesianEdge {D : Type u} [Category.{0} D]
    [Quasicategory X] {q : X ⟶ nerve D} {π : A ⟶ nerve D} {h : A ⊗ Δ[1] ⟶ X}
    (hq : h ≫ q = fst A Δ[1] ≫ π) {a a' : A _⦋0⦌} (e : Edge a a')
    (h₀ : IsCoCartesianEdge q ((ι₀ ≫ h).app _ e.edge))
    (h₁ : IsCoCartesianEdge q ((ι₁ ≫ h).app _ e.edge))
    (ht : IsEquivalenceEdge_o (Edge.mk' (track h a))) :
    IsEquivalenceEdge_o (Edge.mk' (track h a')) := by
  let i : Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm 1) := Edge.mk (stdSimplex.objMk₁ (n := 1) 1)
    (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)
  have hover : ∀ x : A _⦋0⦌, q.app _ ((LocalizationExistence.pairEdge (Edge.id x) i).map h).edge =
      (nerve D).σ 0 (π.app _ x) := fun x ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app hq _) _).trans (σ_naturality_apply π 0 x)
  obtain ⟨ha, hl⟩ := arrowBelow_eq_eqToHom (hover a)
  obtain ⟨hb, hr⟩ := arrowBelow_eq_eqToHom (hover a')
  have hend : ∀ (j : Fin 2),
      (LocalizationExistence.pairEdge e (Edge.id (stdSimplex.obj₀Equiv.symm j))).edge =
        (e.edge, stdSimplex.const 1 j (op ⦋1⦌)) := fun j ↦
    Prod.ext rfl (stdSimplex.objEquiv.injective (by ext m; rfl))
  have htr : ∀ x : A _⦋0⦌, IsEquivalenceEdge_o (Edge.mk' (track h x)) ↔
      X.IsInvertibleEdge ((LocalizationExistence.pairEdge (Edge.id x) i).map h).edge := fun x ↦ by
    exact iff_of_eq (congrArg X.IsInvertibleEdge (congrArg (h.app _)
      (Prod.ext rfl rfl)))
  have c₀ : IsCoCartesianEdge q
      ((LocalizationExistence.pairEdge e (Edge.id (stdSimplex.obj₀Equiv.symm 0))).map h).edge := by
    change IsCoCartesianEdge q (h.app _ (LocalizationExistence.pairEdge e _).edge)
    rw [hend]
    exact h₀
  have c₁ : IsCoCartesianEdge q
      ((LocalizationExistence.pairEdge e (Edge.id (stdSimplex.obj₀Equiv.symm 1))).map h).edge := by
    change IsCoCartesianEdge q (h.app _ (LocalizationExistence.pairEdge e _).edge)
    rw [hend]
    exact h₁
  exact (htr a').2 (c₀.isInvertibleEdge_of_square c₁ ha hb hl hr
    (LocalizationExistence.homMk_square h e i) ((htr a).1 ht))

end FieldTheoryResults.DefectTriple
