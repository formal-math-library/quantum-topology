/-
Two diagrams of preimages over a manifold with structures are equivalent.
-/
import Canon.Lemmas.Checks.CollarAlgebra.Proofs.Uniqueness

/-!
# Two diagrams of preimages over a manifold with structures are equivalent

Families of `B`-manifolds that are given by the preimages of subsets under a function on one
manifold are determined up to equivalence over pointed finite sets.

## Main results

* `Checks.CollarAlgebra.IsPreimages.areNaturallyEquivalentOver`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat Set BManifold
open FactorizationHomology.IntervalOp (Fam Disc)

noncomputable section

namespace Checks.CollarAlgebra

section Models

variable {J : Set ℝ} {M₀ : SnglrInfty} (W W' : UpDisc J ⥤ Model M₀)

/-- Two diagrams of open parts, at the two ends of the interval. -/
def pairObj (X : Fin 2 × Disc.{0} J) : Model M₀ :=
  if X.1 = 0 then W.obj (ULiftHom.objUp X.2) else W'.obj (ULiftHom.objUp X.2)

/-- The embedding of a smaller open part in a larger one keeps the points of the manifold. -/
theorem toFun_diagram_map {a b : Model M₀} (g : a ⟶ b) (x : a.src.space.carrier) :
    b.toFun (((Model.diagram M₀).map g).1 (0, x)) = a.toFun x :=
  congrArg (fun w : a.src ⟶ M₀ => w.1 (0, x)) (Model.lift_hom (leOfHom g))

variable {W W'} {g : M₀.space.carrier → ℝ}
  (hW : ∀ U x, x ∈ (W.obj U).image ↔ g x ∈ (ULiftHom.objDown U).down.1)
  (hW' : ∀ U x, x ∈ (W'.obj U).image ↔ g x ∈ (ULiftHom.objDown U).down.1)

include hW hW' in
/-- The images at the two ends of the interval are the preimages. -/
theorem mem_image_pairObj (X : Fin 2 × Disc.{0} J) (x : M₀.space.carrier) :
    x ∈ (pairObj W W' X).image ↔ g x ∈ X.2.down.1 := by
  unfold pairObj
  split_ifs
  · exact hW _ x
  · exact hW' _ x

/-- The open parts at the two ends of the interval, ordered by their images. -/
def pairModels : Fin 2 × Disc.{0} J ⥤ Model M₀ where
  obj := pairObj W W'
  map f := homOfLE fun x hx => (mem_image_pairObj hW hW' _ x).2
    (f.2.down.down ((mem_image_pairObj hW hW' _ x).1 hx))

/-- Disjoint subsets have disjoint preimages. -/
theorem disjoint_pairModels {X X' Y : Fin 2 × Disc.{0} J} (f : X ⟶ Y) (f' : X' ⟶ Y)
    (h : Disjoint X.2.down.1 X'.2.down.1) :
    Disjoint (range fun x => ((pairModels hW hW' ⋙ Model.diagram M₀).map f).1 (0, x))
      (range fun x => ((pairModels hW hW' ⋙ Model.diagram M₀).map f').1 (0, x)) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, rfl⟩ ⟨x', e⟩
  have hx := (mem_image_pairObj hW hW' X ((pairObj W W' X).toFun x)).1 ⟨x, rfl⟩
  have hx' := (mem_image_pairObj hW hW' X' ((pairObj W W' X').toFun x')).1 ⟨x', rfl⟩
  have e' : (pairObj W W' X').toFun x' = (pairObj W W' X).toFun x :=
    (toFun_diagram_map ((pairModels hW hW').map f') x').symm.trans
      ((congrArg (pairObj W W' Y).toFun e).trans
        (toFun_diagram_map ((pairModels hW hW').map f) x))
  exact Set.disjoint_left.1 h hx (e' ▸ hx')

/-- The two open parts of one subset are equal. -/
theorem surjective_pairModels (U : Disc.{0} J) (f : ((0, U) : Fin 2 × Disc.{0} J) ⟶ (1, U)) :
    Function.Surjective fun x => ((pairModels hW hW' ⋙ Model.diagram M₀).map f).1 (0, x) := by
  intro y
  obtain ⟨x, hx⟩ := (mem_image_pairObj hW hW' (0, U) _).2
    ((mem_image_pairObj hW hW' (1, U) ((pairObj W W' (1, U)).toFun y)).1 ⟨y, rfl⟩)
  exact ⟨x, (pairObj W W' (1, U)).isOpenEmbedding_toFun.injective
    ((toFun_diagram_map ((pairModels hW hW').map f) x).trans hx)⟩

/-- The chains of the open parts at the two ends are those of the square, at its start. -/
theorem toCylinder_comp_modelSquare (h : ∀ U, W.obj U ≤ W'.obj U) :
    toCylinder (Disc.{0} J) ≫ ι₀ ▷ Δ[1] ≫ modelSquare h =
      nerveMap (pairModels hW hW' ⋙ Model.diagram M₀) ≫ CoherentNerve.ofNerve SnglrInfty := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun c => ?_
  refine congrArg (fun t : ComposableArrows (Model M₀) n.unop.len =>
    (CoherentNerve.ofNerve SnglrInfty).app n (t ⋙ Model.diagram M₀)) (SSet.chain_ext
      (s' := c ⋙ pairModels hW hW') fun i => ?_)
  rfl

end Models

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  {M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌} {M₀ : SnglrInfty}
  {g : M₀.space.carrier → ℝ} {J : Set ℝ} {T T' : nerve (Fam.{0} J) ⟶ mfldTensor B P}
  {d d' : nerve (Disc.{0} J) ⟶ altSliceOver (SSet.yonedaEquiv.symm M)}

namespace IsPreimages

/-- **Families of preimages are unique up to equivalence.** -/
theorem areNaturallyEquivalentOver [IsManifoldProperty P] (h : IsPreimages g T d)
    (h' : IsPreimages g T' d') : AreNaturallyEquivalentOver (mfldTensor.proj B P) T T' := by
  obtain ⟨⟨a, v, hv⟩, hd, W, hW, hcone⟩ := h
  obtain ⟨⟨a', v', hv'⟩, hd', W', hW', hcone'⟩ := h'
  obtain ⟨S, hS, hS₀, hS₁⟩ := exists_square hcone hcone' fun U x hx => (hW' U x).2 ((hW U x).1 hx)
  refine areNaturallyEquivalentOver_of_cylinder hv hv' (disjoint_pairModels hW hW')
    (surjective_pairModels hW hW') (u := ι₀ ▷ Δ[1] ≫ S ≫ theMember (forgetOn B P)) ?_ ?_ ?_
  · refine (congrArg (fun t => toCylinder _ ≫ ι₀ ▷ Δ[1] ≫ S ≫ t) theMember_comp_forgetOn).trans ?_
    exact (congrArg (fun t => toCylinder _ ≫ ι₀ ▷ Δ[1] ≫ t) hS).trans
      (toCylinder_comp_modelSquare hW hW' _)
  · have e : ι₀ ≫ ι₀ ▷ Δ[1] ≫ S = d ≫ altSliceOver.forget _ := by
      rw [ι₀_comp_assoc, hS₀, ι₀_comp_assoc, altSliceOver.ι₀_cocone]
    exact (congrArg (· ≫ theMember (forgetOn B P)) e).trans (comp_theMember_eq hv _ hd)
  · have e : ι₁ ≫ ι₀ ▷ Δ[1] ≫ S = d' ≫ altSliceOver.forget _ := by
      rw [ι₁_comp_assoc, hS₁, ι₀_comp_assoc, altSliceOver.ι₀_cocone]
    exact (congrArg (· ≫ theMember (forgetOn B P)) e).trans (comp_theMember_eq hv' _ hd')

end IsPreimages

end Checks.CollarAlgebra
