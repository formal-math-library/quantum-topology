/-
Isotopies of discs in two layers.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedRound
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedTriples
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PairSelections

/-!
# Isotopies of two layers

Isotopies which move two layers of discs, or discs beside a marked surface, are images of paths in
two coordinates, and these commute up to homotopy.

* `FactorizationHomology.Bridge.besideArrow`: a morphism beside a marked surface.
* `homotopic_prod_interchange`, `homotopic_image_interchange`: the two coordinates commute.
* `homotopic_of_image`, `trans_apply_image`: images of paths.
-/

universe u

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface DiskFunctor

/-- A morphism of surfaces without marks, beside a marked surface. -/
abbrev besideArrow (X : MarkedPointSurface.{u}) {U V : Surface.{u} false} (f : U ⟶ V) :
    markedPair X (unmarked U) ⟶ markedPair X (unmarked V) :=
  pairMap (𝟙 X) (unmarkedFunctor.map f) (hits_id X) (hits_unmarked _)

/-- A path followed by one in another coordinate is homotopic to the two in the other order. -/
theorem homotopic_prod_interchange {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {a b : Y} {c d : Z} (γ : Path a b) (δ : Path c d) :
    ((γ.prod (Path.refl c)).trans ((Path.refl b).prod δ)).Homotopic
        (((Path.refl a).prod δ).trans (γ.prod (Path.refl d))) ∧
      ((γ.prod (Path.refl c)).trans ((Path.refl b).prod δ)).Homotopic (γ.prod δ) := by
  rw [Path.trans_prod_eq_prod_trans, Path.trans_prod_eq_prod_trans]
  exact ⟨⟨Path.Homotopic.prodHomotopy
      ((Path.Homotopy.transRefl γ).trans (Path.Homotopy.reflTrans γ).symm)
      ((Path.Homotopy.reflTrans δ).trans (Path.Homotopy.transRefl δ).symm)⟩,
    ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.transRefl γ) (Path.Homotopy.reflTrans δ)⟩⟩

/-- Paths which are the images of homotopic ones are homotopic. -/
theorem homotopic_of_image {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {f : Y → Z}
    (hf : Continuous f) {a b : Y} {p q : Path a b} (hpq : p.Homotopic q) {x y : Z}
    {P Q : Path x y} (hP : ∀ t, P t = f (p t)) (hQ : ∀ t, Q t = f (q t)) : P.Homotopic Q := by
  obtain rfl : x = f a := by rw [← P.source, hP, p.source]
  obtain rfl : y = f b := by rw [← P.target, hP, p.target]
  rw [show P = p.map hf from Path.ext (funext hP), show Q = q.map hf from Path.ext (funext hQ)]
  exact hpq.map ⟨f, hf⟩

/-- Concatenation of images is the image of the concatenation. -/
theorem trans_apply_image {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {f : Y → Z}
    {a b c : Y} {p : Path a b} {q : Path b c} {x y z : Z} {P : Path x y} {Q : Path y z}
    (hP : ∀ t, P t = f (p t)) (hQ : ∀ t, Q t = f (q t)) (t : I) :
    P.trans Q t = f (p.trans q t) := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [hP _, hQ _]

/-- Images of two paths in two coordinates commute up to homotopy. -/
theorem homotopic_image_interchange {Y Z W : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] {φ : Y → Z → W} (hφ : Continuous fun q : Y × Z => φ q.1 q.2) {a a' : Y}
    {γ η : Path a a'} (hγ : γ.Homotopic η) {c d : Z} (δ : Path c d) {x y z z' : W} {P : Path x y}
    {Q : Path y z} {P' : Path x z'} {Q' : Path z' z} (hP : ∀ t, P t = φ (γ t) c)
    (hQ : ∀ t, Q t = φ a' (δ t)) (hP' : ∀ t, P' t = φ a (δ t)) (hQ' : ∀ t, Q' t = φ (η t) d) :
    (P.trans Q).Homotopic (P'.trans Q') := by
  obtain ⟨h, -⟩ := homotopic_prod_interchange γ δ
  exact homotopic_of_image hφ
    (h.trans (Path.Homotopic.hcomp (Path.Homotopic.refl _)
      ⟨Path.Homotopic.prodHomotopy hγ.some (Path.Homotopy.refl _)⟩))
    (trans_apply_image (f := fun q : Y × Z => φ q.1 q.2) hP hQ)
    (trans_apply_image (f := fun q : Y × Z => φ q.1 q.2) hP' hQ')

end FactorizationHomology.Bridge

end
