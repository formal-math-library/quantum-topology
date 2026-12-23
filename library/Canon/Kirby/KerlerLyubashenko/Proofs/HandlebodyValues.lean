/-
Values of morphisms of handlebodies.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.Values
import Canon.Kirby.HandlebodyCategory

/-!
# Values of handlebodies

When diagrams of one class act alike and identity diagrams fix top states, each morphism of
handlebodies has one value, that of any of its diagrams; values respect identities and composition.

## Main definitions

* `Kirby.KL.ValueRule`: diagrams of one class act alike and identity diagrams fix top states.
* `Kirby.KL.handleVal`: the value of a morphism of handlebodies.

## Main results

* `Kirby.KL.isValue_handleVal`: it is the value of every diagram of the morphism.
* `Kirby.KL.handleVal_comp`, `Kirby.KL.handleVal_id`, `Kirby.KL.handleVal_ofDiagram`.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (α : 𝟙_ C ⟶ F) (h : 𝟭 C ⟶ 𝟭 C)

/-- Diagrams of one class act alike, the identity diagram leaves pairs of neighbours below it and
fixes top states. -/
structure ValueRule : Prop where
  /-- The legs are those of the coend. -/
  coend : IsRightDualCoend F j
  /-- 2-deformations. -/
  sim : ∀ {a b : ℕ} {f f' : KirbyDiagram a b}, KirbyDiagram.TwoDeformation f f' →
    ∀ o r : ℕ, Sim j α h (o + b + r) (ops f o) (ops f' o)
  /-- The identity diagram pairs neighbours. -/
  mate : ∀ (g : ℕ) {s : St C}, Pairing s.n s.m → s.n = 2 * g →
    ∀ i < g, (run j α h (ops (idDiagram g) 0) s).m (2 * i) = 2 * i + 1
  /-- The identity diagram fixes top states. -/
  fix : ∀ (g : ℕ) (K : Val C),
    Eqv (run j α h (ops (idDiagram g) 0) (top j g K)) (top j g K)

variable {j α h}

theorem okW_ops {a b : ℕ} (f : KirbyDiagram a b) :
    OkW (ops f 0) b ∧ widthW (ops f 0) b = a := by
  simpa using ops_ok f 0 0

theorem ValueRule.congr (R : ValueRule j α h) {g g' : ℕ}
    {f f' : KirbyDiagram (2 * g) (2 * g')} (e : KirbyTangleCat.homMk f = KirbyTangleCat.homMk f')
    {G : Box C (coendLine F g) (coendLine F g')} (hG : IsValue j α h g g' (ops f 0) G) :
    IsValue j α h g g' (ops f' 0) G :=
  hG.congr R.coend (by simpa using R.sim (Quotient.exact e) 0 0)

/-- The identity diagram has the identity as its value. -/
theorem ValueRule.isValue_idDiagram (R : ValueRule j α h) (g : ℕ) :
    IsValue j α h g g (ops (idDiagram g) 0) (𝟙 _) := by
  refine ⟨(okW_ops (idDiagram g)).1, fun K => (R.fix g K).trans (top_congr R.coend fun t => ?_)⟩
  simp only [headV, List.drop_left]
  refine ((pullW_of_isPath (show IsPath (coendLine F g ++ t)
    [(⟨[], .coupon (show Box C (coendLine F g) (coendLine F g) from 𝟙 _), t⟩ : Sl C)]
    (coendLine F g ++ t) from ⟨rfl, rfl⟩) K).trans ?_).symm
  refine (congrArg (· ≫ K _) ?_).trans (Category.id_comp _)
  change 𝟙 (lineObj (coendLine F g ++ t)) ≫ padEnds id [] t (boxMap (show Box C (coendLine F g)
    (coendLine F g) from 𝟙 _)) ≫ 𝟙 (lineObj (coendLine F g ++ t)) = _
  simp only [padEnds, boxMap]
  rw [id_whiskerRight, Category.id_comp]
  have k : ∀ {X P Q U : C} (A : X ≅ U ⊗ P) (B : P ≅ Q),
      (A.hom ≫ U ◁ (B.hom ≫ 𝟙 Q ≫ B.inv) ≫ A.inv) ≫ 𝟙 X = 𝟙 X := by
    intros
    simp
  exact k _ _

/-- A diagram fixed from below by the identity diagram has a value. -/
theorem ValueRule.exists_isValue_fixed (R : ValueRule j α h) {g g' : ℕ}
    (f : KirbyDiagram (2 * g) (2 * g')) :
    ∃ G, IsValue j α h g g' (ops ((idDiagram g).comp f) 0) G := by
  refine exists_isValue R.coend (okW_ops _).1 (okW_ops _).2 fun K i hi => ?_
  rw [ops, append_run]
  have hs := (good_top R.coend g' K).run R.coend (α := α) (h := h) (w := ops f 0)
    (by rw [n_top]; exact (okW_ops f).1)
  exact R.mate g hs.pairing (by rw [n_run, n_top, (okW_ops f).2]) i hi

theorem ValueRule.exists_value (R : ValueRule j α h) {g g' : ℕ}
    (W : (HandlebodyCat.mk g) ⟶ ⟨g'⟩) :
    ∃ G, ∀ f : KirbyDiagram (2 * g) (2 * g'),
      KirbyTangleCat.homMk f = HandlebodyCat.tangle W → IsValue j α h g g' (ops f 0) G := by
  obtain ⟨f₀, hf₀⟩ := KirbyTangleCat.homMk_surjective (HandlebodyCat.tangle W)
  obtain ⟨G, hG⟩ := R.exists_isValue_fixed f₀
  refine ⟨G, fun f hf => R.congr ?_ hG⟩
  rw [KirbyTangleCat.homMk_comp, hf, hf₀]
  exact HandlebodyCat.idClass_comp_tangle W

/-- The value of a morphism of handlebodies. -/
def handleVal (R : ValueRule j α h) {g g' : ℕ} (W : (HandlebodyCat.mk g) ⟶ ⟨g'⟩) :
    Box C (coendLine F g) (coendLine F g') :=
  (R.exists_value W).choose

variable (R : ValueRule j α h)
include R

/-- The value of a morphism is that of each of its diagrams. -/
theorem isValue_handleVal {g g' : ℕ} (W : (HandlebodyCat.mk g) ⟶ ⟨g'⟩)
    {f : KirbyDiagram (2 * g) (2 * g')}
    (hf : KirbyTangleCat.homMk f = HandlebodyCat.tangle W) :
    IsValue j α h g g' (ops f 0) (handleVal R W) :=
  (R.exists_value W).choose_spec f hf

/-- The value of one diagram is the value of the morphism. -/
theorem handleVal_eq {g g' : ℕ} (W : (HandlebodyCat.mk g) ⟶ ⟨g'⟩)
    {f : KirbyDiagram (2 * g) (2 * g')} {G : Box C (coendLine F g) (coendLine F g')}
    (hf : KirbyTangleCat.homMk f = HandlebodyCat.tangle W)
    (hG : IsValue j α h g g' (ops f 0) G) : handleVal R W = G :=
  (isValue_handleVal R W hf).unique R.coend hG

theorem handleVal_id (g : ℕ) : handleVal R (𝟙 (HandlebodyCat.mk g)) = 𝟙 _ :=
  handleVal_eq R _ rfl (R.isValue_idDiagram g)

theorem handleVal_comp {g g' g'' : ℕ} (W : (HandlebodyCat.mk g) ⟶ ⟨g'⟩)
    (W' : (HandlebodyCat.mk g') ⟶ ⟨g''⟩) :
    handleVal R (W ≫ W') = handleVal R W ≫ handleVal R W' := by
  obtain ⟨f, hf⟩ := KirbyTangleCat.homMk_surjective (HandlebodyCat.tangle W)
  obtain ⟨f', hf'⟩ := KirbyTangleCat.homMk_surjective (HandlebodyCat.tangle W')
  refine handleVal_eq R _ (f := f.comp f') ?_
    ((isValue_handleVal R W hf).append R.coend (isValue_handleVal R W' hf'))
  rw [KirbyTangleCat.homMk_comp, hf, hf']
  rfl

/-- The value of a closed-off diagram is the value of the diagram on the identity diagram. -/
theorem handleVal_ofDiagram {g g' : ℕ} {T : KirbyDiagram (2 * g) (2 * g')}
    {G : Box C (coendLine F g) (coendLine F g')}
    (hG : IsValue j α h g g' (ops ((idDiagram g).comp T) 0) G) :
    handleVal R (HandlebodyCat.ofDiagram T) = G := by
  refine (handleVal_eq R _ (f := ((idDiagram g).comp T).comp (idDiagram g')) ?_
    (hG.append R.coend (R.isValue_idDiagram g'))).trans ?_
  · rw [KirbyTangleCat.homMk_comp, KirbyTangleCat.homMk_comp, Category.assoc]
    rfl
  · exact Category.comp_id _

end Kirby.KL
