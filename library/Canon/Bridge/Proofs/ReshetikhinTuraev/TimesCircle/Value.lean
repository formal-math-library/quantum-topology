/-
The Reshetikhin–Turaev values of surfaces times the circle.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.ClosedInvariant
import Canon.Bridge.Proofs.ReshetikhinTuraev.TimesCircle.Decomposition
import Canon.Bridge.Proofs.ReshetikhinTuraev.TimesCircle.LinkValue
import Canon.Bridge.Proofs.Surface.StandardModel
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem
import Canon.Other.Proofs.Lemmas.TQFT.Surface.UnorientedCircles
import Canon.Published2.CircleProduct.ClosedManifold

/-!
# The values of surfaces times the circle

A closed oriented 3-manifold homeomorphic to the product of a closed surface of genus `g` with the
circle is presented by the model link of `g` handles, whichever its orientation, as turning the
circle over reverses the product.  So in a modular category it has the value
`∑ (D / dim s) ^ (2 g - 2)`.

## Main results

* `Canon.StandardCollar.exists_seifertModel_isPresentedBy_of_homeomorph`: the presentation.
* `Canon.IsMultiplicativeReshetikhinTuraevValue.eq_sum_of_homeomorph_prod_circle`: the value.
-/

noncomputable section

open Set Function Topology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

universe w v u

namespace Canon

/-- A closed oriented 3-manifold homeomorphic to the product of the standard surface with the
circle is presented by the model link of its handles. -/
theorem StandardCollar.exists_seifertModel_isPresentedBy_of_homeomorph {g : ℕ}
    {M : ClosedOrientedManifold 3}
    (h : Nonempty (M.carrier ≃ₜ (StandardCollar.surface g).carrier × Circle)) :
    ∃ (L : SpatialFramedLink) (e : Fin (seifertStrands [] g) ≃ Fin L.numComponents),
      L.IsSeifertModel [] g e ∧ M.IsPresentedBy L := by
  obtain ⟨f⟩ := h
  let S := BordismB.ClosedOrientedManifold.ofOther (StandardCollar.surface g)
  let N := (Published2.CircleProduct.closedManifold S).toOther
  let d : ((StandardCollar.surface g).carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier :=
    (Diffeomorph.prodComm (𝓡 2) (𝓡 1) S.carrier Circle ∞).trans
      (Published2.CircleProduct.toProd S).symm
  have hS : ConnectedSpace (StandardCollar.surface g).carrier :=
    inferInstanceAs (ConnectedSpace (RegularFunction.ZeroSet _))
  have : ConnectedSpace N.carrier := d.surjective.connectedSpace d.continuous
  have : ConnectedSpace M.carrier := f.symm.surjective.connectedSpace f.symm.continuous
  obtain ⟨φ⟩ := nonempty_diffeomorph_of_homeomorph N.orientation M.orientation
    (d.toHomeomorph.symm.trans f.symm)
  let d₁ := d.trans φ
  set o := (StandardCollar.surface g).orientation.prod TQFT.circleOrientation
  let x₀ : (StandardCollar.surface g).carrier × Circle :=
    (Classical.arbitrary _, 1)
  have hb : ∀ x, Bijective (differential ((𝓡 2).prod (𝓡 1)) (𝓡 3) d₁ x) := fun x =>
    bijective_differential (d₁.isLocalDiffeomorph x) (by simp)
  have key : ∀ o' : ManifoldOrientation (𝓡 3) M.carrier, PreservesOrientationAt o o' d₁ x₀ →
      IsOrientationPreserving o o' d₁ := fun o' h x =>
    h.of_isPreconnected isPreconnected_univ
      (fun y _ => (d₁.contMDiff.of_le (by simp)).contMDiffAt) (fun y _ => hb y) (mem_univ _)
      (mem_univ x)
  rcases preservesOrientationAt_or_neg (o := o) (o' := M.orientation) (hb x₀) with h | h
  · exact StandardCollar.exists_seifertModel_isPresentedBy d₁ (key _ h)
  -- turning the circle over
  let r : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
    { toEquiv := Equiv.inv Circle
      contMDiff_toFun := contMDiff_id.inv
      contMDiff_invFun := contMDiff_id.inv }
  let R := (Diffeomorph.refl (𝓡 2) (StandardCollar.surface g).carrier ∞).prodCongr r
  refine StandardCollar.exists_seifertModel_isPresentedBy (R.trans d₁) fun x => ?_
  have hR : PreservesOrientationAt o (-o) R x := by
    unfold PreservesOrientationAt
    rw [show differential ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) R x = _ from
      ((mdifferentiableAt_id (I := 𝓡 2) (x := x.1)).hasMFDerivAt.prodMap
        ((r.mdifferentiable (by simp) x.2).hasMFDerivAt)).mfderiv]
    have := PreservesOrientation.prodMap
      (isOrientationPreserving_id (StandardCollar.surface g).orientation x.1)
      (TQFT.isOrientationReversing_circle_inv x.2)
    rw [show -o = (StandardCollar.surface g).orientation.prod (-TQFT.circleOrientation) from
      ManifoldOrientation.neg_prod_right _ _]
    exact this
  have h₁ : PreservesOrientationAt (-o) M.orientation d₁ (R x) :=
    preservesOrientationAt_neg_left_iff.2 (key _ h (R x))
  exact PreservesOrientationAt.comp (g := d₁) (f := R) h₁ hR (d₁.mdifferentiable (by simp) _)
    (R.mdifferentiable (by simp) x)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]

/-- **The value of a surface times the circle.** -/
theorem IsMultiplicativeReshetikhinTuraevValue.eq_sum_of_homeomorph_prod_circle
    {M : ClosedOrientedManifold 3} {D x : k}
    (hx : IsMultiplicativeReshetikhinTuraevValue k C D M x) {g : ℕ} {T : Type}
    [TopologicalSpace T] (hT : Surface.IsOfType T g 0 0) (h : Nonempty (M.carrier ≃ₜ T × Circle)) :
    x = ∑ s : SimpleClass C, (D / qdim k s.rep) ^ (2 * (g : ℤ) - 2) := by
  obtain ⟨f⟩ := h
  obtain ⟨_, P, -, -, -, hP, ⟨e⟩⟩ := hT
  obtain ⟨c⟩ := Surface.nonempty_homeomorph_closedModel_standard g
  obtain rfl := Finset.card_eq_zero.1 hP
  let e' : T ≃ₜ (StandardCollar.surface g).carrier :=
    (e.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))).trans c.symm
  obtain ⟨L, l, hL, N, hN, hNM⟩ :=
    StandardCollar.exists_seifertModel_isPresentedBy_of_homeomorph
      ⟨f.trans (e'.prodCongr (Homeomorph.refl Circle))⟩
  obtain ⟨d, hd⟩ := L.exists_isNumberedDiagram
  have hy : IsReshetikhinTuraevValue k C D N.orientation
      (reshetikhinTuraevFormula k C D L d hd.isComponentLabelled) :=
    ⟨hx.1, L, _, d, hd.isComponentLabelled, hN, hd.representsFramed, rfl⟩
  rw [← hL.linkValue_nil hx.1, Modular.linkValue_eq D hd.isComponentLabelled hd.representsFramed]
  refine IsMultiplicativeReshetikhinTuraevValue.unique (fun _ _ _ _ h hy hy' =>
    Modular.isReshetikhinTuraevValue_eq_of_areOrientedHomeomorphic h hy hy') hx ?_
  exact ⟨hx.1, 1, fun _ => N, fun _ => _, ((AreOrientedHomeomorphic.disjointUnion_empty N).trans
    hNM), fun _ => hy, by simp⟩

end Canon

end
