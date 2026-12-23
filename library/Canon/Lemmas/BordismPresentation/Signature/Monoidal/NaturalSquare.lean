/-
Naturality squares between products, on representatives.
-/
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Structural
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.CompanionNeutral

/-!
# Naturality squares between products

Let a piece map carry a representative `x` to a representative `x'` transporting the weights, and
let the vertical sides of a square be products and its two mapping cylinders extend over the
bounding 3-manifolds.  Then the square commutes as soon as it does below: both sides receive `x`
along piece maps which transport the weights, as products are neutral in horizontal gluings.

## Main results

* `sides_of_isMappingCylinder_id`, `ends_of_isProductOver`.
* `BordismPresentation.Signature.GluingData.natural_square`.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

variable {A B A' B' : Obj}

/-- Every point of the surface of a product is in the component of a point of either end. -/
theorem ends_of_isProductOver {e : CSig.Hom A B} {Φ : A.bounding.carrier → B.bounding.carrier}
    (he : e.IsProductOver Φ) (s : e.bordism.carrier) :
    (∃ a, e.bordism.inEnd a ∈ connectedComponent s) ∧
      ∃ b, e.bordism.outEnd b ∈ connectedComponent s := by
  obtain ⟨φ, c, -, ⟨-, hin, hout⟩, -⟩ := he
  obtain ⟨⟨u, a⟩, rfl⟩ := c.surjective s
  have hseg : ∀ v, c (v, a) ∈ connectedComponent (c (u, a)) := fun v =>
    mem_connectedComponent_map (f := fun w : Icc (0 : ℝ) 1 => c (w, a))
      (c.continuous.comp (continuous_id.prodMk continuous_const))
      (PreconnectedSpace.connectedComponent_eq_univ u ▸ mem_univ v)
  refine ⟨⟨a, ?_⟩, ⟨φ a, ?_⟩⟩
  · have h := hin (halfLineMk 0) a 0 (by simp [halfLineMk_zero_apply])
    exact (show e.bordism.inEnd a = c (0, a) from h) ▸ hseg 0
  · have h := hout (halfLineMk 0) a 1 (by simp [halfLineMk_zero_apply])
    exact (show e.bordism.outEnd (φ a) = c (1, a) from h) ▸ hseg 1

/-- The sides of a segment times a surface whose components meet both ends meet every
component. -/
theorem sides_of_isMappingCylinder_id {e : CSig.Hom A B} (y : TwoHom e e)
    (hψ : (Class.mk y.bordism).IsMappingCylinder id)
    (hends : ∀ s, (∃ a, e.bordism.inEnd a ∈ connectedComponent s) ∧
      ∃ b, e.bordism.outEnd b ∈ connectedComponent s) :
    (∀ v, ∃ c, y.bordism.inCollar (halfLineMk 0, c) ∈ connectedComponent v) ∧
      ∀ v, ∃ c, y.bordism.outCollar (halfLineMk 0, c) ∈ connectedComponent v := by
  obtain ⟨ξ, -, -, -, eI, eO⟩ := exists_homeomorph_of_isMappingCylinder y hψ
  have hu : ∀ u, Continuous fun s => ξ (u, s) := fun u =>
    ξ.continuous.comp (continuous_const.prodMk continuous_id)
  constructor <;> intro v <;> obtain ⟨⟨u, s⟩, rfl⟩ := ξ.surjective v
  · obtain ⟨a, ha⟩ := (hends s).1
    exact ⟨_, eI u a ▸ mem_connectedComponent_map (hu u) ha⟩
  · obtain ⟨b, hb⟩ := (hends s).2
    exact ⟨_, eO u b ▸ mem_connectedComponent_map (hu u) hb⟩

namespace GluingData

variable (G : GluingData) {f g : CSig.Hom A B} {f' g' : CSig.Hom A' B'}

/-- **The naturality square over products commutes when it does below.** -/
theorem natural_square (hL : IsLocal) (hN : IsNeutral)
    {e₁ : CSig.Hom A A'} {Φ : A.bounding.carrier → A'.bounding.carrier} (he₁ : e₁.IsProductOver Φ)
    (hΦ : Continuous Φ) (hΦ' : Surjective Φ)
    {e₂ : CSig.Hom B B'} {Ψ : B.bounding.carrier → B'.bounding.carrier} (he₂ : e₂.IsProductOver Ψ)
    (p : CollarDiffeo (G.compData f e₂).toHom.bordism (G.compData e₁ f').toHom.bordism)
    (hp : ExtendsOverBounding (f := (G.compData f e₂).toHom) (g := (G.compData e₁ f').toHom) p)
    (q : CollarDiffeo (G.compData g e₂).toHom.bordism (G.compData e₁ g').toHom.bordism)
    (hq : ExtendsOverBounding (f := (G.compData g e₂).toHom) (g := (G.compData e₁ g').toHom) q)
    {x : TwoHom f g} {x' : TwoHom f' g'} {μ : f.bordism.carrier → f'.bordism.carrier}
    {ν : g.bordism.carrier → g'.bordism.carrier} {k : x.bordism.carrier → x'.bordism.carrier}
    {l : x.bounding.carrier → x'.bounding.carrier} (hk : Transports x x' k l)
    (hkp : IsPieceMap x.bordism x'.bordism μ ν k)
    (hμ : ∀ s, p (glueL f.bordism e₂.bordism s) ∈
      connectedComponent (glueR e₁.bordism f'.bordism (μ s)))
    (hν : ∀ s, q (glueL g.bordism e₂.bordism s) ∈
      connectedComponent (glueR e₁.bordism g'.bordism (ν s)))
    (hclass : (G.operations.vcomp (G.operations.hcomp (TwoClass.mk x) (G.operations.idCell e₂))
        (G.operations.cyl (G.compData g e₂).toHom (G.compData e₁ g').toHom q)).bordismClass =
      (G.operations.vcomp (G.operations.cyl (G.compData f e₂).toHom (G.compData e₁ f').toHom p)
        (G.operations.hcomp (G.operations.idCell e₁) (TwoClass.mk x'))).bordismClass) :
    G.operations.vcomp (G.operations.hcomp (TwoClass.mk x) (G.operations.idCell e₂))
        (G.operations.cyl (G.compData g e₂).toHom (G.compData e₁ g').toHom q) =
      G.operations.vcomp (G.operations.cyl (G.compData f e₂).toHom (G.compData e₁ f').toHom p)
        (G.operations.hcomp (G.operations.idCell e₁) (TwoClass.mk x')) := by
  obtain ⟨y₂, hy₂, hy₂0, hy₂c⟩ := G.exists_rep_idCell e₂
  obtain ⟨y₁, hy₁, hy₁0, hy₁c⟩ := G.exists_rep_idCell e₁
  obtain ⟨u, hu, hu0, huc⟩ := G.exists_rep_cyl
    (G.compData g e₂).toHom (G.compData e₁ g').toHom q
  obtain ⟨v, hv, hv0, hvc⟩ := G.exists_rep_cyl
    (G.compData f e₂).toHom (G.compData e₁ f').toHom p
  obtain ⟨w, _, _, _, _, hw⟩ := G.exists_horizontal x y₂
  obtain ⟨w', _, _, _, _, hw'⟩ := G.exists_horizontal y₁ x'
  obtain ⟨z, _, _, _, _, hz⟩ := G.exists_stacked w u
  obtain ⟨z', _, _, _, _, hz'⟩ := G.exists_stacked v w'
  obtain ⟨hu₁, hu₂, -⟩ := segments_of_isMappingCylinder u huc
  obtain ⟨hv₁, -, hv₃⟩ := segments_of_isMappingCylinder v hvc
  rw [← hy₂, ← hy₁, ← hu, ← hv, G.hcomp_mk hL hw, G.hcomp_mk hL hw'] at hclass ⊢
  refine (G.vcomp_mk hL hz).trans (Eq.trans ?_ (G.vcomp_mk hL hz').symm)
  replace hclass : (TwoClass.mk z).bordismClass = (TwoClass.mk z').bordismClass :=
    ((congrArg TwoClass.bordismClass (G.vcomp_mk hL hz)).symm.trans hclass).trans
      (congrArg TwoClass.bordismClass (G.vcomp_mk hL hz'))
  have hback : ∀ t, v.bordism.targetCollar (halfLineMk 0, t) ∈
      connectedComponent (v.bordism.sourceCollar (halfLineMk 0, p.symm t)) := fun t => by
    have h := hv₁ (p.symm t)
    rw [show p (p.symm t) = t from p.toDiffeomorph.apply_symm_apply t] at h
    exact connectedComponent_eq h ▸ mem_connectedComponent
  refine mk_eq_mk_of_pieceMap (hL.determine A B')
    ((hw.transports_left_of_isProductOver he₂ hy₂c hy₂0).trans
      (hN.stacked_left hz (hq.isGood huc).2 hu0))
    ((hk.trans (hw'.transports_right_of_isProductOver he₁ hΦ hΦ' hy₁c hy₁0)).trans
      (hN.stacked_right hz' (hp.isGood hvc).1 hv0))
    ((IsPieceMap.horizontal_left hw.bordism
      (sides_of_isMappingCylinder_id y₂ hy₂c (ends_of_isProductOver he₂)).1).comp
      (IsPieceMap.vertical_left hz.1 hu₁ hu₂))
    ((hkp.comp (IsPieceMap.horizontal_right hw'.bordism
      (sides_of_isMappingCylinder_id y₁ hy₁c (ends_of_isProductOver he₁)).2)).comp
      (IsPieceMap.vertical_right hz'.1 hback hv₃)) (fun s => ?_) (fun t => ?_) hclass
  · have h := mem_connectedComponent_map p.toDiffeomorph.symm.continuous (hμ s)
    rw [p.toDiffeomorph.symm_apply_apply] at h
    exact connectedComponent_eq h ▸ mem_connectedComponent
  · exact connectedComponent_eq (hν t) ▸ mem_connectedComponent

end GluingData

end BordismPresentation.Signature

end
