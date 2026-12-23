/-
Linking with the curves off a spanning surface detects the first homology of the surface.
-/
import Canon.Bridge.Proofs.GordonLitherland.Homology
import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Lemmas.Covering.CircleMapRealisation
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.GordonLitherland.HomologyForm
import Canon.Lemmas.GordonLitherland.Potential
import Canon.Lemmas.Knot.SeifertComplementConnected
import Canon.Other.Proofs.Lemmas.Knot.Linking.GridDuality
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Preconnected

/-!
# Linking detects the homology of a spanning surface

Let `F` be a spanning surface of a link with at least one component.  Every homomorphism of the
fundamental group of `F` to `ℤ` is the winding of a map to the circle, and so the linking with
some class of the complement of `F` (`Canon.exists_linkingWith_eq`).  If a closed curve of `F`
links no smooth closed curve off `F`, then its solid angle has a real lift on the complement, so
it links no such class: its class in the first homology of `F` is killed by every homomorphism to
`ℤ` and, this group being free, is zero.

## Main results

* `Knot.Link.IsSpanningSurface.isPathConnected_compl`: the complement of the surface.
* `Knot.Link.IsSpanningSurface.abelianization_eq_one_of_curveLinkingNumber`: a smooth closed
  curve of the surface that links nothing off it is null-homologous in the surface.
* `Knot.Link.IsSpanningSurface.eq_zero_of_windingHom_solidAngleAt`: the same for classes.
-/

open scoped Manifold ContDiff
open Set Canon Canon.GaussIntegral

noncomputable section

namespace Knot.Link.IsSpanningSurface

open Knot.GordonLitherland (E3)

local instance : Fact ((0 : ℝ) < 4 * Real.pi) := ⟨by positivity⟩

variable {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3}

/-- The complement of a spanning surface of a link with at least one component is path
connected. -/
theorem isPathConnected_compl (h : L.IsSpanningSurface F) (hC : IsConnected F)
    (hn : 0 < n) : IsPathConnected Fᶜ := by
  obtain ⟨cs, hM, -, -, hbd⟩ := exists_chartedSpace_of_isSurfaceAt h.2.2.1 h.2.2.2
  let _ := cs
  have := hM
  have : ConnectedSpace F := isConnected_iff_connectedSpace.1 hC
  have hint : (Subtype.val '' (𝓡∂ 2).interior F : Set E3) = F \ L.carrier := by
    ext p
    rw [← ModelWithCorners.compl_boundary, hbd]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.2, hq⟩
    · exact fun hp => ⟨⟨p, hp.1⟩, hp.2, rfl⟩
  have hconn : IsPreconnected (F \ L.carrier) :=
    hint ▸ (isPreconnected_manifold_interior (I := 𝓡∂ 2) (M := F)).image _
      continuous_subtype_val.continuousOn
  have hne : L.carrier.Nonempty := ⟨L ⟨0, hn⟩ 0, _, ⟨_, rfl⟩, _, rfl⟩
  have hpre : IsPreconnected Fᶜ :=
    isPreconnected_compl_of_isSurfaceWithEdgeAt h.1.isClosed h.2.2.1 h.2.2.2 hne hconn
  exact h.1.isClosed.isOpen_compl.isConnected_iff_isPathConnected.1
    ⟨nonempty_compl.2 h.1.ne_univ, hpre⟩

/-- A closed curve of a spanning surface that links no curve off the surface is killed by every
homomorphism of the fundamental group at its base point to `ℤ`. -/
theorem apply_circleLoop_eq_one (h : L.IsSpanningSurface F) (hC : IsConnected F)
    (hn : 0 < n) {a : C(Circle, F)}
    (ha : ContDiff ℝ ∞ fun t : ℝ => (a (Circle.exp t) : E3))
    (hlk : ∀ z : ℝ → E3, ContDiff ℝ ∞ z → Function.Periodic z (2 * Real.pi) → (∀ t, z t ∉ F) →
      curveLinkingNumber (fun t => (a (Circle.exp t) : E3)) z = 0)
    (φ : FundamentalGroup F (a 1) →* Multiplicative ℤ) :
    φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop a))) =
      1 := by
  obtain ⟨cs, -, -, -, -⟩ := exists_chartedSpace_of_isSurfaceAt h.2.2.1 h.2.2.2
  let _ := cs
  have : CompactSpace F := isCompact_iff_compactSpace.1 h.1
  have := h.pathConnectedSpace hC
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2) F
  obtain ⟨u, hu⟩ := Circle.exists_fundamentalGroupEquiv_map_eq
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 2) F) φ
  -- the curve in period one and its solid angle off the surface
  set γ : ℝ → E3 := fun t => (a (Circle.exp (2 * Real.pi * t)) : E3) with hγdef
  have hα1 : ContDiff ℝ 1 fun t : ℝ => (a (Circle.exp t) : E3) := ha.of_le (by simp)
  have hγ : ContDiff ℝ 1 γ := hα1.comp (contDiff_const.mul contDiff_id)
  have hγp : Function.Periodic γ 1 := fun t => by
    simp only [hγdef, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
  have hγF : ∀ s, γ s ∈ F := fun s => (a _).2
  have hΩ : ContinuousOn (solidAngle γ) Fᶜ := fun x hx =>
    (continuousAt_solidAngle hγ hγp fun s (hs : γ s = x) => hx (hs ▸ hγF s)).continuousWithinAt
  obtain ⟨ψ, hψ, hψΩ⟩ := AddCircle.exists_continuousOn_lift_of_isOpen
    h.1.isClosed.isOpen_compl hΩ fun z hz hzp hzF => by
      have hne : ∀ s t, (a (Circle.exp s) : E3) ≠ z t := fun s t e => hzF t (e ▸ (a _).2)
      have hdis : AreDisjointLoops γ fun t => z (2 * Real.pi * t) :=
        ⟨hγ, (hz.of_le (by simp)).comp (contDiff_const.mul contDiff_id), hγp, fun t => by
          simpa [mul_add] using hzp (2 * Real.pi * t), fun s t => hne _ _⟩
      obtain ⟨η, hη, hηl, hηd⟩ := GridPolygon.exists_lift_solidAngle hdis
      rw [AddCircle.liftIncrease_eq (c := 0) (θ := fun s => η (s / (2 * Real.pi)))
        (hη.comp (by fun_prop)).continuousOn fun s _ => by
          rw [add_zero, hηl, mul_div_cancel₀ _ Real.two_pi_pos.ne']]
      rw [div_self Real.two_pi_pos.ne', zero_div, hηd,
        linkingNumber_comp_two_pi hα1 (hz.of_le (by simp)) (fun t => by simp [Circle.exp_add])
          hzp hne hdis, hlk z hz hzp hzF, Int.cast_zero]
  -- the map to `ℝ / ℤ` and the class that links like it
  let f : C(F, AddCircle (1 : ℝ)) :=
    ⟨fun q => (AddCircle.homeomorphCircle one_ne_zero).symm (u q), by fun_prop⟩
  obtain ⟨x₁, hx₁⟩ := (h.isPathConnected_compl hC hn).nonempty
  obtain ⟨z, hz⟩ := exists_linkingWith_eq h.1 (h.isPathConnected_compl hC hn) ⟨x₁, hx₁⟩ f
  obtain ⟨θ, hθ, hθf⟩ := exists_addCircle_lift
    (g := fun t : ℝ => f ⟨γ t, hγF t⟩)
    (f.continuous.comp (hγ.continuous.subtype_mk _))
  have h01 : (0 : ℝ) = θ 1 - θ 0 := by
    rw [← hz γ hγ hγp hγF θ hθ hθf]
    obtain ⟨g, rfl⟩ : ∃ g, abelianizedClass g = z := by
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective z.toMul
      exact ⟨g, congrArg Additive.ofMul hg⟩
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
    obtain rfl : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = g := by rw [hp]
    rw [GridPolygon.linkingWith_homologyClass]
    have hmem : ∀ t : ℝ, (p.extend t : E3) ∈ Fᶜ := fun t => (p.extend t).2
    refine Eq.trans ?_ (pathTurn_eq (θ := fun t => ψ (p.extend t : E3))
      (hΩ.comp_continuous (continuous_subtype_val.comp p.continuous_extend) hmem)
      (hψ.comp_continuous (continuous_subtype_val.comp p.continuous_extend) hmem).continuousOn
      fun t _ => hψΩ _ (hmem t)).symm
    simp
  rw [← hu]
  let Γ : C(unitInterval, ℝ) := ⟨fun s => 2 * Real.pi * θ s, by fun_prop⟩
  have hΓ : ∀ s, Circle.exp (Γ s) = ((FundamentalGroup.circleLoop a).map u.continuous) s := by
    intro s
    have h1 := congrArg (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))) (hθf (s : ℝ))
    simp only [f, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply,
      AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one] at h1
    exact h1
  refine ((Circle.fundamentalGroupEquiv_apply_eq_iff _ Γ hΓ 0).2 ?_).trans ofAdd_zero
  simp only [Γ, ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, Int.cast_zero, zero_mul,
    add_zero]
  rw [sub_eq_zero.1 h01.symm]

/-- A smooth closed curve of a spanning surface that links no smooth closed curve off the surface
is null-homologous in the surface. -/
theorem abelianization_eq_one_of_curveLinkingNumber (h : L.IsSpanningSurface F) (hC : IsConnected F)
    (hn : 0 < n)
    {x₀ : F} {g : FundamentalGroup F x₀} {a : C(Circle, F)}
    (hg : FundamentalGroup.RepresentsLoop g a)
    (ha : ContDiff ℝ ∞ fun t : ℝ => (a (Circle.exp t) : E3))
    (hlk : ∀ z : ℝ → E3, ContDiff ℝ ∞ z → Function.Periodic z (2 * Real.pi) → (∀ t, z t ∉ F) →
      curveLinkingNumber (fun t => (a (Circle.exp t) : E3)) z = 0) :
    Abelianization.of g = 1 := by
  have := h.free_abelianization hC hn x₀
  obtain ⟨q, hq⟩ := hg
  let b := Module.Free.chooseBasis ℤ (Additive (Abelianization (FundamentalGroup F x₀)))
  have hx : b.repr (Additive.ofMul (Abelianization.of g)) = 0 := by
    ext i
    let c : FundamentalGroup F x₀ →* Multiplicative ℤ :=
      (AddMonoidHom.toMultiplicativeRight (b.coord i).toAddMonoidHom).comp Abelianization.of
    have hc := h.apply_circleLoop_eq_one hC hn ha hlk
      (c.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm.toMonoidHom)
    rw [← hq] at hc
    simpa [c] using hc
  exact congrArg Additive.toMul (b.repr.map_eq_zero_iff.1 hx)

/-- A class of the first homology of a spanning surface on which the solid angle of every smooth
closed curve off the surface winds zero times is zero. -/
theorem eq_zero_of_windingHom_solidAngleAt (h : L.IsSpanningSurface F) (hC : IsConnected F)
    (hn : 0 < n) {x₀ : F}
    (v : Additive (Abelianization (FundamentalGroup F x₀)))
    (hv : ∀ z : ℝ → E3, ContDiff ℝ ∞ z → Function.Periodic z (2 * Real.pi) → (∀ t, z t ∉ F) →
      ∀ u : C(F, AddCircle (4 * Real.pi)), (∀ q : F, u q = solidAngleAt z q) →
        FundamentalGroup.addCircleWindingHom x₀ u v = 0) : v = 0 := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective v.toMul
  obtain rfl : Additive.ofMul (Abelianization.of g) = v := congrArg Additive.ofMul hg
  obtain ⟨a, ha, hga⟩ := exists_contDiff_representsLoop h.2.2.1 h.2.2.2 g
  refine congrArg Additive.ofMul (h.abelianization_eq_one_of_curveLinkingNumber hC hn hga ha ?_)
  intro z hz hzp hzF
  rw [GordonLitherland.curveLinkingNumber_eq_windingHom (hz.of_le (by simp)) hzp hzF hga
    (ha.of_le (by simp))]
  exact hv z hz hzp hzF _ fun _ => rfl

end Knot.Link.IsSpanningSurface
