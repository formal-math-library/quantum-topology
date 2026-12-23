/-
Thin routes on the lifted input of a capped body.
-/
import Canon.Lemmas.DiscEmbedding.Good.CapRoutes
import Canon.Lemmas.DiscEmbedding.Good.CopyBody.Routes
import Canon.Lemmas.DiscEmbedding.Good.CopyBody.ThinLift

/-!
# Routes on the lifted input of a capped body

Every plumbing list of a lift of the input of a capped body has routes, polygonal in the caps and
graphs in the children, thin under the covering map; and the circles of the children lie in the
normal closures of their first lines upstairs as they do downstairs.

## Main results

* `DiscEmbedding.CappedBody.Radii.exists_copyRoutes`: thin routes exist.
* `DiscEmbedding.CappedBody.Radii.rimInLines_lift`: circles of children in their first lines.
-/

open Set Metric Complex
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] {κ : Type} {B : CappedBody J M κ}

namespace CappedBody.Radii

attribute [local instance] CopyInput.topΩ₀ CopyInput.topΩ₁

variable {R : B.Radii} {δ : ℝ} [T2Space M] [Finite κ] {hδ : R.IsFit δ} {G E : Type*} [Group G]
  [TopologicalSpace E] [MulAction G E] {p : E → M} {hp : IsQuotientCoveringMap p G}
  {Φ₀ : (R.input hδ).Ω₀ × ℂ → E} {Φ₁ : ∀ c, (R.input hδ).Ω₁ c × ℂ → E}
  {Φ₂ : (Σ c, (R.input hδ).J c × Bool) → ℂ × ℂ → E}
  (h : (R.input hδ).IsLift p Φ₀ Φ₁ Φ₂)

/-- The boxes read from one cap are apart upstairs. -/
theorem sep_lift (P : PlumbingList (h.input hp)) (e e' : Fin P.n)
    (hk : P.fromCap e = P.fromCap e') (hne : e ≠ e') :
    2 * δ < squareNorm ((P.site e).2.1 - (P.site e').2.1) := by
  obtain ⟨hs, hg⟩ := P.site_mem e
  obtain ⟨hs', hg'⟩ := P.site_mem e'
  refine sep_capSites hδ.small hs hs' hk fun he => hne (P.site_inj ?_)
  have e1 : (P.site e).1 = (P.site e').1 := (congrArg Prod.fst he :)
  have e2 : (P.site e).2.1 = (P.site e').2.1 := (congrArg (fun t => t.2.1) he :)
  have e3 : (P.site e).2.2.1 = (P.site e').2.2.1 := (congrArg (fun t => t.2.2.1) he :)
  have e4 : (P.site e).2.2.2.1 = (P.site e').2.2.2.1 := (congrArg (fun t => t.2.2.2.1) he :)
  have e5 : (P.site e).2.2.2.2.2 = (P.site e').2.2.2.2.2 := (congrArg (fun t => t.2.2.2.2.2) he :)
  have hcol : (P.site e).2.2.2.2.1 = (P.site e').2.2.2.2.1 := by
    refine CopyInput.IsLift.eq_of_smul_eq hp (x := Φ₂ (P.site e').2.2.1 ((P.site e').2.2.2.1, 0)) ?_
    rw [← hg', ← e1, ← e2, ← e3, ← e4]
    exact hg.symm
  exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 (Prod.ext e4 (Prod.ext hcol e5))))

/-- **Thin routes exist** on every lift. -/
theorem exists_copyRoutes (P : PlumbingList (h.input hp)) :
    ∃ R' : CopyRoutes P, R'.IsThin J p := by
  obtain ⟨C, hC⟩ := P.exists_capRoute (sep_lift h P)
  have hs := hδ.small
  choose S hfin hS hcpt hnear hcol hrim hj using fun (c : B.Pair × Bool) (j : B.ChildPair c) =>
    exists_childRoute hs c j
  let R' : CopyRoutes P :=
    { capRoute := C
      childRoute := fun c j =>
        (R.childDiscs c.2).routeTo c.1 (1 - δ) j.1 ⟨-(1 / 4), -(1 / 4)⟩ (S c j)
      isCompact_capRoute := fun e => (hC e).1
      norm_le := fun e => (hC e).2.1
      avoid_box := fun e => (hC e).2.2.1
      sep := fun e e' hk hne => (sep_lift h P e e' hk hne).le
      joined_cap := fun e => (hC e).2.2.2.1
      isCompact_childRoute := hcpt
      avoid_near := hnear
      avoid_collar := hcol
      rim_mem := hrim
      continuous_line := fun c j b => (continuous_childLine c j b).continuousOn
      line_ne_rim := fun c j _ _ _ s _ hρ => childRim_ne_childTorus hs c j _ s hρ
      joined_child := hj }
  refine ⟨R', isThin_of_isLift R' (fun e => ?_) fun c j r hr => ?_⟩
  · obtain ⟨T, hT, he⟩ := (hC e).2.2.2.2
    exact ⟨T, hT.countable, he.subset⟩
  · have hq : (R.childDiscs c.2).tubeRadius ≤ ‖(⟨-(1 / 4), -(1 / 4)⟩ : ℂ)‖ :=
      (R.childDiscs c.2).tubeRadius_pos.2.2.le.trans
        ((le_of_eq (by norm_num)).trans (abs_re_le_norm (⟨-(1 / 4), -(1 / 4)⟩ : ℂ)))
    exact isSurfaceCovered_childMap_routeTo hs j (by linarith [hs.pos])
      (fun _ hpq _ => TubedDiscs.norm_center_lt (hs.le_collarDepth_half c.2) hpq) hq
      ((norm_le_abs_re_add_abs_im _).trans (by norm_num)) (by norm_num [squareNorm]) (hfin c j)
      (hS c j) hr.2

/-- The circles of the children lie in the normal closures of their first lines upstairs. -/
theorem rimInLines_lift : (h.input hp).RimInLines := rimInLines_input hδ

end CappedBody.Radii

end DiscEmbedding

end
