/-
The open gluing maps of the moduli spaces of nodal surfaces with boundary.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Last
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Laws
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Unique

/-!
# The open gluing maps exist

Two surfaces are glued by nodes, and then unstable discs are contracted.  The result depends, up to
isomorphism, only on the two surfaces up to isomorphism.

## Main results

* `mk_eq_of_isStableGluing`: composites of isomorphic surfaces are isomorphic.
* `openGluing`: the open gluing maps.
-/

open Function Set
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.GluingStage

open BorderedNodalSurface (Moduli)

variable {Λ : Type*} {α β γ : OpenClosedBoundary Λ}

/-- Every surface is isomorphic to itself. -/
theorem iso_refl (S : BorderedNodalSurface α β) : S.Iso S :=
  ⟨id, id, .refl _, fun _ => .refl _, .refl _, bijOn_id _, invOn_id _, continuousOn_id,
    continuousOn_id, mdifferentiableOn_id, fun _ _ => rfl, fun _ => .inl rfl, fun _ => ⟨rfl, rfl⟩,
    fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- **Composites of isomorphic surfaces are isomorphic.** -/
theorem mk_eq_of_isStableGluing {S S' : BorderedNodalSurface α β} {T T' : BorderedNodalSurface β γ}
    (hS : S.Iso S') (hT : T.Iso T') {U V : BorderedNodalSurface α γ} (hU : IsStableGluing S T U)
    (hV : IsStableGluing S' T' V) : Moduli.mk U = Moduli.mk V := by
  obtain ⟨A, hA, hU⟩ := hU
  obtain ⟨B, hB, hV⟩ := hV
  obtain ⟨L⟩ := nonempty_listing hA
  obtain ⟨L'⟩ := nonempty_listing hB
  exact agree_of_matching _ S S' T T' _ _ .refl .refl (nonempty_matching_nodal hS hT) rfl A hA
    (hU.not_contracts L) B hB (hV.not_contracts L') U V hU hV

/-- The open gluing maps for two surfaces. -/
def glue (S : BorderedNodalSurface α β) (T : BorderedNodalSurface β γ) : Moduli α γ :=
  Moduli.mk (exists_isStableGluing S T).choose

theorem glue_eq {S S' : BorderedNodalSurface α β} {T T' : BorderedNodalSurface β γ} (hS : S.Iso S')
    (hT : T.Iso T') : glue S T = glue S' T' :=
  mk_eq_of_isStableGluing hS hT (exists_isStableGluing S T).choose_spec
    (exists_isStableGluing S' T').choose_spec

variable (Λ) in
/-- **The open gluing maps**: two surfaces go to their composite. -/
def openGluing : BorderedNodalSurface.OpenGluing Λ :=
  ofStable (Quot.lift₂ glue (fun S _ _ h => glue_eq (iso_refl S) h)
    fun _ _ T h => glue_eq h (iso_refl T)) fun S T _ =>
      mk_eq_of_isStableGluing (iso_refl S) (iso_refl T) (exists_isStableGluing S T).choose_spec

end ComplementaryLemmas.GluingStage
