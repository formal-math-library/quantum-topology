import Canon.CobordismProgram.Retract.Proofs.Formal.Collapse
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.Model

/-!
# The comparison of smooth structured configurations with configurations

A map to the bordisms with fields is presented by the smooth structured configurations with values
in a set of strata when its simplices are, each once, the smooth families of configurations with
these strata over extended simplices, and their images the restrictions of these.  When the links
have local projections and families can be smoothed, such a map is a weak equivalence at every
index onto the configurations with these strata: for all strata onto `configSub`, for the
codimensions at most `k` onto `lowerSub`.

## Main definitions

* `CobordismSingularities.Structured.Excision.SmoothPresentation S f`.

## Main results

* `SmoothPresentation.isWeakEquivalence`, `SmoothPresentation.isLocal`,
  `SmoothPresentation.isEquivFor`: the comparison.
* `SmoothPresentation.restrict`: cutting down the strata.
* `isConfigPartOf_configSub`, `isConfigPartOf_lowerSub`.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord HigherCat CobordismLow
open CobordismLow.Opens (fieldBord value)
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k : ℕ} {X : ConfigShape n k} {S S' : Set (Fin (k + 1))}

/-- All configurations are those with any strata. -/
theorem isConfigPartOf_configSub : IsConfigPartOf (univ : Set (Fin (k + 1))) (configSub X) :=
  fun _ ↦ ⟨fun h ↦ ⟨h, fun _ ↦ mem_univ _⟩, fun h ↦ h.1⟩

/-- The configurations without top stratum are those with strata of smaller codimensions. -/
theorem isConfigPartOf_lowerSub {X : ConfigShape n (k + 1)} :
    IsConfigPartOf ({j | (j : ℕ) ≤ k} : Set (Fin (k + 1 + 1))) (lowerSub X) :=
  fun _ ↦ Iff.rfl

/-- A map to the bordisms with fields is presented by the smooth configurations with strata in
`S`. -/
structure SmoothPresentation (S : Set (Fin (k + 1))) {P : Local.Diagram n}
    (f : P ⟶ fieldBord (configType X)) where
  /-- The smooth family of a simplex. -/
  members {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (z : (P.obj d).obj L) :
    ExtSimplex L.unop.len → ConfigMember X d.1 fun i ↦ (d.2.unop i).len
  members_map {d : Local.Index n} {L L' : SimplexCategoryᵒᵖ} (g : L ⟶ L')
    (z : (P.obj d).obj L) :
    members ((P.obj d).map g z) = members z ∘ ExtSimplex.map g.unop.toOrderHom
  members_restrict {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (z : (P.obj d).obj L) :
    fieldMembers ((f.app d).app L z : StructuredFamily (fieldStructure (configType X)) d.1
      (fun i ↦ (d.2.unop i).len) L.unop) = members z ∘ stdToExt
  members_injective {d : Local.Index n} {L : SimplexCategoryᵒᵖ} :
    Function.Injective (members (d := d) (L := L))
  exists_members_iff {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (v : ExtSimplex L.unop.len → ConfigMember X d.1 fun i ↦ (d.2.unop i).len) :
    (∃ z : (P.obj d).obj L, members z = v) ↔ (IsConfigFamily v ∧ ∀ s, HasStrataIn S (v s)) ∧
      ∃ p : StablePBordTuple n n d.1 (fun i ↦ (d.2.unop i).len) L.unop.len,
        p.toFamily.member = fun s ↦ (v s).base

namespace SmoothPresentation

variable {P P' : Local.Diagram n} {f : P ⟶ fieldBord (configType X)}
  (H : SmoothPresentation S f) {T : Local.Sub (fieldBord (configType X))}

include H

/-- A presented map takes values in the configurations with these strata. -/
theorem mem (hT : IsConfigPartOf S T) {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (z : (P.obj d).obj L) : T.Mem ((f.app d).app L z) := by
  obtain ⟨⟨hv, hS⟩, -⟩ := (H.exists_members_iff _).1 ⟨z, rfl⟩
  refine (hT _).2 ⟨isConfig_iff_isConfigFamily.2 ?_, hasStrataIn_fieldMembers_iff.1 fun s ↦ ?_⟩
  · rw [H.members_restrict z]
    exact hv.comp ⟨stdToExt, continuous_stdToExt⟩
  · rw [H.members_restrict z]
    exact hS _

/-- **A presented map is a weak equivalence** onto the configurations with these strata, at every
index. -/
theorem isWeakEquivalence (hX : HasLinkProjections X)
    (hs : ∀ m K, HasConfigSmoothing X m K) (hT : IsConfigPartOf S T)
    (d : Local.Index n) : Canon.IsWeakEquivalence ((Local.Sub.lift f T (H.mem hT)).app d) := by
  obtain ⟨m, K⟩ := d
  let M := configModel X hX m (fun i ↦ (K.unop i).len) S (hs _ _)
  let e : P.obj (m, K) ⟶ M.smooth :=
    { app := fun L ↦ ↾fun z ↦ ⟨H.members z, (H.exists_members_iff _).1 ⟨z, rfl⟩⟩
      naturality := fun L L' g ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        Subtype.ext (H.members_map g z) }
  have : ∀ L, IsIso (e.app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun _ _ h ↦ H.members_injective (congrArg Subtype.val h :), fun v ↦
      ((H.exists_members_iff (d := (m, K)) (L := L) v.1).2 v.2).imp fun _ h ↦ Subtype.ext h⟩
  have := NatIso.isIso_of_isIso_app e
  exact isWeakEquivalence_of_configModel hX hT (hs _ _) e _ fun L z ↦ H.members_restrict z

/-- The comparison is local. -/
theorem isLocal (hX : HasLinkProjections X)
    (hs : ∀ m K, HasConfigSmoothing X m K) (hT : IsConfigPartOf S T) :
    Local.IsLocal (Local.Sub.lift f T (H.mem hT)) :=
  Local.isLocal_of_levelwise fun d ↦
    (HigherCat.Bridge.isWeakEquivalence_iff _).1 (H.isWeakEquivalence hX hs hT d)

/-- The comparison is an equivalence for every target. -/
theorem isEquivFor {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hC : Local.IsTarget C)
    (hX : HasLinkProjections X)
    (hs : ∀ m K, HasConfigSmoothing X m K) (hT : IsConfigPartOf S T) :
    IsEquivFor C (Local.Sub.lift f T (H.mem hT)) :=
  .of_isLocal (H.isLocal hX hs hT) hC

omit H in
/-- A presentation cut down to fewer strata, by an injective map onto the simplices with these
strata. -/
def restrict (H : SmoothPresentation S f) (hS : S' ⊆ S) (ι : P' ⟶ P)
    (hinj : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ}, Function.Injective ((ι.app d).app L))
    (hrange : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (z : (P.obj d).obj L),
      (∃ z', (ι.app d).app L z' = z) ↔ ∀ s, HasStrataIn S' (H.members z s)) :
    SmoothPresentation S' (ι ≫ f) where
  members z := H.members ((ι.app _).app _ z)
  members_map g z := by rw [NatTrans.naturality_apply, H.members_map]
  members_restrict z := H.members_restrict _
  members_injective {_ _} _ _ h := hinj (H.members_injective h)
  exists_members_iff v := by
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨⟨hv, -⟩, hp⟩ := (H.exists_members_iff _).1 ⟨_, rfl⟩
      exact ⟨⟨hv, (hrange _).1 ⟨z, rfl⟩⟩, hp⟩
    · rintro ⟨⟨hv, hv'⟩, hp⟩
      obtain ⟨z, rfl⟩ := (H.exists_members_iff v).2
        ⟨⟨hv, fun s e w he ↦ hS (hv' s e w he)⟩, hp⟩
      obtain ⟨z', rfl⟩ := (hrange z).2 hv'
      exact ⟨z', rfl⟩

end SmoothPresentation

end CobordismSingularities.Structured.Excision
