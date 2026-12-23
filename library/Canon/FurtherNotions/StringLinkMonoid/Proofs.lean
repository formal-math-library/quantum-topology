/-
The monoid of string links in vertical position is the monoid of all string links: proof.
-/
import Canon.Lemmas.ComparisonTheorems.StringLinkMonoid.Proofs.Isomorphism
import Canon.FurtherNotions.StringLinkMonoid.Statements

/-!
# The monoid of vertical string links is the monoid of all string links: proof

Vertical string links are the links that string links in vertical position trace.  Isotopy of
string links in vertical position is ambient isotopy of the links that they trace, and every string
link is ambient isotopic to such a link, so that the classes agree.  The stack of two string links
in vertical position traces the composition of the two links.
-/

open Clasper
open scoped Manifold ContDiff

namespace ComparisonTheorems.StringLinkMonoid

section Traced

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ} {x : Fin n ↪ I.interior S}
  {γ : StringLink I fun i => (x i : S)}

/-- The arcs of `γ` are the strands of `v` exactly when `γ` is the link that `v` traces. -/
theorem traced_iff_toStringLink {v : VerticalStringLink I x} :
    IsTracedBy γ v ↔ v.toStringLink = γ :=
  ⟨fun h => Link.ext (fun i t => Prod.ext (h i t).1.symm
      (Subtype.ext ((v.coe_toStringLink_arc_snd i t).trans (h i t).2.symm))) fun j => j.elim0,
    fun h i t => h ▸ ⟨rfl, v.coe_toStringLink_arc_snd i t⟩⟩

/-- The vertical string links are the links traced by string links in vertical position. -/
theorem vertical_iff_toStringLink :
    IsVertical γ ↔ ∃ v : VerticalStringLink I x, v.toStringLink = γ :=
  (Published2.Links.VerticalStringLink.exists_toStringLink_eq_iff γ).symm

end Traced

/-- **The monoid of vertical string links is the monoid of all string links** in a thickened
surface.

Route: the source calls the structure of a monoid clear and gives no proof.  That isotopy of
vertical string links is ambient isotopy is
`Published2.Links.VerticalStringLink.isotopic_iff_equivalent`, by isotopy extension and by
straightening the ends of a family of arcs.  That every string link has a vertical one in its class
is `ComparisonTheorems.StringLinkMonoid.exists_equivalent_vertical`.  That composition makes the classes a
monoid is `Checks.StringLinks.existsUnique_monoid`.  That a stack traces a composition is
`Clasper.VerticalStringLink.isStacking_toStringLink_stack`. -/
theorem exists_mulEquiv_quot_equivalent_proved
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : Module.finrank ℝ E = 2)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S]
    {n : ℕ} (x : Fin n ↪ I.interior S) :
    (∀ γ γ' : StringLink I fun i => (x i : S), IsVertical γ → IsVertical γ' →
      (CollaredIsotopic γ γ' ↔ γ.Equivalent γ')) ∧
    (∀ γ : StringLink I fun i => (x i : S), ∃ γ' : StringLink I fun i => (x i : S),
      IsVertical γ' ∧ γ.Equivalent γ') ∧
    ∃ (_ : Monoid (Quot (α := StringLink I fun i => (x i : S)) Link.Equivalent))
      (Φ : VerticalClass I x ≃* Quot (α := StringLink I fun i => (x i : S)) Link.Equivalent),
      (∀ γ γ' δ : StringLink I fun i => (x i : S), IsComposition γ γ' δ →
        Quot.mk Link.Equivalent γ * Quot.mk Link.Equivalent γ' = Quot.mk Link.Equivalent δ) ∧
      (∀ γ γ' : StringLink I fun i => (x i : S), ∃ η η' δ : StringLink I fun i => (x i : S),
        γ.Equivalent η ∧ γ'.Equivalent η' ∧ IsComposition η η' δ) ∧
      (∃ γ : StringLink I fun i => (x i : S), γ.IsTrivial) ∧
      (∀ γ : StringLink I fun i => (x i : S), γ.IsTrivial → Quot.mk Link.Equivalent γ = 1) ∧
      ∀ (c : VerticalClass I x) (γ : StringLink I fun i => (x i : S)),
        IsClassOf c γ ↔ Φ c = Quot.mk Link.Equivalent γ := by
  have := FiniteDimensional.of_finrank_pos (K := ℝ) (V := E) (by omega)
  have hx : ∀ i, (x i : S) ∈ I.interior S := fun i => (x i).2
  have hxi : Function.Injective fun i => (x i : S) := fun i j h => x.injective (Subtype.ext h)
  refine ⟨fun γ γ' hγ hγ' => ⟨?_, fun h => ?_⟩, fun γ => ?_, ?_⟩
  · rintro ⟨Γ, hΓ, h0, h1⟩
    rw [← traced_iff_toStringLink.1 h0, ← traced_iff_toStringLink.1 h1]
    exact (Published2.Links.VerticalStringLink.isotopic_iff_equivalent hE).1 ⟨Γ, hΓ, rfl, rfl⟩
  · obtain ⟨v, rfl⟩ := vertical_iff_toStringLink.1 hγ
    obtain ⟨v', rfl⟩ := vertical_iff_toStringLink.1 hγ'
    obtain ⟨Γ, hΓ, h0, h1⟩ :=
      (Published2.Links.VerticalStringLink.isotopic_iff_equivalent hE).2 h
    exact ⟨Γ, hΓ, traced_iff_toStringLink.2 (h0 ▸ rfl), traced_iff_toStringLink.2 (h1 ▸ rfl)⟩
  · obtain ⟨γ', h, hγ'⟩ := exists_equivalent_vertical hE hx hxi γ
    exact ⟨γ', hγ', h⟩
  · obtain ⟨M, ⟨hM, h1⟩, -⟩ := Checks.StringLinks.existsUnique_monoid hE hx hxi
    obtain ⟨Φ, hΦ⟩ := exists_mulEquiv hE M hM
    refine ⟨M, Φ, hM, Checks.StringLinks.exists_isComposition hE hx hxi,
      ⟨_, VerticalStringLink.isTrivial_toStringLink_trivial x⟩, fun γ hγ => (h1 γ hγ).symm,
      fun c γ => ⟨?_, ?_⟩⟩
    · rintro ⟨v, γ', rfl, hv, h⟩
      obtain rfl := traced_iff_toStringLink.1 hv
      exact (hΦ v).trans (Quot.sound h).symm
    · intro hc
      obtain ⟨γ', h, hγ'⟩ := exists_equivalent_vertical hE hx hxi γ
      obtain ⟨v, rfl⟩ := vertical_iff_toStringLink.1 hγ'
      exact ⟨v, _, Φ.injective ((hΦ v).trans ((Quot.sound h).symm.trans hc.symm)),
        traced_iff_toStringLink.2 rfl, h⟩

end ComparisonTheorems.StringLinkMonoid
