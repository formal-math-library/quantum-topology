/-
Spanning of every surface from the finger, compression and neck steps.
-/
import Canon.AlgebraicTopology.SingularCohomology
import Canon.DGGPR.Proofs.Universal.Spanning
import Canon.DGGPR.Proofs.Universal.Theory
import Canon.Lemmas.Bordism.ComponentRestriction
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Spanning from three geometric steps

Every surface has finitely many fillings that span beside every surface once three steps are
known: a surface is spanned by a surface of the same shape with a projective point in each
component; such a surface with non-zero first cohomology by finitely many surfaces with less;
and such a surface without first cohomology by finitely many with fewer components.

## Main definitions

* `DGGPR.Spanning.HasProjectivePoints`.
* `DGGPR.Spanning.complexity`: the first Betti number plus the number of components.

## Main results

* `DGGPR.Spanning.spansBeside_of_vector_mem`, `DGGPR.Spanning.spansBeside_of_value`: spanning
  from states, and from an identity of values.
* `DGGPR.Spanning.exists_spansBeside_unit_of_steps`.
-/

open CategoryTheory MonoidalCategory DGGPR.Universal AlgebraicTopology Canon.SpinTQFT

noncomputable section

universe w v u

namespace DGGPR.Spanning

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {L : CobordismLaws C} {k : Type w} [Field k]
  {τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k}

/-- Every component of the surface has a marked point with a projective colour. -/
def HasProjectivePoints (S : DecoratedSurface C) : Prop :=
  ∀ x : S.surface.carrier, ∃ p ∈ S.marks, p.pt ∈ connectedComponent x ∧ Projective p.colour

/-- The first Betti number of a surface. -/
def betti (S : DecoratedSurface C) : ℕ :=
  Module.finrank ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)

/-- The number of components of a surface. -/
def numComponents (S : DecoratedSurface C) : ℕ :=
  Nat.card (ConnectedComponents S.surface.carrier)

/-- The measure that the compression and neck steps decrease. -/
def complexity (S : DecoratedSurface C) : ℕ :=
  betti S + numComponents S

/-- A surface without points is isomorphic to the empty surface. -/
def surfaceIsoOfIsEmpty (S : DecoratedSurface C) [IsEmpty S.surface.carrier] :
    SurfaceIso (DecoratedSurface.empty : DecoratedSurface C) S where
  toDiffeomorph :=
    { Equiv.equivOfIsEmpty _ _ with
      contMDiff_toFun := fun x => isEmptyElim x
      contMDiff_invFun := fun x => isEmptyElim x }
  preserves := fun x => isEmptyElim x
  image_marks := by
    ext p
    exact isEmptyElim p.pt
  comap_lagrangian := by
    have := singularCohomologyB.subsingleton_of_isEmpty (R := ℝ) (X := S.surface.carrier) (A := ℝ)
      (n := 1)
    exact Subsingleton.elim _ _

/-- A family spans when beside every object the vectors of all morphisms from the unit are in
the span of its images. -/
theorem spansBeside_of_vector_mem {S : Cob L} {ι : Type*} {R : ι → Cob L} {G : ∀ a, R a ⟶ S}
    (h : ∀ (B : Cob L) (x : 𝟙_ (Cob L) ⟶ S ⊗ B),
      Space.vector τ x ∈ ⨆ a, LinearMap.range (Space.map (τ := τ) (G a ▷ B))) :
    SpansBeside τ G := fun B => by
  refine eq_top_iff.2 (Canon.universalSpace.span_vector.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨x, rfl⟩
  exact h B x

/-- The second factors of a decomposition of the identity by values span: beside every object and
for every closing, the value is the combination of the values through the composites. -/
theorem spansBeside_of_value {S : Cob L} {ι : Type*} [Fintype ι] {R : ι → Cob L}
    {G : ∀ a, R a ⟶ S} (f : ∀ a, S ⟶ R a) (c : ι → k)
    (h : ∀ (B : Cob L) (x : 𝟙_ (Cob L) ⟶ S ⊗ B) (y : S ⊗ B ⟶ 𝟙_ (Cob L)),
      τ (x ≫ y) = ∑ a, c a * τ (x ≫ (f a ≫ G a) ▷ B ≫ y)) :
    SpansBeside τ G := by
  refine SpansBeside.of_sum f c fun B v => Space.ext_evaluate fun y => ?_
  have e : Space.evaluate (τ := τ) y =
      ∑ a, c a • (Space.evaluate y ∘ₗ Space.map ((f a ≫ G a) ▷ B)) :=
    Space.hom_ext fun x => by simp [h B x y]
  simpa using LinearMap.congr_fun e v

/-- **Spanning from the three steps.** -/
theorem exists_spansBeside_unit_of_steps
    (finger : ∀ S : DecoratedSurface C, ∃ (R : DecoratedSurface C)
      (g : (⟨R⟩ : Cob L) ⟶ ⟨S⟩), HasProjectivePoints R ∧ complexity R = complexity S ∧
        SpansBeside τ fun _ : Unit => g)
    (compress : ∀ S : DecoratedSurface C, HasProjectivePoints S → betti S ≠ 0 →
      ∃ (n : ℕ) (R : Fin n → DecoratedSurface C) (G : ∀ a, (⟨R a⟩ : Cob L) ⟶ ⟨S⟩),
        SpansBeside τ G ∧ ∀ a, complexity (R a) < complexity S)
    (neck : ∀ S : DecoratedSurface C, HasProjectivePoints S → betti S = 0 →
      Nonempty S.surface.carrier →
      ∃ (n : ℕ) (R : Fin n → DecoratedSurface C) (G : ∀ a, (⟨R a⟩ : Cob L) ⟶ ⟨S⟩),
        SpansBeside τ G ∧ ∀ a, complexity (R a) < complexity S)
    (S : Cob L) : ∃ (n : ℕ) (g : Fin n → (𝟙_ (Cob L) ⟶ S)), SpansBeside τ g := by
  refine exists_spansBeside_unit (fun T : Cob L => complexity T.surface) (fun T => ?_) S
  obtain ⟨T⟩ := T
  by_cases hT : Nonempty T.surface.carrier
  swap
  · have := not_nonempty_iff.1 hT
    let e : 𝟙_ (Cob L) ≅ ⟨T⟩ := Cob.isoMk (surfaceIsoOfIsEmpty T)
    exact ⟨1, fun _ => 𝟙_ (Cob L), fun _ => e.hom,
      (spansBeside_iso e).reindex (Equiv.ofUnique _ _), fun _ => .inl ⟨Iso.refl _⟩⟩
  obtain ⟨U, g, hU, hUT, hg⟩ := finger T
  by_cases hU' : Nonempty U.surface.carrier
  swap
  · have := not_nonempty_iff.1 hU'
    let e : 𝟙_ (Cob L) ≅ ⟨U⟩ := Cob.isoMk (surfaceIsoOfIsEmpty U)
    exact ⟨1, fun _ => ⟨U⟩, fun _ => g, hg.reindex (Equiv.ofUnique _ _), fun _ => .inl ⟨e⟩⟩
  obtain ⟨n, R, G, hG, hR⟩ :
      ∃ (n : ℕ) (R : Fin n → DecoratedSurface C) (G : ∀ a, (⟨R a⟩ : Cob L) ⟶ ⟨U⟩),
        SpansBeside τ G ∧ ∀ a, complexity (R a) < complexity U := by
    by_cases hb : betti U = 0
    · exact neck U hU hb hU'
    · exact compress U hU hb
  refine ⟨n, fun a => ⟨R a⟩, fun a => G a ≫ g, ?_, fun a => .inr (hUT ▸ hR a)⟩
  have h := hg.comp (κ := fun _ : Unit => Fin n) (Q := fun _ a => (⟨R a⟩ : Cob L))
    (H := fun _ a => G a) fun _ => hG
  exact h.reindex (κ := Fin n) (Equiv.uniqueSigma (α := Unit) fun _ => Fin n).symm

end DGGPR.Spanning

end
