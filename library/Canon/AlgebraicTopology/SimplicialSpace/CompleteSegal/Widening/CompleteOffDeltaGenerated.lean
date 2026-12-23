import Canon.AlgebraicTopology.SimplicialSpace.CompleteSegal
import Mathlib.Topology.Compactness.DeltaGeneratedSpace
import Mathlib.Topology.Instances.RatLemmas

namespace CompleteOffDeltaGenerated

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval Topology

/-- The constant simplicial space on `ℚ`: every face and degeneracy is the identity.

Catalogue: qt-def-complete-segal-space. -/
abbrev constRat : SimplicialObject TopCat.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of ℚ)

/-- Paths in `ℚ` are constant (`ℚ` is totally disconnected).

Catalogue: qt-def-complete-segal-space. -/
theorem path_const (γ : C(I, ℚ)) (t : I) : γ t = γ 0 :=
  (isPreconnected_range γ.continuous).subsingleton ⟨t, rfl⟩ ⟨0, rfl⟩

/-- An isomorphism of Delta-generated spaces is a weak homotopy equivalence.

Catalogue: qt-def-complete-segal-space. -/
theorem weakHomotopyEquivalences_of_isIso {A B : DeltaGenerated.{0}} (f : A ⟶ B) [IsIso f] :
    DeltaGenerated.weakHomotopyEquivalences f := by
  set g := inv f
  have gf : ∀ a, g.hom.hom (f.hom.hom a) = a := fun a =>
    congrArg (fun k : A ⟶ A => k.hom.hom a) (IsIso.hom_inv_id f)
  have fg : ∀ b, f.hom.hom (g.hom.hom b) = b := fun b =>
    congrArg (fun k : B ⟶ B => k.hom.hom b) (IsIso.inv_hom_id f)
  refine ⟨⟨fun a b h => ?_, fun b => ?_⟩, fun n x => ⟨fun a b h => ?_, fun b => ?_⟩⟩
  · induction a with | mk a => induction b with | mk b =>
    obtain ⟨γ⟩ := (Quotient.exact h : Joined (f.hom.hom a) (f.hom.hom b)).map g.hom.hom.continuous
    rw [gf, gf] at γ
    exact ZerothHomotopy.sound γ
  · induction b with | mk b => exact ⟨ZerothHomotopy.mk (g.hom.hom b), by
      show ZerothHomotopy.mk (f.hom.hom (g.hom.hom b)) = _; rw [fg]⟩
  · induction a using Quotient.inductionOn with | h p => induction b using Quotient.inductionOn with
    | h q =>
    obtain ⟨H⟩ := Quotient.exact h
    have H' := H.compContinuousMap g.hom.hom
    have ep : g.hom.hom.comp (f.hom.hom.comp p.1) = p.1 := ContinuousMap.ext fun _ => gf _
    have eq : g.hom.hom.comp (f.hom.hom.comp q.1) = q.1 := ContinuousMap.ext fun _ => gf _
    exact Quotient.sound ⟨ep ▸ eq ▸ H'⟩
  · induction b using Quotient.inductionOn with | h γ =>
    refine ⟨Quotient.mk _ ⟨g.hom.hom.comp γ.1, fun t ht => ?_⟩, ?_⟩
    · show g.hom.hom (γ.1 t) = x
      rw [γ.2 t ht, gf]
    · exact congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun _ => fg _))

/-- A map of spaces that agrees with a homeomorphism is a weak homotopy equivalence after the
Delta-generated coreflection.

Catalogue: qt-def-complete-segal-space. -/
theorem weakHomotopyEquivalences_of_homeomorph {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B)) (e : A ≃ₜ B) (he : ∀ a, e a = f a) :
    DeltaGenerated.weakHomotopyEquivalences (TopCat.toDeltaGenerated.map (TopCat.ofHom f)) := by
  have hf : (TopCat.isoOfHomeo (X := TopCat.of A) (Y := TopCat.of B) e).hom = TopCat.ofHom f :=
    TopCat.ext fun a => he a
  have : IsIso (TopCat.ofHom f) :=
    hf ▸ (TopCat.isoOfHomeo (X := TopCat.of A) (Y := TopCat.of B) e).isIso_hom
  exact weakHomotopyEquivalences_of_isIso _

/-- The constant simplicial space on `ℚ` is a Segal space: its Segal maps are homeomorphisms
(the edges of a point of `X₁ ×ʰ_{X₀} ⋯ ×ʰ_{X₀} X₁` are joined by paths in `ℚ`, which are
constant, so they are one point of `ℚ`).

Catalogue: qt-def-complete-segal-space. -/
theorem isSegalSpace_constRat : constRat.IsSegalSpace := by
  intro n
  have hall : ∀ (p : {e : (Fin (n + 1) → constRat _⦋1⦌) × (Fin n → C(I, constRat _⦋0⦌)) //
      ∀ i : Fin n, e.2 i 0 = constRat.δ 0 (e.1 i.castSucc) ∧
        e.2 i 1 = constRat.δ 1 (e.1 i.succ)}) (i : Fin (n + 1)), p.1.1 i = p.1.1 0 := by
    intro p i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have h0 := (p.2 i).1
      have h1 := (p.2 i).2
      have hc := path_const (p.1.2 i) 1
      exact (h1.symm.trans (hc.trans h0)).trans ih
  let e : constRat _⦋n + 1⦌ ≃ₜ {e : (Fin (n + 1) → constRat _⦋1⦌) ×
      (Fin n → C(I, constRat _⦋0⦌)) // ∀ i : Fin n, e.2 i 0 = constRat.δ 0 (e.1 i.castSucc) ∧
        e.2 i 1 = constRat.δ 1 (e.1 i.succ)} :=
    { toFun := constRat.homotopySegalMap n
      invFun := fun p => p.1.1 0
      left_inv := fun _ => rfl
      right_inv := fun p => by
        refine Subtype.ext (Prod.ext (funext fun i => (hall p i).symm)
          (funext fun i => ContinuousMap.ext fun t => ?_))
        show p.1.1 0 = p.1.2 i t
        rw [path_const (p.1.2 i) t, (p.2 i).1]
        exact (hall p i.castSucc).symm
      continuous_toFun := (constRat.homotopySegalMap n).continuous
      continuous_invFun := (continuous_apply 0).comp (continuous_fst.comp continuous_subtype_val) }
  exact weakHomotopyEquivalences_of_homeomorph _ e fun _ => rfl

/-- The class `[f] ∈ π₀ Map(x, y)` of an edge with endpoints `(x, y)`.

Catalogue: qt-def-complete-segal-space. -/
def cls (X : SimplicialObject TopCat.{0}) (f : X _⦋1⦌) {x y : X _⦋0⦌}
    (h : (X.δ 1 f, X.δ 0 f) = (x, y)) : ZerothHomotopy (X.MappingSpace x y) :=
  ZerothHomotopy.mk (ContinuousMap.toHomotopyPullback ((X.δ 1).hom.prodMk (X.δ 0).hom)
    (ContinuousMap.const PUnit (x, y)) ⟨(f, PUnit.unit), h⟩)

/-- In the constant simplicial space on `ℚ`, every edge (an identity) is invertible: the
degenerate 2-simplex on it witnesses both composites.

Catalogue: qt-def-complete-segal-space. -/
theorem isInvertible_constRat (f : constRat _⦋1⦌) : constRat.IsInvertible f := by
  have hx : (constRat.δ 1 f, constRat.δ 0 f) = (f, f) := rfl
  have hc : constRat.Composes (cls constRat f hx) (cls constRat f hx) (cls constRat f hx) :=
    ⟨f, ContinuousMap.toHomotopyPullback _ _ ⟨(f, PUnit.unit), hx⟩,
      ContinuousMap.toHomotopyPullback _ _ ⟨(f, PUnit.unit), hx⟩,
      ContinuousMap.toHomotopyPullback _ _ ⟨(f, PUnit.unit), hx⟩, rfl, rfl, rfl,
      fun _ => ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  exact ⟨f, f, _, _, _, _, ⟨hx, rfl⟩, ⟨hx, rfl⟩, ⟨hx, rfl⟩, hc, hc⟩

/-- The constant simplicial space on `ℚ` is complete: `s₀ : X₀ → Z` is a homeomorphism onto
`Z = X₁` (both are `ℚ`, and `s₀` is the identity).

Catalogue: qt-def-complete-segal-space. -/
theorem isComplete_constRat : constRat.IsComplete := by
  refine ⟨fun x => isInvertible_constRat (constRat.σ 0 x), ?_⟩
  let e : constRat _⦋0⦌ ≃ₜ constRat.invertibles :=
    { toFun := fun x => ⟨constRat.σ 0 x, isInvertible_constRat (constRat.σ 0 x)⟩
      invFun := fun f => f.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (constRat.σ 0).hom.continuous.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  exact weakHomotopyEquivalences_of_homeomorph _ e fun _ => rfl

/-- The declaration at the instance: the constant simplicial space on `ℚ` is a complete Segal
space in the sense of `IsCompleteSegalSpace`.
See more: Schommer-Pries, Invertible topological field theories, Definition 5.4.
Catalogue: qt-def-complete-segal-space. -/
theorem isCompleteSegalSpace_constRat : constRat.IsCompleteSegalSpace :=
  ⟨isSegalSpace_constRat, isComplete_constRat⟩

/-- The assumption that Schommer-Pries makes and the declaration drops fails at this instance:
the space of objects `ℚ` of the constant simplicial space on `ℚ` is not Delta-generated. A
continuous map `ℝⁿ → ℚ` is constant, so each preimage of `{0}` is empty or everything, and `{0}`
would be open in `ℚ`.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, Definition 5.4.
Catalogue: qt-def-complete-segal-space. -/
theorem not_deltaGeneratedSpace_constRat : ¬ DeltaGeneratedSpace (constRat _⦋0⦌) := by
  intro h
  change Topology.IsGeneratedBy (fun n : ℕ => Fin n → ℝ) ℚ at h
  apply not_isOpen_singleton (0 : ℚ)
  rw [Topology.IsGeneratedBy.isOpen_iff (X := fun n : ℕ => Fin n → ℝ) (Y := ℚ)]
  intro n f
  have hc : ∀ a b, f a = f b := fun a b =>
    (isPreconnected_range f.continuous).subsingleton ⟨a, rfl⟩ ⟨b, rfl⟩
  by_cases h0 : ∃ a, f a = 0
  · obtain ⟨a, ha⟩ := h0
    convert isOpen_univ
    ext b
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact (hc b a).trans ha
  · convert isOpen_empty
    ext b
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    exact fun hb => h0 ⟨b, hb⟩

end CompleteOffDeltaGenerated
