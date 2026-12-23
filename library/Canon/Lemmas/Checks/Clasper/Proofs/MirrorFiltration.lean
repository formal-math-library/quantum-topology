/-
The filtration of homology spheres by Y-graphs does not depend on the sense of the clasps.
-/
import Canon.Lemmas.Checks.Clasper.Proofs.OtherSense
import Canon.Lemmas.Checks.HomologySphereFraming
import Canon.Lemmas.FloerTheory.SlopeFillings.Reversed
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Manifold3.FiniteType.Filtrations.Proofs.DegreeThreeYGraph
import Canon.Manifold3.FiniteType.Filtrations.Proofs.OddFiltration

/-!
# The filtration by Y-graphs with the other sense of the clasps and of the Borromean rings

The alternating sum of a family of Y-graphs in `M`, formed with the other sense of the clasps and of
the Borromean rings, is the mirror image of an alternating sum of Y-graphs: the same surfaces in the
manifold with the opposite orientation (`Checks.MirrorTubes.mirror`).  The filtration by
algebraically split links goes to itself when all orientations are reversed, and its steps `3 n` are
the steps `2 n` of the filtration by Y-graphs.  So the alternating sums with the other sense span
the same filtration.

* `Checks.MirrorTubes.yFiltration_eq_span_mirror`
-/

open Clasper Manifold3 Set
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Checks.MirrorTubes

/-- The closed oriented 3-manifold `M` with the opposite orientation. -/
def reversed (M : BordismB.ClosedOrientedManifold 3) : BordismB.ClosedOrientedManifold 3 :=
  { M with orientation := -M.orientation }

theorem reversed_reversed (M : BordismB.ClosedOrientedManifold 3) : reversed (reversed M) = M :=
  congrArg (fun o => { M with orientation := o }) M.orientation.neg_neg

/-- The reversal of the orientation, on the classes of integral homology spheres. -/
def reverseClass : HomologySphereClass → HomologySphereClass :=
  Quot.map (fun M => ⟨reversed M.1, M.2⟩) fun _ _ ⟨f, hf⟩ =>
    ⟨f, Manifold.Orientation.preserves_neg_neg_iff.2 hf⟩

theorem reverseClass_mk (M : BordismB.ClosedOrientedManifold 3)
    (h : IsIntegralHomologySphere (𝓡 3) M.carrier) :
    reverseClass (.mk M h) = .mk (reversed M) h := rfl

theorem reverseClass_reverseClass (x : HomologySphereClass) :
    reverseClass (reverseClass x) = x := by
  induction x using Quot.inductionOn with
  | h M => exact congrArg (Quot.mk _) (Subtype.ext (reversed_reversed M.1))

/-- The reversal of all orientations, on the free module of the integral homology spheres. -/
def reverse : (HomologySphereClass →₀ ℚ) →ₗ[ℚ] HomologySphereClass →₀ ℚ :=
  Finsupp.lmapDomain ℚ ℚ reverseClass

theorem reverse_reverse (x : HomologySphereClass →₀ ℚ) : reverse (reverse x) = x := by
  rw [reverse, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp,
    show reverseClass ∘ reverseClass = id from funext reverseClass_reverseClass,
    Finsupp.mapDomain_id]

theorem reverse_sum {d : ℕ} (W : Finset (Fin d) → BordismB.ClosedOrientedManifold 3)
    (hW : ∀ s, IsIntegralHomologySphere (𝓡 3) (W s).carrier) :
    reverse (∑ s : Finset (Fin d),
        (-1 : ℚ) ^ s.card • Finsupp.single (HomologySphereClass.mk (W s) (hW s)) 1) =
      ∑ s : Finset (Fin d),
        (-1 : ℚ) ^ s.card • Finsupp.single (HomologySphereClass.mk (reversed (W s)) (hW s)) 1 := by
  simp only [map_sum, map_smul, reverse, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    reverseClass_mk]

/-- Surgery along conjugate solid tori is surgery in the manifolds with the opposite orientations.
-/
theorem isTubeSurgery_neg {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N} {ι : Type*}
    {κ : ι → ℝ × ℂ → M} (h : IsTubeSurgery oM κ oN) :
    IsTubeSurgery (-oM) (fun i p => κ i (p.1, conj p.2)) (-oN) := by
  obtain ⟨c, e, L, T, hT, hS⟩ := h
  refine ⟨c, e, L, T.conj, fun j => funext fun p => congrFun (hT j) (p.1, conj p.2), ?_⟩
  simpa using FloerTheory.SlopeFillings.isOrientedDehnSurgery_reversed hS

/-- The conjugate of a unit-framed tube is unit-framed. -/
theorem hasUnitFraming_conj {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    {T : Knot.Tube L} (h : T.HasUnitFraming) : T.conj.HasUnitFraming := by
  obtain ⟨ε, hε⟩ := h
  have h := (T.twist (-fun i => (ε i : ℤ))).isZeroFramed_conj_iff.2
    ((HomologySphereFraming.hasFraming_iff_isZeroFramed_twist T _).1 hε)
  have key : ∀ A B : Knot.Tube L, A.toFun = B.toFun → A = B := by
    rintro ⟨⟩ ⟨⟩ rfl
    rfl
  refine ⟨-ε, (HomologySphereFraming.hasFraming_iff_isZeroFramed_twist T.conj
    fun i => ((-ε) i : ℤˣ)).2 ((key _ _ ?_).subst h)⟩
  ext i ⟨t, w⟩
  simp [Knot.Tube.twist_apply, ← Complex.exp_conj]

/-- **The filtration by algebraically split links goes to itself** when all orientations are
reversed. -/
theorem map_asFiltration_le (d : ℕ) : (asFiltration ℚ d).map reverse ≤ asFiltration ℚ d := by
  rw [asFiltration, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨M, L, T, hM, hL, hT, W, hW, h, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨reversed M, L, T.conj, hM, hL, hasUnitFraming_conj hT,
    fun s => reversed (W s), hW, fun s => isTubeSurgery_neg (h s), reverse_sum W hW⟩

/-- **The filtration by Y-graphs goes to itself** when all orientations are reversed. -/
theorem map_yFiltration (d : ℕ) : (yFiltration ℚ d).map reverse = yFiltration ℚ d := by
  obtain ⟨e, he⟩ : ∃ e, yFiltration ℚ d = asFiltration ℚ e := by
    obtain ⟨n, rfl | rfl⟩ := d.even_or_odd'
    · exact ⟨_, (asFiltration_three_mul_eq_yFiltration_two_mul_proved n).symm⟩
    · exact ⟨_, (yFiltration_two_mul_add_one_eq_add_two n).trans
        (asFiltration_three_mul_eq_yFiltration_two_mul_proved (n + 1)).symm⟩
  rw [he]
  exact (map_asFiltration_le e).antisymm fun x hx =>
    ⟨reverse x, map_asFiltration_le e ⟨x, hx, rfl⟩, reverse_reverse x⟩

variable {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}

/-- `IsMirrorBracket S κ x` says that `x` is the alternating sum of the family `S` of disjoint
Y-graphs in `M`, formed with the other sense of the clasps and of the Borromean rings.  The solid
tori `κ i` are the mirror images of those of `S i`; surgery runs along their conjugates, which are
positively oriented in `M` and have the same parallels. -/
def IsMirrorBracket (S : Fin d → GraphClasper M.orientation (∅ : Set M.carrier))
    (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier) (x : HomologySphereClass →₀ ℚ) :
    Prop :=
  ∃ (U : Fin d → Set M.carrier) (W : Finset (Fin d) → BordismB.ClosedOrientedManifold 3)
    (hW : ∀ s, IsIntegralHomologySphere (𝓡 3) (W s).carrier),
    (∀ i, (S i).IsYGraph ∧ (mirror (S i)).IsSurgeryTube (U i) (κ i)) ∧
    Pairwise (fun i j => Disjoint (U i) (U j)) ∧
    (∀ s : Finset (Fin d), IsTubeSurgery M.orientation
      (fun (p : Σ i : s, Fin (S i).numEdges × Bool) q => κ p.1 p.2 (q.1, conj q.2))
      (W s).orientation) ∧
    x = ∑ s : Finset (Fin d),
      (-1 : ℚ) ^ s.card • Finsupp.single (HomologySphereClass.mk (W s) (hW s)) 1

/-- The alternating sums with the other sense are the mirror images of those of the same surfaces
in the manifold with the opposite orientation. -/
theorem isMirrorBracket_reverse {S : Fin d → GraphClasper M.orientation (∅ : Set M.carrier)}
    {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier} {x : HomologySphereClass →₀ ℚ}
    (h : IsYBracket ℚ (M := reversed M) (fun i => mirror (S i)) κ x) :
    IsMirrorBracket S κ (reverse x) := by
  obtain ⟨U, W, hW, hS, hU, h, rfl⟩ := h
  refine ⟨U, fun s => reversed (W s), hW, hS, hU, fun s => ?_, reverse_sum W hW⟩
  have h' := isTubeSurgery_neg (h s)
  rwa [show -(reversed M).orientation = M.orientation from M.orientation.neg_neg] at h'

theorem isYBracket_reverse {S : Fin d → GraphClasper M.orientation (∅ : Set M.carrier)}
    {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier} {x : HomologySphereClass →₀ ℚ}
    (h : IsMirrorBracket S κ x) :
    IsYBracket ℚ (M := reversed M) (fun i => mirror (S i)) κ (reverse x) := by
  obtain ⟨U, W, hW, hS, hU, h, rfl⟩ := h
  refine ⟨U, fun s => reversed (W s), hW, hS, hU, fun s => ?_, reverse_sum W hW⟩
  have h' := isTubeSurgery_neg (h s)
  simp only [Complex.conj_conj] at h'
  exact h'

/-- **The sense of the clasps does not matter for finite type invariants.**  The alternating sums of
families of `d` disjoint Y-graphs in integral homology spheres, formed with the other sense of the
clasps and of the Borromean rings, span the same filtration. -/
theorem yFiltration_eq_span_mirror (d : ℕ) : yFiltration ℚ d =
    Submodule.span ℚ {x | ∃ (M : BordismB.ClosedOrientedManifold 3)
      (S : Fin d → GraphClasper M.orientation (∅ : Set M.carrier))
      (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier),
      IsIntegralHomologySphere (𝓡 3) M.carrier ∧ IsMirrorBracket S κ x} := by
  rw [← map_yFiltration, yFiltration, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨x, ⟨M, S, κ, hM, hx⟩, rfl⟩
    obtain ⟨M, rfl⟩ : ∃ M₀, reversed M₀ = M := ⟨_, reversed_reversed M⟩
    choose G hG using fun i => exists_mirror_eq (S i)
    obtain rfl : (fun i => mirror (G i)) = S := funext hG
    exact ⟨M, G, κ, hM, isMirrorBracket_reverse hx⟩
  · rintro ⟨M, S, κ, hM, hx⟩
    exact ⟨_, ⟨reversed M, _, κ, hM, isYBracket_reverse hx⟩, reverse_reverse x⟩

end Checks.MirrorTubes
