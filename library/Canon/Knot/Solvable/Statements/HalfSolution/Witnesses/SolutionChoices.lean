/-
The choices in the definition of a half-solution.
-/
import Canon.Knot.Solvable.Statements.HalfSolution
import Canon.Knot.Solvable.Statements.IntersectionNumber.Witnesses.NumberChange
import Canon.Lemmas.MixedLemmas.HalfSolvable.AlgebraicallySlice
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverManifold
import Canon.Lemmas.MixedLemmas.HalfSolvable.InteriorCover
import Canon.Lemmas.Topology.MappingTorus.Restrict
import Canon.FurtherNotions.IntersectionNumber.Witnesses.CoverOrientation
import Canon.FurtherNotions.IntersectionNumber.Witnesses.Translates
import Canon.Topology.InfiniteCyclicCovering.Sanity

/-!
# The choices in a half-solution

A half-solution of a 3-manifold with infinite cyclic first homology has classes as in the definition
for every choice of the infinite cyclic covering, of its generating transformation and of the two
orientations.  A half-solvable knot has half-solutions for all its zero surgeries.

## Main results

* `MixedLemmas.exists_homeomorph_of_homologyOne`: the infinite cyclic covering is unique.
* `MixedLemmas.IsHalfSolution.exists_classes`
* `MixedLemmas.IsHalfSolvable.exists_isHalfSolution`: the zero surgery and the tube.
-/

open AlgebraicTopology CategoryTheory Metric SingularHomology TopManifold
open scoped Manifold

noncomputable section

namespace MixedLemmas

open HalfSolvable
open FurtherNotions.Wall (exists_orientation_of_connected exists_orientation_preservesOn_homeomorph
  orientation_eq_or_eq_neg push_push)

/-- A space with infinite cyclic first homology has one infinite cyclic covering, up to
homeomorphisms over the space, which keep the generating transformation or invert it. -/
theorem exists_homeomorph_of_homologyOne {W : Type} [TopologicalSpace W]
    [LocallyPathConnectedSpace W] (a : integralH1 W ≃+ ℤ) {E E' : Type} [TopologicalSpace E]
    [TopologicalSpace E'] {p : E → W} {p' : E' → W} {t : E ≃ₜ E} {t' : E' ≃ₜ E'}
    (h : IsInfiniteCyclicCovering p t) (h' : IsInfiniteCyclicCovering p' t') :
    ∃ φ : E ≃ₜ E', (∀ x, p' (φ x) = p x) ∧
      ((∀ x, φ (t x) = t' (φ x)) ∨ ∀ x, φ (t x) = t'⁻¹ (φ x)) := by
  have := h.pathConnectedSpace_base
  have hr : ∀ {F : Type} [TopologicalSpace F] {q : F → W} {s : F ≃ₜ F}
      (hq : IsInfiniteCyclicCovering q s) {x : W} {f : F} (hf : q f = x),
      (FundamentalGroup.mapOfEq ⟨q, hq.1.continuous⟩ hf).range =
        commutator (FundamentalGroup W x) := by
    intro F _ q s hq x f hf
    subst hf
    obtain ⟨ψ, hψ, hker, -⟩ := hq.exists_surjective_ker_eq_range f
    have : IsCyclic (Abelianization (FundamentalGroup W (q f))) :=
      ((Hurewicz.hurewiczAddEquiv ULift.moduleEquiv (q f)).trans a).toMultiplicative.isCyclic.2
        inferInstance
    rw [Hurewicz.mapOfEq_rfl, ← hker]
    exact MonoidHom.ker_eq_commutator_of_isCyclic_abelianization ψ hψ
  obtain ⟨e⟩ := h.2.2.1.nonempty
  obtain ⟨e', he'⟩ := h'.2.1 (p e)
  obtain ⟨φ, h1, -, h2⟩ :=
    h.exists_homeomorph_of_range_mapOfEq_eq h' rfl he' ((hr h rfl).trans (hr h' he').symm)
  exact ⟨φ, h1, h2⟩

/-- **The choices in a half-solution are harmless.**  A half-solution has classes as in the
definition for every infinite cyclic covering of it with a generating transformation, and for all
orientations. -/
theorem IsHalfSolution.exists_classes {M W : Type} [TopologicalSpace M] [TopologicalSpace W]
    {i : C(M, W)} (h : IsHalfSolution i) {E : Type} [TopologicalSpace E]
    {p : C(E, W)} {t : E ≃ₜ E} (hp : IsInfiniteCyclicCovering p t) (o : Orientation (2 + 2) W)
    (o' : Orientation (2 + 2) E) :
    ∃ (m : ℕ) (l : Fin m → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of E))
      (d : Fin m → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)),
      (∀ i j, IsEquivariantIntersectionNumber o' p t (l i) (l j) 0) ∧
      (∀ i j, IsIntersectionNumber o
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom p)).hom (l i)) (d j) (if i = j then 1 else 0)) ∧
      Module.rank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) = 2 * m := by
  obtain ⟨⟨hW, hWc, -, -⟩, hconn, -, -, -, ⟨a⟩, o₀, D, _, q, s, o₁, m, l, d, hq, hll, hld,
    hrank⟩ := h
  have := hW.t2Space
  have := hW.pathConnectedSpace
  have := hW.locallyPathConnectedSpace
  have := hq.2.2.1
  have := hp.2.2.1
  have hD : IsTopologicalManifold 4 D := isTopologicalManifold_of_isCoveringMap hW hq.1
  have hE : IsTopologicalManifold 4 E := isTopologicalManifold_of_isCoveringMap hW hp.1
  have := hD.t2Space
  have := hE.t2Space
  have := pathConnectedSpace_manifoldInterior hE
  have := pathConnectedSpace_manifoldInterior hW
  obtain ⟨φ, hφ, hφt⟩ := exists_homeomorph_of_homologyOne a hq hp
  obtain ⟨o₂, ho₂⟩ := exists_orientation_preservesOn_homeomorph φ o₁
  obtain ⟨oW, hoW⟩ := exists_orientation_of_connected hE hW hp.1.isLocalHomeomorph o' o
  -- a power of the one transformation corresponds to a power of the other one
  have hφn (n : ℤ) : ∃ k : ℤ, ((t ^ n : E ≃ₜ E) : C(E, E)).comp (φ : C(D, E)) =
      (φ : C(D, E)).comp ((s ^ k : D ≃ₜ D) : C(D, D)) := by
    rcases hφt with h | h
    · exact ⟨n, ContinuousMap.ext (MappingTorusB.zpow_apply_of_semiconj (fun x => (h x).symm) n)⟩
    · refine ⟨-n, ContinuousMap.ext fun x => ?_⟩
      have h1 := MappingTorusB.zpow_apply_of_semiconj (fun x => (h x).symm) (-n) x
      rwa [inv_zpow', neg_neg] at h1
  let push := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (φ : C(D, E)))).hom
  have hl (i j) : IsEquivariantIntersectionNumber o' p t (push (l i)) (push (l j)) 0 := by
    refine ⟨hp, ⟨oW, hoW⟩, fun n => ?_⟩
    obtain ⟨k, hk⟩ := hφn n
    have h1 := ((hll i j).2.2 k).map φ ho₂
    rw [push_push, ← hk, ← push_push] at h1
    rcases orientation_eq_or_eq_neg o₂ o' with rfl | ho
    · exact h1
    · simpa using h1.neg_orientation ho
  rw [← show p.comp (φ : C(D, E)) = q from ContinuousMap.ext hφ, TopCat.ofHom_comp,
    Functor.map_comp] at hld
  rcases orientation_eq_or_eq_neg o₀ o with rfl | ho
  · exact ⟨m, fun i => push (l i), d, hl, hld, hrank⟩
  · refine ⟨m, fun i => push (l i), fun j => (-1 : ℤ) • d j, hl, fun i j => ?_, hrank⟩
    have h := ((hld i j).neg_orientation ho).zsmul_right (-1)
    rwa [neg_one_mul, neg_neg] at h

/-- **Any zero surgery will do.**  A half-solvable knot has a half-solution for every zero surgery
along every zero-framed tube. -/
theorem IsHalfSolvable.exists_isHalfSolution
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsHalfSolvable K)
    {T : Knot.Tube K} (hT : T.IsZeroFramed) {M : Type} [TopologicalSpace M]
    (hM : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M) :
    ∃ (W : Type) (_ : TopologicalSpace W) (i : C(M, W)), IsHalfSolution i := by
  obtain ⟨T', M', _, W, _, i, hT', hM', hi⟩ := h
  obtain ⟨e⟩ := Knot.Tube.nonempty_homeomorph_of_isZeroFramed hT hT' hM hM'
  exact ⟨W, _, _, hi.comp_homeomorph e⟩

end MixedLemmas
