/-
One side of a piece: words, lifts and the elements of paths.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.PieceHolonomy
import Canon.Diagram.MoveBound.Proofs.Tower.SubdividedWords

/-!
# One side of a piece

A triangulated piece with a map to a hyperbolic manifold that has a homotopy inverse gets a bounded
presentation of the group of the structure and a lift of every point, such that every path is the
element of its word between the lifts of its ends and the paths inside a simplex are short words.

## Main results

* `LowDimensionalTopology.Tower.exists_pieceSide`
-/

noncomputable section

open Set Topology Hyperbolic Hyperbolic.CompleteStructure
open scoped unitInterval

namespace LowDimensionalTopology.Tower

/-- A path lifts from every point over its first point. -/
theorem exists_lift_path {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) {u v : X}
    (γ : Path u v) {q : UpperHalfSpace} (hq : S.proj q = u) :
    ∃ (y : UpperHalfSpace) (G : Path q y), ∀ s, S.proj (G s) = γ s :=
  have h0 : γ.toContinuousMap 0 = S.proj q := γ.source.trans hq.symm
  let G := S.proj_isCoveringMap.liftPath γ.toContinuousMap q h0
  ⟨_, ⟨G, S.proj_isCoveringMap.liftPath_zero _ _ h0, rfl⟩, fun s =>
    congrFun (S.proj_isCoveringMap.liftPath_lifts γ.toContinuousMap q h0) s⟩

/-- **One side of a piece.** -/
theorem exists_pieceSide {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    {P : Set (EuclideanSpace ℝ (Fin 3))} {T : Finset (Finset (EuclideanSpace ℝ (Fin 3)))}
    (hT : ∀ s ∈ T, s.Nonempty ∧ s.card ≤ 4 ∧
      AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)) ∧
      ∀ u ⊆ s, u.Nonempty → u ∈ T)
    (hint : ∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ (u : Set _) ⊆ convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u))
    (hP : P = ⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) (hc : IsConnected P)
    (j : C(P, X)) (i : C(X, P)) (hji : (j.comp i).Homotopic (ContinuousMap.id X))
    (hij : (i.comp j).Homotopic (ContinuousMap.id P)) :
    let K := 2 ^ ((4 * T.card + 10) ^ 4)
    ∃ (n : ℕ) (a : P) (φ : FreeGroup (Fin n) →* FundamentalGroup P a) (p : ∀ v : P, Path a v)
      (ψ : FreeGroup (Fin n) →* otherGroup S.Γ) (x : P → UpperHalfSpace),
      n ≤ K ∧ Function.Surjective ψ ∧
      (∃ R : Set (FreeGroup (Fin n)), ψ.ker = Subgroup.normalClosure R ∧
        ∀ r ∈ R, r.toWord.length ≤ K) ∧
      (∀ v, S.proj (x v) = j v) ∧
      (∀ s ∈ T, ∀ (u v : P) (γ : Path u v),
        (∀ t, (γ t).1 ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) →
        ∃ w, w.toWord.length ≤ 3 * K ∧ φ w = FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (((p u).trans γ).trans (p v).symm))) ∧
      ∀ (u v : P) (γ : Path u v) (w : FreeGroup (Fin n)),
        φ w = FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (((p u).trans γ).trans (p v).symm)) →
        ∃ d : S.Γ, (∃ G : Path (x u) (d.1 (x v)), ∀ s, S.proj (G s) = j (γ s)) ∧
          otherGroupEquiv S.Γ d = ψ w⁻¹ := by
  intro K
  obtain ⟨n, a, φ, p₀, hn, hφ, ⟨R, hR, hRK⟩, hedge, -⟩ := exists_piece_words hT hint hP hc
  obtain ⟨p, hp⟩ := exists_paths_short_in_simplices hint hP φ p₀ hedge
  obtain ⟨q, hq⟩ : ∃ q, S.proj q = j a := by
    obtain ⟨q, hq⟩ := Quotient.exists_rep (S.homeomorph (j a))
    exact ⟨q, (congrArg S.homeomorph.symm hq).trans (S.homeomorph.symm_apply_apply _)⟩
  obtain ⟨ψ, hψ, hker, hel⟩ := exists_presentation_of_piece j i hji hij hq φ hφ
  -- the lifts of the paths to the points
  have hQ : ∀ v, ∃ (y : UpperHalfSpace) (Q : Path q y), ∀ s, S.proj (Q s) = j (p v s) :=
    fun v => exists_lift_path S ((p v).map j.continuous) hq
  choose x Q hQ using hQ
  have hx : ∀ v, S.proj (x v) = j v := fun v => by simpa using hQ v 1
  refine ⟨n, a, φ, p, ψ, x, hn, hψ, ⟨R, hker.trans hR, hRK⟩, hx, hp, fun u v γ w hw => ?_⟩
  obtain ⟨y, G₀, hG⟩ := exists_lift_path S (γ.map j.continuous) (hx u)
  obtain ⟨d, hd, hdv⟩ := S.proj_eq_iff_exists_mem.1
    ((hx v).trans (show j v = S.proj y by simpa using (hG 1).symm))
  subst hdv
  let G : Path (x u) (d (x v)) := G₀
  refine ⟨⟨d, hd⟩, ⟨G, hG⟩, ?_⟩
  -- the loop of the word lifts to the same element
  obtain ⟨g, hg, hgψ⟩ := hel w a (Path.refl a) (((p u).trans γ).trans (p v).symm) (hw.trans
    (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2
      (((Path.Homotopic.refl_trans _).hcomp (Path.Homotopic.refl _)).trans
        (Path.Homotopic.trans_refl _)).symm))) q (Path.refl q) fun _ => hq
  have hloop : LiftsTo S ((((p u).trans γ).trans (p v).symm).map j.continuous) q d := by
    refine ⟨((Q u).trans G).trans ((Q v).symm.map d.continuous), fun s => ?_⟩
    rw [Path.map_trans, Path.map_trans, Path.trans_apply, Path.trans_apply]
    split_ifs
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · exact hQ u _
      · exact hG _
    · exact (S.proj_apply_of_mem hd _).trans (hQ v _)
  rw [← hgψ]
  exact congrArg _ (Subtype.ext (hloop.eq hg hd g.2))

end LowDimensionalTopology.Tower

end
