/-
The exchange function after the mutations of a flip, in any order within each step.
-/
import Canon.Lemmas.Cluster.FlipQuiver
import Canon.Lemmas.QuantumGroup.ClusterRealisation.CoordinateRun
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# The order of the mutations within a step of a flip does not matter

The mutations of a flip of two triangles come in steps.  For every `m`, whatever the order in
which the centres of each step are taken, they carry half the amalgamated matrix of the two old
triangles and a rest to half that of the two new triangles and the same rest.

* `Cluster.FlipSeed.mutatedExchange_flip`: along any list of centres for each step.
* `Cluster.FlipSeed.mutatedExchange_flip_perm`: along any permutation of each step of
  `Cluster.Flip.mutations`.
-/

namespace Cluster

namespace FlipSeed

variable {I : Type*} [DecidableEq I] {m : ℕ}

/-- Mutation commutes with a change of sign of the exchange function. -/
theorem mutatedExchange_neg (ε : I → I → ℚ) (ks : List I) :
    mutatedExchange (-ε) ks = -mutatedExchange ε ks := by
  induction ks generalizing ε with
  | nil => rfl
  | cons k ks ih =>
    have h : CoordinateSeed.mutateExchange (-ε) k = -CoordinateSeed.mutateExchange ε k := by
      funext i j
      simp only [CoordinateSeed.mutateExchange, Pi.neg_apply, neg_mul_neg, abs_neg]
      split_ifs <;> ring
    simp only [mutatedExchange, List.foldl_cons, h] at ih ⊢
    exact ih _

omit [DecidableEq I] in
/-- The form on `I →₀ ℤ` with the Gram matrix `W` in the standard basis. -/
theorem exists_form (W : I → I → ℤ) (hW : ∀ a b, W b a = -W a b) :
    ∃ η : (I →₀ ℤ) →+ (I →₀ ℤ) →+ ℤ, (∀ x y, η x y = -η y x) ∧
      ∀ a b, η (Finsupp.single a 1) (Finsupp.single b 1) = W a b := by
  refine ⟨Finsupp.liftAddHom fun a => zmultiplesHom ((I →₀ ℤ) →+ ℤ)
    (Finsupp.liftAddHom fun b => zmultiplesHom ℤ (W a b)), fun x y => ?_, fun a b => by simp⟩
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, AddMonoidHom.add_apply, hp, hq, neg_add]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, AddMonoidHom.add_apply, hp, hq, neg_add]
    | single b t =>
      simp only [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, AddMonoidHom.smul_apply,
        smul_eq_mul, hW a b]
      ring

/-- An amalgamated matrix of a triangle is skew-symmetric. -/
theorem amalgamate_triangleMatrix_skew (T : TriangleVertex m → I) (a b : I) :
    amalgamate T (triangleMatrix m) b a = -amalgamate T (triangleMatrix m) a b := by
  simp only [amalgamate, Matrix.of_apply, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
  simp only [triangleMatrix_apply, neg_sub]

variable (hm : 2 ≤ m) {T₁ T₂ : TriangleVertex m → I} {R : Matrix I I ℤ}

/-- **The exchange function after a flip**, the centres of each step taken in any order. -/
theorem mutatedExchange_flip (hT : IsFlipPair hm T₁ T₂) (hR : IsRest hm T₁ T₂ R)
    (hskew : ∀ a b, R b a = -R a b) {f : ℕ → List (ℤ × ℤ)} (hf : IsFlipSequence (m : ℤ) f) :
    mutatedExchange (fun a b => ((amalgamate T₁ (triangleMatrix m) a b +
          amalgamate T₂ (triangleMatrix m) a b + R a b : ℤ) : ℚ) / 2)
        (((List.range (m - 1)).flatMap f).map (quadVertex hm T₁ T₂)) =
      fun a b => ((amalgamate (Flip.upper T₁ T₂) (triangleMatrix m) a b +
          amalgamate (Flip.lower T₁ T₂) (triangleMatrix m) a b + R a b : ℤ) : ℚ) / 2 := by
  set v := quadVertex hm T₁ T₂ with hv
  set W : I → I → ℤ := fun a b => amalgamate T₁ (triangleMatrix m) a b +
    amalgamate T₂ (triangleMatrix m) a b + R a b with hWdef
  have hW : ∀ a b, W b a = -W a b := fun a b => by
    simp only [hWdef, amalgamate_triangleMatrix_skew T₁ a b,
      amalgamate_triangleMatrix_skew T₂ a b, hskew a b]
    ring
  obtain ⟨η, hη, hbasis⟩ := exists_form W hW
  set c : I → I →₀ ℤ := fun a => Finsupp.single a 1 with hc
  have hcW : ∀ a b, η (c a) (c b) = W a b := hbasis
  have hskew' : ∀ x y, (-η) x y = -(-η) y x := fun x y => by
    simp only [AddMonoidHom.neg_apply, hη x y]
  have hin : ∀ u w, IsInner (m : ℤ) u → InQuad (m : ℤ) w →
      W (v u) (v w) = -(2 * pairing u w) := fun u w hu hw => by
    simp only [hWdef, hv]
    rw [amalgamate_quadVertex hm hT (inQuad_of_isInner hu) hw, quadForm_of_isInner hu,
      (hR u hu _).1, add_zero]
  have hout : ∀ z, (∀ p, InQuad (m : ℤ) p → v p ≠ z) → ∀ u, IsInner (m : ℤ) u →
      W (v u) z = 0 := fun z hz u hu => by
    simp only [hWdef, hv]
    rw [(amalgamate_eq_zero T₁ (fun p h => hz _ (inQuad_firstPoint p)
        ((quadVertex_firstPoint hm T₁ T₂ p).trans h)) _).2,
      (amalgamate_eq_zero T₂ (fun p h => hz _ (inQuad_secondPoint p)
        ((quadVertex_secondPoint hm hT p).trans h)) _).2, (hR u hu z).1]
    ring
  have hq : IsQuadSeed (-η) (c ∘ v) (m : ℤ) := fun u w hu hw => by
    simp only [Function.comp_apply, AddMonoidHom.neg_apply, hcW, hin u w hu hw, neg_neg]
  obtain ⟨-, hpts, hrest⟩ := seedAfter_flip hskew' c v hT.2 hq
    (fun z hz u hu => by simp only [AddMonoidHom.neg_apply, hcW, hout z hz u hu, neg_zero])
    hf (m - 1) (by omega)
  obtain ⟨-, hpts', hrest', hform⟩ := flip_mutations η hη hm c hT hR hcW
  set ks := ((List.range (m - 1)).flatMap f).map v with hks
  have hseed : GreenRun.seedAfter (-η) c ks =
      GreenRun.seedAfter (-η) c (Flip.mutations T₁ T₂) := by
    funext z
    by_cases hz : ∃ p, InQuad (m : ℤ) p ∧ v p = z
    · obtain ⟨p, hp, rfl⟩ := hz
      rw [hpts p hp, hpts' p hp, show ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega]
    · push Not at hz
      rw [hrest z hz, hrest' z hz]
  set ε : I → I → ℚ := fun a b => (W b a : ℚ) / 2 with hε
  have hint : ∀ k ∈ ks, ∀ i, ∃ e : ℤ, ε k i = e := by
    intro k hk i
    simp only [hks, List.mem_map, List.mem_flatMap, List.mem_range] at hk
    obtain ⟨u, ⟨s, hs, hu⟩, rfl⟩ := hk
    have hu' := ((hf s (by omega)).2 u).1 hu
    have huI : IsInner (m : ℤ) u := by
      simp only [InStep, IsInner] at hu' ⊢
      omega
    simp only [hε, hW (v u) i, Int.cast_neg]
    by_cases hz : ∃ p, InQuad (m : ℤ) p ∧ v p = i
    · obtain ⟨p, hp, rfl⟩ := hz
      exact ⟨pairing u p, by rw [hin u p huI hp]; push_cast; ring⟩
    · push Not at hz
      exact ⟨0, by rw [hout i hz u huI]; simp⟩
  have hrun := QuasiRFactorisation.form_greenRun (fun x y => hη y x) ks hint
    (C := c) (fun a b => by simp only [hε, hcW]; ring)
  have hneg : (fun a b => (W a b : ℚ) / 2) = -ε := by
    funext a b
    simp only [hε, Pi.neg_apply, hW a b, Int.cast_neg]
    ring
  change mutatedExchange (fun a b => (W a b : ℚ) / 2) ks = _
  rw [hneg, mutatedExchange_neg]
  funext a b
  have h := hrun b a
  rw [hseed, hform, amalgamate_triangleMatrix_skew _ a b, amalgamate_triangleMatrix_skew _ a b,
    hskew a b] at h
  simp only [Pi.neg_apply]
  push_cast at h ⊢
  linarith

/-- The exchange function after a flip does not depend on the order within the steps: every
permutation of each step of `Flip.mutations` leads to the quiver of the new triangles. -/
theorem mutatedExchange_flip_perm (hT : IsFlipPair hm T₁ T₂) (hR : IsRest hm T₁ T₂ R)
    (hskew : ∀ a b, R b a = -R a b) (steps : Fin (m - 1) → List I)
    (hsteps : ∀ s : Fin (m - 1), (steps s).Perm ((List.finRange ((s : ℕ) + 1)).flatMap fun a =>
      (List.finRange (m - 1 - (s : ℕ))).map fun b => Flip.squareCentre T₁ T₂ s a b)) :
    mutatedExchange (fun a b => ((amalgamate T₁ (triangleMatrix m) a b +
          amalgamate T₂ (triangleMatrix m) a b + R a b : ℤ) : ℚ) / 2)
        ((List.finRange (m - 1)).flatMap steps) =
      fun a b => ((amalgamate (Flip.upper T₁ T₂) (triangleMatrix m) a b +
          amalgamate (Flip.lower T₁ T₂) (triangleMatrix m) a b + R a b : ℤ) : ℚ) / 2 := by
  set v := quadVertex hm T₁ T₂ with hv
  set g := Function.invFunOn v {p | InQuad (m : ℤ) p} with hg
  have hseq := isFlipSequence_squareCentres m
  have hgv : ∀ p, InQuad (m : ℤ) p → g (v p) = p := fun p hp => hT.2.leftInvOn_invFunOn hp
  have hcentres : ∀ s : Fin (m - 1), (steps s).Perm ((squareCentres m s).map v) := fun s => by
    refine (hsteps s).trans (List.Perm.of_eq ?_)
    simp only [squareCentres, List.map_flatMap, List.map_map, ← List.map_coe_finRange_eq_range,
      List.flatMap_map, Function.comp_def, squareCentre_eq_quadVertex hm T₁ T₂, hv]
  have hback : ∀ s : Fin (m - 1), ((steps s).map g).Perm (squareCentres m s) := fun s => by
    refine ((hcentres s).map g).trans (List.Perm.of_eq ?_)
    rw [List.map_map]
    refine (List.map_congr_left fun p hp => ?_).trans (List.map_id _)
    exact hgv p (inQuad_of_inStep (((hseq (s : ℕ) (by omega)).2 p).1 hp))
  let f : ℕ → List (ℤ × ℤ) := fun s => if h : s < m - 1 then (steps ⟨s, h⟩).map g else []
  have hf : IsFlipSequence (m : ℤ) f := fun s hs => by
    have h : s < m - 1 := by omega
    simp only [f, dif_pos h]
    exact ⟨(hback ⟨s, h⟩).nodup_iff.2 (hseq s hs).1,
      fun p => (hback ⟨s, h⟩).mem_iff.trans ((hseq s hs).2 p)⟩
  have hlist : (List.finRange (m - 1)).flatMap steps = ((List.range (m - 1)).flatMap f).map v := by
    simp only [List.map_flatMap, ← List.map_coe_finRange_eq_range, List.flatMap_map, f, Fin.is_lt,
      dite_true, Fin.eta, List.map_map]
    refine List.flatMap_congr fun s _ => ((List.map_congr_left fun k hk => ?_).trans
      (List.map_id _)).symm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ((hcentres s).mem_iff.1 hk)
    rw [Function.comp_apply, hgv p (inQuad_of_inStep (((hseq (s : ℕ) (by omega)).2 p).1 hp)), id]
  rw [hlist]
  exact mutatedExchange_flip hm hT hR hskew hf

end FlipSeed

end Cluster
