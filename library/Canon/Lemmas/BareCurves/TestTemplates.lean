/-
Families of almost complex structures that remove the defects of the curves near a given one.
-/
import Canon.Lemmas.BareCurves.ChartMaps
import Canon.Lemmas.BareCurves.Exact.Simple
import Canon.Lemmas.BareCurves.JetTemplates
import Canon.Lemmas.BareCurves.Position.Compact
import Canon.Lemmas.BareCurves.Position.CompactNodes

/-!
# Templates that remove defects

The defects of one kind of a holomorphic curve are in finitely many compact sets of configurations.
So finitely many fields of endomorphisms are enough to move the curve freely at all of them.

## Main result

* `BareCurves.exists_templates_isFreeFor`
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {i : M → X} {u : BareMap (range i)} {J₀ : EndoField E X}
  {J : u.carrier → EndoField E X} {O : Set u.carrier} {W : u.carrier → Set X} {k : ℕ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The points where a curve has to move freely are in finitely many compact sets of
configurations. -/
private theorem exists_isCompact_tests
    (hu : IsMapFamily (fun _ : Fin 0 → ℝ => J₀) i univ fun _ => u.toFun) (hk : k ≤ 6)
    (hd : ∀ j < k, defects (E := E) i u.toFun j = ∅) :
    ∃ (ι : Type) (_ : Finite ι) (m : ι → ℕ) (B : ∀ s, Set (Fin (m s)))
      (K : ∀ s, Set (Fin (m s) → u.carrier)), (∀ s, IsCompact (K s)) ∧
        (∀ s, ∀ Q ∈ K s, Injective Q ∧ ∀ l, Q l ∈ (𝓡∂ 2).boundary u.carrier ↔ l ∈ B s) ∧
        ∀ Q ∈ tests E i k u.toFun, ∃ s, ∃ P ∈ K s, Q = range P := by
  by_cases h6 : k < 6
  · obtain ⟨T, hT, hT'⟩ := exists_isCompact_defects hu hd
    refine ⟨Σ m : Fin 4, Set (Fin m), inferInstance, fun s => s.1, fun s => s.2, fun s => T _ s.2,
      fun s => (hT _ _).1, fun s => (hT _ _).2, fun Q hQ => ?_⟩
    rw [tests, if_pos h6] at hQ
    obtain ⟨m, hm, B, P, hP, rfl⟩ := (hT' _ _ univ _ hu 0 trivial rfl).self_of_nhds Q hQ
    exact ⟨⟨⟨m, by omega⟩, B⟩, P, hP, rfl⟩
  · obtain ⟨m, e, he, hen, -⟩ := exists_range_eq_nodes hu fun j => by
      by_cases hj : j < k
      · exact hd j hj
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ j by omega)
        rw [add_comm]
        rfl
    refine ⟨Unit, inferInstance, fun _ => m, fun _ => {l | e l ∈ (𝓡∂ 2).boundary u.carrier},
      fun _ => {e}, fun _ => isCompact_singleton, fun _ Q hQ => ?_, fun Q hQ => ?_⟩
    · rw [mem_singleton_iff.1 hQ]
      exact ⟨he, fun _ => Iff.rfl⟩
    · rw [tests, if_neg h6, mem_singleton_iff] at hQ
      exact ⟨(), e, rfl, hQ.trans hen.symm⟩

/-- **Templates that remove defects.** There are finitely many fields `R j` of endomorphisms with
support in given windows such that, when the structure is moved by them on one sheet each, the curve
`u`, which has no defects before the number `k`, has enough parameters to remove those number
`k`. -/
theorem exists_templates_isFreeFor (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (hJ₀ : IsAlmostComplexStructure J₀) (hr : ∀ m v v', threefoldDeriv (E := E) i m v =
      structureAt J₀ (i m) (threefoldDeriv i m v') → v = 0)
    (hJ : ∀ p, IsAlmostComplexStructure (J p))
    (hJ' : ∀ p, ∀ᶠ q in 𝓝 (p, u.toFun p), J q.1 q.2 = J p q.2)
    (hJJ : ∀ p m, J p (i m) = J₀ (i m)) (hu : u.IsHolomorphic J) (hk : k ≤ 6)
    (hd : ∀ j < k, defects (E := E) i u.toFun j = ∅) (hO : IsOpen O)
    (hO' : ∀ q ∈ O, q ∈ (𝓡∂ 2).interior u.carrier ∧
      Injective (curveDeriv (E := E) u.toFun q) ∧ u.toFun q ∉ range i)
    (hne : ∀ p, (connectedComponent p ∩ O).Nonempty)
    (hW : ∀ q ∈ O, IsOpen (W q) ∧ u.toFun q ∈ W q ∧
      InjOn u.toFun (connectedComponentIn (u.toFun ⁻¹' W q) q)) :
    ∃ (N : ℕ) (q : Fin N → u.carrier) (R : Fin N → EndoField E X),
      (∀ j, q j ∈ O ∧ (∀ x, IsSmoothEndoAt (R j) x) ∧
        ∃ C, IsCompact C ∧ C ⊆ W (q j) \ range i ∧ ∀ x ∉ C, R j x = 0) ∧
      ∀ l : Fin N → u.carrier → ℝ, (∀ j p, u.toFun p ∈ W (q j) →
        l j p = (connectedComponentIn (u.toFun ⁻¹' W (q j)) (q j)).indicator 1 p) →
      ∀ J' : P → u.carrier → EndoField E X, J' 0 = J → IsSheetFamily J' 0 u.toFun →
        let J₁ : P × (Fin N → ℝ) → u.carrier → EndoField E X := fun e p x =>
          let a : E →L[ℝ] E := 1 + ∑ j, (e.2 j * l j p) • structureAt (R j) x
          a * structureAt (J' e.1 p) x * Ring.inverse a
        IsSheetFamily J₁ 0 u.toFun ∧ J₁ 0 = J ∧ IsFreeFor i u J₁ k := by
  have hh (p) (v) := hu.curveDeriv_turn ((hJ p).comp_self (u.toFun p)) v
  have hu₀ : IsMapFamily (fun _ : Fin 0 → ℝ => J₀) i univ fun _ => u.toFun :=
  { finrank_eq := by rw [hi.2.1, finrank_euclideanSpace_fin]
    isSmoothEmbedding := FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff.1 hi.1
    isClosed_range := hc
    isOpen := isOpen_univ
    isSmoothFamily := fun _ _ => ⟨univ, univ_mem, fun _ _ => hJ₀,
      (hJ₀.contMDiff.comp contMDiff_snd).contMDiffOn⟩
    isTotallyReal := fun _ _ => hr
    contMDiffOn := (hu.1.comp contMDiff_snd).contMDiffOn
    mapsTo := fun _ _ => u.mapsTo_boundary
    isHolomorphic := fun _ _ p hp => ⟨EuclideanSpace.single 0 1, by simp, (hu.2 p).trans (by
      obtain ⟨m, hm⟩ := u.mapsTo_boundary hp
      rw [← hm, hJJ]
      rfl)⟩
    injective_or := fun _ _ p => injective_curveDeriv_or_eq_zero (hh p) }
  obtain ⟨ι, _, m, B, K, hK, hKB, hQ⟩ := exists_isCompact_tests hu₀ hk hd
  -- one more point
  let K₁ : Set (Fin 1 → u.carrier) := {Q | ∃ h : O.Nonempty, Q = fun _ => h.some}
  have hK₁ : IsCompact K₁ := by
    refine (Set.Subsingleton.finite ?_).isCompact
    rintro _ ⟨h, rfl⟩ _ ⟨_, rfl⟩
    rfl
  obtain ⟨N, q, R, hR, h⟩ := exists_templates_of_injective (P := P) (ι := Option ι)
    (m := fun | none => 1 | some s => m s) (K := fun | none => K₁ | some s => K s)
    (B := fun | none => ∅ | some s => B s) hi (fun | none => hK₁ | some s => hK s)
    (fun
      | none => by
        rintro _ ⟨h, rfl⟩
        exact ⟨injective_of_subsingleton _, fun l => by
          simpa using (𝓡∂ 2).compl_boundary.ge (hO' _ h.some_mem).1⟩
      | some s => hKB s) hJ hJ'
    (fun p m v v' h => hr m v v' (by rw [h, structureAt, structureAt, hJJ])) hu hO hO' hne hc hW
  refine ⟨N, q, R, hR, fun l hl J' h0 hs => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h l hl J' h0 hs
  have hJ₁ := hJ
  rw [← h2] at hJ₁ hh
  refine ⟨h1, h2, h3, fun Q hQQ => ?_, fun ⟨p⟩ => ?_⟩
  · obtain ⟨s, P, hP, rfl⟩ := hQ Q hQQ
    exact (h4 (some s) P hP).movesFreely (finite_range P) hJ₁ hu.1 hh
  · have h5 : O.Nonempty := (hne p).right
    have h6 := h4 none _ ⟨h5, rfl⟩
    rw [range_const] at h6
    exact ⟨_, (hO' _ h5.some_mem).1, h6.movesFreely (finite_singleton _) hJ₁ hu.1 hh⟩

end BareCurves
