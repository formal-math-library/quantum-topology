/-
Thin neighbourhoods of the upper parts of a storey.
-/
import Canon.Lemmas.DiscEmbedding.Good.CapTori
import Canon.Lemmas.DiscEmbedding.Good.SeparatedPiece
import Canon.Lemmas.DiscEmbedding.Grope.StoreyUpper.Replace

/-!
# Thin open sets about the upper parts of a storey

The upper part of a storey at depth `j + 1` has thin neighbourhoods inside any open set `N`
about the upper part at depth `j`, such that the loops there, off the body, die in every open set
which contains `N` less the body and in which the double point loops of the caps die.  For `N`
all of what the storey is built in, the thin sets less the body have null loops there; for a
thin `N`, what is known about them is known about all still thinner ones.  In every open set off
the body which holds `N` less the body each family of caps has dual tori, which miss the others.

## Main results

* `DiscEmbedding.IsUpperPart.exists_isOpen_loops_null`: the statement for two adjacent depths.
* `DiscEmbedding.IsUpperCut.spec`: the upper parts with these thin neighbourhoods.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold J ∞ M]
  [LocallyPathConnectedSpace M] {X S : Set M} {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)}

omit [IsManifold J ∞ M] in
/-- **Loops near the next upper part die with the double point loops.** The neighbourhood depends
only on `N`; the open set `V` is any one off the body which holds `N` less the body. -/
theorem IsUpperPart.exists_isOpen_loops_null {K L K' L' : Set M}
    (a : IsUpperPart J X P S (storeyBody P S) K L) (b : IsUpperPart J X P S (storeyBody P S) K' L')
    (hsub : K' ⊆ K) (hdisj : Disjoint K' L) {N : Set M} (hN : IsOpen N) (hKN : K ⊆ N)
    (hNi : N ⊆ J.interior M) :
    ∃ N', IsOpen N' ∧ K' ⊆ N' ∧ N' ⊆ N ∧
      ∀ V, IsOpen V → V ⊆ J.interior M → Disjoint V (storeyBody P S) →
        N \ storeyBody P S ⊆ V → (∀ d ∈ P, d.2.HasNullDoubleLoops V) →
          ∀ γ : C(Circle, ↥V), (∀ z, (γ z : M) ∈ N') → γ.Nullhomotopic := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (I := J)
  set G := storeyBody P S
  set V₀ := N \ L
  have hV₀ : IsOpen V₀ := hN.sdiff a.isClosed
  have hK'V : K' ⊆ V₀ := fun y hy => ⟨hKN (hsub hy), disjoint_left.1 hdisj hy⟩
  have := b.locallyPathConnected
  obtain ⟨N', hN', hKN', hN'V, hjoin, hinto⟩ := FundamentalGroup.exists_isOpen_forall_homotopic_into
    b.isCompact hK'V fun x hx => by
      obtain ⟨B, hBV, hB, hxB, hBs⟩ :=
        Port.exists_isOpen_isSimplyConnected_subset J x V₀ (hV₀.mem_nhds (hK'V hx))
      exact ⟨B, hB, hxB, hBV, hBs⟩
  refine ⟨N', hN', hKN', hN'V.trans sdiff_subset, fun V hV hVi hVG hNV hcaps γ hγ => ?_⟩
  -- a bigger open set, in which the body is negligible
  set V' := V ∪ V₀
  have hV'o : IsOpen V' := hV.union hV₀
  have hVV' : V ⊆ V' := subset_union_left
  have hneg : IsNegligible V' G := a.isNegligible_union hV hVi hVG hN hKN hNi
  -- the double point loops die there
  have hcaps' : ∀ d ∈ P, d.2.HasNullDoubleLoops V' := fun d hd pq hpq hself x c hc => by
    have hmem : ∀ t, (c t : M) ∈ V := fun t => by
      obtain ⟨h1, h2⟩ := d.2.norm_pairs pq hpq
      have hball : (1 - (t : ℝ)) • pq.1.2 + (t : ℝ) • pq.2.2 ∈ ball (0 : ℂ) 1 :=
        convex_ball (0 : ℂ) 1 (mem_ball_zero_iff.2 (by linarith [d.2.radius_pos]))
          (mem_ball_zero_iff.2 (by linarith [d.2.radius_pos])) (by linarith [t.2.2]) t.2.1 (by ring)
      rw [hc t]
      refine hNV ⟨hKN (a.caps d hd
        (mem_iUnion.2 ⟨_, _, ball_subset_closedBall hball, rfl⟩)), fun hG => hG.2 ?_⟩
      exact mem_iUnion₂.2 ⟨d, hd, mem_iUnion.2 ⟨_, _, hball, rfl⟩⟩
    let x' : ↥V := ⟨x, by simpa using hmem 0⟩
    let c' : Path x' x' :=
      { toFun := fun t => ⟨c t, hmem t⟩
        continuous_toFun := (continuous_subtype_val.comp c.continuous).subtype_mk _
        source' := Subtype.ext (by simp [x'])
        target' := Subtype.ext (by simp [x']) }
    have h := (hcaps d hd pq hpq hself x' c' hc).map (ContinuousMap.inclusion hVV')
    exact h
  -- so the loop dies there, as its copy in the upper part does
  let γ₀ : C(Circle, ↥V₀) :=
    ⟨fun z => ⟨γ z, hN'V (hγ z)⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  have hnull' : ((ContinuousMap.inclusion hVV').comp γ).Nullhomotopic := by
    rw [← FundamentalGroup.circleLoop_homotopic_refl_iff]
    obtain ⟨k, hk, hj⟩ := hjoin (γ 1 : M) (hγ 1)
    let p : Path (γ₀ 1) (⟨k, hK'V hk⟩ : ↥V₀) :=
      { toFun := fun t => ⟨hj.somePath t, hN'V (hj.somePath_mem t)⟩
        continuous_toFun := hj.somePath.continuous.subtype_mk _
        source' := Subtype.ext hj.somePath.source
        target' := Subtype.ext hj.somePath.target }
    have hp : ∀ t, (p t : M) ∈ N' := fun t => hj.somePath_mem t
    obtain ⟨δ, hδ, hhom⟩ := hinto (a := ⟨k, hK'V hk⟩) (b := ⟨k, hK'V hk⟩) hk hk
      (p.symm.trans ((FundamentalGroup.circleLoop γ₀).trans p))
      fun t => trans_apply_mem (S := Subtype.val ⁻¹' N') (symm_apply_mem hp)
        (fun s => trans_apply_mem (S := Subtype.val ⁻¹' N') (fun r => hγ _) hp s) t
    set i : C(↥V₀, ↥V') := ContinuousMap.inclusion subset_union_right
    have hdie : (δ.map i.continuous).Homotopic (Path.refl _) :=
      b.null V' hV'o (hK'V.trans subset_union_right) hcaps' _ _ fun t => hδ t
    have h := (hhom.map i).trans hdie
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm] at h
    have h' := homotopic_refl_of_conj h
    exact h'
  let γ' : C(Circle, ↥(V' \ G)) :=
    ⟨fun z => ⟨γ z, Or.inl (γ z).2, disjoint_left.1 hVG (γ z).2⟩,
      (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  have hback : V' \ G ⊆ V := fun y hy => hy.1.elim id fun h => hNV ⟨h.1, hy.2⟩
  exact (hneg γ' hnull').comp_right (ContinuousMap.inclusion hback)

omit [IsManifold J ∞ M] in
/-- **The upper parts of a storey, their thin neighbourhoods and dual tori of the caps in them.**
`K j` is the stages from depth `j` on with the caps. -/
theorem IsUpperCut.spec {n : ℕ} {K : ℕ → Set M} (hcut : IsUpperCut J X P S n K)
    (hfin : P.Finite) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ n) :
    IsCompact (K j) ∧ K j ⊆ S ∧ Disjoint (K j) X ∧ (∀ d ∈ P, d.2.support ⊆ K j) ∧
    (j < n → K (j + 1) ⊆ K j ∧
      ∀ N, IsOpen N → K j ⊆ N → N ⊆ J.interior M →
        (∃ N', IsOpen N' ∧ K (j + 1) ⊆ N' ∧ N' ⊆ N ∧
          ∀ V, IsOpen V → V ⊆ J.interior M → Disjoint V (storeyBody P S) →
            N \ storeyBody P S ⊆ V → (∀ d ∈ P, d.2.HasNullDoubleLoops V) →
              ∀ γ : C(Circle, ↥V), (∀ z, (γ z : M) ∈ N') → γ.Nullhomotopic) ∧
        ∀ U, IsOpen U → U ⊆ J.interior M → Disjoint U (storeyBody P S) →
          N \ storeyBody P S ⊆ U → ∀ d ∈ P, ∃ T : DualTori J Uᶜ d.2,
            ∀ e ∈ P, e ≠ d → ∀ i p, T.torus i p ∉ e.2.support) := by
  obtain ⟨L, hK, hs, htop⟩ := hcut
  have a := hK j h1 h2
  refine ⟨a.isCompact, a.subset, a.disjoint, a.caps, fun hlt => ⟨(hs j h1 hlt).1,
    fun N hN hKN hNi => ⟨a.exists_isOpen_loops_null (hK (j + 1) (by omega) hlt)
      (hs j h1 hlt).1 (hs j h1 hlt).2 hN hKN hNi, fun U hU hUi hUG hNU d hd => ?_⟩⟩⟩
  obtain ⟨κ', T, s, D, rfl, ht, hj⟩ := htop d hd (by omega)
  refine ht.exists_dualTori a (hj j h1 hlt) hfin (fun e he => ?_) hN hKN hNi hU hUi hUG hNU
  obtain ⟨κ'', T', s', D', rfl, ht', -⟩ := htop e he (by omega)
  have := ht'.finite
  exact (isCompact_iUnion fun i => (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
    ((D'.contMDiffOn i).continuousOn.comp (by fun_prop) fun x hx =>
      ⟨closedBall_subset_ball one_lt_two hx, mem_ball_self D'.radius_pos⟩)).isClosed

end DiscEmbedding
