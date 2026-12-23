/-
Cap products of a cochain which is a cocycle away from finitely many points.
-/
import Canon.Lemmas.AlgebraicTopology.CapLeibniz
import Canon.Lemmas.Duality.ConvexChart
import Canon.Lemmas.Duality.Support
import Canon.Lemmas.Lasagna.Decomposition.Balls
import Canon.Lemmas.SingularCohomology.Reindex
import Canon.Lemmas.SingularCohomology.SmallCocycle
import Mathlib.Analysis.Convex.Contractible

/-!
# Residues of cap products

Let `μ` be a three-cycle of a space and let the two-cochain `α` be a cocycle on the simplices
which avoid finitely many points.  For every open set `W` around the points, the cap product of
`α` with a cycle homologous to `μ` and small for `W` and the complement of the points is
independent of that cycle up to boundaries and chains in `W`.  All these classes are those of one
chain with boundary carried by the points, the residue.  A cocycle which agrees with `α` outside a
compact part of a contractible open set `B` therefore has as cap product the residue plus paths
in `B` to the points, with the multiplicities of the boundary of the residue.

## Main results

* `AlgebraicTopology.capChain_sub_mem_modIn`: independence of the small cycle.
* `AlgebraicTopology.exists_residue`: the residue.
* `AlgebraicTopology.capChain_sub_residue_mem`: the cap product of a cocycle extending `α`.
-/

open CategoryTheory Simplicial Opposite Set SingularSimplex SingularSubdivision

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- The one-chains which are boundaries up to chains carried by `W`. -/
def modIn (W : Set X) : Submodule ℤ (singularChain X 1) :=
  LinearMap.range (singularChainBoundary X 2) ⊔ singularChainsIn X W 1

/-- The boundaries up to chains in a set grow with the set. -/
theorem modIn_mono {W W' : Set X} (h : W ⊆ W') : modIn W ≤ modIn W' :=
  sup_le_sup_left (singularChainsIn_mono h 1) _

/-- A chain small for two sets. -/
def IsSmallFor (W A : Set X) {n : ℕ} (c : singularChain X n) : Prop :=
  ∀ τ ∈ c.support, (∀ t, toMap τ t ∈ W) ∨ ∀ t, toMap τ t ∈ A

/-- Smallness for larger sets. -/
theorem IsSmallFor.mono {W A W' A' : Set X} {n : ℕ} {c : singularChain X n}
    (h : IsSmallFor W A c) (hW : W ⊆ W') (hA : A ⊆ A') : IsSmallFor W' A' c := fun τ hτ =>
  (h τ hτ).imp (fun h t => hW (h t)) fun h t => hA (h t)

private theorem iUnion_interior_pair {W A : Set X} (hW : IsOpen W) (hA : IsOpen A)
    (hWA : W ∪ A = univ) : ⋃ V ∈ ({W, A} : Set (Set X)), interior V = Set.univ := by
  simp [hW.interior_eq, hA.interior_eq, hWA]

/-- Every cycle is homologous to one which is small for two open sets covering the space. -/
theorem exists_isSmallFor {W A : Set X} (hW : IsOpen W) (hA : IsOpen A) (hWA : W ∪ A = univ)
    {μ : singularChain X 3} (hμ : singularChainBoundary X 3 μ = 0) :
    ∃ μ' : singularChain X 3, singularChainBoundary X 3 μ' = 0 ∧ IsSmallFor W A μ' ∧
      μ - μ' ∈ LinearMap.range (singularChainBoundary X 4) := by
  obtain ⟨μ', hμ', hs, v, hv, w, hw⟩ := exists_small_boundary_eq_sub_sub (S := ∅)
    (iUnion_interior_pair hW hA hWA) (n := 2) (μ := μ)
    (by rw [hμ]; exact zero_mem _)
  have h0 : ∀ {n : ℕ} {c : singularChain X n}, c ∈ singularChainsIn X ∅ n → c = 0 :=
    fun hc => eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_empty ∅) hc hc
  refine ⟨μ', h0 hμ', fun τ hτ => ?_, w, ?_⟩
  · obtain ⟨V, rfl | rfl, hV⟩ := hs τ hτ
    exacts [Or.inl hV, Or.inr hV]
  · rw [hw, h0 hv, sub_zero]

/-- The faces of a simplex in a set lie in it. -/
theorem toMap_map_mem {S : Set X} {m n : ℕ} {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌}
    (h : ∀ t, toMap σ t ∈ S) (f : ⦋m⦌ ⟶ ⦋n⦌) (t : stdSimplex ℝ (Fin (m + 1))) :
    toMap ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ) t ∈ S := by
  rw [map_eq_reindex, reindex, toMap_ofMap]
  exact h _

/-- The cap product with a chain small for `W` and a set on which the cochain vanishes is
carried by `W`. -/
theorem capChain_mem_singularChainsIn {W A : Set X} {p q n : ℕ} {α : singularCochain X ℤ q}
    (hα : ∀ τ, (∀ t, toMap τ t ∈ A) → α τ = 0) {c : singularChain X n} (hc : IsSmallFor W A c) :
    capChain p q n α c ∈ singularChainsIn X W p := by
  rw [capChain, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun σ hσ => Submodule.smul_mem _ _ ?_
  rcases hc σ hσ with h | h
  · exact single_mem_singularChainsIn_of_forall_mem _ (toMap_map_mem h _) _
  · rw [hα _ (toMap_map_mem h _), Finsupp.single_zero]
    exact zero_mem _

/-- Cochains which agree on the simplices in `A` have cap products with a chain small for `W`
and `A` which agree up to chains in `W`. -/
theorem capChain_sub_mem_of_eqOn {W A : Set X} {α β : singularCochain X ℤ 2}
    (h : ∀ τ, (∀ t, toMap τ t ∈ A) → α τ = β τ) {μ : singularChain X 3} (hμ : IsSmallFor W A μ) :
    capChain 1 2 3 α μ - capChain 1 2 3 β μ ∈ modIn W := by
  rw [← capChain_sub_left 1 2 3]
  exact Submodule.mem_sup_right (capChain_mem_singularChainsIn
    (fun τ hτ => sub_eq_zero.2 (h τ hτ)) hμ)

/-- **Independence of the small cycle.** -/
theorem capChain_sub_mem_modIn {W A : Set X} (hW : IsOpen W) (hA : IsOpen A)
    (hWA : W ∪ A = univ) {α : singularCochain X ℤ 2}
    (hα : ∀ τ, (∀ t, toMap τ t ∈ A) → singularCoboundary ℤ X ℤ 2 α τ = 0)
    {μ μ' : singularChain X 3} (hμ : IsSmallFor W A μ) (hμ' : IsSmallFor W A μ')
    (h : μ - μ' ∈ LinearMap.range (singularChainBoundary X 4)) :
    capChain 1 2 3 α μ - capChain 1 2 3 α μ' ∈ modIn W := by
  classical
  obtain ⟨w, hw⟩ := h
  set 𝒰 : Set (Set X) := {W, A}
  let D := fun k => singHop (X := TopCat.of X) 𝒰 k
  -- the operator kills small chains
  have hkill : D 3 (μ - μ') = 0 := by
    rw [← Finsupp.sum_single (μ - μ'), Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun τ hτ => ?_
    have hsm : (∀ t, toMap τ t ∈ W) ∨ ∀ t, toMap τ t ∈ A := by
      rcases Finset.mem_union.1 (Finsupp.support_sub hτ) with h | h
      exacts [hμ τ h, hμ' τ h]
    rw [← Finsupp.smul_single_one, map_smul]
    suffices D 3 (Finsupp.single τ 1) = 0 by rw [this, smul_zero]
    apply (SingularSubdivision.chainEquiv (TopCat.of X) (3 + 1)).injective
    rw [chainEquiv_singHop, chainEquiv_single, map_zero]
    refine SingularSubdivision.hop_single_of_isSmall ?_
    rcases hsm with h | h
    · exact ⟨W, Or.inl rfl, Set.range_subset_iff.2 h⟩
    · exact ⟨A, Or.inr rfl, Set.range_subset_iff.2 h⟩
  let b : singularChain X 4 := singularChainBoundary X (3 + 1 + 1) (D (3 + 1) w)
  let v : singularChain X 4 := D 3 (singularChainBoundary X (3 + 1) w)
  have hsmall : IsSmallFor W A (w - b - v) := fun τ hτ => by
    obtain ⟨V, rfl | rfl, hV⟩ := exists_mem_of_mem_support_sub_singHop
      (iUnion_interior_pair hW hA hWA) rfl rfl hτ
    exacts [Or.inl hV, Or.inr hV]
  have hv : v = 0 := by rw [← hkill, ← hw]
  have hw' : singularChainBoundary X 4 (w - b - v) = μ - μ' := by
    rw [hv, sub_zero, map_sub, ← hw]
    have hb : singularChainBoundary X 4 b = 0 :=
      singularChainBoundary_singularChainBoundary_succ 4 (D 4 w)
    rw [hb, sub_zero]
  have e := singularChainBoundary_capChain 1 2 4 rfl α (w - b - v)
  rw [hw'] at e
  change singularChainBoundary X 2 (capChain 2 2 4 α (w - b - v)) =
    capChain 1 2 3 α (μ - μ') + _ at e
  rw [map_sub (capChain 1 2 3 α)] at e
  rw [show capChain 1 2 3 α μ - capChain 1 2 3 α μ' =
    singularChainBoundary X 2 (capChain 2 2 4 α (w - b - v)) -
      (-1 : ℤ) ^ 2 • capChain 1 3 4 (singularCoboundary ℤ X ℤ 2 α) (w - b - v) from
    eq_sub_of_add_eq e.symm]
  exact sub_mem (Submodule.mem_sup_left ⟨_, rfl⟩) (Submodule.smul_mem _ _
    (Submodule.mem_sup_right (capChain_mem_singularChainsIn hα hsmall)))

/-- The boundary of the cap product with a small cycle is carried by `W`. -/
theorem singularChainBoundary_capChain_mem {W A : Set X} {α : singularCochain X ℤ 2}
    (hα : ∀ τ, (∀ t, toMap τ t ∈ A) → singularCoboundary ℤ X ℤ 2 α τ = 0)
    {μ : singularChain X 3} (hμ0 : singularChainBoundary X 3 μ = 0) (hμ : IsSmallFor W A μ) :
    singularChainBoundary X 1 (capChain 1 2 3 α μ) ∈ singularChainsIn X W 0 := by
  rw [singularChainBoundary_capChain 0 2 3 rfl α μ, hμ0, map_zero, zero_add]
  exact Submodule.smul_mem _ _ (capChain_mem_singularChainsIn hα hμ)

/-! ### Small balls around finitely many points -/

/-- Finitely many points of an open three-cell have disjoint contractible open neighbourhoods in
any open set around them. -/
theorem exists_disjoint_balls {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : E → X}
    (hψ : Topology.IsOpenEmbedding ψ) {Z : Set X} (hZ : Z.Finite) (hZψ : Z ⊆ range ψ) {W : Set X}
    (hW : IsOpen W) (hZW : Z ⊆ W) :
    ∃ V : Z → Set X, (∀ z, IsOpen (V z)) ∧ (∀ z, ContractibleSpace (V z)) ∧
      (∀ z : Z, (z : X) ∈ V z) ∧ (∀ z, V z ⊆ W) ∧ Pairwise fun z z' => Disjoint (V z) (V z') := by
  classical
  choose y hy using fun z : Z => hZψ z.2
  have := hZ.to_subtype
  have hev : ∀ z : Z, ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), ψ '' Metric.ball (y z) r ⊆ W ∧
      ∀ z', z' ≠ z → 2 * r ≤ dist (y z) (y z') := fun z => by
    refine (Filter.Eventually.and ?_ ?_)
    · obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 (hW.preimage hψ.continuous) (y z)
        (show ψ (y z) ∈ W from (hy z).symm ▸ hZW z.2)
      filter_upwards [Ioo_mem_nhdsGT hr] with s hs
      exact image_subset_iff.2 ((Metric.ball_subset_ball hs.2.le).trans hrW)
    · refine Filter.eventually_all.2 fun z' => ?_
      by_cases h : z' = z
      · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
      · have hd : 0 < dist (y z) (y z') := dist_pos.2 fun e => h (Subtype.ext
          (by rw [← hy z, ← hy z', e]))
        filter_upwards [Ioo_mem_nhdsGT (half_pos hd)] with s hs _
        linarith [hs.2]
  obtain ⟨r, hr, hr0⟩ := ((Filter.eventually_all.2 hev).and self_mem_nhdsWithin).exists
  refine ⟨fun z => ψ '' Metric.ball (y z) r, fun z => hψ.isOpenMap _ Metric.isOpen_ball,
    fun z => ?_, fun z => ⟨y z, Metric.mem_ball_self hr0, hy z⟩, fun z => (hr z).1,
    fun z z' h => disjoint_image_of_injective hψ.injective ?_⟩
  · have : ContractibleSpace (Metric.ball (y z) r) :=
      (convex_ball _ _).contractibleSpace ⟨y z, Metric.mem_ball_self hr0⟩
    exact ((hψ.isEmbedding.comp Topology.IsEmbedding.subtypeVal).toHomeomorph.trans
      (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe]))).symm.contractibleSpace
  · refine Metric.ball_disjoint_ball ?_
    linarith [(hr z).2 z' (Ne.symm h)]

/-! ### Chains in disjoint contractible sets -/

/-- The boundary of the path to the end. -/
theorem singularChainBoundary_single_ofPath {a b : X} (γ : Path a b) :
    singularChainBoundary X 1 (Finsupp.single (ofPath γ) 1) =
      Finsupp.single (vertexAt b) 1 - Finsupp.single (vertexAt a) 1 := by
  rw [singularChainBoundary_single_succ, Fin.sum_univ_two, δ_zero_ofPath, δ_one_ofPath]
  simp [sub_eq_add_neg]

/-- The value of a function of the points on a zero-chain. -/
def pointValue (f : X → ℤ) : singularChain X 0 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun v => f (toMap v (stdSimplex.vertex 0))

/-- A function constant along every simplex of a one-chain vanishes on its boundary. -/
theorem pointValue_boundary_eq_zero {f : X → ℤ} {c : singularChain X 1}
    (h : ∀ τ ∈ c.support, f (toMap τ (stdSimplex.vertex 1)) = f (toMap τ (stdSimplex.vertex 0))) :
    pointValue f (singularChainBoundary X 1 c) = 0 := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun τ hτ => ?_
  rw [singularChainBoundary_single_succ, Fin.sum_univ_two, map_add]
  simp only [pointValue, map_zsmul, Finsupp.linearCombination_single, toMap_δ_apply,
    stdSimplex.map_vertex]
  simp only [show (0 : Fin 2).succAbove 0 = 1 by decide,
    show (1 : Fin 2).succAbove 0 = 0 by decide, h τ hτ]
  simp

/-- A zero-chain carried by finitely many points is the sum of its values at them. -/
theorem exists_eq_sum_vertexAt {Z : Set X} (hZ : Z.Finite) {c : singularChain X 0}
    (hc : c ∈ singularChainsIn X Z 0) :
    ∃ n : X → ℤ, c = ∑ z ∈ hZ.toFinset, n z • Finsupp.single (vertexAt z) 1 := by
  classical
  have hinj : Function.Injective (vertexAt : X → _) := fun a b h => by
    have := congrArg (fun v => toMap v (stdSimplex.vertex 0)) h
    simpa [vertexAt] using this
  refine ⟨fun z => c (vertexAt z), ?_⟩
  conv_lhs => rw [← Finsupp.sum_single c]
  rw [Finsupp.sum, ← Finset.sum_image (f := fun v => c v • Finsupp.single v (1 : ℤ))
    hinj.injOn]
  simp only [Finsupp.smul_single_one]
  refine Finset.sum_subset (fun v hv => ?_) fun v _ hv => ?_
  · obtain ⟨a, rfl⟩ := exists_vertexAt v
    refine Finset.mem_image.2 ⟨a, hZ.mem_toFinset.2 ?_, rfl⟩
    have := (mem_singularChainsIn_iff c).1 hc _ hv (stdSimplex.vertex 0)
    simpa [vertexAt] using this
  · rw [Finsupp.notMem_support_iff.1 hv, Finsupp.single_zero]

variable {Z : Set X} {V : Z → Set X}

/-- A one-chain in disjoint contractible open sets around the points with boundary carried by
the points is a boundary. -/
theorem mem_range_of_boundary_mem_points (hZ : Z.Finite) (hVo : ∀ z, IsOpen (V z))
    (hVc : ∀ z, ContractibleSpace (V z)) (hzV : ∀ z : Z, (z : X) ∈ V z)
    (hd : Pairwise fun z z' => Disjoint (V z) (V z')) {c : singularChain X 1}
    (hc : c ∈ singularChainsIn X (⋃ z, V z) 1)
    (hb : singularChainBoundary X 1 c ∈ singularChainsIn X Z 0) :
    c ∈ LinearMap.range (singularChainBoundary X 2) := by
  classical
  have := hZ.to_subtype
  have h0 : singularChainBoundary X 1 c = 0 := by
    obtain ⟨n, hn⟩ := exists_eq_sum_vertexAt hZ hb
    rw [hn]
    refine Finset.sum_eq_zero fun z hz => ?_
    suffices n z = 0 by rw [this, zero_smul]
    have hzZ := hZ.mem_toFinset.1 hz
    have hv := pointValue_boundary_eq_zero (f := (V ⟨z, hzZ⟩).indicator 1) (c := c) ?_
    · rw [hn, map_sum] at hv
      rw [← hv, Finset.sum_eq_single z]
      · simp [pointValue, vertexAt, Set.indicator_of_mem (hzV ⟨z, hzZ⟩)]
      · intro z' hz' hne
        have : z' ∉ V ⟨z, hzZ⟩ := fun h => disjoint_left.1
          (hd (show (⟨z', hZ.mem_toFinset.1 hz'⟩ : Z) ≠ ⟨z, hzZ⟩ from
            fun e => hne (congrArg Subtype.val e))) (hzV _) h
        simp [pointValue, vertexAt, Set.indicator_of_notMem this]
      · exact fun h => absurd hz h
    intro τ hτ
    have hr : ∀ t, toMap τ t ∈ ⋃ z, V z := (mem_singularChainsIn_iff c).1 hc τ hτ
    have hpre : IsPreconnected (range (toMap τ)) := by
      have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
        Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
      exact isPreconnected_range (toMap τ).continuous
    have key : ∀ t t', toMap τ t ∈ V ⟨z, hzZ⟩ → toMap τ t' ∈ V ⟨z, hzZ⟩ := fun t t' ht => by
      by_contra hn
      obtain ⟨p, -, h1, h2⟩ := hpre (V ⟨z, hzZ⟩) (⋃ z' : {z' : Z // z' ≠ ⟨z, hzZ⟩}, V z'.1)
        (hVo _) (isOpen_iUnion fun z' => hVo _) (by
          rintro _ ⟨s, rfl⟩
          obtain ⟨z', hz'⟩ := mem_iUnion.1 (hr s)
          by_cases e : z' = ⟨z, hzZ⟩
          · exact Or.inl (e ▸ hz')
          · exact Or.inr (mem_iUnion.2 ⟨⟨z', e⟩, hz'⟩))
        ⟨_, ⟨t, rfl⟩, ht⟩ ⟨_, ⟨t', rfl⟩, by
          obtain ⟨z', hz'⟩ := mem_iUnion.1 (hr t')
          exact mem_iUnion.2 ⟨⟨z', fun e => hn (e ▸ hz')⟩, hz'⟩⟩
      obtain ⟨z', hz'⟩ := mem_iUnion.1 h2
      exact disjoint_left.1 (hd z'.2) hz' h1
    by_cases h : toMap τ (stdSimplex.vertex 0) ∈ V ⟨z, hzZ⟩
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (key _ _ h)]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (key _ _ h')]
  obtain ⟨w, -, hw⟩ := exists_boundary_eq_of_mem_iUnion hd (Or.inl hVo) hVc hc h0
  exact ⟨w, hw⟩

/-- A chain with boundary in disjoint contractible sets around the points differs by a chain in
them from one with boundary carried by the points. -/
theorem exists_add_boundary_mem_points (hVc : ∀ z, ContractibleSpace (V z))
    (hzV : ∀ z : Z, (z : X) ∈ V z) {c : singularChain X 1}
    (hc : singularChainBoundary X 1 c ∈ singularChainsIn X (⋃ z, V z) 0) :
    ∃ l ∈ singularChainsIn X (⋃ z, V z) 1,
      singularChainBoundary X 1 (c + l) ∈ singularChainsIn X Z 0 := by
  classical
  have hp : ∀ x ∈ ⋃ z, V z, ∃ (z : Z) (γ : Path x (z : X)), ∀ t, γ t ∈ V z := fun x hx => by
    obtain ⟨z, hz⟩ := mem_iUnion.1 hx
    obtain ⟨γ⟩ := (inferInstance : PathConnectedSpace (V z)).joined ⟨x, hz⟩ ⟨z, hzV z⟩
    exact ⟨z, γ.map continuous_subtype_val, fun t => (γ t).2⟩
  choose zc γ hγ using hp
  let L : singularChain X 0 →ₗ[ℤ] singularChain X 1 :=
    Finsupp.linearCombination ℤ fun v =>
      if h : toMap v (stdSimplex.vertex 0) ∈ ⋃ z, V z then
        Finsupp.single (ofPath (γ _ h)) 1 else 0
  refine ⟨L (singularChainBoundary X 1 c), ?_, ?_⟩
  · show Finsupp.linearCombination ℤ _ _ ∈ _
    rw [Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ ?_
    have h := (mem_singularChainsIn_iff _).1 hc v hv (stdSimplex.vertex 0)
    rw [dif_pos h]
    exact single_mem_singularChainsIn_of_forall_mem _
      (fun t => by rw [toMap_ofPath]; exact mem_iUnion.2 ⟨_, hγ _ h _⟩) _
  · set e := singularChainBoundary X 1 c
    rw [map_add, show singularChainBoundary X 1 c = e from rfl]
    have he : e = e.sum fun v a => a • Finsupp.single v (1 : ℤ) := by
      simp [Finsupp.sum_single]
    show e + singularChainBoundary X 1 (Finsupp.linearCombination ℤ _ e) ∈ _
    rw [Finsupp.linearCombination_apply, map_finsuppSum]
    conv => arg 2; arg 1; rw [he]
    unfold Finsupp.sum
    rw [← Finset.sum_add_distrib]
    refine Submodule.sum_mem _ fun v hv => ?_
    have h := (mem_singularChainsIn_iff _).1 hc v hv (stdSimplex.vertex 0)
    simp only [map_zsmul, dif_pos h, singularChainBoundary_single_ofPath, ← smul_add]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨a, rfl⟩ := exists_vertexAt v
    have ha : toMap (vertexAt a) (stdSimplex.vertex 0) = a := by simp [vertexAt]
    generalize hba : toMap (vertexAt a) (stdSimplex.vertex 0) = b at h ⊢
    obtain rfl : b = a := hba.symm.trans ha
    rw [add_sub_cancel]
    exact single_mem_singularChainsIn_of_forall_mem _
      (fun t => by simp [vertexAt]) _

/-! ### The residue -/

/-- **The residue**: one chain with boundary carried by the points is, for every open set around
them, the cap product with every small cycle up to boundaries and chains in the set. -/
theorem exists_residue [T1Space X] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : E → X}
    (hψ : Topology.IsOpenEmbedding ψ) (hZ : Z.Finite) (hZψ : Z ⊆ range ψ)
    {α : singularCochain X ℤ 2}
    (hα : ∀ τ, (∀ t, toMap τ t ∉ Z) → singularCoboundary ℤ X ℤ 2 α τ = 0)
    {μ : singularChain X 3} (hμ : singularChainBoundary X 3 μ = 0) :
    ∃ γ : singularChain X 1, singularChainBoundary X 1 γ ∈ singularChainsIn X Z 0 ∧
      ∀ (W : Set X) (μ' : singularChain X 3), IsOpen W → Z ⊆ W →
        singularChainBoundary X 3 μ' = 0 → IsSmallFor W Zᶜ μ' →
        μ - μ' ∈ LinearMap.range (singularChainBoundary X 4) →
        γ - capChain 1 2 3 α μ' ∈ modIn W := by
  have hZc : IsOpen Zᶜ := hZ.isClosed.isOpen_compl
  obtain ⟨V, hVo, hVc, hzV, -, hd⟩ := exists_disjoint_balls hψ hZ hZψ isOpen_univ (subset_univ _)
  have hcov : ∀ {W : Set X}, Z ⊆ W → W ∪ Zᶜ = univ := fun hW =>
    eq_univ_of_forall fun x => (em (x ∈ Z)).imp (fun h => hW h) id
  have hW₀ : Z ⊆ ⋃ z, V z := fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hzV ⟨z, hz⟩⟩
  obtain ⟨μ₀, hμ₀, hs₀, hh₀⟩ := exists_isSmallFor (isOpen_iUnion hVo) hZc (hcov hW₀) hμ
  obtain ⟨l₀, hl₀, hb₀⟩ := exists_add_boundary_mem_points hVc hzV
    (singularChainBoundary_capChain_mem hα hμ₀ hs₀)
  refine ⟨capChain 1 2 3 α μ₀ + l₀, hb₀, fun W μ' hW hZW hμ' hs' hh' => ?_⟩
  obtain ⟨V', hV'o, hV'c, hzV', hV'W, hd'⟩ := exists_disjoint_balls hψ hZ hZψ
    (hW.inter (isOpen_iUnion hVo)) (subset_inter hZW hW₀)
  have hW'0 : (⋃ z, V' z) ⊆ ⋃ z, V z := iUnion_subset fun z => (hV'W z).trans inter_subset_right
  have hW'W : (⋃ z, V' z) ⊆ W := iUnion_subset fun z => (hV'W z).trans inter_subset_left
  obtain ⟨μ₁, hμ₁, hs₁, hh₁⟩ := exists_isSmallFor (isOpen_iUnion hV'o) hZc
    (hcov fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hzV' ⟨z, hz⟩⟩) hμ
  obtain ⟨l₁, hl₁, hb₁⟩ := exists_add_boundary_mem_points hV'c hzV'
    (singularChainBoundary_capChain_mem hα hμ₁ hs₁)
  have hsub : ∀ {a b : singularChain X 3}, μ - a ∈ LinearMap.range (singularChainBoundary X 4) →
      μ - b ∈ LinearMap.range (singularChainBoundary X 4) →
      a - b ∈ LinearMap.range (singularChainBoundary X 4) := fun ha hb => by
    simpa using sub_mem hb ha
  -- the two residues agree
  have h1 := capChain_sub_mem_modIn (isOpen_iUnion hVo) hZc (hcov hW₀) hα hs₀
    (hs₁.mono hW'0 subset_rfl) (hsub hh₀ hh₁)
  have h2 : (capChain 1 2 3 α μ₀ + l₀) - (capChain 1 2 3 α μ₁ + l₁) ∈
      modIn (⋃ z, V z) := by
    rw [show capChain 1 2 3 α μ₀ + l₀ - (capChain 1 2 3 α μ₁ + l₁) =
      (capChain 1 2 3 α μ₀ - capChain 1 2 3 α μ₁) + (l₀ - l₁) by abel]
    exact add_mem h1 (Submodule.mem_sup_right
      (sub_mem hl₀ (singularChainsIn_mono hW'0 1 hl₁)))
  obtain ⟨_, ⟨d, rfl⟩, c, hc, hdc⟩ := Submodule.mem_sup.1 h2
  have hcb : singularChainBoundary X 1 c ∈ singularChainsIn X Z 0 := by
    have e := congrArg (singularChainBoundary X 1) hdc
    rw [map_add, map_sub, singularChainBoundary_singularChainBoundary_succ 1 d, zero_add] at e
    rw [e]
    exact sub_mem hb₀ hb₁
  obtain ⟨d', hd'c⟩ := mem_range_of_boundary_mem_points hZ hVo hVc hzV hd hc hcb
  rw [show capChain 1 2 3 α μ₀ + l₀ - capChain 1 2 3 α μ' =
    singularChainBoundary X 2 d + c + l₁ + (capChain 1 2 3 α μ₁ - capChain 1 2 3 α μ') by
      rw [hdc]; abel]
  refine add_mem (add_mem (Submodule.mem_sup_left ?_)
    (Submodule.mem_sup_right (singularChainsIn_mono hW'W 1 hl₁)))
    (capChain_sub_mem_modIn hW hZc (hcov hZW) hα (hs₁.mono hW'W subset_rfl) hs' (hsub hh₁ hh'))
  exact add_mem ⟨d, rfl⟩ ⟨d', hd'c⟩

/-- **A cocycle extending the cochain**: if it agrees with `α` outside a compact part of a
contractible open set `B` around the points, its cap product is the residue, less paths in `B`
from a base point to the points with the multiplicities of the boundary of the residue, up to a
boundary. -/
theorem capChain_sub_residue_mem [T2Space X] {B K : Set X} (hB : IsOpen B)
    [ContractibleSpace B] (hK : IsClosed K) (hKB : K ⊆ B) (hZ : Z.Finite) (hZK : Z ⊆ K)
    {α β : singularCochain X ℤ 2} (hαβ : ∀ τ, (∀ t, toMap τ t ∉ K) → β τ = α τ)
    (hβ : singularCoboundary ℤ X ℤ 2 β = 0)
    {μ : singularChain X 3} (hμ : singularChainBoundary X 3 μ = 0)
    {γ : singularChain X 1}
    (hγ : ∀ (W : Set X) (μ' : singularChain X 3), IsOpen W → Z ⊆ W →
        singularChainBoundary X 3 μ' = 0 → IsSmallFor W Zᶜ μ' →
        μ - μ' ∈ LinearMap.range (singularChainBoundary X 4) →
        γ - capChain 1 2 3 α μ' ∈ modIn W)
    {n : X → ℤ}
    (hn : singularChainBoundary X 1 γ = ∑ z ∈ hZ.toFinset, n z • Finsupp.single (vertexAt z) 1)
    {p : X} (σ : ∀ z, Path p z) (hσ : ∀ z ∈ Z, ∀ t, σ z t ∈ B) :
    capChain 1 2 3 β μ - γ + ∑ z ∈ hZ.toFinset, n z • Finsupp.single (ofPath (σ z)) 1 ∈
      LinearMap.range (singularChainBoundary X 2) := by
  obtain ⟨μ', hμ', hs, ⟨w, hw⟩⟩ := exists_isSmallFor hB hK.isOpen_compl
    (eq_univ_of_forall fun x => (em (x ∈ K)).imp (fun h => hKB h) id) hμ
  have hα0 := hγ B μ' hB (hZK.trans hKB) hμ'
    (hs.mono subset_rfl (compl_subset_compl.2 hZK)) ⟨w, hw⟩
  have hcap : capChain 1 2 3 β μ - capChain 1 2 3 β μ' ∈
      LinearMap.range (singularChainBoundary X 2) := by
    rw [← map_sub, ← hw]
    exact ⟨_, (capChain_singularChainBoundary 1 2 4 rfl β hβ w).symm⟩
  set S := ∑ z ∈ hZ.toFinset, n z • Finsupp.single (ofPath (σ z)) (1 : ℤ)
  have hS : S ∈ singularChainsIn X B 1 := Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _
    (single_mem_singularChainsIn_of_forall_mem _ (fun t => by
      rw [toMap_ofPath]; exact hσ z (hZ.mem_toFinset.1 hz) _) _)
  have hmem : capChain 1 2 3 β μ - γ + S ∈ modIn B := by
    rw [show capChain 1 2 3 β μ - γ + S = (capChain 1 2 3 β μ - capChain 1 2 3 β μ') +
      (capChain 1 2 3 β μ' - capChain 1 2 3 α μ') - (γ - capChain 1 2 3 α μ') + S by abel]
    exact add_mem (sub_mem (add_mem (Submodule.mem_sup_left hcap)
      (capChain_sub_mem_of_eqOn (fun τ hτ => hαβ τ hτ) hs)) hα0) (Submodule.mem_sup_right hS)
  obtain ⟨_, ⟨d, rfl⟩, c, hc, hdc⟩ := Submodule.mem_sup.1 hmem
  -- the boundary is zero
  have hsum : ∑ z ∈ hZ.toFinset, n z = 0 := by
    have h := pointValue_boundary_eq_zero (f := fun _ => 1) (c := γ) fun _ _ => rfl
    rw [hn] at h
    simpa [pointValue] using h
  have hb : singularChainBoundary X 1 (capChain 1 2 3 β μ - γ + S) = 0 := by
    have h1 : singularChainBoundary X 1 (capChain 1 2 3 β μ) = 0 := by
      rw [singularChainBoundary_capChain 0 2 3 rfl β μ, hμ, map_zero, hβ, capChain_zero_left,
        smul_zero, add_zero]
    rw [map_add, map_sub, h1, hn, zero_sub, map_sum]
    simp only [map_zsmul, singularChainBoundary_single_ofPath, smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, hsum, zero_smul, sub_zero, neg_add_cancel]
  have hc0 : singularChainBoundary X 1 c = 0 := by
    rw [← hdc, map_add, singularChainBoundary_singularChainBoundary_succ 1 d, zero_add] at hb
    exact hb
  obtain ⟨d', -, hd'⟩ := exists_boundary_eq_of_contractibleSpace hc hc0
  rw [← hdc]
  exact add_mem ⟨d, rfl⟩ ⟨d', hd'⟩

/-- **Two cocycles**: if they agree outside a closed part of an open set `W`, their cap products
differ by boundaries and chains in `W`. -/
theorem capChain_sub_capChain_mem {W K : Set X} (hW : IsOpen W) (hK : IsClosed K) (hKW : K ⊆ W)
    {α β : singularCochain X ℤ 2} (hαβ : ∀ τ, (∀ t, toMap τ t ∉ K) → α τ = β τ)
    (hα : singularCoboundary ℤ X ℤ 2 α = 0) (hβ : singularCoboundary ℤ X ℤ 2 β = 0)
    {μ : singularChain X 3} (hμ : singularChainBoundary X 3 μ = 0) :
    capChain 1 2 3 α μ - capChain 1 2 3 β μ ∈ modIn W := by
  obtain ⟨μ', -, hs, ⟨w, hw⟩⟩ := exists_isSmallFor hW hK.isOpen_compl
    (eq_univ_of_forall fun x => (em (x ∈ K)).imp (fun h => hKW h) id) hμ
  have key : ∀ {δ : singularCochain X ℤ 2}, singularCoboundary ℤ X ℤ 2 δ = 0 →
      capChain 1 2 3 δ μ - capChain 1 2 3 δ μ' ∈ LinearMap.range (singularChainBoundary X 2) :=
    fun {δ} hδ => by
      rw [← map_sub, ← hw]
      exact ⟨_, (capChain_singularChainBoundary 1 2 4 rfl δ hδ w).symm⟩
  rw [show capChain 1 2 3 α μ - capChain 1 2 3 β μ =
    (capChain 1 2 3 α μ - capChain 1 2 3 α μ') - (capChain 1 2 3 β μ - capChain 1 2 3 β μ') +
      (capChain 1 2 3 α μ' - capChain 1 2 3 β μ') by abel]
  exact add_mem (Submodule.mem_sup_left (sub_mem (key hα) (key hβ)))
    (capChain_sub_mem_of_eqOn hαβ hs)

end AlgebraicTopology
