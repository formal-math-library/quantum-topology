import Canon.AlgebraicTopology.Spectrum.LMS.ChangeOfGroup
import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse.Equivariant.Sanity
import Canon.Models.RotationModel
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

universe w u u' v

open CategoryTheory OnePoint Topology

noncomputable section

namespace CoordinateFree

variable {G H : Type w} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {U' : Type u'} [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] {𝒰 : GUniverse G U}

/-- The stationary homotopy `f ≃ f`, `(t, x) ↦ f(x)`. -/
def Prespectrum.Homotopy.stationary {A : IndexingSet U} {X Y : Prespectrum.{u, v} A}
    (f : X ⟶ Y) : Prespectrum.Homotopy f f where
  map V := (f.map V).comp ContinuousMap.snd
  map_base V _ := f.map_base V
  map_structureMap V W h _ p := f.map_structureMap V W h p
  map_zero _ _ := rfl
  map_one _ _ := rfl

/-- A homotopy `f ≃ g` followed by `φ`, a homotopy `f' ≃ g'` when `f ≫ φ = f'`,
`g ≫ φ = g'`. -/
def Prespectrum.Homotopy.postcomp {A : IndexingSet U} {X Y Z : Prespectrum.{u, v} A}
    {f g : X ⟶ Y} {f' g' : X ⟶ Z} (H : Prespectrum.Homotopy f g) (φ : Y ⟶ Z)
    (hf : f ≫ φ = f') (hg : g ≫ φ = g') : Prespectrum.Homotopy f' g' where
  map V := (φ.map V).comp (H.map V)
  map_base V t := by simp only [ContinuousMap.comp_apply, H.map_base, φ.map_base]
  map_structureMap V W h t p := by
    simp only [ContinuousMap.comp_apply, H.map_structureMap, φ.map_structureMap]
  map_zero V x :=
    (congrArg (φ.map V) (H.map_zero V x)).trans (congrArg (fun k : X ⟶ Z => k.map V x) hf)
  map_one V x :=
    (congrArg (φ.map V) (H.map_one V x)).trans (congrArg (fun k : X ⟶ Z => k.map V x) hg)

/-- A vector of `V' k' i'` with `k', i' ≤ a` lies in `⊕_{k'', i'' ≤ a} V' k'' i''`. -/
theorem LinearIsometrySpace.mem_iSup_fin_of_le (V' : ℕ → ℕ → Submodule ℝ U') {a k' i' : ℕ}
    (hk : k' ≤ a) (hi : i' ≤ a) {w : U'} (hw : w ∈ V' k' i') :
    w ∈ ⨆ (k'' : Fin (a + 1)) (i'' : Fin (a + 1)), V' k'' i'' :=
  Submodule.mem_iSup_of_mem (⟨k', Nat.lt_succ_of_le hk⟩ : Fin (a + 1))
    (Submodule.mem_iSup_of_mem (⟨i', Nat.lt_succ_of_le hi⟩ : Fin (a + 1)) hw)

/-- The identity isometry lies in `Z_1` (growth rate `1`) for `U' = U` with the same summands. -/
theorem LinearIsometrySpace.id_mem_boundedFiltration_one (V : ℕ → ℕ → Submodule ℝ U) :
    (⟨LinearIsometry.id⟩ : LinearIsometrySpace U U) ∈ boundedFiltration V V 1 :=
  fun _ _ _ hv => mem_iSup_fin_of_le V (by omega) (by omega) hv

/-- The filtration is increasing: `Z_n ⊆ Z_{n+1}`. -/
theorem LinearIsometrySpace.boundedFiltration_subset_succ (V : ℕ → ℕ → Submodule ℝ U)
    (V' : ℕ → ℕ → Submodule ℝ U') (n : ℕ) :
    boundedFiltration V V' n ⊆ boundedFiltration V V' (n + 1) := by
  intro f hf k i v hv
  have hle : n * (k + i + 1) ≤ (n + 1) * (k + i + 1) := Nat.mul_le_mul_right _ n.le_succ
  refine (iSup₂_le fun (k' : Fin (n * (k + i + 1) + 1)) (i' : Fin (n * (k + i + 1) + 1)) =>
    ?_ : (⨆ (k' : Fin (n * (k + i + 1) + 1)) (i' : Fin (n * (k + i + 1) + 1)), V' k' i') ≤ _)
    (hf k i v hv)
  exact fun _ hw => mem_iSup_fin_of_le V' (by omega) (by omega) hw

/-- An isometry carrying each `V k i` into one summand `V' (a k i) (b k i)` with
`a k i, b k i ≤ n(k + i + 1)` lies in `Z_n`. -/
theorem LinearIsometrySpace.mem_boundedFiltration_of_le (V : ℕ → ℕ → Submodule ℝ U)
    (V' : ℕ → ℕ → Submodule ℝ U') (n : ℕ) (a b : ℕ → ℕ → ℕ)
    (ha : ∀ k i, a k i ≤ n * (k + i + 1)) (hb : ∀ k i, b k i ≤ n * (k + i + 1))
    (f : LinearIsometrySpace U U') (hf : ∀ k i, ∀ v ∈ V k i, f v ∈ V' (a k i) (b k i)) :
    f ∈ boundedFiltration V V' n := fun k i v hv =>
  mem_iSup_fin_of_le V' (ha k i) (hb k i) (hf k i v hv)

/-- The interleaving isometries of LMS II.1.5 on copies (`V k i` into `V' k (2i) ⊕ V' k (2i+1)`,
e.g. the `i`-th copy to the `2i`-th or the `(2i+1)`-th copy of the same type) lie in `Z_2`; for
`U`, `U'` decomposed into the same types they are `G`-linear. -/
theorem LinearIsometrySpace.mem_boundedFiltration_two_of_interleave
    (V : ℕ → ℕ → Submodule ℝ U) (V' : ℕ → ℕ → Submodule ℝ U') (f : LinearIsometrySpace U U')
    (hf : ∀ k i, ∀ v ∈ V k i, f v ∈ V' k (2 * i) ⊔ V' k (2 * i + 1)) :
    f ∈ boundedFiltration V V' 2 := fun k i v hv =>
  (sup_le (fun _ hw => mem_iSup_fin_of_le V' (by omega) (by omega) hw)
    (fun _ hw => mem_iSup_fin_of_le V' (by omega) (by omega) hw) : V' k (2 * i) ⊔ V' k (2 * i + 1)
      ≤ _) (hf k i v hv)

/-- Each `Z_n` lies in `Z`. -/
theorem LinearIsometrySpace.boundedFiltration_subset_bounded (V : ℕ → ℕ → Submodule ℝ U)
    (V' : ℕ → ℕ → Submodule ℝ U') (n : ℕ) : boundedFiltration V V' n ⊆ bounded V V' :=
  Set.subset_iUnion (boundedFiltration V V') n

/-- For `G`-invariant summands, `Z_n` is closed under the conjugation action of `G`. -/
theorem LinearIsometrySpace.conj_mem_boundedFiltration (𝒰' : GUniverse G U')
    (V : ℕ → ℕ → Submodule ℝ U) (V' : ℕ → ℕ → Submodule ℝ U')
    (hV : ∀ g k i, ∀ v ∈ V k i, 𝒰.act g v ∈ V k i)
    (hV' : ∀ g k i, ∀ v ∈ V' k i, 𝒰'.act g v ∈ V' k i) (n : ℕ) (g : G)
    {f : LinearIsometrySpace U U'} (hf : f ∈ boundedFiltration V V' n) :
    𝒰.conj 𝒰' g f ∈ boundedFiltration V V' n := by
  intro k i v hv
  have h1 := hf k i _ (hV g⁻¹ k i v hv)
  show 𝒰'.act g (f (𝒰.act g⁻¹ v)) ∈ _
  refine Submodule.iSup_induction _ (motive := fun w => 𝒰'.act g w ∈ ⨆ (k' : Fin _)
    (i' : Fin (n * (k + i + 1) + 1)), V' k' i') h1 (fun k' w hw => ?_)
    (by rw [map_zero]; exact zero_mem _) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
  refine Submodule.iSup_induction _ (motive := fun w => 𝒰'.act g w ∈ ⨆ (k' : Fin _)
    (i' : Fin (n * (k + i + 1) + 1)), V' k' i') hw (fun i' w hw => ?_)
    (by rw [map_zero]; exact zero_mem _) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
  exact Submodule.mem_iSup_of_mem k' (Submodule.mem_iSup_of_mem i' (hV' g k' i' w hw))

/-- `Z` excludes isometries: if every `V' k i` is `0` and some `V k i` is nonzero, no isometry
carries the `V k i` into the `V' k' i'`, so `Z = ∅`. -/
theorem LinearIsometrySpace.bounded_eq_empty_of_forall_eq_bot (V : ℕ → ℕ → Submodule ℝ U)
    (V' : ℕ → ℕ → Submodule ℝ U') (hV' : ∀ k i, V' k i = ⊥) {k i : ℕ} {v : U} (hv : v ∈ V k i)
    (hv0 : v ≠ 0) : bounded V V' = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun f hf => hv0 ?_
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hf
  have h := hn k i v hv
  simp only [hV', iSup_bot, Submodule.mem_bot] at h
  rw [← norm_eq_zero, ← f.toLinearIsometry.norm_map v]
  exact norm_eq_zero.2 h

/-- `Z_n` contains a `G`-linear isometry assembled from pairwise orthogonal `G`-linear
isometries `e_{k,i}` on the summands `V k i` of `U = ⊕ V k i` whose images lie in the finite sums
`⊕_{k', i' ≤ n(k + i + 1)} V' k' i'`. -/
theorem LinearIsometrySpace.exists_conj_eq_mem_boundedFiltration_of_pieces
    (𝒰' : GUniverse G U') (V : ℕ → ℕ → Submodule ℝ U) (V' : ℕ → ℕ → Submodule ℝ U')
    (hV : OrthogonalFamily ℝ (fun p : ℕ × ℕ => V p.1 p.2) fun p => (V p.1 p.2).subtypeₗᵢ)
    (hVtop : ⨆ p : ℕ × ℕ, V p.1 p.2 = ⊤) (hinv : ∀ g k i, ∀ v ∈ V k i, 𝒰.act g v ∈ V k i)
    (e : ∀ p : ℕ × ℕ, V p.1 p.2 →ₗᵢ[ℝ] U') (he : OrthogonalFamily ℝ (fun p : ℕ × ℕ => V p.1 p.2) e)
    (hequiv : ∀ g p (v : V p.1 p.2), e p ⟨𝒰.act g v, hinv g p.1 p.2 v v.2⟩ = 𝒰'.act g (e p v))
    (n : ℕ) (hmem : ∀ p (v : V p.1 p.2), e p v ∈
      ⨆ (k' : Fin (n * (p.1 + p.2 + 1) + 1)) (i' : Fin (n * (p.1 + p.2 + 1) + 1)), V' k' i') :
    ∃ f ∈ boundedFiltration V V' n, ∀ g, 𝒰.conj 𝒰' g f = f := by
  classical
  let W : ℕ × ℕ → Submodule ℝ U := fun p => V p.1 p.2
  have hint : DirectSum.IsInternal W :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hV.independent hVtop
  let φ := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hint
  let L : U →ₗ[ℝ] U' :=
    DirectSum.toModule ℝ (ℕ × ℕ) U' (fun p => (e p).toLinearMap) ∘ₗ φ.symm.toLinearMap
  have hLφ : ∀ x, L (φ x) = ∑ p ∈ x.support, e p (x p) := by
    intro x
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    conv_lhs => rw [← DirectSum.sum_support_of x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ =>
      DirectSum.toModule_lof (M := fun p => ↥(W p)) (φ := fun p => (e p).toLinearMap) ℝ p (x p)
  have hφ : ∀ x, φ x = ∑ p ∈ x.support, (V p.1 p.2).subtypeₗᵢ (x p) := by
    intro x
    conv_lhs => rw [← DirectSum.sum_support_of x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ => DirectSum.coeLinearMap_of (A := W) p (x p)
  have hL : ∀ p (v : W p), L v = e p v := by
    intro p v
    have h : (v : U) = φ (DirectSum.of (fun p => W p) p v) :=
      (DirectSum.coeLinearMap_of (A := W) p v).symm
    rw [h]
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact DirectSum.toModule_lof (M := fun p => ↥(W p)) (φ := fun p => (e p).toLinearMap) ℝ p v
  have hnorm : ∀ u, ‖L u‖ = ‖u‖ := by
    intro u
    obtain ⟨x, rfl⟩ := φ.surjective u
    rw [hLφ, hφ]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [he.norm_sum, hV.norm_sum]
  let f : LinearIsometrySpace U U' := ⟨⟨L, hnorm⟩⟩
  have hfeq : ∀ g u, f (𝒰.act g u) = 𝒰'.act g (f u) := by
    intro g u
    have hu : u ∈ ⨆ p : ℕ × ℕ, V p.1 p.2 := hVtop ▸ Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun u => f (𝒰.act g u) = 𝒰'.act g (f u)) hu
      ?_ ?_ ?_
    · intro p v hv
      exact (hL p ⟨_, hinv g p.1 p.2 v hv⟩).trans ((hequiv g p ⟨v, hv⟩).trans
        (congrArg (𝒰'.act g) (hL p ⟨v, hv⟩).symm))
    · simp only [map_zero]
    · intro x y hx hy
      simp only [map_add] at hx hy ⊢
      rw [hx, hy]
  refine ⟨f, fun k i v hv => ?_, fun g => ?_⟩
  · exact (hL (k, i) ⟨v, hv⟩).symm ▸ hmem (k, i) ⟨v, hv⟩
  · refine congrArg LinearIsometrySpace.mk (LinearIsometry.ext fun u => ?_)
    change 𝒰'.act g (f (𝒰.act g⁻¹ u)) = f u
    rw [hfeq, map_inv, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply]

/-- `Z` contains a `G`-linear isometry whenever `J(U, U')` does, for finitely many isotypes (LMS
VI.2.19): `U = ⊕ V k i` (orthogonal, `G`-invariant, `V k i = 0` for types `k ≥ K`), each type
`k < K` of `U` occurring in `U'` as type `σ k ≤ N` with `G`-linear isometries
`V k i → V' (σ k) i` copy by copy. For decompositions into irreducibles this matching is what a
`G`-linear isometry `U → U'` provides (Schur's lemma, not formalised here). The isometry found lies
in `Z_{N+1}`. -/
theorem LinearIsometrySpace.exists_conj_eq_mem_bounded (𝒰' : GUniverse G U')
    (V : ℕ → ℕ → Submodule ℝ U) (V' : ℕ → ℕ → Submodule ℝ U')
    (hV : OrthogonalFamily ℝ (fun p : ℕ × ℕ => V p.1 p.2) fun p => (V p.1 p.2).subtypeₗᵢ)
    (hVtop : ⨆ p : ℕ × ℕ, V p.1 p.2 = ⊤)
    (hV' : OrthogonalFamily ℝ (fun p : ℕ × ℕ => V' p.1 p.2) fun p => (V' p.1 p.2).subtypeₗᵢ)
    (hinv : ∀ g k i, ∀ v ∈ V k i, 𝒰.act g v ∈ V k i) (K N : ℕ)
    (hK : ∀ k i, K ≤ k → V k i = ⊥) (σ : ℕ → ℕ) (hσ : Set.InjOn σ (Set.Iio K))
    (hN : ∀ k < K, σ k ≤ N) (he : ∀ k < K, ∀ i, ∃ e : V k i →ₗᵢ[ℝ] V' (σ k) i,
      ∀ g (v : V k i), (e ⟨𝒰.act g v, hinv g k i v v.2⟩ : U') = 𝒰'.act g (e v)) :
    ∃ f ∈ bounded V V', ∀ g, 𝒰.conj 𝒰' g f = f := by
  classical
  have h0 : ∀ p : ℕ × ℕ, ¬p.1 < K → ∀ v : V p.1 p.2, v = 0 := fun p hp v =>
    Subtype.ext ((Submodule.mem_bot ℝ).1 (hK p.1 p.2 (not_lt.1 hp) ▸ v.2))
  let e : ∀ p : ℕ × ℕ, V p.1 p.2 →ₗᵢ[ℝ] U' := fun p =>
    if hp : p.1 < K then (V' (σ p.1) p.2).subtypeₗᵢ.comp (he p.1 hp p.2).choose
    else ⟨0, fun v => by rw [h0 p hp v]; simp only [LinearMap.zero_apply, norm_zero]⟩
  have hep : ∀ p (hp : p.1 < K) v, e p v = (he p.1 hp p.2).choose v := fun p hp v => by
    simp only [e, dif_pos hp]; rfl
  have horth : OrthogonalFamily ℝ (fun p : ℕ × ℕ => V p.1 p.2) e := by
    intro p q hpq v w
    by_cases hp : p.1 < K
    · by_cases hq : q.1 < K
      · rw [hep p hp, hep q hq]
        refine @hV' (σ p.1, p.2) (σ q.1, q.2) (fun h => hpq ?_) ((he p.1 hp p.2).choose v)
          ((he q.1 hq q.2).choose w)
        exact Prod.ext (hσ hp hq (Prod.mk.inj h).1) (Prod.mk.inj h).2
      · rw [h0 q hq w, map_zero, inner_zero_right]
    · rw [h0 p hp v, map_zero, inner_zero_left]
  have hequiv : ∀ g p (v : V p.1 p.2),
      e p ⟨𝒰.act g v, hinv g p.1 p.2 v v.2⟩ = 𝒰'.act g (e p v) := by
    intro g p v
    by_cases hp : p.1 < K
    · rw [hep p hp, hep p hp]
      exact (he p.1 hp p.2).choose_spec g v
    · rw [h0 p hp ⟨_, _⟩, h0 p hp v, map_zero, map_zero]
  have hmem : ∀ p (v : V p.1 p.2), e p v ∈ ⨆ (k' : Fin ((N + 1) * (p.1 + p.2 + 1) + 1))
      (i' : Fin ((N + 1) * (p.1 + p.2 + 1) + 1)), V' k' i' := by
    intro p v
    by_cases hp : p.1 < K
    · rw [hep p hp]
      refine Submodule.mem_iSup_of_mem (⟨σ p.1, ?_⟩ : Fin ((N + 1) * (p.1 + p.2 + 1) + 1))
        (Submodule.mem_iSup_of_mem (⟨p.2, ?_⟩ : Fin ((N + 1) * (p.1 + p.2 + 1) + 1))
          ((he p.1 hp p.2).choose v).2)
      · have := hN p.1 hp
        nlinarith
      · nlinarith
    · rw [h0 p hp v, map_zero]
      exact zero_mem _
  obtain ⟨f, hf, hfg⟩ := LinearIsometrySpace.exists_conj_eq_mem_boundedFiltration_of_pieces 𝒰' V V'
    hV hVtop hinv e horth hequiv (N + 1) hmem
  exact ⟨f, Set.mem_iUnion.2 ⟨N + 1, hf⟩, hfg⟩

section FixedPoints

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type u'} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

omit [TopologicalSpace G] in
/-- The canonical map sends exactly `∞` to `∞`: it is the one-point extension of a map of
complement bundles, not a collapse to the basepoint. -/
theorem fixedPointsCollapse_eq_infty_iff (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (σ : G →* (W ≃ₗᵢ[ℝ] W))
    (z : OnePoint (fixedComplementBundle ρ σ)) : fixedPointsCollapse ρ σ z = ∞ ↔ z = ∞ := by
  induction z using OnePoint.rec with
  | infty => exact iff_of_true rfl rfl
  | coe p => exact iff_of_false (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _)

omit [TopologicalSpace G] in
/-- For the trivial group action (`V^G = V`, `O(V^⊥, W^⊥)^G` a point) the canonical map is
injective. -/
theorem fixedPointsCollapse_injective_one :
    Function.Injective (fixedPointsCollapse (1 : G →* (V ≃ₗᵢ[ℝ] V)) (1 : G →* (W ≃ₗᵢ[ℝ] W))) := by
  have hfix : ∀ v : V, v ∈ fixedSubspace (1 : G →* (V ≃ₗᵢ[ℝ] V)) := fun v =>
    (Representation.mem_invariants _ v).2 fun _ => rfl
  intro z₁ z₂ h
  induction z₁ using OnePoint.rec with
  | infty => exact ((fixedPointsCollapse_eq_infty_iff _ _ z₂).1 h.symm).symm
  | coe p₁ =>
    induction z₂ using OnePoint.rec with
    | infty => exact absurd ((fixedPointsCollapse_eq_infty_iff _ _ _).1 h) (OnePoint.coe_ne_infty _)
    | coe p₂ =>
      have h' := OnePoint.coe_injective (X := complementBundle (fixedSubspace
        (1 : G →* (V ≃ₗᵢ[ℝ] V))) (fixedSubspace (1 : G →* (W ≃ₗᵢ[ℝ] W)))) h
      congr 1
      refine Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun v => ?_) ?_)
      · exact congrArg (fun q : complementBundle _ _ => ((q.1.1 ⟨v, hfix v⟩ : fixedSubspace _) : W))
          h'
      · exact congrArg (fun q : complementBundle _ _ => ((q.1.2 : fixedSubspace _) : W)) h'

omit [TopologicalSpace G] in
/-- For the trivial group action the canonical map is bijective: under `V^G = V`, `W^G = W` it is
the identity of `J(V, W)`. -/
theorem fixedPointsCollapse_bijective_one :
    Function.Bijective (fixedPointsCollapse (1 : G →* (V ≃ₗᵢ[ℝ] V)) (1 : G →* (W ≃ₗᵢ[ℝ] W))) := by
  refine ⟨fixedPointsCollapse_injective_one, fun z => ?_⟩
  induction z using OnePoint.rec with
  | infty => exact ⟨∞, rfl⟩
  | coe q =>
    have hfix : ∀ v : V, v ∈ fixedSubspace (1 : G →* (V ≃ₗᵢ[ℝ] V)) := fun v =>
      (Representation.mem_invariants _ v).2 fun _ => rfl
    let e : V →L[ℝ] fixedSubspace (1 : G →* (V ≃ₗᵢ[ℝ] V)) :=
      (ContinuousLinearMap.id ℝ V).codRestrict _ hfix
    let f : V →L[ℝ] W := (fixedSubspace (1 : G →* (W ≃ₗᵢ[ℝ] W))).subtypeL.comp (q.1.1.comp e)
    have hf : ∀ v, ‖f v‖ = ‖v‖ := fun v => q.2.1 (e v)
    have hw : (q.1.2 : W) ∈ (LinearMap.range (f : V →ₗ[ℝ] W))ᗮ := by
      rintro _ ⟨v, rfl⟩
      exact q.2.2 _ ⟨e v, rfl⟩
    refine ⟨OnePoint.some ⟨(f, q.1.2), ⟨hf, hw⟩, fun _ => ⟨fun _ => rfl, rfl⟩⟩,
      congrArg OnePoint.some ?_⟩
    exact Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun _ => rfl) rfl)

end FixedPoints

section Untwisting

variable {π : Type w} [Group π] [TopologicalSpace π] (𝒰₀ : GUniverse (G × π) U)
  (𝒰₀' : GUniverse (G × π) U') {X : Type*} [TopologicalSpace X] [MulAction (G × π) X]
  [ContinuousSMul (G × π) X]

/-- If `χ` is constant at a `(G × π)`-fixed isometry `f` (so a `(G × π)`-map), the stationary
homotopy is untwisting. -/
theorem nonempty_untwistingHomotopy_const (f : LinearIsometrySpace U U')
    (hf : ∀ p : G × π, 𝒰₀.conj 𝒰₀' p f = f) :
    Nonempty (UntwistingHomotopy 𝒰₀ 𝒰₀' (.const X f) (fun p _ => (hf p).symm) f) :=
  ⟨⟨.refl _, fun g _ _ => (hf (g, 1)).symm⟩⟩

/-- On a nonempty `X` there is no untwisting homotopy to an isometry `f` not fixed by `G`. -/
theorem isEmpty_untwistingHomotopy [Nonempty X] (χ : C(X, LinearIsometrySpace U U'))
    (hχ : ∀ (p : G × π) x, χ (p • x) = 𝒰₀.conj 𝒰₀' p (χ x))
    (f : LinearIsometrySpace U U') (g : G) (hg : 𝒰₀.conj 𝒰₀' (g, 1) f ≠ f) :
    IsEmpty (UntwistingHomotopy 𝒰₀ 𝒰₀' χ hχ f) := by
  refine ⟨fun Hu => hg ?_⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  have := Hu.map_smul g 1 x
  simp only [ContinuousMap.Homotopy.apply_one, ContinuousMap.const_apply] at this
  exact this.symm

/-- An untwisting homotopy is a `G`-homotopy, not a `(G × π)`-homotopy: it stays untwisting for
any universes `𝒱`, `𝒱'` on which `G = G × 1` acts as on `𝒰₀`, `𝒰₀'`, whatever `π` does. -/
theorem nonempty_untwistingHomotopy_of_act_eq (𝒱 : GUniverse (G × π) U)
    (𝒱' : GUniverse (G × π) U') (h : ∀ g : G, 𝒰₀.act (g, 1) = 𝒱.act (g, 1))
    (h' : ∀ g : G, 𝒰₀'.act (g, 1) = 𝒱'.act (g, 1)) (χ : C(X, LinearIsometrySpace U U'))
    (hχ : ∀ (p : G × π) x, χ (p • x) = 𝒰₀.conj 𝒰₀' p (χ x))
    (hχ' : ∀ (p : G × π) x, χ (p • x) = 𝒱.conj 𝒱' p (χ x)) (f : LinearIsometrySpace U U')
    (H : UntwistingHomotopy 𝒰₀ 𝒰₀' χ hχ f) : Nonempty (UntwistingHomotopy 𝒱 𝒱' χ hχ' f) := by
  have hc : ∀ g : G, 𝒰₀.conj 𝒰₀' (g, 1) = 𝒱.conj 𝒱' (g, 1) := fun g => funext fun e => by
    simp only [GUniverse.conj, map_inv, h g, h' g]
  exact ⟨⟨H.homotopy, fun g t x => (H.map_smul g t x).trans (congrFun (hc g) _)⟩⟩

end Untwisting

section ChangeOfGroup

variable {G₁ G₂ : Type w} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
  {𝒰₁ : GUniverse G₁ U} {𝒰₂ : GUniverse G₂ U'}

/-- A map along `j` commutes with structure maps at the levels `x ↦ k(x, 0)` (`W = jV`):
`k(i_{V,V'}(x, c), 0) = i_{jV,jV'}(k(x, 0), jc)`. -/
theorem IsometryHom.map_structureMap_zero {A : IndexingSet U} {A' : IndexingSet U'}
    {j : U →ₗᵢ[ℝ] U'} {X : Prespectrum.{u, v} A} {Y : Prespectrum.{u', v} A'}
    (k : IsometryHom j X Y) (V V' : A) (W W' : A') (hV : V.1 ≤ V'.1) (hWW' : W.1 ≤ W'.1)
    (hW : V.1.map j.toLinearMap = W.1) (hW' : V'.1.map j.toLinearMap = W'.1) (x : X.space V)
    (c : ↥(V'.1 ⊓ V.1ᗮ)) (d : ↥(W'.1 ⊓ W.1ᗮ)) (hd : (d : U') = j c) :
    k.map V' W' hW'.le (X.structureMap V V' hV (x, .some c), .some 0) =
      Y.structureMap W W' hWW' (k.map V W hW.le (x, .some 0), .some d) := by
  have hjc : j c ∈ W'.1 ⊓ (V.1.map j.toLinearMap)ᗮ :=
    ⟨hW'.le (Submodule.mem_map_of_mem c.2.1), (Submodule.mem_orthogonal _ _).2 fun _ hu => by
      obtain ⟨v, hv, rfl⟩ := hu
      exact (j.inner_map_map v c).trans (Submodule.inner_right_of_mem_orthogonal hv c.2.2)⟩
  exact (k.map_left V V' W' hV hW'.le x c 0 ⟨j c, hjc⟩ (add_zero (j c)).symm).trans
    (k.map_right V W W' hW.le hWW' x 0 d ⟨j c, hjc⟩ (hd.symm.trans (zero_add _).symm)).symm

/-- Maps along `j` into a prespectrum whose spaces are points are unique. -/
theorem IsometryHom.subsingleton {A : IndexingSet U} {A' : IndexingSet U'} (j : U →ₗᵢ[ℝ] U')
    (X : Prespectrum.{u, v} A) (Y : Prespectrum.{u', v} A') (hY : ∀ W, Subsingleton (Y.space W)) :
    Subsingleton (IsometryHom j X Y) :=
  ⟨fun k₁ k₂ => by
    cases k₁; cases k₂
    congr
    funext V W h
    exact ContinuousMap.ext fun _ => Subsingleton.elim (h := hY W) _ _⟩

/-- An isometry `j` fixing every vector maps each subspace `S` onto itself. -/
theorem map_eq_self_of_forall_eq {j : U →ₗᵢ[ℝ] U} (hj : ∀ u, j u = u) (S : Submodule ℝ U) :
    S.map j.toLinearMap = S := by
  rw [show j.toLinearMap = LinearMap.id from LinearMap.ext hj, Submodule.map_id]

/-- For `j` fixing every vector, a point of `W - jV` is a point of `W - V`. -/
theorem mem_complement_of_forall_eq {j : U →ₗᵢ[ℝ] U} (hj : ∀ u, j u = u) (V W : Submodule ℝ U)
    (a : ↥(W ⊓ (V.map j.toLinearMap)ᗮ)) : (a : U) ∈ W ⊓ Vᗮ := by
  simpa only [map_eq_self_of_forall_eq hj V] using a.2

/-- `S^{W-jV} ≅ S^{W-V}` for an isometry `j` fixing every vector. -/
def complementCast {j : U →ₗᵢ[ℝ] U} (hj : ∀ u, j u = u) (V W : Submodule ℝ U) :
    C(OnePoint ↥(W ⊓ (V.map j.toLinearMap)ᗮ), OnePoint ↥(W ⊓ Vᗮ)) :=
  let e := (LinearIsometryEquiv.ofEq _ _ (congrArg (fun S => W ⊓ Sᗮ)
    (map_eq_self_of_forall_eq hj V))).toHomeomorph.onePointCongr
  ⟨e, e.continuous⟩

/-- `S^{W-jV} ≅ S^{W-V}` fixes the point at infinity. -/
theorem complementCast_infty {j : U →ₗᵢ[ℝ] U} (hj : ∀ u, j u = u) (V W : Submodule ℝ U) :
    complementCast hj V W ∞ = ∞ := rfl

/-- `S^{W-jV} ≅ S^{W-V}` is the identity on vectors. -/
theorem complementCast_some {j : U →ₗᵢ[ℝ] U} (hj : ∀ u, j u = u) (V W : Submodule ℝ U)
    (a : ↥(W ⊓ (V.map j.toLinearMap)ᗮ)) :
    complementCast hj V W (.some a) = .some ⟨a, mem_complement_of_forall_eq hj V W a⟩ := rfl

/-- The structure maps `k_{V,W} = i_{V,W}` of `X` as a map along an isometry `j` fixing
every vector. -/
def IsometryHom.ofStructureMaps {A : IndexingSet U} (X : Prespectrum.{u, v} A) (j : U →ₗᵢ[ℝ] U)
    (hj : ∀ u, j u = u) : IsometryHom j X X where
  map V W h := ⟨fun p => X.structureMap V W ((map_eq_self_of_forall_eq hj V.1).ge.trans h)
      (p.1, complementCast hj V.1 W.1 p.2),
    (X.structureMap V W _).continuous.comp
      (continuous_fst.prodMk ((complementCast hj V.1 W.1).continuous.comp continuous_snd))⟩
  map_base V W _ _ := X.structureMap_base V W _ _
  map_infty V W h x := by
    show X.structureMap V W ((map_eq_self_of_forall_eq hj V.1).ge.trans h)
      (x, complementCast hj V.1 W.1 ∞) = X.base W
    rw [complementCast_infty]
    exact X.structureMap_infty V W _ x
  map_right V W W' h hW x a b c hc := by
    show X.structureMap W W' hW (X.structureMap V W ((map_eq_self_of_forall_eq hj V.1).ge.trans h)
      (x, complementCast hj V.1 W.1 (.some a)), .some b) =
        X.structureMap V W' ((map_eq_self_of_forall_eq hj V.1).ge.trans (h.trans hW))
          (x, complementCast hj V.1 W'.1 (.some c))
    rw [complementCast_some, complementCast_some, X.structureMap_trans]
    exact congrArg (fun y => X.structureMap V W' _ (x, .some y)) (Subtype.ext hc.symm)
  map_left V V' W hV h' x c a b hb := by
    show X.structureMap V' W ((map_eq_self_of_forall_eq hj V'.1).ge.trans h')
      (X.structureMap V V' hV (x, .some c), complementCast hj V'.1 W.1 (.some a)) =
        X.structureMap V W ((map_eq_self_of_forall_eq hj V.1).ge.trans
          ((Submodule.map_mono hV).trans h')) (x, complementCast hj V.1 W.1 (.some b))
    rw [complementCast_some, complementCast_some, X.structureMap_trans]
    exact congrArg (fun y => X.structureMap V W _ (x, .some y))
      (Subtype.ext (hb.trans (congrArg (· + (a : U)) (hj c))).symm)

/-- The structure maps as a map along `j`, on a vector `a`: `k_{V,W}(x, a) = i_{V,W}(x, a)`.
-/
theorem IsometryHom.ofStructureMaps_map_some {A : IndexingSet U} (X : Prespectrum.{u, v} A)
    (j : U →ₗᵢ[ℝ] U) (hj : ∀ u, j u = u) (V W : A) (h : V.1.map j.toLinearMap ≤ W.1)
    (x : X.space V) (a : ↥(W.1 ⊓ (V.1.map j.toLinearMap)ᗮ)) :
    (IsometryHom.ofStructureMaps X j hj).map V W h (x, .some a) =
      X.structureMap V W ((map_eq_self_of_forall_eq hj V.1).ge.trans h)
        (x, .some ⟨a, mem_complement_of_forall_eq hj V.1 W.1 a⟩) := rfl

/-- The structure maps of any prespectrum are a map along an isometry `j` fixing every vector. -/
theorem IsometryHom.nonempty_of_forall_eq {A : IndexingSet U} (X : Prespectrum.{u, v} A)
    (j : U →ₗᵢ[ℝ] U) (hj : ∀ u, j u = u) : Nonempty (IsometryHom j X X) :=
  ⟨IsometryHom.ofStructureMaps X j hj⟩

omit [TopologicalSpace H] in
/-- The structure maps of a `G₁`-prespectrum as an `H`-map `β*X → j*X` along an isometry
`j` fixing every vector. -/
def ChangeOfGroupHom.ofStructureMaps (X : GPrespectrum.{w, u, v} 𝒰₁) (β : H →* G₁)
    (j : U →ₗᵢ[ℝ] U) (hj : ∀ u, j u = u) : ChangeOfGroupHom β β j X X where
  toIsometryHom := IsometryHom.ofStructureMaps X.toPrespectrum j hj
  map_act h V W _ x _ _ hb := by
    rw [IsometryHom.ofStructureMaps_map_some, IsometryHom.ofStructureMaps_map_some]
    exact X.structureMap_act V W _ (β h) x _ _ hb

omit [TopologicalSpace H] in
/-- The structure maps of a `G₁`-prespectrum are an `H`-map `β*X → j*X` along an isometry `j`
fixing every vector, for any `β : H → G₁`. -/
theorem ChangeOfGroupHom.nonempty_of_forall_eq (X : GPrespectrum.{w, u, v} 𝒰₁) (β : H →* G₁)
    (j : U →ₗᵢ[ℝ] U) (hj : ∀ u, j u = u) : Nonempty (ChangeOfGroupHom β β j X X) :=
  ⟨{ toIsometryHom := IsometryHom.ofStructureMaps X.toPrespectrum j hj
     map_act := fun h V W _ x _ _ hb => by
      rw [IsometryHom.ofStructureMaps_map_some, IsometryHom.ofStructureMaps_map_some]
      exact X.structureMap_act V W _ (β h) x _ _ hb }⟩

omit [TopologicalSpace H] in
/-- `H`-maps along `j` into a `G₂`-prespectrum whose spaces are points are unique. -/
theorem ChangeOfGroupHom.subsingleton (β₁ : H →* G₁) (β₂ : H →* G₂) (j : U →ₗᵢ[ℝ] U')
    (X : GPrespectrum.{w, u, v} 𝒰₁) (Y : GPrespectrum.{w, u', v} 𝒰₂)
    (hY : ∀ W, Subsingleton (Y.space W)) : Subsingleton (ChangeOfGroupHom β₁ β₂ j X Y) :=
  ⟨fun k₁ k₂ => by
    obtain ⟨i₁, _⟩ := k₁
    obtain ⟨i₂, _⟩ := k₂
    obtain rfl := (IsometryHom.subsingleton j _ _ hY).elim i₁ i₂
    rfl⟩

/-- The `G`-map `x ↦ k(x, 0)` of a `G`-map `k : X → Y` along the identity isometry. -/
def ChangeOfGroupHom.toGHom {X Y : GSpectrum.{w, u, v} 𝒰}
    (k : ChangeOfGroupHom (MonoidHom.id G) (MonoidHom.id G) LinearIsometry.id X.obj Y.obj) :
    X ⟶ Y :=
  ObjectProperty.homMk
    ⟨⟨fun V => (k.map V V (map_eq_self_of_forall_eq (fun _ => rfl) V.1).le).comp
        (ContinuousMap.id _ |>.prodMk (ContinuousMap.const _ (.some 0))),
      fun V => k.map_base V V _ _,
      fun V W h p => by
        obtain ⟨x, a⟩ := p
        induction a using OnePoint.rec with
        | infty =>
          show k.map W W _ (X.obj.structureMap V W h (x, ∞), .some 0) =
            Y.obj.structureMap V W h (k.map V V _ (x, .some 0), ∞)
          rw [X.obj.structureMap_infty, k.map_base, Y.obj.structureMap_infty]
        | coe c =>
          exact k.map_structureMap_zero V W V W h h (map_eq_self_of_forall_eq (fun _ => rfl) V.1)
            (map_eq_self_of_forall_eq (fun _ => rfl) W.1) x c c rfl⟩,
      fun V g x => k.map_act g V V _ x 0 0 (by
        simp only [ZeroMemClass.coe_zero, map_zero])⟩

section Functoriality

variable {β₁ : H →* G₁} {β₂ : H →* G₂} {j : U →ₗᵢ[ℝ] U'}

omit [TopologicalSpace H] in
/-- `1 ∘ k = k`: an `H`-map `k` along `j` followed by the identity is `k`. -/
theorem ChangeOfGroupHom.postcomp_id {X : GPrespectrum.{w, u, v} 𝒰₁}
    {Y : GSpectrum.{w, u', v} 𝒰₂} (k : ChangeOfGroupHom β₁ β₂ j X Y.obj) :
    k.postcomp (𝟙 Y) = k := rfl

omit [TopologicalSpace H] in
/-- `ψ ∘ (φ ∘ k) = (ψ ∘ φ) ∘ k` for an `H`-map `k` along `j` and `G₂`-maps `φ`, `ψ`. -/
theorem ChangeOfGroupHom.postcomp_comp {X : GPrespectrum.{w, u, v} 𝒰₁}
    {Y Y' Y'' : GSpectrum.{w, u', v} 𝒰₂} (k : ChangeOfGroupHom β₁ β₂ j X Y.obj) (φ : Y ⟶ Y')
    (ψ : Y' ⟶ Y'') : (k.postcomp φ).postcomp ψ = k.postcomp (φ ≫ ψ) := rfl

omit [TopologicalSpace H] in
/-- `k ∘ 1 = k`: the identity followed by an `H`-map `k` along `j` is `k`. -/
theorem ChangeOfGroupHom.precomp_id {X : GSpectrum.{w, u, v} 𝒰₁}
    {Y : GPrespectrum.{w, u', v} 𝒰₂} (k : ChangeOfGroupHom β₁ β₂ j X.obj Y) :
    ChangeOfGroupHom.precomp (𝟙 X) k = k := rfl

omit [TopologicalSpace H] in
/-- `(k ∘ ψ) ∘ φ = k ∘ (ψ ∘ φ)` for an `H`-map `k` along `j` and `G₁`-maps `φ`, `ψ`. -/
theorem ChangeOfGroupHom.precomp_comp {X X' X'' : GSpectrum.{w, u, v} 𝒰₁}
    {Y : GPrespectrum.{w, u', v} 𝒰₂} (φ : X'' ⟶ X') (ψ : X' ⟶ X)
    (k : ChangeOfGroupHom β₁ β₂ j X.obj Y) :
    ChangeOfGroupHom.precomp φ (ChangeOfGroupHom.precomp ψ k) =
      ChangeOfGroupHom.precomp (φ ≫ ψ) k := rfl

end Functoriality

end ChangeOfGroup

section Coherent

variable {ι : Type*} {Γ : ι → Type w} [∀ i, Group (Γ i)] [∀ i, TopologicalSpace (Γ i)]
  {Ū : ι → Type u} [∀ i, NormedAddCommGroup (Ū i)] [∀ i, InnerProductSpace ℝ (Ū i)]
  (𝔘 : CoherentUniverses Γ Ū)

/-- For `α : Γ i → Γ k`, `δ : Γ k → Γ i` in `𝒢` with `αδ = 1`, `j_δ ∘ j_α` is joined to the
identity `j_1 = 1` of `U_k` by a path of `Γ k`-isometries. -/
theorem CoherentUniverses.joinedIn_iso_comp_of_comp_eq_id {i k : ι} (α : Γ i →* Γ k)
    (δ : Γ k →* Γ i) (hα : α ∈ 𝔘.hom i k) (hδ : δ ∈ 𝔘.hom k i)
    (h₁ : α.comp δ = MonoidHom.id (Γ k)) :
    JoinedIn {f : LinearIsometrySpace (Ū k) (Ū k) |
        ∀ h u, f ((𝔘.gUniverse k).act h u) = (𝔘.gUniverse k).act h (f u)}
      ⟨LinearIsometry.id⟩ ⟨(𝔘.iso k i δ).comp (𝔘.iso i k α)⟩ := by
  have e : 𝔘.iso k k (α.comp δ) = LinearIsometry.id := by rw [h₁, 𝔘.iso_id]
  have h := 𝔘.iso_comp_joined k i k α δ hα hδ
  rw [e] at h
  refine h.mono fun f hf h u => ?_
  simpa only [← MonoidHom.comp_apply, h₁, MonoidHom.id_apply] using hf h u

/-- `j_α : α*U_k → U_i` carries `Γ k`-fixed vectors to `Γ i`-fixed vectors. -/
theorem CoherentUniverses.iso_fixed {i k : ι} (α : Γ i →* Γ k) (hα : α ∈ 𝔘.hom i k) (u : Ū k)
    (hu : ∀ g, (𝔘.gUniverse k).act g u = u) (h : Γ i) :
    (𝔘.gUniverse i).act h (𝔘.iso i k α u) = 𝔘.iso i k α u := by
  rw [← 𝔘.iso_act i k α hα h u, hu]

variable {𝔘}

end Coherent

section CoherentUnit

/-- The map on `π_n` induced by the identity map of a space is bijective. -/
theorem bijective_genLoop_map_of_eq_id {S : Type*} [TopologicalSpace S] (f : C(S, S))
    (hf : f = ContinuousMap.id S) (n : ℕ) (x : S) :
    Function.Bijective <| Quotient.map' (s₁ := GenLoop.Homotopic.setoid (Fin n) x)
      (s₂ := GenLoop.Homotopic.setoid (Fin n) (f x))
      (fun p => ⟨f.comp p.1, fun t ht => congrArg f (p.2 t ht)⟩)
      (fun _ _ ⟨F⟩ => ⟨F.compContinuousMap _⟩) := by
  subst hf
  refine ⟨fun a b hab => ?_, fun b => ?_⟩
  · induction a using Quotient.inductionOn'
    induction b using Quotient.inductionOn'
    exact hab
  · induction b using Quotient.inductionOn' with
    | h p => exact ⟨Quotient.mk'' p, rfl⟩

/-- A `G`-map `ζ : X → j*X` along an isometry `j` fixing every vector with
`ζ(x, 0) = x` is an equivalence: every fixed level map `x ↦ ζ(x, 0)` is the identity. -/
theorem ChangeOfGroupHom.isEquivalence_of_map_zero {X : GPrespectrum.{w, u, v} 𝒰}
    {j : U →ₗᵢ[ℝ] U} (ζ : ChangeOfGroupHom (MonoidHom.id G) (MonoidHom.id G) j X X)
    (hj : ∀ u, j u = u) (hζ : ∀ V h x, ζ.map V V h (x, .some 0) = x) : ζ.IsEquivalence := by
  intro K _ V W hW n x
  obtain rfl : V = W := Subtype.ext ((map_eq_self_of_forall_eq hj V.1).symm.trans hW)
  exact bijective_genLoop_map_of_eq_id _
    (ContinuousMap.ext fun y => Subtype.ext (hζ V hW.le y.1)) n x

variable {Γ : Type w} [Group Γ] [TopologicalSpace Γ] {Ū : Type u} [NormedAddCommGroup Ū]
  [InnerProductSpace ℝ Ū] {𝔘 : CoherentUniverses (fun _ : Unit => Γ) fun _ => Ū}

/-- On a one-object `𝒢` whose only morphism is the identity, every `j_α` is the identity
(`j_1 = 1`). -/
theorem CoherentUniverses.iso_apply_of_hom_eq_id (h𝔘 : ∀ α ∈ 𝔘.hom () (), α = MonoidHom.id Γ)
    (i k : Unit) (α : Γ →* Γ) (hα : α ∈ 𝔘.hom i k) (u : Ū) : 𝔘.iso i k α u = u := by
  cases i; cases k
  rw [h𝔘 α hα, 𝔘.iso_id, LinearIsometry.id_apply]

end CoherentUnit

section Finite

variable [Finite G] {A : IndexingSet U} {E : Prespectrum.{u, v} A}

/-- At a `G`-invariant level `V` the level maps `x ↦ ζ_g(x, 0)` are a (left) action of `G` on
`E_V`: `ζ_e(x, 0) = x`, `ζ_g(ζ_k(x, 0), 0) = ζ_{gk}(x, 0)`. -/
theorem FiniteGroupAction.exists_mulAction (ζ : FiniteGroupAction 𝒰 E) (V : A)
    (hV : ∀ g, V.1.map (𝒰.act g).toLinearIsometry.toLinearMap ≤ V.1) :
    ∃ _ : MulAction G (E.space V), ∀ g x, g • x = (ζ.zeta g).map V V (hV g) (x, .some 0) :=
  ⟨{ smul := fun g x => (ζ.zeta g).map V V (hV g) (x, .some 0)
     one_smul := fun x => (ζ.zeta_one V V (hV 1) le_rfl x 0 0 rfl).trans (E.structureMap_self V x)
     mul_smul := fun g k x => (ζ.zeta_mul g k V V V (hV k) (hV g) (hV (g * k)) x 0 0 0
      (by simp only [ZeroMemClass.coe_zero, map_zero, add_zero])).symm }, fun _ _ => rfl⟩

/-- At a `G`-invariant level `V` each `x ↦ ζ_g(x, 0)` is a bijection `E_V → E_V` (inverse
`x ↦ ζ_{g⁻¹}(x, 0)`). -/
theorem FiniteGroupAction.bijective_zeta (ζ : FiniteGroupAction 𝒰 E) (V : A)
    (hV : ∀ g, V.1.map (𝒰.act g).toLinearIsometry.toLinearMap ≤ V.1) (g : G) :
    Function.Bijective fun x => (ζ.zeta g).map V V (hV g) (x, .some 0) := by
  obtain ⟨_, h⟩ := ζ.exists_mulAction V hV
  rw [show (fun x => (ζ.zeta g).map V V (hV g) (x, .some 0)) = (g • · : E.space V → E.space V)
    from funext fun x => (h g x).symm]
  exact MulAction.bijective g

/-- On a universe with trivial `G`-action the structure maps (`ζ_g = i` for every `g`) are a
`G`-action on any prespectrum. -/
theorem FiniteGroupAction.nonempty_of_isTrivial (h𝒰 : 𝒰.IsTrivial) (E : Prespectrum.{u, v} A) :
    Nonempty (FiniteGroupAction 𝒰 E) := by
  have h : ∀ (g : G) (u : U), (𝒰.act g).toLinearIsometry u = u := h𝒰
  refine ⟨{ zeta := fun g => IsometryHom.ofStructureMaps E (𝒰.act g).toLinearIsometry (h g)
            zeta_one := fun V W _ _ x _ _ hab => ?_
            zeta_mul := fun g _ V W W' _ _ _ x a b c hc => ?_ }⟩
  · rw [IsometryHom.ofStructureMaps_map_some]
    exact congrArg (fun y => E.structureMap V W _ (x, .some y)) (Subtype.ext hab)
  · rw [IsometryHom.ofStructureMaps_map_some, IsometryHom.ofStructureMaps_map_some,
      IsometryHom.ofStructureMaps_map_some, E.structureMap_trans]
    exact congrArg (fun y => E.structureMap V W' _ (x, .some y))
      (Subtype.ext (show (a : U) + b = c by rw [hc]; exact congrArg (· + (b : U)) (h g a).symm))

end Finite

namespace ChangeOfGroupSanity

/-- `ℝ^∞`: the span of the standard basis vectors `eₙ` of `ℓ²(ℕ)`. -/
abbrev realInfty : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  Submodule.span ℝ (Set.range fun n : ℕ => lp.single 2 n (1 : ℝ))

/-- The standard basis vectors `eₙ` of `ℓ²(ℕ)` are orthonormal. -/
theorem orthonormal_single : Orthonormal ℝ fun n : ℕ => lp.single 2 n (1 : ℝ) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : i = j
  · subst h
    simp only [Pi.single_eq_same, inner_self_eq_norm_sq_to_K, norm_one, RCLike.ofReal_real_eq_id,
      id_eq, one_pow, ↓reduceIte]
  · simp only [ne_eq, h, not_false_eq_true, Pi.single_eq_of_ne, RCLike.inner_apply, conj_trivial,
      mul_one, ↓reduceIte]

/-- `ℝ^∞` has countably infinite dimension. -/
theorem isUniverse_realInfty : IsUniverse realInfty :=
  ⟨(rank_span orthonormal_single.linearIndependent).trans
    ((Cardinal.mk_range_eq _ orthonormal_single.linearIndependent.injective).trans
      Cardinal.mk_nat)⟩

/-- In a universe, every finite-dimensional inner-product space embeds isometrically orthogonally
to any finite-dimensional subspace. -/
theorem exists_isometry_orthogonal [IsUniverse U] (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (W : Submodule ℝ U) [FiniteDimensional ℝ W] :
    ∃ f : V →ₗᵢ[ℝ] U, ∀ v, f v ∈ Wᗮ := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hc : IsCompl W Wᗮ := Submodule.isCompl_orthogonal W
  have hr := Submodule.rank_sup_add_rank_inf_eq W Wᗮ
  rw [hc.sup_eq_top, hc.inf_eq_bot, rank_top, rank_bot, add_zero,
    IsUniverse.rank_eq_aleph0 (U := U)] at hr
  have hperp : (Module.finrank ℝ V : Cardinal) ≤ Module.rank ℝ Wᗮ := by
    by_contra h
    exact (Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 ℝ W)
      ((not_le.1 h).trans Cardinal.natCast_lt_aleph0)).ne hr.symm
  obtain ⟨s, hs, hli⟩ := le_rank_iff_exists_linearIndependent_finset.1 hperp
  have hS : Module.finrank ℝ (Submodule.span ℝ (s : Set Wᗮ)) = Module.finrank ℝ V := by
    rw [finrank_span_finset_eq_card hli, hs]
  let e : V ≃ₗᵢ[ℝ] Submodule.span ℝ (s : Set Wᗮ) := (stdOrthonormalBasis ℝ V).repr.trans
    ((stdOrthonormalBasis ℝ (Submodule.span ℝ (s : Set Wᗮ))).reindex (finCongr hS)).repr.symm
  exact ⟨Wᗮ.subtypeₗᵢ.comp ((Submodule.span ℝ (s : Set Wᗮ)).subtypeₗᵢ.comp e.toLinearIsometry),
    fun v => ((e v : Submodule.span ℝ (s : Set Wᗮ)) : Wᗮ).2⟩

/-- `ℝ^∞` with the trivial action of `G`. -/
def trivialUniverse (G : Type w) [Group G] [TopologicalSpace G] : GUniverse G realInfty where
  act := 1
  continuous_act _ := continuous_const
  isUniverse := isUniverse_realInfty
  exists_invariant_le W hW := ⟨W, hW, fun _ _ hv => hv, le_rfl⟩
  exists_fixed := ⟨⟨lp.single 2 0 1, Submodule.subset_span (Set.mem_range_self 0)⟩,
    fun h => orthonormal_single.ne_zero 0 (congrArg Subtype.val h), fun _ => rfl⟩
  exists_copy V W hV hW _ :=
    let ⟨f, hf⟩ := @exists_isometry_orthogonal _ _ _ isUniverse_realInfty V _ _ hV W hW
    ⟨f, fun _ v v' h => show f v' = f v from congrArg f (Subtype.ext h), hf⟩

/-- The one-point `G`-prespectrum: every `E_V` is a point. -/
def pointGPrespectrum (𝒰 : GUniverse G U) : GPrespectrum.{w, u, v} 𝒰 where
  space _ := PUnit
  base _ := PUnit.unit
  structureMap _ _ _ := ContinuousMap.const _ PUnit.unit
  structureMap_base _ _ _ _ := rfl
  structureMap_infty _ _ _ _ := rfl
  structureMap_self _ _ := rfl
  structureMap_trans _ _ _ _ _ _ _ _ := rfl
  act _ _ x := x
  continuous_act _ := continuous_snd
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  structureMap_act _ _ _ _ _ _ _ _ := rfl

/-- The one-point `G`-prespectrum is a `G`-spectrum: every `E_V → Ω^{W-V} E_W` is a homeomorphism
of points. -/
theorem isSpectrum_pointGPrespectrum (𝒰 : GUniverse G U) :
    GPrespectrum.IsSpectrum (pointGPrespectrum.{w, u, v} 𝒰) := by
  intro V W h
  have : Subsingleton (ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ))
      ((pointGPrespectrum.{w, u, v} 𝒰).base W)) :=
    ⟨fun f g => Subtype.ext (ContinuousMap.ext fun _ => rfl)⟩
  exact ⟨continuous_of_const fun _ _ => Subsingleton.elim _ _,
    fun s _ => Subsingleton.set_cases (p := IsOpen) isOpen_empty isOpen_univ _,
    ⟨fun _ _ _ => rfl, fun y => ⟨PUnit.unit, Subsingleton.elim _ _⟩⟩⟩

/-- The one-point `G`-spectrum. -/
def pointGSpectrum (𝒰 : GUniverse G U) : GSpectrum.{w, u, v} 𝒰 :=
  ⟨pointGPrespectrum 𝒰, isSpectrum_pointGPrespectrum 𝒰⟩

/-- The `G`-map from the one-point `G`-spectrum, onto the basepoints. -/
def fromPointGHom {𝒰 : GUniverse G U} (Y : GSpectrum.{w, u, v} 𝒰) : pointGSpectrum 𝒰 ⟶ Y :=
  ObjectProperty.homMk ⟨⟨fun V => ContinuousMap.const _ (Y.obj.base V), fun _ => rfl,
    fun V W h p => (Y.obj.structureMap_base V W h p.2).symm⟩,
    fun V _ _ => (Y.obj.act_base V _).symm⟩

/-- The one-point `G`-spectrum is initial: every `G`-map out of it is `fromPointGHom`. -/
theorem eq_fromPointGHom {𝒰 : GUniverse G U} (Y : GSpectrum.{w, u, v} 𝒰)
    (f : pointGSpectrum 𝒰 ⟶ Y) : f = fromPointGHom Y :=
  ObjectProperty.hom_ext _ (GPrespectrum.Hom.ext
    (Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun _ => f.hom.toHom.map_base V)))

/-- The `G`-map to the one-point `G`-spectrum. -/
def toPointGHom {𝒰 : GUniverse G U} (X : GSpectrum.{w, u, v} 𝒰) : X ⟶ pointGSpectrum 𝒰 :=
  ObjectProperty.homMk ⟨⟨fun _ => ContinuousMap.const _ PUnit.unit, fun _ => rfl,
    fun _ _ _ _ => rfl⟩, fun _ _ _ => rfl⟩

/-- The one-point `G`-spectrum is terminal: every `G`-map into it is `toPointGHom`. -/
theorem eq_toPointGHom {𝒰 : GUniverse G U} (X : GSpectrum.{w, u, v} 𝒰)
    (f : X ⟶ pointGSpectrum 𝒰) : f = toPointGHom X :=
  ObjectProperty.hom_ext _ (GPrespectrum.Hom.ext
    (Prespectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => rfl)))

/-- The constant homotopy between maps into the one-point prespectrum. -/
def pointHomotopy {A : IndexingSet U} {X Y : Prespectrum.{u, v} A} {f g : X ⟶ Y}
    (hY : ∀ V, Subsingleton (Y.space V)) : Prespectrum.Homotopy f g where
  map V := ContinuousMap.const _ (Y.base V)
  map_base _ _ := rfl
  map_structureMap V W h _ p := (Y.structureMap_base V W h p.2).symm
  map_zero V _ := Subsingleton.elim (h := hY V) _ _
  map_one V _ := Subsingleton.elim (h := hY V) _ _

/-- The homotopy, constant at the basepoint, between two maps out of a prespectrum whose
spaces are points. -/
def fromPointHomotopy {A : IndexingSet U} {X Y : Prespectrum.{u, v} A} {f g : X ⟶ Y}
    (hX : ∀ V, Subsingleton (X.space V)) : Prespectrum.Homotopy f g where
  map V := ContinuousMap.const _ (Y.base V)
  map_base _ _ := rfl
  map_structureMap V W h _ p := (Y.structureMap_base V W h p.2).symm
  map_zero V x :=
    ((congrArg (f.map V) (Subsingleton.elim (h := hX V) x (X.base V))).trans (f.map_base V)).symm
  map_one V x :=
    ((congrArg (g.map V) (Subsingleton.elim (h := hX V) x (X.base V))).trans (g.map_base V)).symm

section Point

variable {G₁ G₂ : Type w} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
  {𝒰₁ : GUniverse G₁ U} {𝒰₂ : GUniverse G₂ U'}

/-- The `H`-map along `j` between one-point `G`-prespectra. -/
def pointChangeOfGroupHom (β₁ : H →* G₁) (β₂ : H →* G₂) (j : U →ₗᵢ[ℝ] U') :
    ChangeOfGroupHom β₁ β₂ j (pointGPrespectrum.{w, u, v} 𝒰₁)
      (pointGPrespectrum.{w, u', v} 𝒰₂) where
  map _ _ _ := ContinuousMap.const _ PUnit.unit
  map_base _ _ _ _ := rfl
  map_infty _ _ _ _ := rfl
  map_right _ _ _ _ _ _ _ _ _ _ := rfl
  map_left _ _ _ _ _ _ _ _ _ _ := rfl
  map_act _ _ _ _ _ _ _ _ := rfl

/-- An `H`-map between one-point `G`-prespectra is an `H`-equivalence. -/
theorem pointChangeOfGroupHom_isEquivalence (β₁ : H →* G₁) (β₂ : H →* G₂) (j : U →ₗᵢ[ℝ] U') :
    (pointChangeOfGroupHom.{w, u, u', v} (𝒰₁ := 𝒰₁) (𝒰₂ := 𝒰₂) β₁ β₂ j).IsEquivalence := by
  intro K _ V W hW n x
  refine ⟨fun a b _ => ?_, fun b => ⟨Quotient.mk' GenLoop.const, ?_⟩⟩
  · induction a using Quotient.inductionOn'
    induction b using Quotient.inductionOn'
    exact congrArg _ (Subtype.ext (ContinuousMap.ext fun _ => Subtype.ext rfl))
  · induction b using Quotient.inductionOn'
    exact congrArg _ (Subtype.ext (ContinuousMap.ext fun _ => Subtype.ext rfl))

end Point

/-- `ℝ^∞` is a complete universe for the trivial group. -/
theorem isComplete_trivialUniverse_unit : (trivialUniverse Unit).IsComplete := by
  intro V _ _ _ ρ _
  obtain ⟨f, -⟩ := @exists_isometry_orthogonal _ _ _ isUniverse_realInfty V _ _ _ ⊥ _
  exact ⟨f, fun g v => by rw [show ρ g = 1 from by rw [Subsingleton.elim g 1, map_one]]; rfl⟩

/-- Degenerate: the coherent system on the one-object category of the trivial group. -/
def unitCoherentUniverses : CoherentUniverses (fun _ : Unit => Unit) fun _ => realInfty where
  hom _ _ := Set.univ
  id_mem _ := trivial
  comp_mem _ _ _ _ _ _ _ := trivial
  continuous_hom _ _ _ _ := continuous_of_discreteTopology
  gUniverse _ := trivialUniverse Unit
  isComplete _ := isComplete_trivialUniverse_unit
  iso _ _ _ := LinearIsometry.id
  iso_act _ _ _ _ _ _ := rfl
  iso_id _ := rfl
  iso_comp_joined _ _ _ _ _ _ _ := JoinedIn.refl fun _ _ => rfl

section CoherentRotation

/-- Continuity on `X × Y`, `X` locally compact, `Y` with the colimit topology of maps
`fᵢ : Yᵢ → Y` covering `Y`, is checked on each `X × Yᵢ`. -/
theorem continuous_prod_iSup_coh {ι : Type*} {Y₀ : ι → Type*} [T : ∀ i, TopologicalSpace (Y₀ i)]
    {Y X Z : Type*} [TopologicalSpace X] [LocallyCompactSpace X] (tZ : TopologicalSpace Z)
    (f : ∀ i, Y₀ i → Y) (hf : ∀ y, ∃ i p, f i p = y) (g : X → Y → Z)
    (hg : ∀ i, Continuous fun q : X × Y₀ i => g q.1 (f i q.2)) :
    @Continuous (X × Y) Z
      (@instTopologicalSpaceProd X Y _ (⨆ i, TopologicalSpace.coinduced (f i) (T i))) tZ
      fun q => g q.1 q.2 := by
  let tY : TopologicalSpace Y := ⨆ i, TopologicalSpace.coinduced (f i) (T i)
  have hs : ∀ y, Continuous fun x => g x y := fun y => by
    obtain ⟨i, p, rfl⟩ := hf y
    exact (hg i).comp (Continuous.prodMk continuous_id continuous_const)
  let G : Y → C(X, Z) := fun y => ⟨fun x => g x y, hs y⟩
  have hG : Continuous G := continuous_iSup_dom.2 fun i => continuous_coinduced_dom.2
    (ContinuousMap.continuous_of_continuous_uncurry _ ((hg i).comp continuous_swap))
  exact (ContinuousMap.continuous_uncurry_of_continuous ⟨G, hG⟩).comp continuous_swap

/-- A linear map out of a finite-dimensional space is continuous into the colimit topology: it
factors through its finite-dimensional range. -/
theorem continuous_colim_of_linear_coh {E X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Ψ : E →ₗ[ℝ] F) {G : X → E} (hG : Continuous G) :
    @Continuous X F _ (colimitTopology F) fun q => Ψ (G q) := by
  let W := LinearMap.range Ψ
  have hW : @Continuous W F _ (colimitTopology F) (↑) :=
    continuous_iSup_rng (i := ⟨W, inferInstance⟩) continuous_coinduced_rng
  exact @Continuous.comp X W F _ _ (colimitTopology F) _ _ hW
    (Ψ.rangeRestrict.continuous_of_finiteDimensional.comp hG)

/-- A family of linear isometries is continuous into `J(E, F)` when it is jointly continuous for
the colimit topologies. -/
theorem continuous_linearIsometrySpace_coh {E F X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [TopologicalSpace X]
    (G : X → LinearIsometrySpace E F)
    (h : @Continuous (X × E) F (@instTopologicalSpaceProd X E _ (colimitTopology E))
      (colimitTopology F) fun q => G q.1 q.2) : Continuous G :=
  continuous_induced_rng.2 (@ContinuousMap.continuous_of_continuous_uncurry _ _ _ _
    (colimitTopology _) (colimitTopology _) _ h)

variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- The quarter turn `(a, b) ↦ (-b, a)` of `Q ⊕ Q`. -/
def cohQuarterTurn : WithLp 2 (Q × Q) →ₗ[ℝ] WithLp 2 (Q × Q) where
  toFun y := WithLp.toLp 2 (-y.snd, y.fst)
  map_add' _ _ := EquivariantSanity.dbl_ext (neg_add _ _) rfl
  map_smul' c _ := EquivariantSanity.dbl_ext (smul_neg c _).symm rfl

theorem inner_cohQuarterTurn (y : WithLp 2 (Q × Q)) : inner ℝ y (cohQuarterTurn y) = 0 := by
  rw [WithLp.prod_inner_apply]
  change inner ℝ y.fst (-y.snd) + inner ℝ y.snd y.fst = 0
  rw [inner_neg_right, real_inner_comm]
  ring

theorem norm_cohQuarterTurn (y : WithLp 2 (Q × Q)) : ‖cohQuarterTurn y‖ = ‖y‖ := by
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
  change √(‖-y.snd‖ ^ 2 + ‖y.fst‖ ^ 2) = _
  rw [norm_neg, add_comm]

/-- The rotation `R_θ = cos θ + sin θ J` of `Q ⊕ Q`, `J` the quarter turn. -/
def cohRotLin (θ : ℝ) : WithLp 2 (Q × Q) →ₗ[ℝ] WithLp 2 (Q × Q) :=
  Real.cos θ • LinearMap.id + Real.sin θ • cohQuarterTurn

theorem cohRotLin_apply (θ : ℝ) (u : WithLp 2 (Q × Q)) :
    cohRotLin θ u = Real.cos θ • u + Real.sin θ • cohQuarterTurn u := rfl

theorem norm_cohRotLin (θ : ℝ) (u : WithLp 2 (Q × Q)) : ‖cohRotLin θ u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [cohRotLin_apply, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, inner_cohQuarterTurn, norm_cohQuarterTurn, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  linear_combination (‖u‖ ^ 2) * Real.cos_sq_add_sin_sq θ

/-- `R_θ` as a point of `J(Q ⊕ Q, Q ⊕ Q)`. -/
def cohRotIso (θ : ℝ) : LinearIsometrySpace (WithLp 2 (Q × Q)) (WithLp 2 (Q × Q)) :=
  ⟨⟨cohRotLin θ, norm_cohRotLin θ⟩⟩

/-- `x ↦ R_{φ(x)}` is continuous into `J(Q ⊕ Q, Q ⊕ Q)` for `φ` continuous, `X` locally
compact. -/
theorem continuous_cohRotIso {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] {φ : X → ℝ}
    (hφ : Continuous φ) : Continuous fun x => cohRotIso (Q := Q) (φ x) := by
  refine continuous_linearIsometrySpace_coh _ ?_
  refine continuous_prod_iSup_coh (colimitTopology _)
    (fun V : {V : Submodule ℝ (WithLp 2 (Q × Q)) // FiniteDimensional ℝ V} =>
      ((↑) : V.1 → WithLp 2 (Q × Q)))
    (fun x => ⟨⟨ℝ ∙ x, inferInstance⟩, ⟨x, Submodule.mem_span_singleton_self x⟩, rfl⟩)
    (fun q x => cohRotIso (φ q) x) fun V => ?_
  have := V.2
  let Ψ : V.1 × V.1 →ₗ[ℝ] WithLp 2 (Q × Q) :=
    V.1.subtype ∘ₗ LinearMap.fst ℝ _ _ + cohQuarterTurn ∘ₗ V.1.subtype ∘ₗ LinearMap.snd ℝ _ _
  have e : (fun q : X × V.1 => cohRotIso (Q := Q) (φ q.1) (q.2 : _)) =
      fun q => Ψ (Real.cos (φ q.1) • q.2, Real.sin (φ q.1) • q.2) :=
    funext fun q => by
      simp only [Ψ, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, Submodule.coe_subtype, Submodule.coe_smul,
        map_smul]
      rfl
  rw [e]
  have hφ' : Continuous fun q : X × V.1 => φ q.1 := hφ.comp continuous_fst
  exact continuous_colim_of_linear_coh Ψ
    (((Real.continuous_cos.comp hφ').smul continuous_snd).prodMk
      ((Real.continuous_sin.comp hφ').smul continuous_snd))

/-- `R_0 = 1` and `R_π = -1` are joined in `J(Q ⊕ Q, Q ⊕ Q)` by `t ↦ R_{πt}`. -/
theorem joined_cohRotIso_zero_pi :
    Joined (⟨LinearIsometry.id⟩ : LinearIsometrySpace (WithLp 2 (Q × Q)) (WithLp 2 (Q × Q)))
      ⟨(cohRotIso Real.pi).toLinearIsometry⟩ :=
  ⟨{ toFun := fun t => cohRotIso (Real.pi * t)
     continuous_toFun := continuous_cohRotIso (continuous_const.mul continuous_subtype_val)
     source' := congrArg LinearIsometrySpace.mk (LinearIsometry.ext fun u => by
       change cohRotLin (Real.pi * ((0 : unitInterval) : ℝ)) u = u
       rw [Set.Icc.coe_zero, mul_zero, cohRotLin_apply, Real.cos_zero, Real.sin_zero,
         one_smul, zero_smul, add_zero])
     target' := by rw [Set.Icc.coe_one, mul_one] }⟩

/-- `ℝ^∞ ⊕ ℝ^∞`. -/
abbrev CohPair : Type :=
  WithLp 2 (↥EquivariantSanity.realInfty × ↥EquivariantSanity.realInfty)

/-- `ℝ^∞ ⊕ ℝ^∞` as a universe for the trivial group. -/
def cohUnitUniverse : GUniverse Unit CohPair where
  act := 1
  continuous_act _ := continuous_const
  isUniverse := EquivariantSanity.signRealUniverse.isUniverse
  exists_invariant_le W hW := ⟨W, hW, fun _ _ hv => hv, le_rfl⟩
  exists_fixed :=
    let ⟨u, hu, _⟩ := EquivariantSanity.signRealUniverse.exists_fixed
    ⟨u, hu, fun _ => rfl⟩
  exists_copy V W hV hW _ :=
    let ⟨f, hf⟩ := @exists_isometry_orthogonal _ _ _
      EquivariantSanity.signRealUniverse.isUniverse V _ _ hV W hW
    ⟨f, fun _ v v' h => show f v' = f v from congrArg f (Subtype.ext h), hf⟩

/-- `j_{false, true} = R_π = -1`; every other `j` is the identity. -/
def cohIso : Bool → Bool → (CohPair →ₗᵢ[ℝ] CohPair)
  | false, true => (cohRotIso Real.pi).toLinearIsometry
  | _, _ => LinearIsometry.id

/-- The coherent system on `𝒢 = {e, e}` (two copies of the trivial group, all homomorphisms) with
`U = ℝ^∞ ⊕ ℝ^∞` and `j_{false, true} = -1`: `j_{true, false} ∘ j_{false, true} = -1` is joined to
`j_1 = 1` by rotations, not equal to it. -/
def rotationCoherentUniverses : CoherentUniverses (fun _ : Bool => Unit) fun _ => CohPair where
  hom _ _ := Set.univ
  id_mem _ := trivial
  comp_mem _ _ _ _ _ _ _ := trivial
  continuous_hom _ _ _ _ := continuous_of_discreteTopology
  gUniverse _ := cohUnitUniverse
  isComplete _ := EquivariantSanity.isComplete_of_unit _
  iso i k _ := cohIso i k
  iso_act _ _ _ _ _ _ := rfl
  iso_id i := by cases i <;> rfl
  iso_comp_joined i k l _ _ _ _ := by
    refine JoinedIn.mono (joinedIn_univ.2 ?_) fun _ _ _ _ => rfl
    cases i <;> cases k <;> cases l <;>
      simp only [cohIso, LinearIsometry.id_comp, LinearIsometry.comp_id] <;>
      first
        | exact Joined.refl _
        | exact joined_cohRotIso_zero_pi

end CoherentRotation

section SignLines

variable {P : Type u} [NormedAddCommGroup P] [InnerProductSpace ℝ P] (b : ℕ → P)

/-- The vector spanning the `i`-th copy of the `k`-th type of `P ⊕ P^σ`: `(bᵢ, 0)` (trivial,
`k = 0`), `(0, bᵢ)` (sign, `k = 1`), `0` for `k ≥ 2`. -/
def signLineVec : ℕ → ℕ → WithLp 2 (P × P)
  | 0, i => WithLp.toLp 2 (b i, 0)
  | 1, i => WithLp.toLp 2 (0, b i)
  | _ + 2, _ => 0

/-- The decomposition of `P ⊕ P^σ` by type `k` (`0` trivial, `1` sign) and copy `i`, the lines
through `(bᵢ, 0)` and `(0, bᵢ)`. -/
def signLines (k i : ℕ) : Submodule ℝ (WithLp 2 (P × P)) :=
  ℝ ∙ signLineVec b k i

variable {b}

/-- Distinct lines are orthogonal. -/
theorem inner_signLineVec (hb : Orthonormal ℝ b) {k i k' j : ℕ} (h : (k, i) ≠ (k', j)) :
    inner ℝ (signLineVec b k i) (signLineVec b k' j) = 0 := by
  have hb' := orthonormal_iff_ite.1 hb
  rcases k with _ | _ | k <;> rcases k' with _ | _ | k' <;>
    simp_all only [ne_eq, Prod.mk.injEq, true_and, false_and, and_false, and_self, not_and,
      not_false_eq_true, zero_add, add_zero, zero_ne_one, one_ne_zero, OfNat.ofNat_ne_zero,
      Nat.right_eq_add, Nat.add_eq_right, Nat.add_eq_zero_iff, Nat.add_right_cancel_iff,
      signLineVec, WithLp.prod_inner_apply, ↓reduceIte, inner_self_eq_norm_sq_to_K, norm_zero,
      RCLike.ofReal_real_eq_id, id_eq, zero_pow, inner_zero_left, inner_zero_right]

/-- The lines form an orthogonal family. -/
theorem orthogonalFamily_signLines (hb : Orthonormal ℝ b) :
    OrthogonalFamily ℝ (fun p : ℕ × ℕ => signLines b p.1 p.2)
      fun p => (signLines b p.1 p.2).subtypeₗᵢ :=
  orthogonalFamily_iff_pairwise.2 fun p q hpq => Submodule.isOrtho_span.2 fun u hu v hv => by
    rw [Set.mem_singleton_iff.1 hu, Set.mem_singleton_iff.1 hv]
    exact inner_signLineVec hb hpq

/-- There are two types, trivial and sign. -/
theorem signLines_eq_bot (k i : ℕ) (hk : 2 ≤ k) : signLines b k i = ⊥ := by
  rcases k with _ | _ | k
  · omega
  · omega
  · exact Submodule.span_singleton_eq_bot.2 rfl

/-- The lines span `P ⊕ P^σ` when the `bᵢ` span `P`. -/
theorem iSup_signLines (hb : Submodule.span ℝ (Set.range b) = ⊤) :
    ⨆ p : ℕ × ℕ, signLines b p.1 p.2 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have h1 : ∀ a : P, WithLp.toLp 2 (a, 0) ∈ ⨆ p : ℕ × ℕ, signLines b p.1 p.2 := by
    intro a
    have ha : a ∈ Submodule.span ℝ (Set.range b) := hb ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact Submodule.mem_iSup_of_mem (0, i) (Submodule.mem_span_singleton_self _)
    | zero =>
      convert zero_mem (⨆ p : ℕ × ℕ, signLines b p.1 p.2) using 1
      exact EquivariantSanity.dbl_ext (by simp only [WithLp.toLp_fst, WithLp.zero_fst])
        (by simp only [WithLp.toLp_snd, WithLp.zero_snd])
    | add y z _ _ hy hz =>
      convert add_mem hy hz using 1
      exact EquivariantSanity.dbl_ext (by simp only [WithLp.toLp_fst, WithLp.add_fst])
        (by simp only [WithLp.toLp_snd, WithLp.add_snd, add_zero])
    | smul c y _ hy =>
      convert Submodule.smul_mem _ c hy using 1
      exact EquivariantSanity.dbl_ext (by simp only [WithLp.toLp_fst, WithLp.smul_fst])
        (by simp only [WithLp.toLp_snd, WithLp.smul_snd, smul_zero])
  have h2 : ∀ a : P, WithLp.toLp 2 (0, a) ∈ ⨆ p : ℕ × ℕ, signLines b p.1 p.2 := by
    intro a
    have ha : a ∈ Submodule.span ℝ (Set.range b) := hb ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact Submodule.mem_iSup_of_mem (1, i) (Submodule.mem_span_singleton_self _)
    | zero =>
      convert zero_mem (⨆ p : ℕ × ℕ, signLines b p.1 p.2) using 1
      exact EquivariantSanity.dbl_ext (by simp only [WithLp.toLp_fst, WithLp.zero_fst])
        (by simp only [WithLp.toLp_snd, WithLp.zero_snd])
    | add y z _ _ hy hz =>
      convert add_mem hy hz using 1
      exact EquivariantSanity.dbl_ext (by simp only [WithLp.toLp_fst, WithLp.add_fst, add_zero])
        (by simp only [WithLp.toLp_snd, WithLp.add_snd])
    | smul c y _ hy =>
      convert Submodule.smul_mem _ c hy using 1
      exact EquivariantSanity.dbl_ext
        (by simp only [WithLp.toLp_fst, WithLp.smul_fst, smul_zero])
        (by simp only [WithLp.toLp_snd, WithLp.smul_snd])
  convert add_mem (h1 x.fst) (h2 x.snd) using 1
  exact EquivariantSanity.dbl_ext (by simp only [WithLp.add_fst, WithLp.toLp_fst, add_zero])
    (by simp only [WithLp.add_snd, WithLp.toLp_snd, zero_add])

/-- Each line is `ℤˣ`-invariant. -/
theorem signLines_invariant (g : ℤˣ) (k i : ℕ) :
    ∀ v ∈ signLines b k i, EquivariantSanity.signAct g v ∈ signLines b k i := by
  intro v hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  rw [map_smul]
  refine Submodule.smul_mem _ c ?_
  rcases k with _ | _ | k
  · rw [show EquivariantSanity.signAct g (signLineVec b 0 i) = signLineVec b 0 i from
      EquivariantSanity.dbl_ext (EquivariantSanity.signAct_fst g _)
        (by
          rw [EquivariantSanity.signAct_snd]
          simp only [signLineVec, WithLp.toLp_snd, smul_zero])]
    exact Submodule.mem_span_singleton_self _
  · rw [show EquivariantSanity.signAct g (signLineVec b 1 i) =
        ((g : ℤ) : ℝ) • signLineVec b 1 i from
      EquivariantSanity.dbl_ext
        (by
          rw [EquivariantSanity.signAct_fst]
          simp only [signLineVec, WithLp.toLp_fst, WithLp.smul_fst, smul_zero])
        (by
          rw [EquivariantSanity.signAct_snd]
          simp only [signLineVec, WithLp.toLp_snd, WithLp.smul_snd])]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · simp only [signLineVec, map_zero, zero_mem]

end SignLines

/-- The `i`-th standard basis vector of `ℝ^∞`. -/
def basisVec (i : ℕ) : ↥EquivariantSanity.realInfty :=
  ⟨lp.single 2 i 1, Submodule.subset_span (Set.mem_range_self i)⟩

/-- The `eᵢ` are orthonormal in `ℝ^∞`. -/
theorem orthonormal_basisVec : Orthonormal ℝ basisVec :=
  orthonormal_iff_ite.2 fun i j => by
    rw [Submodule.coe_inner]
    exact orthonormal_iff_ite.1 EquivariantSanity.orthonormal_single i j

/-- The `eᵢ` span `ℝ^∞`. -/
theorem span_basisVec : Submodule.span ℝ (Set.range basisVec) = ⊤ := by
  convert Submodule.span_span_coe_preimage (R := ℝ)
    (s := Set.range fun n : ℕ => lp.single 2 n (1 : ℝ)) using 2
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Subtype.ext hi⟩

end ChangeOfGroupSanity

/-- There is a coherent system on two trivial groups with `j_δ ∘ j_α = -1` for the mutually
inverse `α, δ`, although `αδ = 1` and `j_1 = 1`: `j_δ ∘ j_α` is not the identity (it is joined to
it by rotations). -/
theorem CoherentUniverses.exists_iso_comp_ne_id :
    ∃ (P : Type) (_ : NormedAddCommGroup P) (_ : InnerProductSpace ℝ P)
      (𝔘 : CoherentUniverses (fun _ : Bool => Unit) fun _ => P),
      MonoidHom.id Unit ∈ 𝔘.hom true false ∧ MonoidHom.id Unit ∈ 𝔘.hom false true ∧
        (𝔘.iso true false (MonoidHom.id Unit)).comp (𝔘.iso false true (MonoidHom.id Unit)) ≠
          LinearIsometry.id := by
  refine ⟨_, _, _, ChangeOfGroupSanity.rotationCoherentUniverses, trivial, trivial, fun h => ?_⟩
  obtain ⟨u, hu, -⟩ := EquivariantSanity.signRealUniverse.exists_fixed
  have e := congrArg (fun F : ChangeOfGroupSanity.CohPair →ₗᵢ[ℝ] ChangeOfGroupSanity.CohPair =>
    F u) h
  simp only [ChangeOfGroupSanity.rotationCoherentUniverses, ChangeOfGroupSanity.cohIso,
    LinearIsometry.id_comp, LinearIsometry.id_apply, ChangeOfGroupSanity.cohRotIso] at e
  rw [LinearIsometry.coe_mk, ChangeOfGroupSanity.cohRotLin_apply, Real.cos_pi, Real.sin_pi,
    zero_smul, add_zero, neg_one_smul, neg_eq_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at e
  exact hu (e.resolve_left two_ne_zero)

/-- `Z` contains a `ℤˣ`-linear isometry for `U = U' = ℝ^∞ ⊕ (ℝ^∞)^σ` decomposed by type (trivial,
sign) and copy (the lines `(eᵢ, 0)`, `(0, eᵢ)`), where `J(U, U')` contains the identity. With a single index, with
sign lines at odd positions in `U` and at positions `2^m` in `U'`, `Z` has no `ℤˣ`-linear
isometry. -/
theorem LinearIsometrySpace.exists_conj_eq_mem_bounded_signLines :
    ∃ f ∈ bounded (ChangeOfGroupSanity.signLines ChangeOfGroupSanity.basisVec)
      (ChangeOfGroupSanity.signLines ChangeOfGroupSanity.basisVec),
      ∀ g, EquivariantSanity.signRealUniverse.conj EquivariantSanity.signRealUniverse g f = f :=
  exists_conj_eq_mem_bounded (𝒰 := EquivariantSanity.signRealUniverse)
    EquivariantSanity.signRealUniverse _ _
    (ChangeOfGroupSanity.orthogonalFamily_signLines ChangeOfGroupSanity.orthonormal_basisVec)
    (ChangeOfGroupSanity.iSup_signLines ChangeOfGroupSanity.span_basisVec)
    (ChangeOfGroupSanity.orthogonalFamily_signLines ChangeOfGroupSanity.orthonormal_basisVec)
    ChangeOfGroupSanity.signLines_invariant 2 1 ChangeOfGroupSanity.signLines_eq_bot id
    (Set.injOn_id _) (fun _ hk => Nat.lt_succ_iff.1 hk)
    fun _ _ _ => ⟨LinearIsometry.id, fun _ _ => rfl⟩

namespace ChangeOfGroupSanity.Models

open RotationModel

section Sphere

variable {G G' : Type w} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Group G']
  [TopologicalSpace G'] [DiscreteTopology G'] {U U' : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] [NormedAddCommGroup U'] [InnerProductSpace ℝ U']

/-- The map `f_*S_U → S_{U'}` along an isometry `f`: `k_{V,W}(x, a) = f x + a`. -/
def sphereIsometryHom (𝒰 : GUniverse G U) (𝒰' : GUniverse G' U') (f : U →ₗᵢ[ℝ] U') :
    IsometryHom f (EquivariantSanity.sphereGPrespectrum 𝒰).toPrespectrum
      (EquivariantSanity.sphereGPrespectrum 𝒰').toPrespectrum where
  map V W h :=
    have := W.2.1
    have := V.2.1
    EquivariantSanity.twistSphereMap (f := f) W.1 V.1 h
  map_base _ _ _ _ := rfl
  map_infty _ _ _ x := by induction x using OnePoint.rec <;> rfl
  map_right V W W' h hW x a b c hc := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe y =>
      refine congrArg OnePoint.some (Subtype.ext ?_)
      change f y + a + b = f y + c
      rw [hc, add_assoc]
  map_left V V' W hV h' x c a b hb := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe y =>
      refine congrArg OnePoint.some (Subtype.ext ?_)
      change f (y + c) + a = f y + b
      rw [hb, map_add, add_assoc]

/-- `k_{V,W}(x, a) = f x + a` on finite points. -/
theorem sphereIsometryHom_map_coe (𝒰 : GUniverse G U) (𝒰' : GUniverse G' U')
    (f : U →ₗᵢ[ℝ] U') (V : 𝒰.indexingSet) (W : 𝒰'.indexingSet) (h) (y : ↥V.1)
    (a : ↥(W.1 ⊓ (V.1.map f.toLinearMap)ᗮ)) :
    (sphereIsometryHom 𝒰 𝒰' f).map V W h (.some y, .some a) =
      .some ⟨f y + a, add_mem (h (Submodule.mem_map_of_mem y.2)) a.2.1⟩ := rfl

end Sphere

section ChangeOfGroupSphere

variable {H G₁ G₂ : Type w} [Group H] [Group G₁] [TopologicalSpace G₁] [DiscreteTopology G₁]
  [Group G₂] [TopologicalSpace G₂] [DiscreteTopology G₂] {U U' : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] [NormedAddCommGroup U'] [InnerProductSpace ℝ U']

/-- The `H`-map `β₁*S_U → j*S_{U'}` along an `H`-isometry `j`: `k_{V,W}(x, a) = j x + a`. -/
def sphereChangeOfGroupHom (𝒰₁ : GUniverse G₁ U) (𝒰₂ : GUniverse G₂ U') (β₁ : H →* G₁)
    (β₂ : H →* G₂) (j : U →ₗᵢ[ℝ] U') (hj : ∀ h u, j (𝒰₁.act (β₁ h) u) = 𝒰₂.act (β₂ h) (j u)) :
    ChangeOfGroupHom β₁ β₂ j (EquivariantSanity.sphereGPrespectrum 𝒰₁)
      (EquivariantSanity.sphereGPrespectrum 𝒰₂) where
  toIsometryHom := sphereIsometryHom 𝒰₁ 𝒰₂ j
  map_act h V W hW x a b hb := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe y =>
      refine congrArg OnePoint.some (Subtype.ext ?_)
      change j (𝒰₁.act (β₁ h) y) + b = 𝒰₂.act (β₂ h) (j y + a)
      rw [hb, map_add, hj]

end ChangeOfGroupSphere

/-- The action of a finite `G` on the sphere prespectrum: `ζ_g(x, a) = g x + a`. -/
def sphereFiniteGroupAction {G : Type w} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [Finite G] {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (𝒰 : GUniverse G U) :
    FiniteGroupAction 𝒰 (EquivariantSanity.sphereGPrespectrum 𝒰).toPrespectrum where
  zeta g := sphereIsometryHom 𝒰 𝒰 (𝒰.act g).toLinearIsometry
  zeta_one V W h h' x a b hab := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe y =>
      refine congrArg OnePoint.some (Subtype.ext ?_)
      change 𝒰.act 1 y + a = y + b
      rw [hab]
      exact congrArg (· + (b : U)) (by simp)
  zeta_mul g k V W W' h h' h'' x a b c hc := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe y =>
      refine congrArg OnePoint.some (Subtype.ext ?_)
      change 𝒰.act g (𝒰.act k y + a) + b = 𝒰.act (g * k) y + c
      rw [hc, map_mul, map_add, add_assoc]
      rfl

/-- The sphere `ℤˣ`-prespectrum `S` on `ℝ^∞ ⊕ (ℝ^∞)^σ`. -/
abbrev signSphere : GPrespectrum.{0, 0, 0} EquivariantSanity.signRealUniverse :=
  EquivariantSanity.sphereGPrespectrum EquivariantSanity.signRealUniverse

/-- The vector `σ`-line generator `(0, e₀)` of `ℝ^∞ ⊕ (ℝ^∞)^σ`, `-1` acting on it by `-1`. -/
def signVec : WithLp 2 (↥EquivariantSanity.realInfty × ↥EquivariantSanity.realInfty) :=
  WithLp.toLp 2 (0, EquivariantSanity.basisZero)

/-- `-1` acts on `(0, e₀)` by `-1`. -/
theorem act_neg_one_signVec : EquivariantSanity.signRealUniverse.act (-1) signVec = -signVec :=
  EquivariantSanity.dbl_ext
    (by
      change (EquivariantSanity.signAct (-1) signVec).fst = _
      rw [EquivariantSanity.signAct_fst]; simp [signVec])
    (by
      change (EquivariantSanity.signAct (-1) signVec).snd = _
      rw [EquivariantSanity.signAct_snd]; simp [signVec])

/-- `e₀ ≠ -e₀` in `ℝ^∞`. -/
theorem basisZero_ne_neg : EquivariantSanity.basisZero ≠ -EquivariantSanity.basisZero := fun h2 =>
  EquivariantSanity.basisZero_ne_zero (by
    have h3 : (2 : ℝ) • EquivariantSanity.basisZero = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h2]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero)

/-- `(0, e₀) ≠ -(0, e₀)`. -/
theorem signVec_ne_neg : signVec ≠ -signVec := fun h =>
  basisZero_ne_neg (congrArg (fun z => z.snd) h)

/-- The sign line `ℝ (0, e₀)`, a `ℤˣ`-invariant indexing space of `ℝ^∞ ⊕ (ℝ^∞)^σ`. -/
def signLine : EquivariantSanity.signRealUniverse.indexingSet :=
  ⟨ℝ ∙ signVec, inferInstance, fun g v hv => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [map_smul]
    refine Submodule.smul_mem _ c ?_
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [map_one]; exact Submodule.mem_span_singleton_self _
    · rw [act_neg_one_signVec]; exact neg_mem (Submodule.mem_span_singleton_self _)⟩

/-- `(0, e₀)` as a point of the sign line. -/
def signPt : ↥signLine.1 := ⟨signVec, Submodule.mem_span_singleton_self _⟩

/-- `ζ_{-1} : σ_*S → S` along the reflection `σ = -1 : (x, y) ↦ (x, -y)` of `ℝ^∞ ⊕ (ℝ^∞)^σ`,
`k_{V,W}(x, a) = σ x + a` on `S^V ∧ S^{W-σV}`, `S` the sphere `ℤˣ`-prespectrum `V ↦ S^V`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Remarks II.4.15(iii), p. 83
(pdf p. 47), where maps along an isometry are built from such structure maps. -/
def signFlipIsometryHom :
    IsometryHom (EquivariantSanity.signRealUniverse.act (-1)).toLinearIsometry
      signSphere.toPrespectrum signSphere.toPrespectrum :=
  sphereIsometryHom _ _ _

/-- On the sign line `σ x + 0 = -x` for `x = (0, e₀)`. -/
theorem signFlip_signPt (h) :
    signFlipIsometryHom.map signLine signLine h (.some signPt, .some 0) =
      .some ⟨-signVec, neg_mem signPt.2⟩ := by
  refine congrArg OnePoint.some (Subtype.ext ?_)
  change EquivariantSanity.signRealUniverse.act (-1) signVec + 0 = -signVec
  rw [add_zero, act_neg_one_signVec]

/-- Separation: at the sign line, `x ↦ k(x, 0)` moves the finite point `(0, e₀)` to another
finite point, so `signFlipIsometryHom` is neither the structure maps (`IsometryHom.ofStructureMaps`,
`k(x, 0) = x`) nor constant at the basepoint (`sphereConstChangeOfGroupHom`). -/
theorem signFlipIsometryHom_separates (h) :
    signFlipIsometryHom.map signLine signLine h (.some signPt, .some 0) ≠ .some signPt ∧
      signFlipIsometryHom.map signLine signLine h (.some signPt, .some 0) ≠ ∞ := by
  rw [signFlip_signPt]
  exact ⟨fun e => signVec_ne_neg (congrArg Subtype.val (OnePoint.coe_injective e)).symm,
    OnePoint.coe_ne_infty _⟩

/-- The `ℤˣ`-map `σ_*S → S` along the `ℤˣ`-linear reflection `σ = -1` of `ℝ^∞ ⊕ (ℝ^∞)^σ`,
`β₁ = β₂ = id` (no change of group at this term): `k_{V,W}(x, a) = σ x + a` (`ℤˣ` is abelian, so
`σ` is a `ℤˣ`-isometry).
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §II.8 (pdf p. 58), on maps
of spectra along a change of groups. -/
def signFlipChangeOfGroupHom :
    ChangeOfGroupHom (MonoidHom.id ℤˣ) (MonoidHom.id ℤˣ)
      (EquivariantSanity.signRealUniverse.act (-1)).toLinearIsometry signSphere signSphere :=
  sphereChangeOfGroupHom _ _ _ _ _ fun h u => by
    change (EquivariantSanity.signRealUniverse.act (-1) *
      EquivariantSanity.signRealUniverse.act h) u =
      (EquivariantSanity.signRealUniverse.act h * EquivariantSanity.signRealUniverse.act (-1)) u
    rw [← map_mul, ← map_mul, mul_comm]

/-- The indexing space `signLine` is carried into itself by every `g : ℤˣ` (its invariance), so
the hypotheses on `signLine` in the statements above and below are inhabited. -/
theorem signLine_map_le (g : ℤˣ) : signLine.1.map
    (EquivariantSanity.signRealUniverse.act g).toLinearIsometry.toLinearMap ≤ signLine.1 :=
  Submodule.map_le_iff_le_comap.2 fun v hv => signLine.2.2 g v hv

/-- `-1` moves `(0, e₀)` on `S^{σ-line}` (a fact on `signSphere`); the second clause is the field
`map_act` at `h = -1`; the third and fourth are at the term: `k(-(0, e₀), 0) = (0, e₀)` and
`k((0, e₀), 0) ≠ ∞`, both false for the map constant at the basepoint
(`sphereConstChangeOfGroupHom`). -/
theorem signFlipChangeOfGroupHom_act_signPt (h : signLine.1.map
      (EquivariantSanity.signRealUniverse.act (-1)).toLinearIsometry.toLinearMap ≤ signLine.1) :
    signSphere.act signLine (-1) (.some signPt) ≠ .some signPt ∧
      signFlipChangeOfGroupHom.map signLine signLine h
        (signSphere.act signLine (-1) (.some signPt), .some 0) =
        signSphere.act signLine (-1) (signFlipChangeOfGroupHom.map signLine signLine h
          (.some signPt, .some 0)) ∧
      signFlipChangeOfGroupHom.map signLine signLine h
        (signSphere.act signLine (-1) (.some signPt), .some 0) = .some signPt ∧
      signFlipChangeOfGroupHom.map signLine signLine h (.some signPt, .some 0) ≠ ∞ := by
  refine ⟨fun e => signVec_ne_neg ?_, signFlipChangeOfGroupHom.map_act (-1) _ _ _ _ 0 0
    (by simp), congrArg OnePoint.some (Subtype.ext ?_), OnePoint.coe_ne_infty _⟩
  · have := congrArg Subtype.val (OnePoint.coe_injective e)
    change EquivariantSanity.signRealUniverse.act (-1) signVec = signVec at this
    rw [act_neg_one_signVec] at this
    exact this.symm
  · change EquivariantSanity.signRealUniverse.act (-1)
      (EquivariantSanity.signRealUniverse.act (-1) signVec) + 0 = signVec
    rw [add_zero, act_neg_one_signVec, map_neg, act_neg_one_signVec, neg_neg]

/-- The action `ζ_g(x, a) = g x + a` of `ℤˣ` on the sphere prespectrum `V ↦ S^V` indexed on
`ℝ^∞ ⊕ (ℝ^∞)^σ`; `ζ_{-1}` is the reflection `σ` on the sign line.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Remarks II.4.15(iii), p. 83
(pdf p. 47), on actions of a finite group on a prespectrum. -/
def signSphereAction :
    FiniteGroupAction EquivariantSanity.signRealUniverse signSphere.toPrespectrum :=
  sphereFiniteGroupAction _

/-- At the term: on the sign line `x ↦ ζ_{-1}(x, 0)` is a bijection
(`FiniteGroupAction.bijective_zeta`, true of every action), and `ζ_{-1}` moves `(0, e₀)`: the
universe is not trivial, unlike the degenerate `FiniteGroupAction.nonempty_of_isTrivial`. -/
theorem signSphereAction_signLine (hV : ∀ g, signLine.1.map
      (EquivariantSanity.signRealUniverse.act g).toLinearIsometry.toLinearMap ≤ signLine.1) :
    Function.Bijective (fun x => (signSphereAction.zeta (-1)).map signLine signLine (hV (-1))
      (x, .some 0)) ∧
    (signSphereAction.zeta (-1)).map signLine signLine (hV (-1)) (.some signPt, .some 0) ≠
      .some signPt ∧ ¬ EquivariantSanity.signRealUniverse.IsTrivial := by
  refine ⟨signSphereAction.bijective_zeta signLine hV (-1), fun e => signVec_ne_neg ?_,
    fun ht => signVec_ne_neg ((ht (-1) signVec).symm.trans act_neg_one_signVec)⟩
  have := congrArg Subtype.val (OnePoint.coe_injective e)
  change EquivariantSanity.signRealUniverse.act (-1) signVec + 0 = signVec at this
  rw [add_zero, act_neg_one_signVec] at this
  exact this.symm

/-- At the term, `ζ` recovers the action of the sphere `ℤˣ`-prespectrum:
`ζ_g(x, 0) = g x` on `S^V` for every `ℤˣ`-invariant level `V` and every `g`. -/
theorem signSphereAction_zeta_zero (V : EquivariantSanity.signRealUniverse.indexingSet)
    (hV : ∀ g, V.1.map
      (EquivariantSanity.signRealUniverse.act g).toLinearIsometry.toLinearMap ≤ V.1)
    (g : ℤˣ) (x : OnePoint ↥V.1) :
    (signSphereAction.zeta g).map V V (hV g) (x, .some 0) = signSphere.act V g x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe y => exact congrArg OnePoint.some (Subtype.ext (add_zero _))

/-- The instance at `signLine` of the invariance hypotheses: for every `g`, `x ↦ ζ_g(x, 0)` on
`S^{σ-line}` is the action of `g`, and `ζ_{-1}(x, 0)` of `(0, e₀)` is `-(0, e₀)`. -/
theorem signSphereAction_signLine_act (g : ℤˣ) (x : OnePoint ↥signLine.1) :
    (signSphereAction.zeta g).map signLine signLine (signLine_map_le g) (x, .some 0) =
        signSphere.act signLine g x ∧
      (signSphereAction.zeta (-1)).map signLine signLine (signLine_map_le (-1))
        (.some signPt, .some 0) = .some ⟨-signVec, neg_mem signPt.2⟩ :=
  ⟨signSphereAction_zeta_zero signLine signLine_map_le g x, congrArg OnePoint.some
    (Subtype.ext (by
      change EquivariantSanity.signRealUniverse.act (-1) signVec + 0 = -signVec
      rw [add_zero, act_neg_one_signVec]))⟩

/-- At the term: on the sign line `x ↦ k(x, 0)` of `signFlipIsometryHom` is a bijection of
`S^{σ-line}` (false for the map constant at the basepoint). -/
theorem signFlipIsometryHom_bijective :
    Function.Bijective fun x => signFlipIsometryHom.map signLine signLine (signLine_map_le (-1))
      (x, .some 0) :=
  signSphereAction.bijective_zeta signLine signLine_map_le (-1)

section Subgroups

/-- A subgroup of `ℤˣ` containing `-1` contains every unit. -/
theorem units_mem_of_neg_one_mem {K : Subgroup ℤˣ} (hK : (-1 : ℤˣ) ∈ K) (g : ℤˣ) : g ∈ K := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact K.one_mem
  · exact hK

/-- A subgroup of `ℤˣ` without `-1` is trivial. -/
theorem eq_one_of_neg_one_notMem {K : Subgroup ℤˣ} (hK : (-1 : ℤˣ) ∉ K) (k : K) :
    (k : ℤˣ) = 1 := by
  rcases Int.units_eq_one_or k.1 with h | h
  · exact h
  · exact absurd (h ▸ k.2) hK

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The restriction of a `ℤˣ`-universe to a subgroup `K ≤ ℤˣ`. -/
def subgroupUniverse (𝒰 : GUniverse ℤˣ U) (K : Subgroup ℤˣ) : GUniverse K U where
  act := 𝒰.act.comp K.subtype
  continuous_act u := (𝒰.continuous_act u).comp continuous_subtype_val
  isUniverse := 𝒰.isUniverse
  exists_invariant_le W hW :=
    let ⟨V, h₁, h₂, h₃⟩ := 𝒰.exists_invariant_le W hW
    ⟨V, h₁, fun k => h₂ k, h₃⟩
  exists_fixed :=
    let ⟨u, hu, hf⟩ := 𝒰.exists_fixed
    ⟨u, hu, fun k => hf k⟩
  exists_copy V W hV hW hinv := by
    by_cases hK : (-1 : ℤˣ) ∈ K
    · obtain ⟨f, hf, hfW⟩ := 𝒰.exists_copy V W hV hW
        fun g v hv => hinv ⟨g, units_mem_of_neg_one_mem hK g⟩ v hv
      exact ⟨f, fun k v v' h => hf k v v' h, hfW⟩
    · obtain ⟨f, hf⟩ := @exists_isometry_orthogonal _ _ _ 𝒰.isUniverse V _ _ hV W hW
      refine ⟨f, fun k v v' h => ?_, hf⟩
      have hk : 𝒰.act (k : ℤˣ) = 1 := by
        rw [eq_one_of_neg_one_notMem hK k, map_one]
      have hv : v' = v := Subtype.ext (h.trans (congrArg (fun e => e (v : U)) hk))
      rw [hv]
      exact (congrArg (fun e => e (f v)) hk).symm

/-- The restriction of a complete `ℤˣ`-universe to a subgroup is complete. -/
theorem isComplete_subgroupUniverse {𝒰 : GUniverse ℤˣ U} (h𝒰 : 𝒰.IsComplete)
    (K : Subgroup ℤˣ) : (subgroupUniverse 𝒰 K).IsComplete := by
  intro V _ _ _ ρ _
  by_cases hK : (-1 : ℤˣ) ∈ K
  · let ι : ℤˣ →* K := ⟨⟨fun g => ⟨g, units_mem_of_neg_one_mem hK g⟩, rfl⟩, fun _ _ => rfl⟩
    obtain ⟨f, hf⟩ := h𝒰 V (ρ.comp ι) fun _ => continuous_of_discreteTopology
    exact ⟨f, fun k v => hf k v⟩
  · obtain ⟨f, -⟩ := @exists_isometry_orthogonal _ _ _ 𝒰.isUniverse V _ _ _ ⊥ _
    refine ⟨f, fun k v => ?_⟩
    have hk : k = 1 := Subtype.ext (eq_one_of_neg_one_notMem hK k)
    subst hk
    simp

/-- The coherent system of universes on the subgroups `K` of `ℤˣ` and their inclusions: `U_K` the
restriction of the complete `ℤˣ`-universe `ℝ^∞ ⊕ (ℝ^∞)^σ`, `j_α = 1` for each inclusion `α`;
every `j_α` is the identity, so `iso_id` holds by `rfl` and `iso_comp_joined` by the constant
path at the identity.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §II.8 (pdf p. 58), on
coherent systems of universes. -/
def subgroupUniverses : CoherentUniverses (fun K : Subgroup ℤˣ => ↥K)
    fun _ => WithLp 2 (↥EquivariantSanity.realInfty × ↥EquivariantSanity.realInfty) where
  hom _ _ := {α | ∀ k, (α k : ℤˣ) = k}
  id_mem _ _ := rfl
  comp_mem _ _ _ α δ hα hδ k := (hα (δ k)).trans (hδ k)
  continuous_hom _ _ _ _ := continuous_of_discreteTopology
  gUniverse := subgroupUniverse EquivariantSanity.signRealUniverse
  isComplete := isComplete_subgroupUniverse EquivariantSanity.isComplete_signRealUniverse
  iso _ _ _ := LinearIsometry.id
  iso_act _ _ α hα h u := by
    change EquivariantSanity.signRealUniverse.act (α h : ℤˣ) u =
      EquivariantSanity.signRealUniverse.act (h : ℤˣ) u
    rw [hα h]
  iso_id _ := rfl
  iso_comp_joined _ _ _ α δ hα hδ := JoinedIn.refl fun h u => by
    change EquivariantSanity.signRealUniverse.act (α (δ h) : ℤˣ) u =
      EquivariantSanity.signRealUniverse.act (h : ℤˣ) u
    rw [hα (δ h), hδ h]

/-- Separation from `unitCoherentUniverses` (one object, the trivial group): `𝒢` has two distinct
objects `1 ≤ ℤˣ` joined by the inclusion, and `ℤˣ` acts on `U_{ℤˣ}` non-trivially. -/
theorem subgroupUniverses_separates :
    (⊥ : Subgroup ℤˣ) ≠ ⊤ ∧ (subgroupUniverses.hom ⊥ ⊤).Nonempty ∧
      ¬ (subgroupUniverses.gUniverse ⊤).IsTrivial := by
  refine ⟨fun h => ?_, ⟨Subgroup.inclusion bot_le, fun _ => rfl⟩, fun ht => ?_⟩
  · have : (-1 : ℤˣ) ∈ (⊥ : Subgroup ℤˣ) := h ▸ Subgroup.mem_top _
    exact absurd (Subgroup.mem_bot.1 this) (by decide)
  · have := ht ⟨-1, Subgroup.mem_top _⟩ signVec
    change EquivariantSanity.signRealUniverse.act (-1) signVec = signVec at this
    rw [act_neg_one_signVec] at this
    exact signVec_ne_neg this.symm

/-- The reflection `σ = -1 : (x, y) ↦ (x, -y)` of `ℝ^∞ ⊕ (ℝ^∞)^σ` as an isometry. -/
abbrev signFlip : WithLp 2 (↥EquivariantSanity.realInfty × ↥EquivariantSanity.realInfty) →ₗᵢ[ℝ]
    WithLp 2 (↥EquivariantSanity.realInfty × ↥EquivariantSanity.realInfty) :=
  (EquivariantSanity.signRealUniverse.act (-1)).toLinearIsometry

/-- `σ ∘ σ = 1`. -/
theorem signFlip_comp_signFlip : signFlip.comp signFlip = LinearIsometry.id :=
  LinearIsometry.ext fun u => by
    change (EquivariantSanity.signRealUniverse.act (-1) *
      EquivariantSanity.signRealUniverse.act (-1)) u = u
    rw [← map_mul, show (-1 : ℤˣ) * -1 = 1 by decide, map_one]
    rfl

/-- `σ` commutes with the action of every `g : ℤˣ` (`ℤˣ` is abelian). -/
theorem signFlip_act (g : ℤˣ) (u : WithLp 2 (↥EquivariantSanity.realInfty ×
    ↥EquivariantSanity.realInfty)) :
    signFlip (EquivariantSanity.signRealUniverse.act g u) =
      EquivariantSanity.signRealUniverse.act g (signFlip u) := by
  change (EquivariantSanity.signRealUniverse.act (-1) *
    EquivariantSanity.signRealUniverse.act g) u =
    (EquivariantSanity.signRealUniverse.act g * EquivariantSanity.signRealUniverse.act (-1)) u
  rw [← map_mul, ← map_mul, mul_comm]

/-- Two equal linear isometries are joined, inside any set of isometries that holds the first, by
the constant path. -/
theorem joinedIn_mk_of_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {S : Set (LinearIsometrySpace E F)}
    {f g : E →ₗᵢ[ℝ] F} (hfg : f = g) (hf : (⟨f⟩ : LinearIsometrySpace E F) ∈ S) :
    JoinedIn S ⟨f⟩ ⟨g⟩ :=
  hfg ▸ JoinedIn.refl hf

/-- The isometries of the two copies compose strictly: for copies `i`, `k`, `l` the direct
isometry (`1` within a copy, `σ` between copies) is the one through `k`, since `σ² = 1`. -/
theorem doubledIso_comp (i k l : Bool × Subgroup ℤˣ) :
    (if i.1 = l.1 then LinearIsometry.id else signFlip) =
      (if i.1 = k.1 then LinearIsometry.id else signFlip).comp
        (if k.1 = l.1 then LinearIsometry.id else signFlip) := by
  rcases i with ⟨_ | _, _⟩ <;> rcases k with ⟨_ | _, _⟩ <;> rcases l with ⟨_ | _, _⟩ <;>
    first | rfl | exact signFlip_comp_signFlip.symm

/-- A coherent system with isometries `j_α` other than the identity: two copies `(b, K)`,
`b : Bool`, of each subgroup `K ≤ ℤˣ`, `U_{(b, K)}` the restriction of the complete
`ℤˣ`-universe `ℝ^∞ ⊕ (ℝ^∞)^σ` to `K`, the inclusions as morphisms, `j_α = 1` within a copy and
`j_α = σ` between the two copies; the isometries compose strictly because `σ² = 1`, so
`iso_comp_joined` holds by the constant path; `iso_act` holds because `σ` commutes with `ℤˣ`. -/
def doubledUniverses : CoherentUniverses (fun p : Bool × Subgroup ℤˣ => ↥p.2)
    fun _ => WithLp 2 (↥EquivariantSanity.realInfty × ↥EquivariantSanity.realInfty) where
  hom _ _ := {α | ∀ k, (α k : ℤˣ) = k}
  id_mem _ _ := rfl
  comp_mem _ _ _ α δ hα hδ k := (hα (δ k)).trans (hδ k)
  continuous_hom _ _ _ _ := continuous_of_discreteTopology
  gUniverse p := subgroupUniverse EquivariantSanity.signRealUniverse p.2
  isComplete p := isComplete_subgroupUniverse EquivariantSanity.isComplete_signRealUniverse p.2
  iso p q _ := if p.1 = q.1 then LinearIsometry.id else signFlip
  iso_act p q α hα h u := by
    change (if p.1 = q.1 then LinearIsometry.id else signFlip)
        (EquivariantSanity.signRealUniverse.act (α h : ℤˣ) u) =
      EquivariantSanity.signRealUniverse.act (h : ℤˣ)
        ((if p.1 = q.1 then LinearIsometry.id else signFlip) u)
    rw [hα h]
    split_ifs
    · rfl
    · exact signFlip_act _ _
  iso_id _ := if_pos rfl
  iso_comp_joined i k l α δ hα hδ := joinedIn_mk_of_eq (doubledIso_comp i k l) fun h u => by
    change (if i.1 = l.1 then LinearIsometry.id else signFlip)
        (EquivariantSanity.signRealUniverse.act (α (δ h) : ℤˣ) u) =
      EquivariantSanity.signRealUniverse.act (h : ℤˣ)
        ((if i.1 = l.1 then LinearIsometry.id else signFlip) u)
    rw [hα (δ h), hδ h]
    split_ifs
    · rfl
    · exact signFlip_act _ _

/-- At the term: between the two copies of `ℤˣ` the identity homomorphism has `j = σ`, and the
round trip `j ∘ j` through the other copy is the identity (`σ² = 1`), while `σ` moves
`(0, e₀)`. -/
theorem doubledUniverses_iso_swap :
    doubledUniverses.iso (false, ⊤) (true, ⊤) (MonoidHom.id _) = signFlip ∧
      (doubledUniverses.iso (false, ⊤) (true, ⊤) (MonoidHom.id _)).comp
        (doubledUniverses.iso (true, ⊤) (false, ⊤) (MonoidHom.id _)) = LinearIsometry.id ∧
      signFlip signVec ≠ signVec :=
  ⟨rfl, signFlip_comp_signFlip, fun h => signVec_ne_neg (by
    rw [← act_neg_one_signVec]
    exact h.symm)⟩

/-- Separation from `subgroupUniverses`: `doubledUniverses` has a morphism `α` of `𝒢` with
`j_α ≠ 1`; `subgroupUniverses` has none (every `j_α` there is the identity). -/
theorem doubledUniverses_separates :
    (∃ i k, ∃ α ∈ doubledUniverses.hom i k, doubledUniverses.iso i k α ≠ LinearIsometry.id) ∧
      ¬ ∃ i k, ∃ α ∈ subgroupUniverses.hom i k,
        subgroupUniverses.iso i k α ≠ LinearIsometry.id := by
  refine ⟨⟨(false, ⊤), (true, ⊤), MonoidHom.id _, fun _ => rfl, fun h => ?_⟩,
    fun ⟨_, _, _, _, h⟩ => h rfl⟩
  have := congrArg (fun F : _ →ₗᵢ[ℝ] _ => F signVec) h
  change EquivariantSanity.signRealUniverse.act (-1) signVec = signVec at this
  rw [act_neg_one_signVec] at this
  exact signVec_ne_neg this.symm

end Subgroups

section SphereCoherent

/-- A map agreeing with a homeomorphism induces bijections on the classes of generalised
loops `Iⁿ → X` rel boundary, as in `ChangeOfGroupHom.IsEquivalence`. -/
theorem bijective_genLoop_map_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (e : X ≃ₜ Y) (hf : ∀ x, f x = e x) (n : ℕ) (x : X) :
    Function.Bijective (Quotient.map' (s₁ := GenLoop.Homotopic.setoid (Fin n) x)
      (s₂ := GenLoop.Homotopic.setoid (Fin n) (f x))
      (fun p => ⟨f.comp p.1, fun t ht => congrArg f (p.2 t ht)⟩)
      (fun _ _ ⟨F⟩ => ⟨F.compContinuousMap _⟩)) := by
  let g : C(Y, X) := e.symm
  have hgf : ∀ x, g (f x) = x := fun x => by rw [hf]; exact e.symm_apply_apply x
  have hfg : ∀ y, f (g y) = y := fun y => by rw [hf]; exact e.apply_symm_apply y
  refine ⟨fun a b hab => ?_, fun b => ?_⟩
  · induction a using Quotient.inductionOn'
    induction b using Quotient.inductionOn'
    obtain ⟨F⟩ := Quotient.exact' hab
    refine Quotient.sound' ?_
    have e₁ : ∀ p : C(Fin n → unitInterval, X), g.comp (f.comp p) = p := fun p =>
      ContinuousMap.ext fun t => hgf (p t)
    have H := F.compContinuousMap g
    rw [e₁, e₁] at H
    exact ⟨H⟩
  · induction b using Quotient.inductionOn' with
    | h b =>
      refine ⟨Quotient.mk'' ⟨g.comp b.1, fun t ht => ?_⟩, ?_⟩
      · exact (congrArg g (b.2 t ht)).trans (hgf x)
      · exact congrArg Quotient.mk'' (Subtype.ext (ContinuousMap.ext fun t => hfg (b.1 t)))

/-- `ζ_α : α*S_L → j_α*S_K` on `subgroupUniverses` for an inclusion `α : K → L` of subgroups of
`ℤˣ`: `(x, a) ↦ j_α x + a`. -/
def sphereZeta (K L : Subgroup ℤˣ) (α : ↥K →* ↥L) (hα : α ∈ subgroupUniverses.hom K L) :
    ChangeOfGroupHom α (MonoidHom.id ↥K) (subgroupUniverses.iso K L α)
      (EquivariantSanity.sphereGPrespectrum (subgroupUniverses.gUniverse L))
      (EquivariantSanity.sphereGPrespectrum (subgroupUniverses.gUniverse K)) :=
  sphereChangeOfGroupHom _ _ α (MonoidHom.id _) _ fun h u => subgroupUniverses.iso_act K L α hα h u

/-- LMS Examples II.8.7(ii) at the prespectrum level: each sphere map `ζ_α`, `α` an inclusion of
subgroups of `ℤˣ`, is a `K`-equivalence (its fixed level maps are homeomorphisms). -/
theorem sphereZeta_isEquivalence (K L : Subgroup ℤˣ) (α : ↥K →* ↥L)
    (hα : α ∈ subgroupUniverses.hom K L) : (sphereZeta K L α hα).IsEquivalence := by
  intro K' _ V W hW n x₀
  have hVW : V.1 = W.1 :=
    (map_eq_self_of_forall_eq (j := LinearIsometry.id) (fun _ => rfl) V.1).symm.trans hW
  have key : ∀ (k : ↥K) (y : WithLp 2 (↥EquivariantSanity.realInfty ×
      ↥EquivariantSanity.realInfty)),
      (subgroupUniverses.gUniverse L).act (α k) y = (subgroupUniverses.gUniverse K).act k y :=
    fun k y => by
      change EquivariantSanity.signRealUniverse.act ((α k : ↥L) : ℤˣ) y =
        EquivariantSanity.signRealUniverse.act (k : ℤˣ) y
      rw [hα k]
  let e₀ : OnePoint ↥V.1 ≃ₜ OnePoint ↥W.1 :=
    (LinearIsometryEquiv.ofEq _ _ hVW).toHomeomorph.onePointCongr
  have hiff : ∀ z : OnePoint ↥V.1,
      (∀ k ∈ K', (EquivariantSanity.sphereGPrespectrum (subgroupUniverses.gUniverse L)).act V
        (α k) z = z) ↔
        ∀ k ∈ K', (EquivariantSanity.sphereGPrespectrum (subgroupUniverses.gUniverse K)).act W
          (MonoidHom.id ↥K k) (e₀ z) = e₀ z := fun z => by
    induction z using OnePoint.rec with
    | infty => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    | coe y =>
      have he : e₀ (y : OnePoint ↥V.1) = ((⟨y, hVW ▸ y.2⟩ : ↥W.1) : OnePoint ↥W.1) := rfl
      refine forall₂_congr fun k _ => ?_
      rw [he]
      change ((⟨_, _⟩ : ↥V.1) : OnePoint ↥V.1) = _ ↔ ((⟨_, _⟩ : ↥W.1) : OnePoint ↥W.1) = _
      exact ⟨fun h => congrArg OnePoint.some (Subtype.ext ((key k y).symm.trans
          (congrArg Subtype.val (OnePoint.coe_injective h)))),
        fun h => congrArg OnePoint.some (Subtype.ext ((key k y).trans
          (congrArg Subtype.val (OnePoint.coe_injective h))))⟩
  let f := (sphereZeta K L α hα).fixedLevelMap K' V W hW
  have hf : ∀ z, f z = e₀.subtype hiff z := fun z => by
    obtain ⟨z, -⟩ := z
    refine Subtype.ext ?_
    induction z using OnePoint.rec with
    | infty => rfl
    | coe y => exact congrArg OnePoint.some (Subtype.ext
        (show (y : WithLp 2 (↥EquivariantSanity.realInfty × ↥EquivariantSanity.realInfty)) + 0 = y
          from add_zero _))
  exact bijective_genLoop_map_of_homeomorph f (e₀.subtype hiff) hf n x₀

section ConstSphere

variable {H G₁ G₂ : Type w} [Group H] [Group G₁] [TopologicalSpace G₁] [DiscreteTopology G₁]
  [Group G₂] [TopologicalSpace G₂] [DiscreteTopology G₂]
  {U U' : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup U'] [InnerProductSpace ℝ U']

/-- The `H`-map `β₁*S_U → j*S_{U'}` along `j` constant at the basepoint: `k_{V,W} = *`. -/
def sphereConstChangeOfGroupHom (𝒰₁ : GUniverse G₁ U) (𝒰₂ : GUniverse G₂ U') (β₁ : H →* G₁)
    (β₂ : H →* G₂) (j : U →ₗᵢ[ℝ] U') :
    ChangeOfGroupHom β₁ β₂ j (EquivariantSanity.sphereGPrespectrum 𝒰₁)
      (EquivariantSanity.sphereGPrespectrum 𝒰₂) where
  map _ _ _ := ContinuousMap.const _ ∞
  map_base _ _ _ _ := rfl
  map_infty _ _ _ _ := rfl
  map_right _ _ _ _ _ _ _ _ _ _ := rfl
  map_left _ _ _ _ _ _ _ _ _ _ := rfl
  map_act _ _ _ _ _ _ _ _ := rfl

/-- The zero subspace as an indexing space. -/
def botIndexing {G : Type w} [Group G] [TopologicalSpace G] (𝒰 : GUniverse G U) :
    𝒰.indexingSet :=
  ⟨⊥, inferInstance, fun g v hv => by
    rw [Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]⟩

/-- Failing competitor: the map constant at the basepoint is not an `H`-equivalence: at level
`0` it collapses the two points of `S⁰`, so it is not injective on `π_0`. -/
theorem not_isEquivalence_sphereConstChangeOfGroupHom [TopologicalSpace H]
    (𝒰₁ : GUniverse G₁ U) (𝒰₂ : GUniverse G₂ U') (β₁ : H →* G₁) (β₂ : H →* G₂)
    (j : U →ₗᵢ[ℝ] U') : ¬ (sphereConstChangeOfGroupHom 𝒰₁ 𝒰₂ β₁ β₂ j).IsEquivalence := by
  intro hζ
  let V := botIndexing 𝒰₁
  have : Subsingleton ↥V.1 := inferInstanceAs (Subsingleton ↥(⊥ : Submodule ℝ U))
  let P : OnePoint ↥V.1 → Prop := fun z =>
    ∀ k ∈ (⊤ : Subgroup H), (EquivariantSanity.sphereGPrespectrum 𝒰₁).act V (β₁ k) z = z
  let x₀ : {z // P z} := ⟨∞, fun _ _ => rfl⟩
  let x₁ : {z // P z} := ⟨.some 0, fun _ _ => congrArg OnePoint.some (Subsingleton.elim _ _)⟩
  have hinj := (hζ ⊤ (by rw [Subgroup.coe_top]; exact isClosed_univ) V (botIndexing 𝒰₂)
    (Submodule.map_bot _) 0 x₀).1
  let c : {z // P z} → GenLoop (Fin 0) {z // P z} x₀ := fun y =>
    ⟨ContinuousMap.const _ y, fun _ ⟨i, _⟩ => i.elim0⟩
  have heq : (Quotient.mk'' (c x₀) : Quotient (GenLoop.Homotopic.setoid (Fin 0) x₀)) =
      Quotient.mk'' (c x₁) :=
    hinj (congrArg Quotient.mk'' (Subtype.ext (ContinuousMap.ext fun _ => Subtype.ext rfl)))
  obtain ⟨F⟩ := Quotient.exact' heq
  let y₀ : Fin 0 → unitInterval := fun i => i.elim0
  have hc : Continuous fun t : unitInterval => ((F (t, y₀)).1 : OnePoint ↥V.1) :=
    continuous_subtype_val.comp (F.continuous.comp (continuous_id.prodMk continuous_const))
  have hopen : IsOpen ({∞} : Set (OnePoint ↥V.1)) := by
    refine (OnePoint.isOpen_iff_of_mem (s := {∞}) rfl).2 ?_
    have : ((↑) ⁻¹' ({∞} : Set (OnePoint ↥V.1)) : Set ↥V.1)ᶜ = Set.univ :=
      Set.eq_univ_of_forall fun z hz => OnePoint.coe_ne_infty z hz
    rw [this]
    exact ⟨isClosed_univ, Set.subsingleton_of_subsingleton.isCompact⟩
  have hcl : IsClopen ({∞} : Set (OnePoint ↥V.1)) := ⟨OnePoint.isClosed_infty, hopen⟩
  have h1 := (hcl.preimage hc).eq_univ ⟨0, by
      show ((F (0, y₀)).1 : OnePoint ↥V.1) = ∞
      rw [F.apply_zero]
      rfl⟩
  have h2 : ((F (1, y₀)).1 : OnePoint ↥V.1) = ∞ := (h1.symm ▸ Set.mem_univ (1 : unitInterval) :)
  rw [F.apply_one] at h2
  exact OnePoint.coe_ne_infty _ h2

end ConstSphere

end SphereCoherent

section Untwisting

/-- `1 ⊕ R_θ` commutes with `σ^g = 1 ⊕ (±1)`. -/
theorem rotLin_signAct {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] (θ : ℝ)
    (g : ℤˣ) (u : WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q))) :
    rotLin θ (EquivariantSanity.signAct g u) = EquivariantSanity.signAct g (rotLin θ u) :=
  EquivariantSanity.dbl_ext
    (by rw [rotLin_fst, EquivariantSanity.signAct_fst, EquivariantSanity.signAct_fst, rotLin_fst])
    (by rw [rotLin_snd, EquivariantSanity.signAct_snd, EquivariantSanity.signAct_snd, rotLin_snd,
      map_smul, smul_add, smul_comm (Real.cos θ), smul_comm (Real.sin θ)])

/-- The `K`-universe `α*U` of a `G`-universe, for a surjection `α : K → G`, `K` discrete. -/
def comapUniverse {G K : Type} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
    [DiscreteTopology K] {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (𝒰 : GUniverse G U) (α : K →* G) (hα : Function.Surjective α) : GUniverse K U where
  act := 𝒰.act.comp α
  continuous_act _ := continuous_of_discreteTopology
  isUniverse := 𝒰.isUniverse
  exists_invariant_le W hW :=
    let ⟨V, h₁, h₂, h₃⟩ := 𝒰.exists_invariant_le W hW
    ⟨V, h₁, fun k => h₂ (α k), h₃⟩
  exists_fixed :=
    let ⟨u, hu, hf⟩ := 𝒰.exists_fixed
    ⟨u, hu, fun k => hf (α k)⟩
  exists_copy V W hV hW hinv :=
    let ⟨f, hf, hfW⟩ := 𝒰.exists_copy V W hV hW fun g v hv => by
      obtain ⟨k, rfl⟩ := hα g
      exact hinv k v hv
    ⟨f, fun k => hf (α k), hfW⟩

/-- `P = ℝ^∞ ⊕ ℝ^∞`. -/
abbrev RealPair : Type := WithLp 2 (↥EquivariantSanity.realInfty × ↥EquivariantSanity.realInfty)

/-- `P ⊕ P^σ` for `P = ℝ^∞ ⊕ ℝ^∞`: `-1` acts by `(x, y) ↦ (x, -y)`, a rotation by `π` of the
second summand. -/
def pairUniverse : GUniverse ℤˣ (WithLp 2 (RealPair × RealPair)) :=
  haveI := EquivariantSanity.isUniverse_realInfty
  haveI : IsUniverse RealPair := EquivariantSanity.isUniverse_dbl
  EquivariantSanity.signUniverse (P := RealPair) (WithLp.toLp 2 (EquivariantSanity.basisZero, 0))
    fun h => EquivariantSanity.basisZero_ne_zero (congrArg WithLp.fst h)

/-- `U = P ⊕ P^σ` as a `(G × π)`-universe, `G = π = ℤˣ`, `(g, p)` acting by `σ^{gp}`: `π` acts
effectively. -/
def twistUniverse : GUniverse (ℤˣ × ℤˣ) (WithLp 2 (RealPair × RealPair)) :=
  comapUniverse pairUniverse (MonoidHom.fst ℤˣ ℤˣ * MonoidHom.snd ℤˣ ℤˣ)
    fun g => ⟨(g, 1), mul_one g⟩

/-- `U' = P ⊕ P^σ` as a `(G × π)`-universe, `(g, p)` acting by `σ^g`: `π` acts trivially. -/
def fixUniverse : GUniverse (ℤˣ × ℤˣ) (WithLp 2 (RealPair × RealPair)) :=
  comapUniverse pairUniverse (MonoidHom.fst ℤˣ ℤˣ) Prod.fst_surjective

/-- The free `π`-orbit `π = ℤˣ`, `(g, p)` acting by `p`. -/
def SignOrbit : Type := ℤˣ

/-- The discrete topology on the orbit. -/
scoped instance : TopologicalSpace SignOrbit := ⊥

/-- The orbit is discrete. -/
scoped instance : DiscreteTopology SignOrbit := ⟨rfl⟩

/-- `(g, p)` acts on the orbit `π` by `p`. -/
scoped instance : MulAction (ℤˣ × ℤˣ) SignOrbit where
  smul p x := (p.2 * (show ℤˣ from x) : ℤˣ)
  one_smul x := one_mul (show ℤˣ from x)
  mul_smul p q x := mul_assoc p.2 q.2 (show ℤˣ from x)

/-- The action on the discrete orbit is continuous. -/
scoped instance : ContinuousSMul (ℤˣ × ℤˣ) SignOrbit := ⟨continuous_of_discreteTopology⟩

/-- `0` at `1` and `π` at `-1`. -/
def angle (x : SignOrbit) : ℝ := Real.pi * (1 - (((show ℤˣ from x) : ℤ) : ℝ)) / 2

/-- `χ : π → J(U, U')`, `χ(1) = 1`, `χ(-1) = 1 ⊕ R_π = σ`. -/
def rotationOrbitMap : C(SignOrbit, LinearIsometrySpace (WithLp 2 (RealPair × RealPair))
    (WithLp 2 (RealPair × RealPair))) :=
  ⟨fun x => rotIso (angle x), continuous_of_discreteTopology⟩

/-- Conjugation by `(g, 1)` fixes `1 ⊕ R_θ`. -/
theorem conj_rotIso (g : ℤˣ) (θ : ℝ) :
    twistUniverse.conj fixUniverse (g, 1) (rotIso θ) = rotIso θ :=
  congrArg LinearIsometrySpace.mk (LinearIsometry.ext fun u => by
    change EquivariantSanity.signAct g (rotLin θ (EquivariantSanity.signAct (g⁻¹ * 1⁻¹) u)) =
      rotLin θ u
    rw [rotLin_signAct]
    change ((EquivariantSanity.signAct g * EquivariantSanity.signAct (g⁻¹ * 1⁻¹) :
      WithLp 2 (RealPair × RealPair) ≃ₗᵢ[ℝ] WithLp 2 (RealPair × RealPair)) (rotLin θ u)) = _
    rw [← map_mul, show g * (g⁻¹ * 1⁻¹) = 1 by simp, map_one]
    rfl)

/-- At the angle of `x = ±1`, `1 ⊕ R_θ` is `σ^x`: `R_0 = 1`, `R_π = -1`. -/
theorem rotLin_angle (x : SignOrbit) (u : WithLp 2 (RealPair × RealPair)) :
    rotLin (angle x) u = EquivariantSanity.signAct (show ℤˣ from x) u := by
  rcases Int.units_eq_one_or (show ℤˣ from x) with hx | hx <;>
    refine EquivariantSanity.dbl_ext (by rw [rotLin_fst, EquivariantSanity.signAct_fst]) ?_ <;>
    rw [rotLin_snd, EquivariantSanity.signAct_snd, angle, hx]
  · simp
  · have : Real.pi * (1 - (((-1 : ℤˣ) : ℤ) : ℝ)) / 2 = Real.pi := by push_cast; ring
    rw [this, Real.cos_pi, Real.sin_pi, zero_smul, add_zero]
    push_cast
    rfl

/-- `χ` is a `(G × π)`-map for the conjugation action on `J(U, U')`:
`χ(p x) = σ^g χ(x) σ^{-gp}`. -/
theorem rotationOrbitMap_equivariant (p : ℤˣ × ℤˣ) (x : SignOrbit) :
    rotationOrbitMap (p • x) = twistUniverse.conj fixUniverse p (rotationOrbitMap x) := by
  obtain ⟨g, q⟩ := p
  refine congrArg LinearIsometrySpace.mk (LinearIsometry.ext fun u => ?_)
  change rotLin (angle (show SignOrbit from (q * show ℤˣ from x))) u =
    EquivariantSanity.signAct g (rotLin (angle x) (EquivariantSanity.signAct (g⁻¹ * q⁻¹) u))
  rw [rotLin_angle, rotLin_angle]
  change EquivariantSanity.signAct (q * show ℤˣ from x) u =
    ((EquivariantSanity.signAct g * EquivariantSanity.signAct (show ℤˣ from x) *
      EquivariantSanity.signAct (g⁻¹ * q⁻¹) :
      WithLp 2 (RealPair × RealPair) ≃ₗᵢ[ℝ] WithLp 2 (RealPair × RealPair)) u)
  rw [← map_mul, ← map_mul]
  congr 2
  rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or q with rfl | rfl <;>
    rcases Int.units_eq_one_or (show ℤˣ from x) with h | h <;> rw [h] <;> decide

/-- The untwisting `G`-homotopy `χ ≃ ω(1)` on the free `π`-orbit, `G = π = ℤˣ`:
`h(t, p) = 1 ⊕ R_{(1-t) θ_p}`, `θ_1 = 0`, `θ_{-1} = π`, a homotopy through `G`-fixed isometries
(`1 ⊕ R_θ` commutes with `σ`); `X = π` is `π`-free.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §VI.4, p. 333 (pdf p. 172),
on untwisting homotopies. On p. 334 (pdf p. 173) the construction is applied with `X = π` and
`χ` the action of `π` on `U`, after choosing an untwisting `G`-homotopy. -/
def untwistingRotation :
    UntwistingHomotopy twistUniverse fixUniverse rotationOrbitMap rotationOrbitMap_equivariant
      (rotIso 0) where
  homotopy :=
    { toFun := fun q => rotIso ((1 - (q.1 : ℝ)) * angle q.2)
      continuous_toFun := continuous_rotIso ((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_of_discreteTopology (f := angle)).comp continuous_snd))
      map_zero_left := fun x => by
        change rotIso ((1 - ((0 : unitInterval) : ℝ)) * angle x) = rotIso (angle x)
        rw [Set.Icc.coe_zero, sub_zero, one_mul]
      map_one_left := fun x => by
        change rotIso ((1 - ((1 : unitInterval) : ℝ)) * angle x) = rotIso 0
        rw [Set.Icc.coe_one, sub_self, zero_mul] }
  map_smul g t x := by
    have hx : ((g, 1) : ℤˣ × ℤˣ) • x = x := one_mul (show ℤˣ from x)
    rw [hx]
    exact (conj_rotIso g _).symm

/-- Separation from the stationary homotopy of `nonempty_untwistingHomotopy_const`: `χ` is not
constant (`χ(-1) = σ ≠ 1 = χ(1)`), so no homotopy from `χ` to a constant map is stationary (a
statement on `χ`, `X`, `U`; it does not name `untwistingRotation`); and `π` acts freely on `X`
while acting non-trivially on `U`. -/
theorem untwistingRotation_separates (f : LinearIsometrySpace (WithLp 2 (RealPair × RealPair))
      (WithLp 2 (RealPair × RealPair))) :
    rotationOrbitMap ≠ ContinuousMap.const SignOrbit f ∧
      (∀ x : SignOrbit, ((1 : ℤˣ), (-1 : ℤˣ)) • x ≠ x) ∧
      ¬ ∀ u, twistUniverse.act ((1 : ℤˣ), (-1 : ℤˣ)) u = u := by
  let u₀ : WithLp 2 (RealPair × RealPair) :=
    WithLp.toLp 2 (0, WithLp.toLp 2 (EquivariantSanity.basisZero, 0))
  have hσ : EquivariantSanity.signAct (-1 : ℤˣ) u₀ ≠ u₀ := fun h => by
    have h1 := congrArg (fun z => z.snd) h
    simp only [EquivariantSanity.signAct_snd] at h1
    have h2 := congrArg WithLp.fst h1
    rw [WithLp.smul_fst] at h2
    change (((-1 : ℤˣ) : ℤ) : ℝ) • EquivariantSanity.basisZero = EquivariantSanity.basisZero at h2
    rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul] at h2
    exact basisZero_ne_neg h2.symm
  refine ⟨fun h => hσ ?_, fun x hx => ?_, fun h => hσ ?_⟩
  · have e1 : rotationOrbitMap (show SignOrbit from (-1 : ℤˣ)) = f := by rw [h]; rfl
    have e2 : rotationOrbitMap (show SignOrbit from (1 : ℤˣ)) = f := by rw [h]; rfl
    have e := congrArg (fun F : LinearIsometrySpace _ _ => F u₀) (e1.trans e2.symm)
    change rotLin (angle (show SignOrbit from (-1 : ℤˣ))) u₀ =
      rotLin (angle (show SignOrbit from (1 : ℤˣ))) u₀ at e
    rw [rotLin_angle, rotLin_angle] at e
    rw [e]
    change EquivariantSanity.signAct (1 : ℤˣ) u₀ = u₀
    rw [map_one]
    rfl
  · have : ((-1 : ℤˣ) * show ℤˣ from x) = show ℤˣ from x := hx
    rcases Int.units_eq_one_or (show ℤˣ from x) with h | h <;> rw [h] at this <;>
      exact absurd this (by decide)
  · exact h u₀

/-- The vector `(0, (e₀, 0))` of `P ⊕ P^σ`. -/
def twistVec : WithLp 2 (RealPair × RealPair) :=
  WithLp.toLp 2 (0, WithLp.toLp 2 (EquivariantSanity.basisZero, 0))

/-- `σ` moves `(0, (e₀, 0))`. -/
theorem signAct_neg_one_twistVec : EquivariantSanity.signAct (-1 : ℤˣ) twistVec ≠ twistVec :=
  fun h => by
    have h1 := congrArg (fun z => z.snd) h
    simp only [EquivariantSanity.signAct_snd] at h1
    have h2 := congrArg WithLp.fst h1
    rw [WithLp.smul_fst] at h2
    change (((-1 : ℤˣ) : ℤ) : ℝ) • EquivariantSanity.basisZero = EquivariantSanity.basisZero at h2
    rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul] at h2
    exact basisZero_ne_neg h2.symm

/-- At the term (LMS pdf p. 173, `d(1, t) = 1`): on the orbit point `1` the homotopy stays at
`1` for every `t`; and `f = 1` is not a `π`-map (pdf p. 172): conjugation by `(1, -1)` moves it. -/
theorem untwistingRotation_one :
    (∀ t, untwistingRotation.homotopy (t, (show SignOrbit from (1 : ℤˣ))) = rotIso 0) ∧
      twistUniverse.conj fixUniverse (1, -1) (rotIso 0) ≠ rotIso 0 := by
  refine ⟨fun t => ?_, fun h => signAct_neg_one_twistVec ?_⟩
  · change rotIso ((1 - (t : ℝ)) * angle (show SignOrbit from (1 : ℤˣ))) = rotIso 0
    rw [show angle (show SignOrbit from (1 : ℤˣ)) = 0 by
      simp only [angle, Units.val_one, Int.cast_one, sub_self, mul_zero, zero_div], mul_zero]
  · have := congrArg (fun F : LinearIsometrySpace (WithLp 2 (RealPair × RealPair))
      (WithLp 2 (RealPair × RealPair)) => F twistVec) h
    change EquivariantSanity.signAct (1 : ℤˣ) (rotLin 0 (EquivariantSanity.signAct
      ((1 : ℤˣ)⁻¹ * (-1 : ℤˣ)⁻¹) twistVec)) = rotLin 0 twistVec at this
    rw [rotLin_zero, rotLin_zero, map_one, show (1 : ℤˣ)⁻¹ * (-1 : ℤˣ)⁻¹ = -1 by decide] at this
    exact this

/-- At the term: at `t = 1/2` on the orbit point `-1` the homotopy is the quarter rotation
`1 ⊕ R_{π/2}`, which is not `1`. -/
theorem untwistingRotation_half :
    untwistingRotation.homotopy ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval),
        (show SignOrbit from (-1 : ℤˣ))) = rotIso (Real.pi / 2) ∧
      rotIso (Q := ↥EquivariantSanity.realInfty) (Real.pi / 2) ≠ rotIso 0 := by
  refine ⟨?_, fun h => EquivariantSanity.basisZero_ne_zero ?_⟩
  · change rotIso ((1 - 1 / 2) * angle (show SignOrbit from (-1 : ℤˣ))) = rotIso (Real.pi / 2)
    congr 1
    simp only [angle]
    push_cast
    ring
  · have := congrArg (fun F : LinearIsometrySpace (WithLp 2 (RealPair × RealPair))
      (WithLp 2 (RealPair × RealPair)) => (F twistVec).snd.fst) h
    change (rotLin (Real.pi / 2) twistVec).snd.fst = (rotLin 0 twistVec).snd.fst at this
    rw [rotLin_snd, rotLin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, zero_add,
      one_smul] at this
    change -(0 : ↥EquivariantSanity.realInfty) = EquivariantSanity.basisZero at this
    rw [neg_zero] at this
    exact this.symm

/-- An `H`-map with a change of group: `H = ℤˣ × ℤˣ`, `β₁ = μ : (g, p) ↦ gp` into `ℤˣ` acting on
`P ⊕ P^σ` (`pairUniverse`), `β₂ = id` onto `twistUniverse`, `j = 1`: the map `μ*S → S`,
`k_{V,W}(x, a) = x + a`. -/
def mulChangeOfGroupHom :
    ChangeOfGroupHom (MonoidHom.fst ℤˣ ℤˣ * MonoidHom.snd ℤˣ ℤˣ) (MonoidHom.id (ℤˣ × ℤˣ))
      LinearIsometry.id (EquivariantSanity.sphereGPrespectrum pairUniverse)
      (EquivariantSanity.sphereGPrespectrum twistUniverse) :=
  sphereChangeOfGroupHom _ _ _ _ _ fun _ _ => rfl

/-- Helper, on `μ` alone (does not name `mulChangeOfGroupHom`): `μ` kills `(-1, -1) ≠ 1`. -/
theorem mulChangeOfGroupHom_beta :
    (MonoidHom.fst ℤˣ ℤˣ * MonoidHom.snd ℤˣ ℤˣ) ((-1 : ℤˣ), (-1 : ℤˣ)) = 1 ∧
      ((-1 : ℤˣ), (-1 : ℤˣ)) ≠ 1 :=
  ⟨by decide, by decide⟩

end Untwisting

section CoherentSign

/-- `P ⊕ P^σ`, `P = ℝ^∞ ⊕ ℝ^∞`, is a complete `ℤˣ`-universe: for an orthogonal
`ℤˣ`-representation `V`, `σ = ρ(-1)` and an isometry `e : V → P`, the map
`v ↦ (e((v + σv)/2), e((v - σv)/2))` is an equivariant isometry (parallelogram law). -/
theorem isComplete_pairUniverse : pairUniverse.IsComplete := by
  intro V _ _ _ ρ _
  have := EquivariantSanity.isUniverse_realInfty
  have : IsUniverse RealPair := EquivariantSanity.isUniverse_dbl
  obtain ⟨e, -⟩ := EquivariantSanity.exists_isometry_orthogonal V (⊥ : Submodule ℝ RealPair)
  have hσ : ∀ v, ρ (-1) (ρ (-1) v) = v := fun v => by
    change (ρ (-1) * ρ (-1)) v = v
    rw [← map_mul]
    simp
  let F : V →ₗ[ℝ] WithLp 2 (RealPair × RealPair) :=
    (WithLp.linearEquiv 2 ℝ (RealPair × RealPair)).symm.toLinearMap ∘ₗ
      (e.toLinearMap ∘ₗ ((1 / 2 : ℝ) • (LinearMap.id + (ρ (-1)).toLinearEquiv.toLinearMap))).prod
      (e.toLinearMap ∘ₗ ((1 / 2 : ℝ) • (LinearMap.id - (ρ (-1)).toLinearEquiv.toLinearMap)))
  have hF₁ : ∀ v, (F v).fst = e ((1 / 2 : ℝ) • (v + ρ (-1) v)) := fun _ => rfl
  have hF₂ : ∀ v, (F v).snd = e ((1 / 2 : ℝ) • (v - ρ (-1) v)) := fun _ => rfl
  refine ⟨⟨F, fun v => ?_⟩, fun g v => ?_⟩
  · rw [WithLp.prod_norm_eq_of_L2, hF₁, hF₂, e.norm_map, e.norm_map, norm_smul, norm_smul,
      mul_pow, mul_pow, ← mul_add, parallelogram_law_with_norm ℝ, (ρ (-1)).norm_map]
    rw [show ‖(1 / 2 : ℝ)‖ ^ 2 * (2 * (‖v‖ ^ 2 + ‖v‖ ^ 2)) = ‖v‖ ^ 2 by
      rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring]
    exact Real.sqrt_sq (norm_nonneg v)
  · change F (ρ g v) = EquivariantSanity.signAct g (F v)
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [map_one, map_one]; rfl
    · refine EquivariantSanity.dbl_ext ?_ ?_
      · rw [EquivariantSanity.signAct_fst, hF₁, hF₁, hσ, add_comm]
      · rw [EquivariantSanity.signAct_snd, hF₂, hF₂, hσ, ← map_smul]
        congr 1
        rw [smul_comm, ← neg_sub]
        simp

/-- `j_{false, true} = 1 ⊕ R_π` on `P ⊕ P^σ` (the reflection `σ`); every other `j` is the
identity. -/
def signRotIso : Bool → Bool →
    (WithLp 2 (RealPair × RealPair) →ₗᵢ[ℝ] WithLp 2 (RealPair × RealPair))
  | false, true => (rotIso (Q := ↥EquivariantSanity.realInfty) Real.pi).toLinearIsometry
  | _, _ => LinearIsometry.id

/-- Each `j` commutes with the action of `ℤˣ` on `P ⊕ P^σ`. -/
theorem signRotIso_act (i k : Bool) (g : ℤˣ) (u : WithLp 2 (RealPair × RealPair)) :
    signRotIso i k (pairUniverse.act g u) = pairUniverse.act g (signRotIso i k u) := by
  cases i <;> cases k
  · rfl
  · exact rotLin_signAct _ _ _
  · rfl
  · rfl

/-- `1 = R_0` and `1 ⊕ R_π` are joined by `t ↦ 1 ⊕ R_{πt}`, a path through isometries that
commute with the action of `ℤˣ` on `P ⊕ P^σ` (each `1 ⊕ R_θ` does). -/
theorem joinedIn_id_signRot :
    JoinedIn {f : LinearIsometrySpace (WithLp 2 (RealPair × RealPair))
        (WithLp 2 (RealPair × RealPair)) |
        ∀ (g : ℤˣ) u, f (pairUniverse.act g u) = pairUniverse.act g (f u)}
      ⟨LinearIsometry.id⟩ ⟨signRotIso false true⟩ :=
  ⟨{ toFun := fun t => rotIso (Q := ↥EquivariantSanity.realInfty) (Real.pi * t)
     continuous_toFun := continuous_rotIso (continuous_const.mul continuous_subtype_val)
     source' := congrArg LinearIsometrySpace.mk (LinearIsometry.ext fun u => by
       change rotLin (Real.pi * ((0 : unitInterval) : ℝ)) u = u
       rw [Set.Icc.coe_zero, mul_zero, rotLin_zero])
     target' := by
       change rotIso (Real.pi * ((1 : unitInterval) : ℝ)) = rotIso Real.pi
       rw [Set.Icc.coe_one, mul_one] },
    fun _ g u => rotLin_signAct _ g u⟩

/-- For all `i`, `k`, `l`, the direct `j` from `l` to `i` is joined to the composite through `k`
by a path of isometries commuting with `ℤˣ`: a constant path where they agree, and the rotation
path `1 ≃ 1 ⊕ R_π` at the two triples where they differ. -/
theorem joinedIn_signRotIso_comp (i k l : Bool) :
    JoinedIn {f : LinearIsometrySpace (WithLp 2 (RealPair × RealPair))
        (WithLp 2 (RealPair × RealPair)) |
        ∀ (g : ℤˣ) u, f (pairUniverse.act g u) = pairUniverse.act g (f u)}
      ⟨signRotIso i l⟩ ⟨(signRotIso i k).comp (signRotIso k l)⟩ := by
  cases i <;> cases k <;> cases l <;>
    simp only [signRotIso, LinearIsometry.id_comp, LinearIsometry.comp_id] <;>
    first
      | exact JoinedIn.refl fun _ _ => rfl
      | exact JoinedIn.refl fun g u => rotLin_signAct _ g u
      | exact joinedIn_id_signRot

/-- A coherent system with a non-trivial group and a moving path: `𝒢 = {ℤˣ, ℤˣ}` (two copies
`false`, `true` of `ℤˣ`, the identity as morphism), `U = P ⊕ P^σ` the complete `ℤˣ`-universe,
`j_{false, true} = 1 ⊕ R_π` and every other `j` the identity; at the triples
`(false, true, false)` and `(true, false, true)` the composite `1 ⊕ R_π` is not `j_1 = 1`, and the
two are joined by the rotations `1 ⊕ R_{πt}`, which commute with `ℤˣ`. -/
def signRotationUniverses :
    CoherentUniverses (fun _ : Bool => ℤˣ) fun _ => WithLp 2 (RealPair × RealPair) where
  hom _ _ := {α | ∀ g, α g = g}
  id_mem _ _ := rfl
  comp_mem _ _ _ α δ hα hδ g := (hα (δ g)).trans (hδ g)
  continuous_hom _ _ _ _ := continuous_of_discreteTopology
  gUniverse _ := pairUniverse
  isComplete _ := isComplete_pairUniverse
  iso i k _ := signRotIso i k
  iso_act i k α hα h u := by
    change signRotIso i k (pairUniverse.act (α h) u) = pairUniverse.act h (signRotIso i k u)
    rw [hα h]
    exact signRotIso_act i k h u
  iso_id i := by cases i <;> rfl
  iso_comp_joined i k l α δ hα hδ := (joinedIn_signRotIso_comp i k l).mono fun f hf h u => by
    rw [hα (δ h), hδ h]
    exact hf h u

/-- `1 ⊕ R_π` moves `(0, (e₀, 0))`. -/
theorem rotLin_pi_twistVec :
    rotLin (Q := ↥EquivariantSanity.realInfty) Real.pi twistVec ≠ twistVec := by
  have h := rotLin_angle (show SignOrbit from (-1 : ℤˣ)) twistVec
  rw [show angle (show SignOrbit from (-1 : ℤˣ)) = Real.pi by
    simp only [angle]; push_cast; ring] at h
  rw [h]
  exact signAct_neg_one_twistVec

/-- At the term: the two ends of the path at the triple `(false, true, false)` differ: `j_1 = 1`,
while the composite through `true` is `1 ⊕ R_π`, which moves `(0, (e₀, 0))`; so the path of
`iso_comp_joined` there is not constant. -/
theorem signRotationUniverses_iso_comp_ne :
    signRotationUniverses.iso false false ((MonoidHom.id ℤˣ).comp (MonoidHom.id ℤˣ)) ≠
      (signRotationUniverses.iso false true (MonoidHom.id ℤˣ)).comp
        (signRotationUniverses.iso true false (MonoidHom.id ℤˣ)) := fun h => by
  have := congrArg (fun F : _ →ₗᵢ[ℝ] _ => F twistVec) h
  change twistVec = rotLin Real.pi twistVec at this
  exact rotLin_pi_twistVec this.symm

/-- At the term: the group is not trivial on the universe: `-1` moves `(0, (e₀, 0))` in every
`U_i`. -/
theorem signRotationUniverses_act_ne (i : Bool) :
    (signRotationUniverses.gUniverse i).act (-1) twistVec ≠ twistVec :=
  signAct_neg_one_twistVec

/-- Separation from `doubledUniverses`: there every composite `j_δ ∘ j_α` equals `j_{αδ}`
(`σ² = 1`), so its path clause holds by constant paths; in `signRotationUniverses` they differ at
a triple of morphisms of `𝒢`, so no constant path joins them. -/
theorem signRotationUniverses_separates :
    (∀ (i k l : Bool × Subgroup ℤˣ) (α : ↥k.2 →* ↥l.2) (δ : ↥i.2 →* ↥k.2),
        doubledUniverses.iso i l (α.comp δ) =
          (doubledUniverses.iso i k δ).comp (doubledUniverses.iso k l α)) ∧
      ∃ i k l, ∃ α ∈ signRotationUniverses.hom k l, ∃ δ ∈ signRotationUniverses.hom i k,
        signRotationUniverses.iso i l (α.comp δ) ≠
          (signRotationUniverses.iso i k δ).comp (signRotationUniverses.iso k l α) :=
  ⟨fun i k l _ _ => doubledIso_comp i k l, false, true, false, MonoidHom.id ℤˣ, fun _ => rfl,
    MonoidHom.id ℤˣ, fun _ => rfl, signRotationUniverses_iso_comp_ne⟩

end CoherentSign

end ChangeOfGroupSanity.Models

/-- The wide `Z_n` still bounds the target type: on `U = U' = ℝ`, with `V 0 0 = ℝ` and
`V' 2 0 = ℝ` (all other summands `0`), the identity, carrying type `0` into type `2`, is not in
`Z_1`, whose type bound at `k = i = 0` is `1`.
Catalogue: ht-con-the-space-z-of-bounded-linear-isometries-u-u-and-its-g-homot. -/
theorem LinearIsometrySpace.id_not_mem_boundedFiltration_one_of_type_overshoot :
    (⟨LinearIsometry.id⟩ : LinearIsometrySpace ℝ ℝ) ∉ boundedFiltration
      (fun k i : ℕ => if k = 0 ∧ i = 0 then (⊤ : Submodule ℝ ℝ) else ⊥)
      (fun k i : ℕ => if k = 2 ∧ i = 0 then (⊤ : Submodule ℝ ℝ) else ⊥) 1 := by
  intro hf
  have h := hf 0 0 1 (by simp)
  have hle : (⨆ (k' : Fin (1 * (0 + 0 + 1) + 1)) (i' : Fin (1 * (0 + 0 + 1) + 1)),
      (fun k i : ℕ => if k = 2 ∧ i = 0 then (⊤ : Submodule ℝ ℝ) else ⊥) k' i') ≤ ⊥ :=
    iSup₂_le fun k' _ => by
      have : (k' : ℕ) ≠ 2 := by have := k'.2; omega
      simp [this]
  exact one_ne_zero ((Submodule.mem_bot ℝ).1 (hle h))

end CoordinateFree
