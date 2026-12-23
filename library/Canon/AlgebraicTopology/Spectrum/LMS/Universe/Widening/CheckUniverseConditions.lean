import Canon.AlgebraicTopology.Spectrum.LMS.Universe
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section

namespace CoordinateFree.LMSUniverseWidening.Exhaustion

open CoordinateFree Module

variable {G : Type*} [Group G] [TopologicalSpace G]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

omit [TopologicalSpace G] in
/-- Every vector lies in a finite-dimensional invariant subspace if and only if every
finite-dimensional subspace lies in one: the second is the condition `exists_invariant_le` of a
`G`-universe.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §2, unnumbered, prose.
See more: Gepner–Meier, On equivariant topological modular forms, p. 45, prose.
See more: Mandell, May, Equivariant orthogonal spectra and S-modules, Ch. II, Definition 1.1
(universe, complete, trivial); Definition 1.2 (G-prespectrum); Arzhantsev, Zaidenberg, Borel
subalgebras of Lie algebras of vector fields, arXiv:2510.17223.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 1.1 (Chapter II).
See more: Schwede, Global homotopy theory, Definition 1.1.12 (complete G-universe).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 241.
See more: Mandell, May, Equivariant orthogonal spectra and S-modules, Ch. II, Definition 1.1
(complete).
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered (complete universe).
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered (G-universe).
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.2.9.
See more: Schwede, Global homotopy theory, Definition 1.1.12 (G-universe).
Catalogue: ht-def-g-universe. -/
theorem exists_invariant_le_iff (act : G →* (U ≃ₗᵢ[ℝ] U)) :
    (∀ W : Submodule ℝ U, FiniteDimensional ℝ W →
      ∃ V : Submodule ℝ U, FiniteDimensional ℝ V ∧ (∀ g, ∀ v ∈ V, act g v ∈ V) ∧ W ≤ V) ↔
    ∀ u : U,
      ∃ V : Submodule ℝ U, FiniteDimensional ℝ V ∧ (∀ g, ∀ v ∈ V, act g v ∈ V) ∧ u ∈ V := by
  constructor
  · intro h u
    obtain ⟨V, h₁, h₂, h₃⟩ := h (ℝ ∙ u) inferInstance
    exact ⟨V, h₁, h₂, h₃ (Submodule.mem_span_singleton_self u)⟩
  · intro h W hW
    have key : ∀ s : Finset U, ∃ V : Submodule ℝ U, FiniteDimensional ℝ V ∧
        (∀ g, ∀ v ∈ V, act g v ∈ V) ∧ Submodule.span ℝ (s : Set U) ≤ V := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨⊥, inferInstance, fun g v hv => ?_, by simp⟩
        rw [(Submodule.mem_bot ℝ).1 hv, map_zero]
        exact zero_mem _
      | insert a s _ ih =>
        obtain ⟨V₁, hV₁, hi₁, hs₁⟩ := ih
        obtain ⟨V₂, hV₂, hi₂, ha₂⟩ := h a
        refine ⟨V₁ ⊔ V₂, inferInstance, fun g v hv => ?_, ?_⟩
        · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
          rw [map_add]
          exact Submodule.add_mem_sup (hi₁ g y hy) (hi₂ g z hz)
        · rw [Finset.coe_insert, Submodule.span_insert]
          exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
            (Submodule.mem_sup_right ha₂)) (hs₁.trans le_sup_left)
    obtain ⟨s, rfl⟩ := (Submodule.fg_iff_finiteDimensional W).2 hW
    exact key s

omit [TopologicalSpace G] in
/-- `U` is the supremum of its finite-dimensional invariant subspaces if and only if every
vector lies in one of them.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §2, unnumbered, prose.
See more: Gepner–Meier, On equivariant topological modular forms, p. 45, prose.
See more: Mandell, May, Equivariant orthogonal spectra and S-modules, Ch. II, Definition 1.1
(universe, complete, trivial); Definition 1.2 (G-prespectrum); Arzhantsev, Zaidenberg, Borel
subalgebras of Lie algebras of vector fields, arXiv:2510.17223.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 1.1 (Chapter II).
See more: Schwede, Global homotopy theory, Definition 1.1.12 (complete G-universe).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 241.
See more: Mandell, May, Equivariant orthogonal spectra and S-modules, Ch. II, Definition 1.1
(complete).
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered (complete universe).
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered (G-universe).
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.2.9.
See more: Schwede, Global homotopy theory, Definition 1.1.12 (G-universe).
Catalogue: ht-def-g-universe. -/
theorem sSup_invariant_eq_top_iff (act : G →* (U ≃ₗᵢ[ℝ] U)) :
    sSup {V : Submodule ℝ U | FiniteDimensional ℝ V ∧ ∀ g, ∀ v ∈ V, act g v ∈ V} = ⊤ ↔
    ∀ u : U,
      ∃ V : Submodule ℝ U, FiniteDimensional ℝ V ∧ (∀ g, ∀ v ∈ V, act g v ∈ V) ∧ u ∈ V := by
  have hne : {V : Submodule ℝ U | FiniteDimensional ℝ V ∧ ∀ g, ∀ v ∈ V, act g v ∈ V}.Nonempty :=
    ⟨⊥, inferInstance, fun g v hv => by rw [(Submodule.mem_bot ℝ).1 hv, map_zero]; exact zero_mem _⟩
  have hdir : DirectedOn (· ≤ ·)
      {V : Submodule ℝ U | FiniteDimensional ℝ V ∧ ∀ g, ∀ v ∈ V, act g v ∈ V} := by
    rintro V₁ ⟨hV₁, hi₁⟩ V₂ ⟨hV₂, hi₂⟩
    refine ⟨V₁ ⊔ V₂, ⟨inferInstance, fun g v hv => ?_⟩, le_sup_left, le_sup_right⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    exact Submodule.add_mem_sup (hi₁ g y hy) (hi₂ g z hz)
  constructor
  · intro h u
    obtain ⟨V, ⟨h₁, h₂⟩, h₃⟩ :=
      (Submodule.mem_sSup_of_directed hne hdir).1 (h ▸ Submodule.mem_top : u ∈ _)
    exact ⟨V, h₁, h₂, h₃⟩
  · intro h
    refine eq_top_iff.2 fun u _ => ?_
    obtain ⟨V, h₁, h₂, h₃⟩ := h u
    exact (Submodule.mem_sSup_of_directed hne hdir).2 ⟨V, ⟨h₁, h₂⟩, h₃⟩

/-- The square of the norm of a finite sum of pairwise orthogonal vectors is the sum of the
squares of their norms. -/
theorem norm_sum_sq_of_inner_eq_zero {ι : Type*} (s : Finset ι) (x : ι → U)
    (h : ∀ i j, i ≠ j → inner ℝ (x i) (x j) = 0) :
    ‖∑ i ∈ s, x i‖ ^ 2 = ∑ i ∈ s, ‖x i‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single i (fun j _ hj => h i j (Ne.symm hj))
    (fun hi' => absurd hi hi'), real_inner_self_eq_norm_sq]

omit [TopologicalSpace G] in
/-- For a finite-dimensional subspace `V`, if for every finite-dimensional `W` there is an
equivariant linear isometry `V → U` with range orthogonal to `W` (the condition `exists_copy`
at `V`), then there is a sequence of equivariant linear isometries `V → U` with pairwise
orthogonal ranges: the `n`-th is orthogonal to the sum of the ranges of the earlier ones.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §2, unnumbered, prose.
See more: Gepner–Meier, On equivariant topological modular forms, p. 45, prose.
See more: Mandell, May, Equivariant orthogonal spectra and S-modules, Ch. II, Definition 1.1
(universe, complete, trivial); Definition 1.2 (G-prespectrum); Arzhantsev, Zaidenberg, Borel
subalgebras of Lie algebras of vector fields, arXiv:2510.17223.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 1.1 (Chapter II).
See more: Schwede, Global homotopy theory, Definition 1.1.12 (complete G-universe).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 241.
See more: Mandell, May, Equivariant orthogonal spectra and S-modules, Ch. II, Definition 1.1
(complete).
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered (complete universe).
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered (G-universe).
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.2.9.
See more: Schwede, Global homotopy theory, Definition 1.1.12 (G-universe).
Catalogue: ht-def-g-universe. -/
theorem exists_orthogonal_copies_of_exists_copy (act : G →* (U ≃ₗᵢ[ℝ] U))
    (V : Submodule ℝ U) (hV : FiniteDimensional ℝ V)
    (hcopy : ∀ W : Submodule ℝ U, FiniteDimensional ℝ W → ∃ f : V →ₗᵢ[ℝ] U,
      (∀ g (v v' : V), (v' : U) = act g v → f v' = act g (f v)) ∧ ∀ v, f v ∈ Wᗮ) :
    ∃ f : ℕ → (V →ₗᵢ[ℝ] U),
      (∀ n g (v v' : V), (v' : U) = act g v → f n v' = act g (f n v)) ∧
      ∀ m n, m ≠ n → ∀ v w : V, inner ℝ (f m v) (f n w) = 0 := by
  choose F hFe hFo using fun W : {W : Submodule ℝ U // FiniteDimensional ℝ W} => hcopy W.1 W.2
  let step : {W : Submodule ℝ U // FiniteDimensional ℝ W} →
      {W : Submodule ℝ U // FiniteDimensional ℝ W} := fun W =>
    ⟨W.1 ⊔ LinearMap.range (F W).toLinearMap, by have := W.2; infer_instance⟩
  let S : ℕ → {W : Submodule ℝ U // FiniteDimensional ℝ W} := fun n =>
    Nat.rec ⟨⊥, inferInstance⟩ (fun _ W => step W) n
  have hmono : Monotone fun n => (S n).1 :=
    monotone_nat_of_le_succ fun n => (le_sup_left : (S n).1 ≤ (step (S n)).1)
  have hlt : ∀ m n, m < n → ∀ v w : V, inner ℝ (F (S m) v) (F (S n) w) = 0 := by
    intro m n hmn v w
    have hm : F (S m) v ∈ (S n).1 :=
      hmono (Nat.succ_le_of_lt hmn)
        (Submodule.mem_sup_right (LinearMap.mem_range_self (F (S m)).toLinearMap v))
    exact Submodule.inner_right_of_mem_orthogonal hm (hFo (S n) w)
  refine ⟨fun n => F (S n), fun n => hFe (S n), fun m n hmn v w => ?_⟩
  rcases lt_or_gt_of_ne hmn with h | h
  · exact hlt m n h v w
  · rw [real_inner_comm]
    exact hlt n m h w v

omit [TopologicalSpace G] in
/-- For a finite-dimensional subspace `V`, a sequence of equivariant linear isometries `V → U`
with pairwise orthogonal ranges gives, for every finite-dimensional `W`, an equivariant linear
isometry `V → U` with range orthogonal to `W`: among more than `dim Hom(V, W)` of the copies
some combination `∑ cᵢ fᵢ` with `∑ cᵢ² = 1` has zero projection onto `W`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §2, unnumbered, prose.
See more: Gepner–Meier, On equivariant topological modular forms, p. 45, prose.
See more: Mandell, May, Equivariant orthogonal spectra and S-modules, Definition 1.1.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 1.1 (Chapter II).
See more: Schwede, Global homotopy theory, Definition 1.1.12 (complete G-universe).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 241.
See more: Mandell, May, Equivariant orthogonal spectra and S-modules, Ch. II, Definition 1.1
(complete).
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered (complete universe).
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered (G-universe).
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.2.9.
See more: Schwede, Global homotopy theory, Definition 1.1.12 (G-universe).
Catalogue: ht-def-g-universe. -/
theorem exists_copy_of_exists_orthogonal_copies (act : G →* (U ≃ₗᵢ[ℝ] U))
    (V : Submodule ℝ U) (hV : FiniteDimensional ℝ V)
    (hseq : ∃ f : ℕ → (V →ₗᵢ[ℝ] U),
      (∀ n g (v v' : V), (v' : U) = act g v → f n v' = act g (f n v)) ∧
      ∀ m n, m ≠ n → ∀ v w : V, inner ℝ (f m v) (f n w) = 0)
    (W : Submodule ℝ U) (hW : FiniteDimensional ℝ W) :
    ∃ f : V →ₗᵢ[ℝ] U, (∀ g (v v' : V), (v' : U) = act g v → f v' = act g (f v)) ∧
      ∀ v, f v ∈ Wᗮ := by
  obtain ⟨f, hfe, hfo⟩ := hseq
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  let N := finrank ℝ (V →ₗ[ℝ] W) + 1
  let P : U →ₗ[ℝ] W := (W.orthogonalProjectionOnto : U →L[ℝ] W)
  let T : (Fin N → ℝ) →ₗ[ℝ] (V →ₗ[ℝ] W) :=
    ∑ i : Fin N, (LinearMap.proj i : (Fin N → ℝ) →ₗ[ℝ] ℝ).smulRight (P ∘ₗ (f i).toLinearMap)
  have hT : ∀ c v, T c v = ∑ i : Fin N, c i • P (f i v) := by
    intro c v
    simp [T, LinearMap.sum_apply]
  have hker : LinearMap.ker T ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [Module.finrank_fin_fun]; omega)
  obtain ⟨c, hcT, hc0⟩ := (Submodule.ne_bot_iff _).1 hker
  rw [LinearMap.mem_ker] at hcT
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hc0
  set s := ∑ i : Fin N, c i ^ 2 with hs_def
  have hs : 0 < s :=
    Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ _, sq_pos_iff.2 hi₀⟩
  let d : Fin N → ℝ := (Real.sqrt s)⁻¹ • c
  have hdT : T d = 0 := by rw [map_smul, hcT, smul_zero]
  have hd1 : ∑ i : Fin N, d i ^ 2 = 1 := by
    simp only [d, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow,
      Real.sq_sqrt hs.le, ← hs_def, inv_mul_cancel₀ hs.ne']
  let L : V →ₗ[ℝ] U := ∑ i : Fin N, d i • (f i).toLinearMap
  have hL : ∀ v, L v = ∑ i : Fin N, d i • f i v := by
    intro v
    simp [L, LinearMap.sum_apply]
  have hnorm : ∀ v, ‖L v‖ = ‖v‖ := by
    intro v
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [hL, norm_sum_sq_of_inner_eq_zero]
    · simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, LinearIsometry.norm_map,
        ← Finset.sum_mul, hd1, one_mul]
    · intro i j hij
      rw [real_inner_smul_left, real_inner_smul_right,
        hfo i j (fun h => hij (Fin.ext h)) v v, mul_zero, mul_zero]
  refine ⟨{ toLinearMap := L, norm_map' := hnorm }, fun g v v' hv => ?_, fun v => ?_⟩
  · change L v' = act g (L v)
    rw [hL, hL, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hfe i g v v' hv, map_smul]
  · change L v ∈ Wᗮ
    rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff, hL]
    have h := hT d v
    rw [hdT, LinearMap.zero_apply] at h
    change P _ = 0
    rw [map_sum]
    simpa only [map_smul] using h.symm

omit [TopologicalSpace G] in
/-- The condition `exists_copy` at a finite-dimensional subspace `V` holds if and only if there
is a sequence of equivariant linear isometries `V → U` with pairwise orthogonal ranges.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §2, unnumbered, prose.
See more: Gepner–Meier, On equivariant topological modular forms, p. 45, prose.
See more: Mandell, May, Equivariant orthogonal spectra and S-modules, Ch. II, Definition 1.1
(universe, complete, trivial); Definition 1.2 (G-prespectrum); Arzhantsev, Zaidenberg, Borel
subalgebras of Lie algebras of vector fields, arXiv:2510.17223.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 1.1 (Chapter II).
See more: Schwede, Global homotopy theory, Definition 1.1.12 (complete G-universe).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 241.
See more: Mandell, May, Equivariant orthogonal spectra and S-modules, Ch. II, Definition 1.1
(complete).
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered (complete universe).
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered (G-universe).
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.2.9.
See more: Schwede, Global homotopy theory, Definition 1.1.12 (G-universe).
Catalogue: ht-def-g-universe. -/
theorem exists_copy_iff_exists_orthogonal_copies (act : G →* (U ≃ₗᵢ[ℝ] U))
    (V : Submodule ℝ U) (hV : FiniteDimensional ℝ V) :
    (∀ W : Submodule ℝ U, FiniteDimensional ℝ W → ∃ f : V →ₗᵢ[ℝ] U,
      (∀ g (v v' : V), (v' : U) = act g v → f v' = act g (f v)) ∧ ∀ v, f v ∈ Wᗮ) ↔
    ∃ f : ℕ → (V →ₗᵢ[ℝ] U),
      (∀ n g (v v' : V), (v' : U) = act g v → f n v' = act g (f n v)) ∧
      ∀ m n, m ≠ n → ∀ v w : V, inner ℝ (f m v) (f n w) = 0 :=
  ⟨exists_orthogonal_copies_of_exists_copy act V hV,
    fun h W hW => exists_copy_of_exists_orthogonal_copies act V hV h W hW⟩

/-- In a `G`-universe, every finite-dimensional invariant subspace `V` has a sequence of
equivariant linear isometries `V → U` (equivariant in the sense of `exists_copy`) with pairwise
orthogonal ranges.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §2, unnumbered, prose.
See more: Gepner–Meier, On equivariant topological modular forms, p. 45, prose.
See more: Mandell, May, Equivariant orthogonal spectra and S-modules, Ch. II, Definition 1.1
(universe, complete, trivial); Definition 1.2 (G-prespectrum); Arzhantsev, Zaidenberg, Borel
subalgebras of Lie algebras of vector fields, arXiv:2510.17223.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 1.1 (Chapter II).
See more: Schwede, Global homotopy theory, Definition 1.1.12 (complete G-universe).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 241.
See more: Mandell, May, Equivariant orthogonal spectra and S-modules, Ch. II, Definition 1.1
(complete).
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered (complete universe).
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered (G-universe).
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.2.9.
See more: Schwede, Global homotopy theory, Definition 1.1.12 (G-universe).
Catalogue: ht-def-g-universe. -/
theorem exists_orthogonal_copies (𝒰 : GUniverse G U) (V : Submodule ℝ U)
    (hV : FiniteDimensional ℝ V) (hinv : ∀ g, ∀ v ∈ V, 𝒰.act g v ∈ V) :
    ∃ f : ℕ → (V →ₗᵢ[ℝ] U),
      (∀ n g (v v' : V), (v' : U) = 𝒰.act g v → f n v' = 𝒰.act g (f n v)) ∧
      ∀ m n, m ≠ n → ∀ v w : V, inner ℝ (f m v) (f n w) = 0 :=
  exists_orthogonal_copies_of_exists_copy 𝒰.act V hV fun W hW => 𝒰.exists_copy V W hV hW hinv

omit [TopologicalSpace G] in
/-- For an action by linear isometric equivalences in which every finite-dimensional invariant
subspace has a sequence of equivariant linear isometries into `U` with pairwise orthogonal
ranges, the condition `exists_copy` of a `G`-universe holds: every finite-dimensional invariant
`V` has, for every finite-dimensional `W`, an equivariant copy with range orthogonal to `W`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §2, unnumbered, prose.
See more: Gepner–Meier, On equivariant topological modular forms, p. 45, prose.
See more: Mandell, May, Equivariant orthogonal spectra and S-modules, Definition 1.1.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 1.1 (Chapter II).
See more: Schwede, Global homotopy theory, Definition 1.1.12 (complete G-universe).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 241.
See more: Mandell, May, Equivariant orthogonal spectra and S-modules, Ch. II, Definition 1.1
(complete).
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered (complete universe).
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered (G-universe).
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.2.9.
See more: Schwede, Global homotopy theory, Definition 1.1.12 (G-universe).
Catalogue: ht-def-g-universe. -/
theorem exists_copy_of_forall_orthogonal_copies (act : G →* (U ≃ₗᵢ[ℝ] U))
    (hseq : ∀ V : Submodule ℝ U, FiniteDimensional ℝ V → (∀ g, ∀ v ∈ V, act g v ∈ V) →
      ∃ f : ℕ → (V →ₗᵢ[ℝ] U),
        (∀ n g (v v' : V), (v' : U) = act g v → f n v' = act g (f n v)) ∧
        ∀ m n, m ≠ n → ∀ v w : V, inner ℝ (f m v) (f n w) = 0) :
    ∀ V W : Submodule ℝ U, FiniteDimensional ℝ V → FiniteDimensional ℝ W →
      (∀ g, ∀ v ∈ V, act g v ∈ V) → ∃ f : V →ₗᵢ[ℝ] U,
        (∀ g (v v' : V), (v' : U) = act g v → f v' = act g (f v)) ∧ ∀ v, f v ∈ Wᗮ :=
  fun V W hV hW hinv => exists_copy_of_exists_orthogonal_copies act V hV (hseq V hV hinv) W hW

end CoordinateFree.LMSUniverseWidening.Exhaustion
