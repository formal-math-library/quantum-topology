/-
Homeomorphisms that are the identity somewhere keep local orientations.
-/
import Canon.Lemmas.ComplementaryLemmas.Newman.Push

/-!
# Homeomorphisms that are the identity somewhere

On a connected open piece of `ℝⁿ`, `n > 0`, an open embedding into itself that is the identity on a
non-empty open set keeps a locally consistent family of non-zero classes of the local homology in
degree `n`.

## Main results

* `ComplementaryLemmas.Newman.exists_family_push_eq`
* `ComplementaryLemmas.Newman.exists_family_restrict`: the family on an open subset.
-/

open AlgebraicTopology Function Set Topology

universe v

namespace ComplementaryLemmas.Newman

variable {R : Type v} [CommRing R] {d : ℕ} {X : Type} [TopologicalSpace X]

/-- **A homeomorphism that is the identity somewhere keeps local orientations.** -/
theorem exists_family_push_eq [Nontrivial R] [PreconnectedSpace X]
    {j : C(X, EuclideanSpace ℝ (Fin (d + 1)))} (hj : IsOpenEmbedding j) {f : C(X, X)}
    (hf : IsOpenEmbedding f) {V : Set X} (hV : IsOpen V) (hne : V.Nonempty)
    (hfix : ∀ x ∈ V, f x = x) :
    ∃ μ : ∀ x : X, homologyAlong R ({x} : Set X) (d + 1),
      IsLocallyConsistent R (d + 1) μ ∧ (∀ x, μ x ≠ 0) ∧
        ∀ x (h : f ⁻¹' {f x} ⊆ {x}), push R f h (d + 1) (μ x) = μ (f x) := by
  have : T2Space X := hj.isEmbedding.t2Space
  have : RegularSpace X := hj.isInducing.regularSpace
  obtain ⟨ν, hν0, hν⟩ := homologyAlong.exists_isLocallyConsistent_euclideanSpace R (d + 1)
  obtain ⟨μ, hμν⟩ := homologyAlong.exists_map_eq j hj ν
  have hμ := hν.of_map_eq j hj hμν
  obtain ⟨μ', hμ'⟩ := homologyAlong.exists_map_eq f hf μ
  -- the family and its pull-back agree at a point where the map is the identity
  obtain ⟨v₀⟩ := hne.to_subtype
  have h₀ : μ' v₀ = μ v₀ := by
    refine (homologyAlong.bijective_map R f hf v₀ (d + 1)).1 ((hμ' v₀).trans ?_)
    let ι : C(V, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have hι : IsOpenEmbedding ι := hV.isOpenEmbedding_subtypeVal
    have hA : ({v₀} : Set V) = ι ⁻¹' {(v₀ : X)} := by
      ext z
      exact Subtype.ext_iff
    obtain ⟨m, hm⟩ := (bijective_push_of_isOpenEmbedding R hι isClosed_singleton
      (singleton_subset_iff.2 ⟨v₀, rfl⟩) hA (d + 1)).2 (μ v₀)
    have h1 : f.comp ι = ι := ContinuousMap.ext fun z => hfix z z.2
    have h2 : ∀ (y : X) (_ : y = v₀) (h : ι ⁻¹' {y} ⊆ ({v₀} : Set V)),
        push R ι h (d + 1) m = μ y := by
      rintro _ rfl _
      exact hm
    have h5 : f ⁻¹' {f v₀} ⊆ ({(v₀ : X)} : Set X) := fun z hz => hf.injective hz
    have h6 := push_push R h1 hA.ge h5 (d + 1) m
    rw [hm, h2 _ (hfix v₀ v₀.2)] at h6
    exact h6.symm
  have hchart : ∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (d + 1))),
      x ∈ e.source := fun x => by
    have : Nonempty X := ⟨x⟩
    exact ⟨hj.toOpenPartialHomeomorph j, mem_univ x⟩
  have h : ∀ x, μ' x = μ x := (hμ.of_map_eq f hf hμ').eq_of_eq hchart hμ h₀
  refine ⟨μ, hμ, fun x hx => ?_, fun x _ => (congrArg _ (h x).symm).trans (hμ' x)⟩
  have hb := hν0 (j x)
  rw [← hμν x, hx, map_zero] at hb
  exact zero_ne_one (hb.1 ((smul_zero (0 : R)).trans (smul_zero (1 : R)).symm))

/-- **The restriction to an open subset** of a family that a map keeps. -/
theorem exists_family_restrict [T3Space X] {f : C(X, X)} (hf : Injective f)
    {μ : ∀ x : X, homologyAlong R ({x} : Set X) (d + 1)} (hμ : IsLocallyConsistent R (d + 1) μ)
    (hμ0 : ∀ x, μ x ≠ 0)
    (hfμ : ∀ x (h : f ⁻¹' {f x} ⊆ {x}), push R f h (d + 1) (μ x) = μ (f x)) {Y : Type}
    [TopologicalSpace Y] {ι : C(Y, X)} (hι : IsOpenEmbedding ι) {f' : C(Y, Y)}
    (hf' : ∀ y, ι (f' y) = f (ι y)) :
    ∃ ν : ∀ y : Y, homologyAlong R ({y} : Set Y) (d + 1),
      IsLocallyConsistent R (d + 1) ν ∧ (∀ y, ν y ≠ 0) ∧
        ∀ y (h : f' ⁻¹' {f' y} ⊆ {y}), push R f' h (d + 1) (ν y) = ν (f' y) := by
  obtain ⟨ν, hν⟩ := homologyAlong.exists_map_eq ι hι μ
  refine ⟨ν, hμ.of_map_eq ι hι hν, fun y hy => hμ0 (ι y) ?_, fun y h => ?_⟩
  · rw [← hν y, hy, map_zero]
  · have h1 : ι ⁻¹' {ι (f' y)} ⊆ ({f' y} : Set Y) := fun z hz => hι.injective hz
    have h2 : ι ⁻¹' {ι y} ⊆ ({y} : Set Y) := fun z hz => hι.injective hz
    have h3 : ∀ z (_ : z = f (ι y)) (h : f ⁻¹' {z} ⊆ {ι y}),
        push R f h (d + 1) (μ (ι y)) = μ z := by
      rintro _ rfl h
      exact hfμ _ h
    have h4 : f ⁻¹' {ι (f' y)} ⊆ ({ι y} : Set X) := fun z hz => hf ((hf' y).symm.trans hz.symm).symm
    have h5 : push R ι h2 (d + 1) (ν y) = μ (ι y) := hν y
    refine (homologyAlong.bijective_map R ι hι (f' y) (d + 1)).1 (Eq.trans ?_ (hν (f' y)).symm)
    refine (push_push R (ContinuousMap.ext hf' : ι.comp f' = f.comp ι) h h1 (d + 1) (ν y)).trans ?_
    rw [← push_push R rfl h2 h4, h5, h3 _ (hf' y)]

end ComplementaryLemmas.Newman
