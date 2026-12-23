import Canon.AlgebraicTopology.Spectrum.Tested
import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Points

/-!
# Maps of spectra from functions on points

A function on the points of a tested prespectrum that moves the levels by an isometry `i` and
respects structure maps and continuous families is a map of spectra to a pull-back along `i`.

## Main results

* `ComplementaryLemmas.LinearSmash.exists_hom_pullback`: the map.
-/

universe u

open CategoryTheory CoordinateFree OnePoint
open CoordinateFree.IndexingSet (mapIsometry)

noncomputable section

namespace ComplementaryLemmas.LinearSmash

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

variable (U) in
theorem nontrivial_of_isUniverse [IsUniverse U] : Nontrivial U :=
  (rank_pos_iff_nontrivial (R := ℝ)).1 (IsUniverse.rank_eq_aleph0 (U := U) ▸ Cardinal.aleph0_pos)

/-- A function on points over an isometry `i` is a map to the pull-back along `i`. -/
theorem exists_hom_pullback [Nontrivial U]
    {X : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)} (hX : IsTested X)
    {Y : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)} {i : U →ₗᵢ[ℝ] U}
    {f : (Σ V : Level U, X.space V) → Σ V : Level U, Y.obj.space V}
    (hl : ∀ x, (f x).1 = mapIsometry i x.1)
    (hp : ∀ W a x, f (push X W a x) = push Y.obj (mapIsometry i W) (i a) (f x))
    (hf : ∀ (V : Level U) (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
      (x : C(K, X.space V)),
        ∃ (W : Level U) (y : C(K, Y.obj.space W)), ∀ k, f ⟨V, x k⟩ = ⟨W, y k⟩) :
    ∃ φ : X ⟶ Y.obj.pullback i, ∀ V x, f ⟨V, x⟩ = ⟨mapIsometry i V, φ.map V x⟩ := by
  have h (V : Level U) (x : X.space V) :
      ∃ y : Y.obj.space (mapIsometry i V), f ⟨V, x⟩ = ⟨_, y⟩ := by
    have h := hl ⟨V, x⟩
    generalize f ⟨V, x⟩ = z at h
    obtain ⟨W, y⟩ := z
    subst h
    exact ⟨y, rfl⟩
  choose φ hφ using h
  have inj {V : Level U} {y z : Y.obj.space V}
      (e : (⟨V, y⟩ : Σ V : Level U, Y.obj.space V) = ⟨V, z⟩) : y = z :=
    eq_of_heq (Sigma.ext_iff.1 e).2
  have hb (V : Level U) : φ V (X.base V) = Y.obj.base _ := by
    obtain ⟨a, ha⟩ := exists_ne (0 : U)
    have h₁ : ¬(V.1 ≤ V.1 ∧ a ∈ V.1 ⊓ V.1ᗮ) := fun e =>
      ha ((Submodule.mem_bot ℝ).1 (V.1.orthogonal_disjoint.le_bot e.2))
    have h₂ := hp V a ⟨V, X.base V⟩
    rw [push_of_not X h₁, hφ, push_of_not Y.obj (mt (mem_complement_iff i V V a).1 h₁)] at h₂
    exact inj h₂
  have hs (V W : Level U) (hVW : V.1 ≤ W.1) (x : X.space V) (a) :
      φ W (X.structureMap V W hVW (x, a)) = (Y.obj.pullback i).structureMap V W hVW (φ V x, a) := by
    induction a using OnePoint.rec with
    | infty =>
      exact ((congrArg (φ W) (X.structureMap_infty V W hVW x)).trans (hb W)).trans
        ((Y.obj.pullback i).structureMap_infty V W hVW _).symm
    | coe a =>
      have h₂ := hp W a ⟨V, x⟩
      rw [push_of_mem X hVW, hφ, hφ] at h₂
      exact inj (h₂.trans (push_of_mem Y.obj (Submodule.map_mono hVW) (φ V x)
        ⟨i a, ((mem_complement_iff i V W a).2 ⟨hVW, a.2⟩).2⟩))
  refine ⟨⟨fun V => ⟨φ V, hX ((Spectrum.pullback i).obj Y) φ hb hs (fun V P _ _ _ z => ?_) V⟩, hb,
    fun V W h p => hs V W h p.1 p.2⟩, hφ⟩
  obtain ⟨W, y, hy⟩ := hf V P z
  rcases isEmpty_or_nonempty P with hP | ⟨⟨p₀⟩⟩
  · exact continuous_of_const fun p => hP.elim p
  · obtain rfl : mapIsometry i V = W := congrArg Sigma.fst ((hφ V (z p₀)).symm.trans (hy p₀))
    exact y.continuous.congr fun p => inj ((hy p).symm.trans (hφ V (z p)))

end ComplementaryLemmas.LinearSmash
