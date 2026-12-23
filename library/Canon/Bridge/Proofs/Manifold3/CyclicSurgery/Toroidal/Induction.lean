/-
The distance bound by induction on a family of bands with atoroidal pieces.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.Core
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.FamilySplit
import Canon.Manifold3.CyclicSurgery.Proofs.Reduction.BoundaryTorus

/-!
# The induction of the toroidal case

A manifold bounded by one torus with first Betti number at most one has bands whose pieces are
geometrically atoroidal.  Without bands it is atoroidal.  Otherwise the piece at the boundary
torus is split from far sides, each with fewer bands, for which the bound holds by induction; so
the bound for all these manifolds follows from the one for such a split.

## Main results

* `Manifold3.CyclicSurgery.IsTorusCut.isIrreducible_right`
* `Manifold3.CyclicSurgery.boundsCyclicSlopes_of_core`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff
open NormalSurfaces.TorusUniqueness (IsGeomAtoroidal IsToralPiece)

namespace Manifold3.CyclicSurgery

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

omit [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- A side of an injective bicollared torus in an irreducible manifold is irreducible. -/
theorem IsTorusCut.isIrreducible_right {e : (Circle × Circle) × ℝ → M} {A B : Set M}
    (hc : IsTorusCut e A B) (hirr : Canon.IsIrreducible M)
    (hinj : ∀ x, Injective (FundamentalGroup.map (bandTorus hc.isOpenEmbedding 0) x)) :
    Canon.IsIrreducible B := by
  let b : Unit → (Circle × Circle) × ℝ → M := fun _ p => e (p.1, p.2 - 1)
  have hbe : ∀ i, IsOpenEmbedding (b i) := fun _ => hc.isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap (Homeomorph.subRight (1 : ℝ)).isOpenEmbedding)
  have hb : IsTorusBands b :=
    { isOpenEmbedding := hbe
      pairwise_disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
      injective := fun i x => by
        have h := injective_map_bandTorus hc.isOpenEmbedding hinj (-1) x
        have e' : bandTorus (hbe i) 0 = bandTorus hc.isOpenEmbedding (-1) :=
          ContinuousMap.ext fun y => show e (y, 0 - 1) = e (y, -1) by rw [zero_sub]
        rw [← e'] at h
        exact h }
  have hBsub : B ⊆ bandCut b := fun y hy h => by
    obtain ⟨_, p, hp, rfl⟩ := mem_iUnion.1 h
    have h1 : 0 ≤ p.2 - 1 := (hc.mem_right_iff (p.1, p.2 - 1)).1 hy
    linarith [hp.2]
  have hy₀ : e ((1, 1), 0) ∈ B := (hc.mem_right_iff _).2 le_rfl
  have hM := TopManifold.IsTopologicalManifold.of_chartedSpace (n := 3) (X := M)
  have := hM.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hBc : IsPreconnected B := isPreconnected_iff_preconnectedSpace.2
    hc.pathConnectedSpace_right.connectedSpace.toPreconnectedSpace
  have hU : IsOpen (e '' {p | p.2 ∈ Ioi (-2 : ℝ)}) :=
    hc.isOpenEmbedding.isOpenMap _ (isOpen_Ioi.preimage continuous_snd)
  -- the piece is the side
  suffices h : connectedComponentIn (bandCut b) (e ((1, 1), 0)) = B by
    have := hb.isIrreducible_piece hirr (hBsub hy₀)
    rwa [h] at this
  refine Subset.antisymm (fun y hy => ?_) (hBc.subset_connectedComponentIn hy₀ hBsub)
  have hnot : ∀ z ∈ connectedComponentIn (bandCut b) (e ((1, 1), 0)), z ∉ B →
      z ∈ A ∩ (e '' {p | p.2 ∈ Ioi (-2 : ℝ)})ᶜ := by
    refine fun z hz hzB => ⟨(eq_univ_iff_forall.1 hc.union_eq z).resolve_right hzB, ?_⟩
    rintro ⟨⟨x, t⟩, ht, rfl⟩
    have ht' : -2 < t := ht
    have ht0 : t < 0 := not_le.1 (mt (hc.mem_right_iff (x, t)).2 hzB)
    refine connectedComponentIn_subset _ _ hz (mem_iUnion.2 ⟨(), (x, t + 1), ?_, ?_⟩)
    · exact ⟨by simp only; linarith, by simp only; linarith⟩
    · simp [b]
  by_contra hyB
  obtain ⟨w, -, hw1, hw2⟩ := isPreconnected_closed_iff.1
    (isPreconnected_connectedComponentIn (F := bandCut b) (x := e ((1, 1), 0))) B
    (A ∩ (e '' {p | p.2 ∈ Ioi (-2 : ℝ)})ᶜ) hc.isClosed_right
    (hc.isClosed_left.inter hU.isClosed_compl)
    (fun z hz => (em (z ∈ B)).imp id (hnot z hz))
    ⟨_, mem_connectedComponentIn (hBsub hy₀), hy₀⟩ ⟨y, hy, hnot y hy hyB⟩
  obtain ⟨x, rfl⟩ := hc.inter_eq.subset ⟨hw2.1, hw1⟩
  exact hw2.2 ⟨(x, 0), by simp, rfl⟩

/-- **The bound by induction.**  The distance bound of manifolds bounded by one torus with first
Betti number at most one follows from the atoroidal case and from the case of a split along a
geometrically atoroidal piece whose far sides have the bound. -/
theorem boundsCyclicSlopes_of_core (hbase : AtoroidalBound)
    (core : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
      [IsManifold (𝓡∂ 3) ∞ M], Manifold.IsOrientableB (𝓡∂ 3) M → IsIrreducible M →
      IsEmpty (SeifertFibration M) → ∀ (TM : BoundaryTori M 1) (P : Type) [TopologicalSpace P]
        [T2Space P] [SecondCountableTopology P] [CompactSpace P] [ConnectedSpace P]
        [ChartedSpace (EuclideanHalfSpace 3) P] [IsManifold (𝓡∂ 3) ∞ P] (k : ℕ)
        (T : BoundaryTori P (k + 1)) (S : TorusSplit TM T), 1 ≤ k →
        Manifold.IsOrientableB (𝓡∂ 3) P → IsToralPiece P → IsGeomAtoroidal P →
        (∀ i, IsToralPiece (S.far i) ∧
          Canon.manifoldBoundary 3 (S.far i) = range (S.farTorus i) ∧
          BoundsCyclicSlopes (S.far i) (S.farTorus i)) →
        BoundsCyclicSlopes M ⟨TM.torus 0, (TM.isEmbedding 0).continuous⟩)
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M) (TM : BoundaryTori M 1)
    (hrank : ∀ a b : FundamentalGroup M (TM.torus 0 (1, 1)), ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      a ^ m * b ^ n ∈ commutator (FundamentalGroup M (TM.torus 0 (1, 1)))) :
    BoundsCyclicSlopes M ⟨TM.torus 0, (TM.isEmbedding 0).continuous⟩ := by
  suffices key : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M],
      Manifold.IsOrientableB (𝓡∂ 3) M → IsIrreducible M → SeparatesTori M →
      ∀ (TM : BoundaryTori M 1) (ι : Type) [Finite ι] (b : ι → (Circle × Circle) × ℝ → M),
        IsTorusBands b → (∀ x ∈ bandCut b, IsGeomAtoroidal ↥(connectedComponentIn (bandCut b) x)) →
        Nat.card ι = n → BoundsCyclicSlopes M ⟨TM.torus 0, (TM.isEmbedding 0).continuous⟩ by
    obtain ⟨ι, _, b, hb, hat⟩ := exists_isTorusBands_isGeomAtoroidal hor hirr TM
    exact key _ M hor hirr (separatesTori_of_zpow_mem_commutator hor TM hrank) TM ι b hb hat rfl
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro M _ _ _ _ _ _ _ hor hirr hsep TM ι _ b hb hat hn
  rcases isEmpty_or_nonempty (SeifertFibration M) with hsf | ⟨⟨F⟩⟩
  swap
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact Or.inr ⟨F⟩
  rcases isEmpty_or_nonempty ι with he | hne
  · have huniv : bandCut b = univ := by simp [bandCut]
    have hx : TM.torus 0 (1, 1) ∈ bandCut b := huniv.symm ▸ mem_univ _
    refine hbase M hor hirr hsf ((hat _ hx).of_homeomorph ?_) TM
    exact (Homeomorph.setCongr (by rw [huniv, connectedComponentIn_univ,
      PreconnectedSpace.connectedComponent_eq_univ])).trans (Homeomorph.Set.univ M)
  obtain ⟨P, _, _, _, _, _, _, _, k, T, S, hk, horP, hPpiece, hPat, hS⟩ :=
    hb.exists_torusSplit hor hirr hsep TM (TM.injective_map_torus hirr hsf 0) hat
  refine core M hor hirr hsf TM P k T S hk horP hPpiece hPat fun l => ?_
  obtain ⟨i, σ, hσ, hcol⟩ := hS l
  have hc := S.isTorusCut_near l
  have hinj : ∀ x, Injective (FundamentalGroup.map (bandTorus hc.isOpenEmbedding 0) x) := by
    intro x
    have h := injective_map_bandTorus (hb.isOpenEmbedding i) (hb.injective i) σ x
    have e : bandTorus hc.isOpenEmbedding 0 = bandTorus (hb.isOpenEmbedding i) σ :=
      ContinuousMap.ext fun y => (congrFun hcol (y, 0)).trans (endCollar_zero i σ y)
    rw [← e] at h
    exact h
  obtain ⟨_, _, TB, horB, _, _, hTB⟩ :=
    hc.exists_boundaryTori_right hor TM (S.range_torus_subset_near l)
  have hfar : (⟨TB.torus 0, (TB.isEmbedding 0).continuous⟩ : C(Circle × Circle, S.far l)) =
      S.farTorus l := ContinuousMap.ext hTB
  have hirrB : IsIrreducible (S.far l) :=
    (isIrreducible_iff_other TopManifold.IsTopologicalManifold.of_chartedSpace).2
      (hc.isIrreducible_right
        (hirr.toOther TopManifold.IsTopologicalManifold.of_chartedSpace) hinj)
  refine ⟨isToralPiece_of_boundaryTori horB hirrB TB fun m x => ?_, ?_, ?_⟩
  · obtain rfl := Fin.fin_one_eq_zero m
    refine Canon.fundamentalGroup_map_injective_of_comp
      (g := (⟨Subtype.val, continuous_subtype_val⟩ : C(S.far l, M))) ?_
    rw [hfar]
    exact hinj x
  · rw [Canon.manifoldBoundary_eq_boundary, ← TB.iUnion_range, ← hfar]
    exact iUnion_eq_const fun m => by rw [Fin.fin_one_eq_zero m]; rfl
  · have hc' : IsTorusCut (endCollar b i σ) (S.near l) (S.far l) := hcol ▸ hc
    obtain ⟨J, _, b', hlt, hb', hat'⟩ := hb.exists_bands_right hat hσ hc'
    exact hfar ▸ ih _ (hn ▸ hlt) (S.far l) horB hirrB (hc.separatesTori_right hsep) TB J b' hb'
      hat' rfl

end Manifold3.CyclicSurgery

end
