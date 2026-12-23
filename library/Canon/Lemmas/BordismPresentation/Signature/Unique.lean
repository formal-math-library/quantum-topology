/-
Uniqueness and homeomorphism invariance of the signature of a bounding manifold.
-/
import Canon.Lemmas.AlgebraicTopology.RelativeMap
import Canon.Lemmas.Bordism.BoundingSignature
import Canon.Lemmas.BordismPresentation.Signature.Wall.Value
import Canon.Lemmas.Manifold.CollarCollapse
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.Manifold.LocalCycleConstancy
import Canon.Lemmas.RelativeCohomology.Homotopy

/-!
# The signature of a bounding manifold is unique

Every class relative to the boundary is represented by a cocycle which vanishes on a collar, so
the intersection form does not depend on the fundamental cycle. It follows that every open and
closed part of a bounding manifold has exactly one signature, and that this signature is an
invariant of homeomorphisms which are orientation preserving local diffeomorphisms on a dense
set: nothing is asked of the smooth structures at a crease.

## Main results

* `BordismPresentation.SignatureLayer.isSignature_of_homeomorph`.
* `BordismB.Bounding.isSignature_unique`,
  `BordismB.Bounding.existsUnique_isSignature_restrictOpens`.
* `BordismB.Bounding.isSignature_iff_of_homeomorph`.
-/

open Set Function Module TopologicalSpace AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismPresentation.SignatureLayer

section Homeomorph

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type} [TopologicalSpace M'] [T2Space M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  [LocallyConnectedSpace M'] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A homeomorphism which respects the boundary and is an orientation preserving differentiable
map at the interior points of a dense set carries fundamental cycles to fundamental cycles. -/
theorem isFundamentalCycle_push_of_homeomorph {n : ℕ} {z : singularChain M n}
    (hz : Manifold.IsFundamentalCycle o z) (hE : finrank ℝ E' = finrank ℝ E) (f : M ≃ₜ M')
    (hb : ∀ x, f x ∈ I'.boundary M' ↔ x ∈ I.boundary M) {D : Set M} (hD : Dense D)
    (hf : ∀ x ∈ D, I.IsInteriorPoint x → MDifferentiableAt I I' f x ∧ o.PreservesAt o' f x) :
    Manifold.IsFundamentalCycle o' (singularChainPush n (f : C(M, M')) z) := by
  have hbd : singularChainBoundary M' n (singularChainPush n (f : C(M, M')) z) ∈
      singularChainsIn M' (I'.boundary M') (n - 1) := by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ _ (fun x hx => (hb x).2 hx) hz.2.1
  refine ⟨hE.trans hz.1, hbd, fun y hy => ?_⟩
  obtain ⟨Ω, hΩi, hΩ, hyΩ, hΩc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
    ‹LocallyConnectedSpace M'› y (I'.interior M') ((I'.isOpen_interior one_ne_zero).mem_nhds hy)
  obtain ⟨x, hxΩ, hxD⟩ := hD.inter_open_nonempty _ (hΩ.preimage f.continuous)
    ⟨f.symm y, by simpa using hyΩ⟩
  have hxi : I.IsInteriorPoint x := (I.isInteriorPoint_or_isBoundaryPoint x).resolve_right
    fun h => Set.disjoint_left.1 (I'.disjoint_interior_boundary) (hΩi hxΩ) ((hb x).2 h)
  obtain ⟨hd, ho⟩ := hf x hxD hxi
  refine Manifold.IsLocalCycleAt.of_isPreconnected (hE.trans hz.1) hΩ hΩc.isPreconnected
    (fun p hp => hΩi hp) (singularChainsIn_mono (T := Ωᶜ) (fun p hp hpΩ => ?_) _ hbd) hxΩ hyΩ ?_
  · exact Set.disjoint_left.1 (I'.disjoint_interior_boundary) (hΩi hpΩ) hp
  · exact Manifold.IsLocalCycleAt.push hz.1 (f : C(M, M')) hxi (hΩi hxΩ) hd ho
      (fun _ h => f.injective h) (hz.2.2 x hxi)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A homeomorphism which respects the boundary and is an orientation preserving differentiable
map at the interior points of a dense set carries signatures to signatures. -/
theorem isSignature_of_homeomorph {k : ℕ} {s : ℤ} (h : Manifold.IsSignature k o s)
    (hE : finrank ℝ E' = finrank ℝ E) (f : M ≃ₜ M')
    (hb : ∀ x, f x ∈ I'.boundary M' ↔ x ∈ I.boundary M) {D : Set M} (hD : Dense D)
    (hf : ∀ x ∈ D, I.IsInteriorPoint x → MDifferentiableAt I I' f x ∧ o.PreservesAt o' f x) :
    Manifold.IsSignature k o' s := by
  obtain ⟨z, Q, hz, hQ, rfl⟩ := Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.1 h
  let g : C(M, M') := f
  let g' : C(M', M) := f.symm
  have hg : Set.MapsTo g (I.boundary M) (I'.boundary M') := fun x hx => (hb x).2 hx
  have hg' : Set.MapsTo g' (I'.boundary M') (I.boundary M) := fun y hy => by
    refine (hb _).1 ?_
    simpa [g'] using hy
  let F := relativeCohomology.map ℝ ℝ (2 * k) g hg
  let G := relativeCohomology.map ℝ ℝ (2 * k) g' hg'
  have hidM : Set.MapsTo (ContinuousMap.id M) (I.boundary M) (I.boundary M) := fun _ hx => hx
  have hidM' : Set.MapsTo (ContinuousMap.id M') (I'.boundary M') (I'.boundary M') :=
    fun _ hx => hx
  have hgg' : g'.comp g = ContinuousMap.id M := ContinuousMap.ext f.symm_apply_apply
  have hg'g : g.comp g' = ContinuousMap.id M' := ContinuousMap.ext f.apply_symm_apply
  have hgg'm : Set.MapsTo (g'.comp g) (I.boundary M) (I.boundary M) := hg'.comp hg
  have hg'gm : Set.MapsTo (g.comp g') (I'.boundary M') (I'.boundary M') := hg.comp hg'
  have hFG : ∀ c, F (G c) = c := fun c => by
    show relativeCohomology.map ℝ ℝ (2 * k) g hg (relativeCohomology.map ℝ ℝ (2 * k) g' hg' c) = c
    rw [relativeCohomology.map_map ℝ ℝ (2 * k) g' g hg' hg c hgg'm,
      relativeCohomology.map_congr ℝ ℝ (2 * k) hgg'm hidM hgg', relativeCohomology.map_id,
      LinearMap.id_apply]
  have hGF : ∀ c, G (F c) = c := fun c => by
    show relativeCohomology.map ℝ ℝ (2 * k) g' hg' (relativeCohomology.map ℝ ℝ (2 * k) g hg c) = c
    rw [relativeCohomology.map_map ℝ ℝ (2 * k) g g' hg hg' c hg'gm,
      relativeCohomology.map_congr ℝ ℝ (2 * k) hg'gm hidM' hg'g, relativeCohomology.map_id,
      LinearMap.id_apply]
  let e : relativeCohomology ℝ M' ℝ (I'.boundary M') (2 * k) ≃ₗ[ℝ]
      relativeCohomology ℝ M ℝ (I.boundary M) (2 * k) :=
    LinearEquiv.ofLinearMap F G (LinearMap.ext hFG) (LinearMap.ext hGF)
  refine Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.2
    ⟨singularChainPush (2 * k + 2 * k) g z, Q.comp e.toLinearMap,
      isFundamentalCycle_push_of_homeomorph hz hE f hb hD hf, fun φ => ?_, ?_⟩
  · show Q (F (Submodule.Quotient.mk φ)) = _
    rw [relativeCohomology.map_mk, hQ, linearCombination_singularChainPush]
    refine congrArg (fun θ => Finsupp.linearCombination ℤ θ z) (funext fun σ => ?_)
    exact cochainCup_naturality (TopCat.toSSet.map (TopCat.ofHom g)) (LinearMap.mul ℝ ℝ) _ _
      φ.1 φ.1 σ
  · have h1 : QuadraticMap.Equivalent (Q.comp e.toLinearMap) Q :=
      ⟨{ e with map_app' := fun _ => rfl }⟩
    have h2 : QuadraticMap.Equivalent (-(Q.comp e.toLinearMap)) (-Q) :=
      ⟨{ e with map_app' := fun _ => rfl }⟩
    rw [h1.sigPos_eq, ← sigPos_neg (Q := Q.comp e.toLinearMap), h2.sigPos_eq, sigPos_neg]

end Homeomorph

end BordismPresentation.SignatureLayer

namespace BordismB.Bounding

open BordismPresentation.SignatureLayer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P} (W : Bounding I P o)

/-- The collar of width one of a bounding manifold. -/
theorem isOpen_collar_lt_one :
    IsOpen (W.collar '' {p | Manifold.halfLineCoord p.1 < 1}) :=
  W.isOpenEmbedding_collar.isOpenMap _
    (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const)

/-- The boundary lies in the collar of width one. -/
theorem boundary_subset_collar_lt_one :
    ((𝓡∂ 1).prod I).boundary W.carrier ⊆ W.collar '' {p | Manifold.halfLineCoord p.1 < 1} := by
  rw [W.boundary_eq]
  exact image_mono fun p hp => (show p.1.1 0 = 0 from hp).trans_lt one_pos

/-- The identity of a bounding manifold is homotopic, through maps which keep the boundary, to a
map which sends the collar of width one to the boundary. -/
theorem exists_homotopy_push : ∃ G : C(unitInterval × W.carrier, W.carrier),
    (∀ x, G (0, x) = x) ∧
      (∀ t, ∀ x ∈ ((𝓡∂ 1).prod I).boundary W.carrier,
        G (t, x) ∈ ((𝓡∂ 1).prod I).boundary W.carrier) ∧
      ∀ x ∈ W.collar '' {p | Manifold.halfLineCoord p.1 < 1},
        G (1, x) ∈ ((𝓡∂ 1).prod I).boundary W.carrier := by
  have := W.compactSpace_boundary
  let c := Manifold.collarCollapse W.isOpenEmbedding_collar
  refine ⟨c.toContinuousMap, c.apply_zero, fun t x hx => ?_, ?_⟩
  · rw [W.boundary_eq] at hx
    obtain ⟨⟨s, p⟩, hs, rfl⟩ := hx
    obtain rfl : s = Manifold.halfLineMk 0 := by
      rw [← Manifold.halfLineMk_coord s]
      exact congrArg _ hs
    show c (t, _) ∈ _
    rw [Manifold.collarCollapse_apply_zero, W.collar_mem_boundary_iff,
      Manifold.halfLineCoord_mk_of_nonneg le_rfl]
  · rintro _ ⟨p, hp, rfl⟩
    show c (1, _) ∈ _
    rw [Manifold.collarCollapse_one_apply_of_le _ (le_of_lt hp), W.collar_mem_boundary_iff,
      Manifold.halfLineCoord_mk_of_nonneg le_rfl]

/-- Every class relative to the boundary has a representative which vanishes on the collar of
width one. -/
theorem exists_isVanishingOn_collar {k : ℕ}
    (c : relativeCohomology ℝ W.carrier ℝ (((𝓡∂ 1).prod I).boundary W.carrier) k) :
    ∃ φ : relativeCocycles ℝ W.carrier ℝ (((𝓡∂ 1).prod I).boundary W.carrier) k,
      Submodule.Quotient.mk φ = c ∧
        IsVanishingOn φ.1 (W.collar '' {p | Manifold.halfLineCoord p.1 < 1}) := by
  obtain ⟨G, h0, hS, h1⟩ := W.exists_homotopy_push
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hid : Set.MapsTo (ContinuousMap.id W.carrier) (((𝓡∂ 1).prod I).boundary W.carrier)
      (((𝓡∂ 1).prod I).boundary W.carrier) := fun _ hx => hx
  have hg : Set.MapsTo (homotopySlice G 1) (((𝓡∂ 1).prod I).boundary W.carrier)
      (((𝓡∂ 1).prod I).boundary W.carrier) := fun x hx => hS 1 x hx
  refine ⟨relativeCocycleMap ℝ ℝ k (homotopySlice G 1) hg φ, ?_, fun σ hσ => ?_⟩
  · rw [← relativeCohomology.map_mk, ← relativeCohomology.map_eq_of_homotopy ℝ ℝ k hid hg G h0
      (fun _ => rfl) hS, relativeCohomology.map_id, LinearMap.id_apply]
  · exact Manifold.IntersectionForm.apply_eq_zero_of_mem_relativeCochains φ.2.1 _
      fun t => h1 _ (hσ t)

/-- The intersection forms of two fundamental cycles agree. -/
theorem cupSquare_eq {k : ℕ} {z z' : singularChain W.carrier (2 * k + 2 * k)}
    (hz : Manifold.IsFundamentalCycle W.orientation z)
    (hz' : Manifold.IsFundamentalCycle W.orientation z')
    (φ : relativeCocycles ℝ W.carrier ℝ (((𝓡∂ 1).prod I).boundary W.carrier) (2 * k))
    (hφ : IsVanishingOn φ.1 (W.collar '' {p | Manifold.halfLineCoord p.1 < 1})) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) (2 * k) (2 * k) φ.1 φ.1) z =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) (2 * k) (2 * k) φ.1 φ.1) z' := by
  set N := W.collar '' {p | Manifold.halfLineCoord p.1 < 1}
  have hi : ∀ x ∈ Nᶜ, ((𝓡∂ 1).prod I).IsInteriorPoint x := fun x hx =>
    (((𝓡∂ 1).prod I).isInteriorPoint_or_isBoundaryPoint x).resolve_right
      fun h => hx (W.boundary_subset_collar_lt_one h)
  refine linearCombination_eq_of_forall_isLocalCycleAt hz.1
    W.isOpen_collar_lt_one.isClosed_compl.isCompact hi ?_ ?_
    (fun x hx => hz.2.2 x (hi x hx)) (fun x hx => hz'.2.2 x (hi x hx))
    (mem_singularCocycles.1 (cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ) φ.2.2 φ.2.2))
    (by rw [compl_compl]; exact hφ.cochainCupAux_left (LinearMap.mul ℝ ℝ) (2 * k) _ φ.1)
  · rw [compl_compl]
    exact singularChainsIn_mono W.boundary_subset_collar_lt_one _ hz.2.1
  · rw [compl_compl]
    exact singularChainsIn_mono W.boundary_subset_collar_lt_one _ hz'.2.1

/-- **A bounding manifold has at most one signature.** -/
theorem isSignature_unique {k : ℕ} {s s' : ℤ} (h : Manifold.IsSignature k W.orientation s)
    (h' : Manifold.IsSignature k W.orientation s') : s = s' := by
  obtain ⟨z, Q, hz, hQ, rfl⟩ := Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.1 h
  obtain ⟨z', Q', hz', hQ', rfl⟩ := Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.1 h'
  have hQQ : Q = Q' := by
    ext c
    obtain ⟨φ, rfl, hφ⟩ := W.exists_isVanishingOn_collar c
    rw [hQ, hQ', W.cupSquare_eq hz hz' φ hφ]
  rw [hQQ]

/-- An open and closed part of a bounding manifold has at most one signature. -/
theorem isSignature_restrictOpens_unique (U : Opens W.carrier) (hU : IsClosed (U : Set W.carrier))
    {k : ℕ} {s s' : ℤ} (h : Manifold.IsSignature k (W.orientation.restrictOpens U) s)
    (h' : Manifold.IsSignature k (W.orientation.restrictOpens U) s') : s = s' :=
  (W.restrict U hU).isSignature_unique h h'

/-- **An open and closed part of a bounding 4-manifold has exactly one signature.** -/
theorem existsUnique_isSignature_restrictOpens (hE : finrank ℝ E = 3) (U : Opens W.carrier)
    (hU : IsClosed (U : Set W.carrier)) :
    ∃! s : ℤ, Manifold.IsSignature 1 (W.orientation.restrictOpens U) s := by
  obtain ⟨s, hs⟩ := W.exists_isSignature_restrictOpens hE U hU
  exact ⟨s, hs, fun s' hs' => W.isSignature_restrictOpens_unique U hU hs' hs⟩

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P' : Type} [TopologicalSpace P'] [ChartedSpace H' P'] [IsManifold I' ∞ P']
  {o' : Manifold.Orientation I' P'} {W' : Bounding I' P' o'}

/-- **The signature of a part is a topological invariant**: a homeomorphism of bounding
manifolds which respects the boundaries and is an orientation preserving local diffeomorphism at
the interior points of a dense set carries the signature of a part to that of its image. -/
theorem isSignature_iff_of_homeomorph (hE : finrank ℝ E = 3) (hE' : finrank ℝ E' = 3)
    (f : W.carrier ≃ₜ W'.carrier)
    (hb : ∀ x, f x ∈ ((𝓡∂ 1).prod I').boundary W'.carrier ↔
      x ∈ ((𝓡∂ 1).prod I).boundary W.carrier)
    {D : Set W.carrier} (hD : Dense D)
    (hf : ∀ x ∈ D, ((𝓡∂ 1).prod I).IsInteriorPoint x →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I') ∞ f x ∧
        W.orientation.PreservesAt W'.orientation f x)
    {U : Opens W.carrier} (hU : IsClosed (U : Set W.carrier)) {U' : Opens W'.carrier}
    (hUU' : ∀ x, f x ∈ U' ↔ x ∈ U) (s : ℤ) :
    Manifold.IsSignature 1 (W.orientation.restrictOpens U) s ↔
      Manifold.IsSignature 1 (W'.orientation.restrictOpens U') s := by
  have hU' : IsClosed (U' : Set W'.carrier) := by
    rw [← f.isClosed_preimage, show f ⁻¹' U' = U from Set.ext hUU']
    exact hU
  suffices key : ∀ t, Manifold.IsSignature 1 (W.orientation.restrictOpens U) t →
      Manifold.IsSignature 1 (W'.orientation.restrictOpens U') t by
    refine ⟨key s, fun h => ?_⟩
    obtain ⟨t, ht⟩ := W.exists_isSignature_restrictOpens hE U hU
    rwa [W'.isSignature_restrictOpens_unique U' hU' h (key t ht)]
  intro t ht
  have := (W'.restrict U' hU').compactSpace
  have : LocallyConnectedSpace U' := U'.2.locallyConnectedSpace
  refine isSignature_of_homeomorph ht (by simp [hE, hE']) (f.subtype fun x => (hUU' x).symm)
    (fun x => ?_) (hD.preimage U.2.isOpenEmbedding_subtypeVal.isOpenMap) fun x hx hxi => ?_
  · rw [ModelWithCorners.boundary_open, ModelWithCorners.boundary_open]
    exact hb x
  · rw [ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val] at hxi
    obtain ⟨hd, ho⟩ := hf x hx hxi
    have hdx : MDifferentiableAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I')
        (f.subtype fun y => (hUU' y).symm) x :=
      (Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
        (Manifold.isLocalDiffeomorph_subtype_val U' _)
        ((Manifold.isLocalDiffeomorph_subtype_val U x).comp _ _ hd)
        (f.subtype fun y => (hUU' y).symm).continuous.continuousAt).mdifferentiableAt (by simp)
    have h1 : (W.orientation.restrictOpens U).PreservesAt W'.orientation (f ∘ Subtype.val) x :=
      Manifold.Orientation.PreservesAt.comp ho (W.orientation.restrictOpens_preserves U x)
        (hd.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero x)
    exact ⟨hdx, Manifold.Orientation.PreservesAt.of_comp_left
      (W'.orientation.restrictOpens_preserves U' _) h1
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _) hdx⟩

end BordismB.Bounding
