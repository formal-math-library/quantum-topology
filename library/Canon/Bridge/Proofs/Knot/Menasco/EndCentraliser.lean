/-
What commutes with the group of an end torus fixes its piece, unless it is the only end.
-/
import Canon.Bridge.Proofs.Knot.Menasco.TorusTree

/-!
# Centralisers of end tori

In a 3-manifold without boundary and with trivial second homotopy group let finitely many
π₁-injective tori each cut off an end in the shape of a half collar.  The tree of their union is
a star, and two of its edges with commensurable stabilisers are all the edges at the centre.  So
an element that commutes with the stabiliser of a piece over an end torus fixes the piece, or
there is this end only and the pieces over it are two.

## Main results

* `Canon.TwoSidedCut.smul_eq_self_or_of_commute`.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Topology.Homotopy
open Path.Homotopic (Quotient)

namespace Canon.TwoSidedCut

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- An element that commutes with the stabiliser of a piece over an end torus fixes the piece,
unless the end is the only one and there are two pieces over it. -/
theorem smul_eq_self_or_of_commute (hπ₂ : ∀ x : M, Subsingleton (π_ 2 M x)) {ι : Type*}
    [Finite ι] (D : ι → TwoSidedCut M) (hD : ∀ i, Nonempty ((D i).surface ≃ₜ Circle × Circle))
    (hDi : ∀ i, IsPi1Injective (D i).surface)
    (hcl : ∀ i, IsClosed ((D i).collar '' (univ ×ˢ Iic 0)))
    (hDD : Pairwise fun i j =>
      Disjoint ((D i).collar '' (univ ×ˢ Iic 0)) ((D j).collar '' (univ ×ˢ Iic 0)))
    {x₀ : M} {i : ι} {b : Piece x₀ (D i).surface} {g : FundamentalGroup M x₀}
    (hg : ∀ h ∈ stabilizer (FundamentalGroup M x₀) b, Commute g h) :
    g • b = b ∨ ((∀ j, j = i) ∧ ∀ h : FundamentalGroup M x₀, h • b = b ∨ h • b = g • b) := by
  classical
  refine or_iff_not_imp_left.2 fun hgb => ?_
  let : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hM : manifoldInterior 3 M = univ := manifoldInterior_eq_univ_of_chartedSpace
  have hMm : IsTopologicalManifoldWithBoundary 3 M :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hM
  have := hMm.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a) := fun x =>
    letI := hMm.atlas
    exists_nhds_loops_nullhomotopic_of_model (modelWithCornersEuclideanHalfSpace 3) x
  have hDNb : ∀ j, (D j).surface ⊆ (D j).collar '' (univ ×ˢ Iic 0) := fun j x hx =>
    ⟨(⟨x, hx⟩, 0), ⟨trivial, le_refl (0 : ℝ)⟩, (D j).collar_zero _⟩
  have hDDs : Pairwise fun j k => Disjoint (D j).surface (D k).surface := fun j k h =>
    (hDD h).mono (hDNb j) (hDNb k)
  -- the union of the tori
  let _ := Fintype.ofFinite ι
  obtain ⟨X, hX⟩ : ∃ X : TwoSidedCut M, X.surface = ⋃ j, (D j).surface := by
    obtain ⟨X, hX⟩ := (D i).exists_union_finset (fun j : {j // j ≠ i} => D j.1)
      (fun j => hDDs j.2.symm) (fun j k h => hDDs fun e => h (Subtype.ext e)) Finset.univ
    refine ⟨X, hX.trans (Subset.antisymm ?_ ?_)⟩
    · exact union_subset (subset_iUnion (fun j => (D j).surface) i)
        (iUnion₂_subset fun j _ => subset_iUnion (fun j => (D j).surface) j.1)
    · refine iUnion_subset fun j => ?_
      rcases eq_or_ne j i with rfl | hj
      · exact subset_union_left
      · exact fun x hx => .inr (mem_iUnion₂.2 ⟨⟨j, hj⟩, Finset.mem_univ _, hx⟩)
  have hDX : ∀ j, (D j).surface ⊆ X.surface := fun j =>
    hX.symm ▸ subset_iUnion (fun j => (D j).surface) j
  have hNX : ∀ j, Disjoint ((D j).collar '' (univ ×ˢ Iio 0)) X.surface := fun j =>
    disjoint_left.2 fun x hx hxX => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hX.subset hxX)
      rcases eq_or_ne k j with rfl | hkj
      · obtain ⟨⟨s, t⟩, ⟨-, ht : t < 0⟩, rfl⟩ := hx
        exact ht.ne ((D k).collar_mem_surface_iff.1 hk)
      · exact disjoint_left.1 (hDD hkj) (hDNb k hk)
          (image_mono (prod_mono le_rfl Iio_subset_Iic_self) hx)
  -- the surfaces
  have hDs : ∀ j, PathConnectedSpace (D j).surface ∧ manifoldInterior 2 (D j).surface = univ ∧
      ∀ s : (D j).surface,
        Nonempty (FundamentalGroup (D j).surface s ≃* Multiplicative (ℤ × ℤ)) := fun j => by
    obtain ⟨φ⟩ := hD j
    refine ⟨φ.symm.surjective.pathConnectedSpace φ.symm.continuous, ?_, fun s => ?_⟩
    · have h := image_manifoldInterior (n := 2) φ.symm
      rw [manifoldInterior_torus, image_univ, φ.symm.range_coe] at h
      exact h.symm
    · exact ⟨(MulEquiv.ofBijective _ (fundamentalGroup_map_bijective_of_homeomorph φ s)).trans
        ((FundamentalGroup.torusEquiv (φ s).1 (φ s).2).trans
          (MulEquiv.prodMultiplicative ℤ ℤ).symm)⟩
  have hDc : ∀ j, IsClosed (D j).surface := fun j => (D j).isCompact.isClosed
  have hXs : manifoldInterior 2 X.surface = univ :=
    manifoldInterior_eq_univ_of_cover _ hX hDc hDDs fun j => (hDs j).2.1
  have hXi : IsPi1Injective X.surface := isPi1Injective_of_cover _ hX hDc hDDs hDi
  -- the edges over the tori
  let iD : ∀ j, Piece x₀ (D j).surface → Piece x₀ X.surface := fun j => Piece.ofSubset (hDX j)
  have hrest : ∀ j, IsClosed (⋃ k ∈ {k | k ≠ j}, (D k).surface) := fun j =>
    (toFinite _).isClosed_biUnion fun k _ => hDc k
  have hdis : ∀ j, Disjoint (D j).surface (⋃ k ∈ {k | k ≠ j}, (D k).surface) := fun j =>
    disjoint_iUnion₂_right.2 fun k hk => hDDs (Ne.symm hk)
  have hsub : ∀ j, X.surface ⊆ (D j).surface ∪ ⋃ k ∈ {k | k ≠ j}, (D k).surface := fun j x hx => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hX.subset hx)
    rcases eq_or_ne k j with rfl | hkj
    · exact .inl hk
    · exact .inr (mem_iUnion₂.2 ⟨k, hkj, hk⟩)
  have hiD : ∀ j, Injective (iD j) := fun j =>
    Piece.ofSubset_injective (hDc j) (hrest j) (hdis j) (hDX j) (hsub j)
  have hst : ∀ j v, stabilizer (FundamentalGroup M x₀) (iD j v) = stabilizer _ v := fun j v =>
    Subgroup.ext fun a => ⟨fun (h : a • iD j v = iD j v) => hiD j
        ((Piece.ofSubset_smul (hDX j) a v).trans h),
      fun (h : a • v = v) => show a • iD j v = iD j v from
        (Piece.ofSubset_smul (hDX j) a v).symm.trans (congrArg (iD j) h)⟩
  have hinf : ∀ c : Piece x₀ X.surface, Infinite (stabilizer (FundamentalGroup M x₀) c) :=
    fun c => by
      obtain ⟨x, hx, p, rfl⟩ := c.exists_of
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hX.subset hx)
      have := (hDs j).1
      obtain ⟨e⟩ := (D j).nonempty_mulEquiv_stabilizer (hDi j) (Piece.of (x₀ := x₀) hj p) ⟨x, hj⟩
      obtain ⟨e'⟩ := (hDs j).2.2 ⟨x, hj⟩
      show Infinite (stabilizer (FundamentalGroup M x₀) (iD j (Piece.of hj p)))
      rw [hst]
      exact Infinite.of_injective _ (e.trans e').symm.injective
  -- the centre
  obtain ⟨u, hu⟩ := X.exists_centre D hloc hcl hX hNX (iD i b)
  set c₁ := iD i b with hc₁
  set c₂ := iD i (g • b) with hc₂
  have hne : c₁ ≠ c₂ := fun h => hgb (hiD i h).symm
  have heq : stabilizer (FundamentalGroup M x₀) c₁ ⊓ stabilizer _ c₂ = stabilizer _ c₂ := by
    refine inf_eq_right.2 fun a ha => ?_
    rw [hc₂, hst, mem_stabilizer_iff] at ha
    rw [hc₁, hst, mem_stabilizer_iff]
    have h1 : (g⁻¹ * a * g) • b = b := by rw [mul_smul, mul_smul, ha, inv_smul_smul]
    have h2 := (hg _ h1).eq
    have h3 : g⁻¹ * a * g = a := by
      have h4 : a * g = g⁻¹ * a * g * g :=
        calc a * g = g * (g⁻¹ * a * g) := by group
          _ = _ := h2
      exact (mul_right_cancel h4).symm
    rwa [h3] at h1
  have hedges : ∀ c : Piece x₀ X.surface, c = c₁ ∨ c = c₂ := fun c =>
    X.eq_or_eq_of_relIndex_ne_zero hM hπ₂ hXs hXi (hu c₁) (hu c₂) hne (fun c _ => hinf c)
      (by rw [heq, Subgroup.relIndex_self]; exact one_ne_zero) c (hu c)
  refine ⟨fun j => ?_, fun h => ?_⟩
  · by_contra hji
    have := (hDs j).1
    obtain ⟨s⟩ := (inferInstance : Nonempty (D j).surface)
    obtain ⟨q⟩ := PathConnectedSpace.joined x₀ (s : M)
    have hnotover : ∀ v : Piece x₀ (D i).surface,
        iD j (Piece.of s.2 (Path.Homotopic.Quotient.mk q)) ≠ iD i v := fun v h => by
      obtain ⟨x, hx, p, rfl⟩ := v.exists_of
      change Piece.of (hDX j s.2) _ = Piece.of (hDX i hx) p at h
      obtain ⟨η, hη, -⟩ := Piece.of_eq_of_iff.1 h
      obtain ⟨z, ⟨t, rfl⟩, h1, h2⟩ := isPreconnected_closed_iff.1
        (isPreconnected_range η.continuous) _ _ (hDc j) (hrest j)
        (range_subset_iff.2 fun t => hsub j (hη t)) ⟨_, ⟨0, η.source⟩, s.2⟩
        ⟨_, ⟨1, η.target⟩, mem_iUnion₂.2 ⟨i, Ne.symm hji, hx⟩⟩
      exact disjoint_left.1 (hdis j) h1 h2
    rcases hedges (iD j (Piece.of s.2 (Path.Homotopic.Quotient.mk q))) with h | h <;>
      exact hnotover _ h
  · exact (hedges (iD i (h • b))).imp (fun e => hiD i e) fun e => hiD i e

end Canon.TwoSidedCut

end
