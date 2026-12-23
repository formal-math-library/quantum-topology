/-
The halves of the split along two copies of a coherent surface.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.DoubledHalves
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.DoubledSetting
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.SurfaceType

/-!
# The halves of a doubled split

The surface of the split along two copies of a coherent surface is the pullback of the two levels
`±1` of the collar.  Each pullback is connected, π₁-injective, bounded by the circles of one
parity, and has the group of a level; so it is of the type of the coherent surface.

## Main results

* `CyclicSurgery.bijective_map_preimage_section`: the group of a pullback.
* `CyclicSurgery.Split.IsDoubled.exists_doubledHalves`: the halves.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace CyclicSurgery

/-- A map with a section that is deformed to the identity restricts to a bijection of groups
between the preimage of a set and the set, if the preimage is injective. -/
theorem bijective_map_preimage_section {M : Type*} [TopologicalSpace M] {R e : C(M, M)}
    (hRe : ∀ x, R (e x) = x) (hR : R.Homotopic (ContinuousMap.id M)) {A : Set M}
    (hA : Manifold3.IsPi1Injective (R ⁻¹' A)) (y : A) :
    Bijective (FundamentalGroup.map
      (⟨fun z => ⟨R z, z.2⟩, by fun_prop⟩ : C(R ⁻¹' A, A))
      ⟨e y, by rw [mem_preimage, hRe]; exact y.2⟩) := by
  let G : C(R ⁻¹' A, A) := ⟨fun z => ⟨R z, z.2⟩, by fun_prop⟩
  let E : C(A, R ⁻¹' A) := ⟨fun z => ⟨e z, by rw [mem_preimage, hRe]; exact z.2⟩, by fun_prop⟩
  let ι : C(R ⁻¹' A, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hhom : ι.Homotopic (R.comp ι) := by
    simpa using (hR.comp (ContinuousMap.Homotopic.refl ι)).symm
  refine ⟨fun u v huv => Canon.fundamentalGroup_map_injective_of_homotopic hhom (hA (E y)) ?_, ?_⟩
  · rw [show R.comp ι = (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M)).comp G from rfl,
      FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply]
    exact congrArg _ huv
  · have key : ∀ k : C(A, A), k = ContinuousMap.id A →
        Surjective (FundamentalGroup.map k y) := by
      rintro k rfl w
      exact ⟨w, FundamentalGroup.map_id_apply _ w⟩
    intro w
    obtain ⟨v, hv⟩ := key (G.comp E) (ContinuousMap.ext fun z => Subtype.ext (hRe z)) w
    rw [FundamentalGroup.map_comp_apply] at hv
    exact ⟨_, hv⟩

/-- A level of a collar is a copy of the surface. -/
theorem nonempty_homeomorph_collarBand {M : Type*} [TopologicalSpace M] (C : Canon.TwoSidedCut M)
    (c : ℝ) : Nonempty (C.surface ≃ₜ collarBand C {c}) := by
  have hemb : IsEmbedding fun s : C.surface => C.collar (s, c) :=
    C.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft c)
  refine ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr ?_)⟩
  ext x
  exact ⟨fun ⟨s, hs⟩ => hs ▸ (collar_mem_collarBand C).2 rfl,
    fun ⟨⟨s, t⟩, ⟨_, ht⟩, hx⟩ => ⟨s, (show t = c from ht) ▸ hx⟩⟩

namespace Split.IsDoubled

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  {r : ℤ × ℤ} {E : Canon.TwoSidedCut M} {f : C(M, Circle)} {R : C(M, M)}
  {Ψ : Circle × Circle ≃ₜ Circle × Circle} {P : Split M}

/-- **The halves.**  In an oriented manifold the doubled split of a coherent surface, which meets
the torus in the circles over the roots of one value, has two π₁-injective halves of the type of
the surface, the pullbacks of the levels `±1`. -/
theorem exists_doubledHalves (T : Manifold3.BoundaryTori M 1)
    {φ : FundamentalGroup M ((⟨T.torus 0, (T.isEmbedding 0).continuous⟩ :
      C(Circle × Circle, M)) (1, 1)) →* Multiplicative ℤ}
    (hS : P.IsDoubled ⟨T.torus 0, (T.isEmbedding 0).continuous⟩ r φ E f R Ψ)
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (ψ : (Circle × Circle) ≃ₜ (Circle × Circle)) {d : ℤ}
    (hd : d ≠ 0) (hnum : P.num = d.natAbs) {c : Circle}
    (hlev : ∀ z u, T.torus 0 (ψ (z, u)) ∈ E.surface ↔ z ^ d = c) :
    ∃ H : P.DoubledHalves, Surface.IsOfType E.surface H.genus P.num 0 ∧
      (∃ sg : ℝ, (sg = 1 ∨ sg = -1) ∧
        ∀ b, H.half b = R ⁻¹' collarBand E {if b then sg else -sg}) ∧
      ∀ b (x : H.half b), Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(H.half b, M)) x) := by
  classical
  obtain ⟨sg, hsg, hcirc⟩ := hS.circle_mem
  let s : Bool → ℝ := fun b => if b then -sg else sg
  let half : Bool → Set M := fun b => R ⁻¹' collarBand E {s b}
  have hclosed : ∀ b, IsClosed (half b) := fun b =>
    (isClosed_collarBand E isCompact_singleton).preimage R.continuous
  have hne : s true ≠ s false := by rcases hsg with rfl | rfl <;> simp [s] <;> norm_num
  have hdisj : ∀ b, Disjoint (half b) (half (!b)) := fun b => by
    refine Disjoint.preimage _ (disjoint_left.2 ?_)
    rintro _ ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩ hp
    rw [collar_mem_collarBand] at hp
    cases b
    exacts [hne (hp.symm.trans ht), hne (ht.symm.trans hp)]
  have hunion : ∀ b, half b ∪ half (!b) = P.surface := fun b => by
    rw [hS.surface_eq, ← preimage_union]
    congr 1
    rw [collarBand, collarBand, collarBand, ← image_union, ← prod_union, singleton_union]
    congr 2
    rcases hsg with rfl | rfl <;> cases b <;> simp [s, pair_comm]
  have hcm : ∀ k u, P.circle k u ∈ half (decide (Odd k)) := fun k u => by
    have h := hcirc k u
    rcases Nat.even_or_odd k with hk | hk
    · simpa [half, s, hk.neg_one_pow, Nat.not_odd_iff_even.2 hk] using h
    · simpa [half, s, hk.neg_one_pow, hk] using h
  have hcm' : ∀ b k u, P.circle k u ∈ half b ↔ decide (Odd k) = b := fun b k u => by
    refine ⟨fun h => ?_, fun h => h ▸ hcm k u⟩
    by_contra hne'
    exact disjoint_left.1 (hdisj b) h (Bool.eq_not.2 hne' ▸ hcm k u)
  have hinj : ∀ b, Manifold3.IsPi1Injective (half b) := fun b =>
    hS.isPi1Injective_preimage _ (isPi1Injective_collarBand E (fun x => hS.isPi1Injective x) _)
  -- the surface
  have hor := Bridge.isOrientableManifold_of_isOrientableB_halfSpace
    (h := (hM : Manifold.IsOrientableB (𝓡∂ 3) M))
  obtain ⟨o⟩ := hM
  obtain ⟨g, -, -, hg, -⟩ := Manifold3.CyclicSurgery.exists_isOfType_circles o T hS.smooth
    hS.isPathConnected.isConnected ψ hd hlev
  rw [← hnum] at hg
  obtain ⟨e, he⟩ := hS.exists_section
  -- the type of a half
  have htype : ∀ b, Surface.IsOfType (half b) g P.num 0 ∧
      ∀ y : half b, ¬ Surface.IsPlanarAt y ↔ ∃ k u, P.circle k u = y := fun b => by
    have hsub : half b ⊆ P.surface := hunion b ▸ subset_union_left
    obtain ⟨g', hg', hb⟩ := P.exists_isOfType_closed_part hor hS.range_torus hS.flat (hclosed b)
      (hS.isPathConnected_half _).isConnected hsub
      (by rw [← hunion b, union_sdiff_left, (hdisj b).symm.sdiff_eq_left]; exact hclosed _)
      (R := (Finset.range P.num).image fun i => 2 * i + if b then 1 else 0)
      (fun k => by
        rw [Finset.mem_image, hcm' b k 1]
        constructor
        · rintro ⟨i, hi, rfl⟩
          rw [Finset.mem_range] at hi
          cases b <;> simp [parity_simps] <;> omega
        · rintro ⟨hk, hkb⟩
          refine ⟨k / 2, Finset.mem_range.2 (by omega), ?_⟩
          cases b <;> simp [Nat.odd_iff] at hkb <;> simp <;> omega)
    rw [Finset.card_image_of_injective _ (fun i j h => by simpa using h), Finset.card_range] at hg'
    refine ⟨?_, hb⟩
    obtain ⟨y, hy⟩ := hS.isPathConnected.nonempty
    obtain ⟨η⟩ := nonempty_homeomorph_collarBand E (s b)
    let y₁ : collarBand E {s b} := η ⟨y, hy⟩
    let x₁ : half b := ⟨e y₁, by simp only [half, mem_preimage, he]; exact y₁.2⟩
    let π₁ : FundamentalGroup (half b) x₁ ≃* _ := MulEquiv.ofBijective _
      (bijective_map_preimage_section he hS.homotopicRel.homotopic (hinj b) y₁)
    obtain ⟨m, hm⟩ : ∃ m, P.num = m + 1 := ⟨P.num - 1, by have := P.num_pos; omega⟩
    have h₁ := hg'
    have h₂ := hg.of_homeomorph η
    rw [hm] at h₁ h₂
    obtain ⟨u⟩ := h₁.nonempty_addEquiv_abelianization x₁
    obtain ⟨v⟩ := h₂.nonempty_addEquiv_abelianization _
    let w := u.symm.trans ((MulEquiv.toAdditive π₁.abelianizationCongr).trans v)
    have hcard := (w.toLinearEquiv fun (c : ℤ) x => by exact map_zsmul w _ _).finrank_eq
    simp at hcard
    obtain rfl : g' = g := by omega
    exact hg'
  refine ⟨⟨half, g, hclosed, fun b => hS.isPathConnected_half _, by simpa using hdisj true,
    by simpa using hunion true, hcm, fun b => (htype b).1, fun b => (htype b).2⟩, hg,
    ⟨-sg, by rcases hsg with rfl | rfl <;> simp, fun b => ?_⟩, hinj⟩
  cases b <;> simp [half, s]

end Split.IsDoubled

end CyclicSurgery

end
