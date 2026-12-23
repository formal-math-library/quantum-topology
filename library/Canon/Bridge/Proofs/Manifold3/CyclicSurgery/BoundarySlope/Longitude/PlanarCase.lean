/-
Two planar halves make the class of the surface a fibred one.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.DoubledStages
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.FibreKernel
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.PlanarBasis
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.PlanarTube
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.StableLetter.Setting
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.SurfaceInjective

/-!
# The planar case

When small separating surfaces are boundary parallel and the two halves of a doubled split are
planar, the circles of the strands but any one are a basis of the group of the first piece, so
each half carries this group and the class of the surface has finitely generated kernel: the
surface is that of a fibration.

## Main results

* `CyclicSurgery.Split.IsDoubled.hasCircleBasis_of_planar`
* `CyclicSurgery.Split.IsDoubled.fg_ker_of_planar`
-/

open Set Function Topology FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace CyclicSurgery.Split.IsDoubled

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
  (T : Manifold3.BoundaryTori M 1)
  (C : Hyperbolic.CompleteStructure ((𝓡∂ 3).interior M)) (hvol : C.volume < ⊤)
  {r : ℤ × ℤ} (hr : IsCoprime r.1 r.2)
  (hrank : ∀ x y : FundamentalGroup M (T.torus 0 (1, 1)), ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
    x ^ m * y ^ n ∈ commutator (FundamentalGroup M (T.torus 0 (1, 1))))
  {φ : FundamentalGroup M (T.torus 0 (1, 1)) →* Multiplicative ℤ} (hφ : Surjective φ)
  {E : Canon.TwoSidedCut M} {f : C(M, Circle)} {R : C(M, M)}
  {Ψ : Circle × Circle ≃ₜ Circle × Circle} {P : Split M}
  (h : P.IsDoubled ⟨T.torus 0, (T.isEmbedding 0).continuous⟩ r φ E f R Ψ)
  (hsmall : HasNoSmallSeparating (T.torus 0) r P.num)
  (H : P.DoubledHalves) (hH : ∀ b, ∃ s : ℝ, H.half b = R ⁻¹' collarBand E {s})
  (hg : H.genus = 0)
  (hstep : ∀ L ⊆ Finset.range P.num, ∀ i < P.num, i ∉ L →
    (H.genus ≠ 0 ∨ H.HasRoom (insert i L)) → H.InjectiveAt L →
    ¬ P.IsFilledInjective (P.tubedAt_subset_pieceOne i) L →
    H.InjectiveAt (insert i L) ∧ H.IsAsphericalAt L i)

include hM hirr C hvol hr hrank hφ h hsmall hH hg hstep in
/-- **The strands but one are a basis** of the group of the first piece. -/
theorem hasCircleBasis_of_planar {m : ℕ} (hm : P.num = m + 1) (hn : 2 ≤ P.num) (i : Fin (m + 1))
    (x : P.pieceOne) : P.HasCircleBasis x i := by
  have hi : (i : ℕ) < P.num := by have := i.2; omega
  have hl : Odd (2 * (i : ℕ) + 1) := odd_two_mul_add_one _
  let S := P.tubeSplit hl hn
  have : PathConnectedSpace S.surface := isPathConnected_iff_pathConnectedSpace.1
    (P.isPathConnected_tubeSplit_surface hl hn (h.isPathConnected_tubedAt _))
  let x₀ : S.surface := S.circleMap 0 1
  have hx₀ : (x₀ : M) ∈ range (T.torus 0) := by
    have hc : (x₀ : M) ∈ range S.torus := ⟨_, rfl⟩
    rw [P.range_tubeSplit_torus hl hn] at hc
    obtain ⟨q, hq⟩ := hc
    exact ⟨Ψ q, (h.torus_eq q).symm.trans hq⟩
  obtain ⟨U, _, idx, g, hidx, hmod, hpair, hadj, -, -, -, hrange, hstrand, hcirc⟩ :=
    h.exists_bandHom hM T C hvol hr hrank hφ hsmall hl hn x₀
  have hstage : ∀ j < S.num, _ ∧ _ := fun j hj =>
    h.isAspherical_stages_of_planar hM T C hvol hr hrank hφ hsmall H hH hstep hi hn x₀ hj
  have htop : S.circleKernel x₀ univ = ⊤ := H.circleKernel_tubeSplit_eq_top hg hi hn x₀
  have hinj : Injective g := S.injective_surfaceLettersHom_of_planar x₀ htop hidx hmod hpair g
    hcirc S.num_pos (hstage 0 S.num_pos).1 (hstage 0 S.num_pos).2
  obtain ⟨s, jm, jp, θ, t, hconj, -, -, hA, hA', -, -, hlift, hP, -, -⟩ :=
    h.exists_stableLetter (hl := hl) (hn := hn) x₀ hx₀
  obtain ⟨o⟩ := id hM
  obtain ⟨e, he⟩ := S.exists_circleBasis_of_planar x₀ o.toOther hirr
    (by
      rw [P.range_tubeSplit_torus hl hn, h.range_torus, TopManifold.boundary_eq_modelBoundary,
        ← Canon.manifoldBoundary_eq_boundary])
    (P.isPathConnected_tubeSplit_pieceOne hl hn h.isPathConnected_pieceOne)
    (P.isPathConnected_tubeSplit_pieceTwo hl hn h.isPathConnected_pieceTwo)
    (P.tubeSplit_flat hl hn h.range_torus h.flat) hlift hA hA'
    (by rw [MonoidHom.range_comp]; exact hP) htop hidx hmod hadj g hinj hrange hstrand hcirc
    fun j hj => (hstage j hj).2
  have key : ∀ k, k = S.num → ∃ e : FreeGroup (Fin k) ≃* FundamentalGroup S.pieceOne
      (inclusion inter_subset_left x₀), ∀ j : Fin k,
        RepresentsLoop (e (.of j)) (S.pieceCircle (2 * (j : ℕ) + 1)) := by
    rintro _ rfl
    exact ⟨e, he⟩
  exact P.exists_basis_pieceOne hm hn i h.isPathConnected_pieceOne hl _
    (key m (show m = P.num - 1 by omega)) x

include hM hirr C hvol hr hrank hφ h hsmall hH hg hstep in
/-- **The planar case.**  Two planar halves make the kernel of the class finitely generated. -/
theorem fg_ker_of_planar (hn : 2 ≤ P.num) : φ.ker.FG := by
  have : LocallyPathConnectedSpace M :=
    Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨m, hm⟩ : ∃ m, P.num = m + 1 := ⟨P.num - 1, by omega⟩
  have hbasis : ∀ (i : Fin (m + 1)) (x : P.pieceOne), P.HasCircleBasis x i := fun i x =>
    h.hasCircleBasis_of_planar hM hirr T C hvol hr hrank hφ hsmall H hH hg hstep hm hn i x
  obtain ⟨e, he⟩ := h.exists_section
  obtain ⟨sg, hsg, hcirc⟩ := h.circle_mem
  -- the levels of the halves
  have hhalf : ∀ b, H.half b = R ⁻¹' collarBand E {if b then -sg else sg} := fun b => by
    obtain ⟨s, hs⟩ := hH b
    have h1 := hs.subset (show P.circle (if b then 1 else 0) 1 ∈ H.half b by
      have h0 := H.circle_mem (if b then 1 else 0) 1
      cases b <;> simpa using h0)
    obtain ⟨⟨u, a⟩, ⟨-, ha⟩, hu⟩ := hcirc (if b then 1 else 0) 1
    obtain rfl : a = _ := ha
    rw [mem_preimage, ← hu, collar_mem_collarBand, mem_singleton_iff] at h1
    rw [hs, ← h1]
    cases b <;> simp
  have hside : ∀ (a : ℝ) (ha : a ≠ 0), a = -1 ∨ a = 1 → ∀ s,
      Surjective (FundamentalGroup.map (E.sideMap ha) s) := fun a ha ha' s => by
    obtain ⟨b, hb⟩ : ∃ b : Bool, (if b then -sg else sg) = a := by
      rcases hsg with rfl | rfl <;> rcases ha' with rfl | rfl
      exacts [⟨true, by simp⟩, ⟨false, rfl⟩, ⟨false, rfl⟩, ⟨true, by simp⟩]
    obtain ⟨y, hy⟩ := (H.isPathConnected b).nonempty
    exact surjective_map_sideMap_of_preimage E h.homotopicRel.homotopic he h.isPathConnected
      h.pieceOne_eq h.isPathConnected_pieceOne h.isPi1Injective_pieceOne ha (hb ▸ hhalf b)
      (H.half_subset b) ⟨y, hy⟩ (H.surjective_map_half hg hm hbasis b _) s
  -- a point off the surface, and the group there
  obtain ⟨y, hy⟩ := h.isPathConnected_pieceOne.nonempty
  set B := (collarBand E (Ioo (-1) 1))ᶜ
  have hBC : B ⊆ E.surfaceᶜ := compl_subset_compl.2 (by
    rw [surface_eq_collarBand]
    exact collarBand_mono E (by norm_num))
  have hy' : y ∈ R ⁻¹' B := h.pieceOne_eq ▸ hy
  let G : C(P.pieceOne, ↥E.surfaceᶜ) := ⟨fun z => ⟨R z, hBC (h.pieceOne_eq.subset z.2)⟩,
    (R.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have : Group.FG (FundamentalGroup P.pieceOne ⟨y, hy⟩) := by
    obtain ⟨b, -⟩ := hbasis 0 ⟨y, hy⟩
    exact Group.fg_of_surjective (f := b.toMonoidHom) b.surjective
  have hG : Surjective (FundamentalGroup.map G ⟨y, hy⟩) := by
    have key : ∀ Q (hQ : Q = R ⁻¹' B) (k : C(Q, ↥E.surfaceᶜ)) (q : Q),
        (∀ z, (k z : M) = R z) → Surjective (FundamentalGroup.map k q) := by
      rintro Q rfl k q hk d
      obtain rfl : k = (⟨inclusion hBC, continuous_inclusion hBC⟩ : C(B, ↥E.surfaceᶜ)).comp
          (R.restrictPreimage B) := ContinuousMap.ext fun z => Subtype.ext (hk z)
      obtain ⟨v, rfl⟩ := surjective_map_compl_band E rfl hBC _ d
      obtain ⟨u, rfl⟩ := (bijective_map_restrictPreimage h.homotopicRel.homotopic he
        (h.pieceOne_eq ▸ h.isPathConnected_pieceOne) (h.pieceOne_eq ▸ h.isPi1Injective_pieceOne)
        q).2 v
      exact ⟨u, FundamentalGroup.map_comp_apply _ _ _ _⟩
    exact key _ h.pieceOne_eq G _ fun _ => rfl
  have : Group.FG (FundamentalGroup ↥E.surfaceᶜ ⟨R y, hBC hy'⟩) :=
    Group.fg_of_surjective hG
  -- the class at that point
  let γ := PathConnectedSpace.somePath (R y) ((⟨T.torus 0, (T.isEmbedding 0).continuous⟩ :
    C(Circle × Circle, M)) (1, 1))
  let eγ := (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm
  have hψ : (Canon.windingHom f (R y)).comp eγ.toMonoidHom = φ := by
    rw [← h.windingHom_eq]
    exact MonoidHom.ext fun d => Canon.windingHom_conj_path f γ d
  have hfg := fg_ker_windingHom_of_surjective_sides E
      TopManifold.IsTopologicalManifold.of_chartedSpace
    h.isPi1Injective h.isPathConnected h.isPreconnected_compl f h.ne_one (hBC hy')
    (fun c => by
      obtain ⟨d, hd⟩ := hφ c
      exact ⟨eγ d, (DFunLike.congr_fun hψ d).trans hd⟩)
    (hside _ _ (.inl rfl)) (hside _ _ (.inr rfl))
  rw [← hψ, ← MonoidHom.comap_ker, Subgroup.comap_equiv_eq_map_symm', Subgroup.fg_iff_submonoid_fg]
  exact ((Subgroup.fg_iff_submonoid_fg _).1 hfg).map _

end CyclicSurgery.Split.IsDoubled

end
