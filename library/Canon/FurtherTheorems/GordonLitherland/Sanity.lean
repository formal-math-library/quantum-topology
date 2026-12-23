/-
Tests for the Murasugi invariant of a link and for the signature and the slope of a spanning
surface.
-/
import Canon.FurtherTheorems.GordonLitherland
import Canon.Knot.GordonLitherlandForm.Sanity
import Canon.Knot.LinkingNumber.Sanity
import Canon.Knot.Signature.Sanity
import Canon.Knot.SpanningSurface.Sanity
import Canon.Knot.SurfaceEulerNumber.Sanity
import Canon.LinearAlgebra.BilinearForm.LatticeSignature.Sanity
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.Knot.CrowellMurasugi.SurfaceMatrixSize
import Canon.Lemmas.FurtherTheorems.GordonLitherland.Reorientation
import Canon.Lemmas.SingularHomology.ContractibleSheets
import Canon.Lemmas.SingularHomology.FirstHomologyUnion

/-!
# Tests for the Murasugi invariant, the slope and the signature of a surface
-/

namespace FurtherTheorems.GordonLitherland

open scoped Manifold ContDiff Topology BigOperators
open Set Filter Knot

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}

/-! ### The Murasugi invariant -/

/-- The Murasugi invariant is `ξ (L) = σ (L) + lk (L)`, for every orientation of the link. -/
theorem isMurasugiInvariant_iff (hn : 0 < n) {σ : ℤ} (hσ : IsSignature L σ) (ξ : ℚ) :
    IsMurasugiInvariant L ξ ↔ ξ = σ + L.totalLinkingNumber := by
  have h : ∀ f : (Fin n → Bool) → ℤ, (∀ ε, IsSignature (L.reorient ε) (f ε)) →
      𝔼 ε, (f ε : ℚ) = σ + L.totalLinkingNumber := fun f hf => by
    have h1 : ∀ ε, (f ε : ℚ) =
        (σ + L.totalLinkingNumber) + (-1) * ((L.reorient ε).totalLinkingNumber : ℚ) :=
      fun ε => by
        rw [(SignatureSanity.existsUnique_isSignature hn _).unique (hf ε)
          (isSignature_reorient hn hσ ε)]
        push_cast
        ring
    simp only [h1, Finset.expect_add_distrib, ← Finset.mul_expect,
      expect_totalLinkingNumber_reorient, Fintype.expect_const]
    ring
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact h f hf
  · rintro rfl
    exact ⟨_, isSignature_reorient hn hσ, (h _ (isSignature_reorient hn hσ)).symm⟩

/-- Every link has exactly one Murasugi invariant. -/
theorem existsUnique_isMurasugiInvariant (hn : 0 < n)
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : ∃! ξ, IsMurasugiInvariant L ξ := by
  obtain ⟨σ, hσ, -⟩ := SignatureSanity.existsUnique_isSignature hn L
  exact ⟨_, (isMurasugiInvariant_iff hn hσ _).2 rfl, fun ξ => (isMurasugiInvariant_iff hn hσ ξ).1⟩

/-- The Murasugi invariant does not depend on the directions of the components of the link. -/
theorem isMurasugiInvariant_reorient_iff (hn : 0 < n) (ε : Fin n → Bool) (ξ : ℚ) :
    IsMurasugiInvariant (L.reorient ε) ξ ↔ IsMurasugiInvariant L ξ := by
  obtain ⟨σ, hσ, -⟩ := SignatureSanity.existsUnique_isSignature hn L
  rw [isMurasugiInvariant_iff hn (isSignature_reorient hn hσ ε), isMurasugiInvariant_iff hn hσ]
  push_cast
  rw [sub_add_cancel]

/-- The mirror image has the negated Murasugi invariant. -/
theorem IsMurasugiInvariant.mirror (hn : 0 < n) {ξ : ℚ} (h : IsMurasugiInvariant L ξ) :
    IsMurasugiInvariant L.mirror (-ξ) := by
  obtain ⟨σ, hσ, -⟩ := SignatureSanity.existsUnique_isSignature hn L
  rw [isMurasugiInvariant_iff hn (SignatureSanity.IsSignature.mirror hσ),
    (isMurasugiInvariant_iff hn hσ ξ).1 h, LinkingNumberSanity.totalLinkingNumber_mirror]
  push_cast
  ring

/-- The Murasugi invariant of a knot is its signature. -/
theorem isMurasugiInvariant_knot_iff {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {σ : ℤ} :
    IsMurasugiInvariant K σ ↔ IsSignature K σ := by
  obtain ⟨τ, hτ, hu⟩ := SignatureSanity.existsUnique_isSignature one_pos K
  rw [isMurasugiInvariant_iff one_pos hτ, LinkingNumberSanity.totalLinkingNumber_fin_one,
    Int.cast_zero, add_zero, Int.cast_inj]
  exact ⟨fun h => h ▸ hτ, hu σ⟩

/-- The right-handed trefoil has the Murasugi invariant `-2`, and the left-handed one `2`. -/
theorem isMurasugiInvariant_trefoil :
    IsMurasugiInvariant rightTrefoil (-2) ∧ IsMurasugiInvariant leftTrefoil 2 :=
  ⟨by simpa using isMurasugiInvariant_knot_iff.2 (SignatureSanity.isSignature_rightTrefoil_iff.2 rfl),
    by simpa using isMurasugiInvariant_knot_iff.2 (SignatureSanity.isSignature_leftTrefoil_iff.2 rfl)⟩

/-- The Hopf link has the Murasugi invariant `0` and no other, although its signature is `-1` for
one orientation and `1` for the other. -/
theorem isMurasugiInvariant_bandLink_iff (ξ : ℚ) : IsMurasugiInvariant bandLink ξ ↔ ξ = 0 := by
  rw [isMurasugiInvariant_iff two_pos (SignatureSanity.isSignature_bandLink_iff.2.1.2 rfl),
    LinkingNumberSanity.totalLinkingNumber_fin_two, linkingNumber_bandLink (by decide)]
  simp

/-! ### The slope -/

/-- The source's footnote `-e (F, L) = s (F) + 2 lk (L)`, for every orientation of the link. -/
theorem isSlope_iff {e : ℤ} (he : L.IsBoundaryEulerNumber F e) (s : ℚ) :
    IsSlope L F s ↔ s = -e - 2 * L.totalLinkingNumber := by
  have h : ∀ f : (Fin n → Bool) → ℤ, (∀ ε, (L.reorient ε).IsBoundaryEulerNumber F (f ε)) →
      -𝔼 ε, (f ε : ℚ) = -e - 2 * L.totalLinkingNumber := fun f hf => by
    have h1 : ∀ ε, (f ε : ℚ) =
        (e + 2 * L.totalLinkingNumber) + (-2) * ((L.reorient ε).totalLinkingNumber : ℚ) :=
      fun ε => by
        rw [(SurfaceEulerNumberSanity.existsUnique_isBoundaryEulerNumber (hf ε).1).unique (hf ε)
          (isBoundaryEulerNumber_reorient he ε)]
        push_cast
        ring
    simp only [h1, Finset.expect_add_distrib, ← Finset.mul_expect,
      expect_totalLinkingNumber_reorient, Fintype.expect_const]
    ring
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact h f hf
  · rintro rfl
    exact ⟨_, isBoundaryEulerNumber_reorient he, (h _ (isBoundaryEulerNumber_reorient he)).symm⟩

/-- Every spanning surface has exactly one slope, and nothing else has one. -/
theorem existsUnique_isSlope_iff : (∃! s, IsSlope L F s) ↔ L.IsSpanningSurface F := by
  constructor
  · rintro ⟨s, ⟨e, he, -⟩, -⟩
    exact (SpanningSurfaceSanity.isSpanningSurface_congr (Link.carrier_reorient L _) F).1
      (he fun _ => false).1
  · intro hF
    obtain ⟨e, he, -⟩ := SurfaceEulerNumberSanity.existsUnique_isBoundaryEulerNumber hF
    exact ⟨_, (isSlope_iff he _).2 rfl, fun s hs => (isSlope_iff he s).1 hs⟩

/-- The slope of a surface does not depend on the directions of the components of the link. -/
theorem isSlope_reorient_iff (ε : Fin n → Bool) (s : ℚ) :
    IsSlope (L.reorient ε) F s ↔ IsSlope L F s := by
  have key : ∀ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (δ : Fin n → Bool),
      IsSlope K F s → IsSlope (K.reorient δ) F s := by
    rintro K δ ⟨e, he, rfl⟩
    have h0 := he fun _ => false
    rw [Link.reorient_false] at h0
    rw [isSlope_iff (isBoundaryEulerNumber_reorient h0 δ), (isSlope_iff h0 _).1 ⟨e, he, rfl⟩]
    push_cast
    ring
  refine ⟨fun h => ?_, key L ε⟩
  have := key _ ε h
  rwa [Link.reorient_reorient_self] at this

/-- **The sum of the boundary slopes.**  The slope is the sum of the framings `lk (Lᵢ, L̂ᵢ)` of the
components of the link in the surface. -/
theorem IsSlope.eventually_eq_sum_framings {s : ℚ} (hs : IsSlope L F s)
    {w : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hw : ∀ j, ContDiff ℝ ∞ (w j) ∧ Function.Periodic (w j) (2 * Real.pi))
    (hin : ∀ j t, w j t ∈ posTangentConeAt F (L j t) ∧ ∀ c : ℝ, w j t ≠ c • deriv (L j) t) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), s = ∑ i, curveLinkingNumber (L i) fun t => L i t + δ • w i t := by
  obtain ⟨e, he, -⟩ := id hs
  have h0 := he fun _ => false
  rw [Link.reorient_false] at h0
  filter_upwards [SurfaceEulerNumberSanity.eq_neg_sum_framings_sub_two_mul_totalLinkingNumber
    h0 hw hin] with δ hδ
  rw [(isSlope_iff h0 s).1 hs, hδ]
  push_cast
  ring

/-- The flat disc has slope `0` and no other. -/
theorem isSlope_planeDisc_iff (s : ℚ) : IsSlope unknot planeDisc s ↔ s = 0 := by
  rw [isSlope_iff ((SurfaceEulerNumberSanity.isBoundaryEulerNumber_planeDisc_iff 0).2 rfl),
    LinkingNumberSanity.totalLinkingNumber_fin_one]
  simp

/-- The band with half a twist has slope `-2` and no other. -/
theorem isSlope_halfTwistBand_iff (s : ℚ) : IsSlope halfTwistKnot halfTwistBand s ↔ s = -2 := by
  rw [isSlope_iff ((SurfaceEulerNumberSanity.isBoundaryEulerNumber_halfTwistBand_iff 2).2 rfl),
    LinkingNumberSanity.totalLinkingNumber_fin_one]
  simp

/-- The band with one full twist has slope `-2` and no other, although its oriented Euler number
is `0` for the orientation of the link as its boundary. -/
theorem isSlope_twistedBand_iff (s : ℚ) : IsSlope bandLink twistedBand s ↔ s = -2 := by
  rw [isSlope_iff SurfaceEulerNumberSanity.isBoundaryEulerNumber_twistedBand,
    LinkingNumberSanity.totalLinkingNumber_fin_two, linkingNumber_bandLink (by decide)]
  simp

/-! ### The signature of a surface -/

/-- A surface has at most one signature, and only surfaces that span a link have one. -/
theorem IsSurfaceSignature.unique {k k' : ℤ} (hk : IsSurfaceSignature F k) :
    (IsSurfaceSignature F k' → k' = k) ∧
      ∃ (n : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n), L.IsSpanningSurface F := by
  obtain ⟨⟨m, A, hA⟩, h⟩ := hk
  obtain ⟨G, a, hG, -⟩ := id hA
  exact ⟨fun hk' => (hk'.2 m A hA).symm.trans (h m A hA), hG.1⟩

/-- **The signature of the form.**  On every free group of finite rank identified with `H₁(F; ℤ)` the
Gordon–Litherland form has the signature of the surface. -/
theorem IsSurfaceSignature.eq_latticeSignature {k : ℤ} (hk : IsSurfaceSignature F k)
    {G : LinearMap.BilinForm ℤ (SingularHomology.integralH1 F)} (hG : IsGordonLitherlandForm F G)
    {V : Type*} [AddCommGroup V] [Module.Free ℤ V] [Module.Finite ℤ V]
    (f : V ≃+ SingularHomology.integralH1 F) {B : LinearMap.BilinForm ℤ V} (hs : B.IsSymm)
    (hB : ∀ x y, B x y = G (f x) (f y)) : k = B.latticeSignature := by
  let f' : V ≃ₗ[ℤ] SingularHomology.integralH1 F :=
    { f with map_smul' := fun m x => by simpa using map_intCast_smul f ℤ ℤ m x }
  let b := Module.finBasis ℤ V
  rw [LinearMap.BilinForm.LatticeSignatureSanity.latticeSignature_eq_signature_toMatrix b hs]
  refine (hk.2 _ _ ⟨G, b.map f', hG, fun i j => ?_⟩).symm
  rw [LinearMap.BilinForm.toMatrix_apply, hB]
  rfl

/-- **The basis does not matter**: the matrices of a symmetric form in two bases have one signature. -/
theorem signature_eq_of_basis {V : Type*} [AddCommGroup V] [inst : Module ℤ V] {r s : ℕ}
    (b : Module.Basis (Fin r) ℤ V) (c : Module.Basis (Fin s) ℤ V) {B : LinearMap.BilinForm ℤ V}
    (hB : ∀ x y, B x y = B y x) {M : Matrix (Fin r) (Fin r) ℤ} {N : Matrix (Fin s) (Fin s) ℤ}
    (hM : ∀ i j, M i j = B (b i) (b j)) (hN : ∀ i j, N i j = B (c i) (c j)) :
    (M.map (Int.cast : ℤ → ℝ)).signature = (N.map (Int.cast : ℤ → ℝ)).signature := by
  obtain rfl : inst = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  have h := LinearMap.BilinForm.signature_map_toMatrix_eq b c ⟨hB⟩
  rwa [show LinearMap.BilinForm.toMatrix b B = M from Matrix.ext fun i j =>
      (LinearMap.BilinForm.toMatrix_apply b B i j).trans (hM i j).symm,
    show LinearMap.BilinForm.toMatrix c B = N from Matrix.ext fun i j =>
      (LinearMap.BilinForm.toMatrix_apply c B i j).trans (hN i j).symm] at h

/-- **Seifert surfaces.**  The signature of an oriented surface is the signature of the link that it
bounds; the matrix `A + Aᵀ` of a Seifert matrix `A` of the surface is one of its Goeritz matrices. -/
theorem isSurfaceSignature_iff_isSignature (hn : 0 < n)
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hS : IsSeifertMatrix.IsOrientedSurface L F ν) (k : ℤ) :
    IsSurfaceSignature F k ↔ IsSignature L k := by
  obtain ⟨g, hg⟩ := id hS.1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨A, hA⟩ := hS.exists_onSurface_of_isOfType hg
  have hL : IsSignature L (IsSignature.seifertMatrixSignature A) := by
    obtain ⟨σ, hσ, -⟩ := SignatureSanity.existsUnique_isSignature hn L
    rwa [hσ.2 _ A ⟨F, ν, hS, hA⟩]
  obtain ⟨x₀, a, b, hsm, hrep, hAc⟩ := hA
  have := hg.connectedSpace
  have : PathConnectedSpace F := pathConnectedSpace_of_surface hS.2.1 hS.2.2.1
  have hv : ∀ i, b.map (Knot.GordonLitherland.baseEquiv x₀) i =
      IsGordonLitherlandForm.curveClass (a i) := fun i => by
    obtain ⟨g, hg, hbi⟩ := hrep i
    rw [Module.Basis.map_apply, hbi, Knot.GordonLitherland.baseEquiv_apply hg]
  obtain ⟨⟨G, hG, -⟩, h⟩ := GordonLitherlandFormSanity.existsUnique_isGordonLitherlandForm_of_oriented
    hn hS a _ hsm hv hAc
  have h0 : IsSurfaceSignature F (IsSignature.seifertMatrixSignature A) := by
    refine ⟨⟨_, A + A.transpose, G, _, hG, fun i j => ((h G hG).1 i j).symm⟩, ?_⟩
    rintro r M ⟨G', c, hG', hM⟩
    exact signature_eq_of_basis c _ (h G' hG').2 hM fun i j => ((h G' hG').1 i j).symm
  constructor
  · intro hk
    rwa [h0.unique.1 hk]
  · intro hk
    rwa [(SignatureSanity.existsUnique_isSignature hn L).unique hk hL]

/-- The flat disc has the signature `0` and no other. -/
theorem isSurfaceSignature_planeDisc_iff (k : ℤ) : IsSurfaceSignature planeDisc k ↔ k = 0 := by
  rw [isSurfaceSignature_iff_isSignature one_pos isOrientedSeifertSurface_unknot_planeDisc,
    SignatureSanity.isSignature_unknot_iff (Link.IsotopicB.refl _)]

/-- The band with one full twist has the signature `-1` and no other. -/
theorem isSurfaceSignature_twistedBand_iff (k : ℤ) : IsSurfaceSignature twistedBand k ↔ k = -1 := by
  rw [isSurfaceSignature_iff_isSignature two_pos isOrientedSeifertSurface_bandLink_twistedBand,
    SignatureSanity.isSignature_bandLink_iff.2.1]

/-- **A surface that is not orientable.**  The Goeritz matrices of the band with half a twist are
`(-1)`; the band has the signature `-1` and no other, although its boundary, a knot, has an even
signature. -/
theorem isSurfaceSignature_halfTwistBand_iff :
    IsSurfaceSignature.IsGoeritzMatrix halfTwistBand !![-1] ∧
      ∀ k : ℤ, IsSurfaceSignature halfTwistBand k ↔ k = -1 := by
  have hF := SurfaceEulerNumberSanity.spans_halfTwistBand
  have : ConnectedSpace halfTwistBand :=
    isConnected_iff_connectedSpace.1 isCompact_isConnected_halfTwistBand.2
  have : PathConnectedSpace halfTwistBand := pathConnectedSpace_of_surface hF.2.2.1 hF.2.2.2
  obtain ⟨⟨G, hG, -⟩, h⟩ := GordonLitherlandFormSanity.existsUnique_isGordonLitherlandForm_halfTwistBand
  set c := IsGordonLitherlandForm.curveClass halfTwistCore with hcdef
  obtain ⟨g₀, hg₀⟩ := FundamentalGroup.exists_representsLoop (halfTwistCore 1) halfTwistCore
  have hcl : ∀ x, ∃ m : ℤ, m • c = x := fun x => by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective
      (Additive.toMul ((Knot.GordonLitherland.baseEquiv (halfTwistCore 1)).symm x))
    obtain ⟨m, rfl⟩ := exists_zpow_eq_of_halfTwistCore hg₀ g
    refine ⟨m, ?_⟩
    rw [hcdef, ← Knot.GordonLitherland.baseEquiv_apply hg₀, ← map_zsmul,
      ← LinearEquiv.eq_symm_apply]
    exact congrArg Additive.ofMul hg
  have hli : LinearIndependent ℤ fun _ : Fin 1 => c := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    have := congrArg (fun x => G x c) hf
    simpa [(h G hG).2, Subsingleton.elim i 0] using this
  have hsp : ⊤ ≤ Submodule.span ℤ (range fun _ : Fin 1 => c) := fun x _ => by
    obtain ⟨m, rfl⟩ := hcl x
    exact zsmul_mem (Submodule.subset_span (mem_range_self (0 : Fin 1))) m
  have hval : ∀ G', IsGordonLitherlandForm halfTwistBand G' → ∀ i j, !![-1] i j =
      G' (Module.Basis.mk hli hsp i) (Module.Basis.mk hli hsp j) := fun G' hG' i j => by
    rw [Module.Basis.mk_apply, Module.Basis.mk_apply, (h G' hG').2, Subsingleton.elim i 0,
      Subsingleton.elim j 0]
    rfl
  have hM : IsSurfaceSignature.IsGoeritzMatrix halfTwistBand !![-1] :=
    ⟨G, Module.Basis.mk hli hsp, hG, hval G hG⟩
  have h0 : IsSurfaceSignature halfTwistBand (-1) := by
    refine ⟨⟨1, _, hM⟩, ?_⟩
    rintro r M ⟨G', b, hG', hM'⟩
    rw [signature_eq_of_basis b (Module.Basis.mk hli hsp) (h G' hG').1 hM' (hval G' hG'),
      Matrix.signature_map_intCast_of_subsingleton _ 0]
    rfl
  exact ⟨hM, fun k => ⟨fun hk => h0.unique.1 hk, fun e => e ▸ h0⟩⟩

/-- Two closed curves of a surface in the plane `z = 0` have transfer linking number `0`. -/
theorem isTransferLinkingNumber_of_flat (hflat : ∀ x ∈ F, x 2 = 0)
    {a b : ℝ → EuclideanSpace ℝ (Fin 3)} (ha : Knot.GordonLitherland.IsLoopIn F a)
    (hb : Knot.GordonLitherland.IsLoopIn F b) : IsTransferLinkingNumber F a b 0 := by
  refine ⟨fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ), ⟨contDiff_const, fun t =>
    ⟨by simp, fun w hw => ?_⟩⟩, ?_⟩
  · have h := fderiv_eq_zero_of_mem_tangentConeAt
      ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := b t))
      (eventually_mem_nhdsWithin.mono fun x hx => by
        show x 2 = b t 2
        rw [hflat x hx, hflat _ (hb.mem t)]) hw
    simpa [EuclideanSpace.inner_single_left] using h
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have h2 : ContDiff ℝ ∞ fun t => b (2 * t) := hb.contDiff.comp (contDiff_const.mul contDiff_id)
    have hp : Function.Periodic (fun t => b (2 * t)) (2 * Real.pi) := fun t => by
      show b (2 * (t + 2 * Real.pi)) = b (2 * t)
      rw [mul_add, two_mul (2 * Real.pi), ← add_assoc, hb.periodic, hb.periodic]
    obtain ⟨k, hk⟩ := exists_int_linkingIntegral (ha.contDiff.of_le (by simp))
      (c₂ := fun t => b (2 * t) + ε • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      ((h2.add contDiff_const).of_le (by simp)) ha.periodic
      (fun t => by simp only [hp t]) fun s t h => by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
        simp [hflat _ (ha.mem s), hflat _ (hb.mem _)] at this
        exact (ne_of_gt hε) this.symm
    have hk' := linkingIntegral_mirror a
      fun t => b (2 * t) + ε • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    rw [hk, show (fun s => !₂[a s 0, a s 1, -a s 2]) = a from funext fun s => by
        ext i; fin_cases i <;> simp [hflat _ (ha.mem s)],
      show (fun t => !₂[(b (2 * t) + ε • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0,
        (b (2 * t) + ε • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1,
        -(b (2 * t) + ε • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2]) =
        fun t => b (2 * t) - ε • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) from funext fun t => by
        ext i; fin_cases i <;> simp [hflat _ (hb.mem _)]] at hk'
    rw [Link.curveLinkingNumber_eq_of_linkingIntegral_eq hk,
      Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := -k) (by rw [hk']; push_cast; ring)]
    ring

/-- The first homology of two separate flat discs is trivial. -/
theorem subsingleton_homology_latticeDiscs :
    Subsingleton (SingularHomology.integralH1 (latticeDiscs 2)) := by
  let l : latticeDiscs 2 → Bool := fun x => decide (1 / 2 < (x : EuclideanSpace ℝ (Fin 3)) 0)
  have hco : Continuous fun x : latticeDiscs 2 => (x : EuclideanSpace ℝ (Fin 3)) 0 := by fun_prop
  have hlt : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 3)), x ∈ latticeDisc i →
      (i = 0 → x 0 < 1 / 2) ∧ (i = 1 → 1 / 2 < x 0) := fun i x hx => by
    constructor <;> rintro rfl <;> have := hx.2 <;> simp at this ⊢ <;> nlinarith [sq_nonneg (x 1)]
  have hmem : ∀ x : latticeDiscs 2, (x.1 ∈ latticeDisc 0 ∧ x.1 0 < 1 / 2) ∨
      (x.1 ∈ latticeDisc 1 ∧ 1 / 2 < x.1 0) := fun ⟨x, h2, i, hi⟩ => by
    fin_cases i
    exacts [Or.inl ⟨⟨h2, hi⟩, (hlt 0 x ⟨h2, hi⟩).1 rfl⟩, Or.inr ⟨⟨h2, hi⟩, (hlt 1 x ⟨h2, hi⟩).2 rfl⟩]
  have hl : Continuous l := by
    rw [continuous_bool_rng true]
    have h1 : l ⁻¹' {true} = {x | 1 / 2 < x.1 0} := by ext x; simp [l]
    have h2 : l ⁻¹' {true} = {x | 1 / 2 ≤ x.1 0} := by
      rw [h1]
      refine Subset.antisymm (fun x (h : 1 / 2 < x.1 0) => h.le) fun x (h : 1 / 2 ≤ x.1 0) => ?_
      exact (hmem x).elim (fun h' => absurd h (not_le.2 h'.2)) fun h' => h'.2
    exact ⟨h2 ▸ isClosed_le continuous_const hco, h1 ▸ isOpen_lt continuous_const hco⟩
  have hconv : ∀ i : ℕ, Convex ℝ (latticeDisc i) := fun i x hx y hy a b ha hb hab => by
    refine ⟨by simp [hx.1, hy.1], ?_⟩
    obtain rfl : b = 1 - a := by linarith
    have h1 := hx.2
    have h2 := hy.2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0)),
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 1 - y 1)), mul_le_mul_of_nonneg_left h1 ha,
      mul_le_mul_of_nonneg_left h2 hb]
  have hdisc : ∀ (i : Fin 2) (S : Set (latticeDiscs 2)),
      S = Subtype.val ⁻¹' latticeDisc i → ContractibleSpace S := by
    rintro i S rfl
    have := (hconv i).contractibleSpace (isConnected_latticeDisc i).nonempty
    exact (Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange (by
      rw [Subtype.range_coe]
      exact latticeDisc_subset_latticeDiscs i)).contractibleSpace
  have hfib : ∀ j, ContractibleSpace (l ⁻¹' {j}) := by
    rintro (- | -)
    · refine hdisc 0 _ (ext fun x => ?_)
      simp only [l, mem_preimage, mem_singleton_iff, decide_eq_false_iff_not, not_lt]
      exact ⟨fun h => (hmem x).elim (fun h' => h'.1) fun h' => absurd h (not_le.2 h'.2),
        fun h => ((hlt 0 _ h).1 rfl).le⟩
    · refine hdisc 1 _ (ext fun x => ?_)
      simp only [l, mem_preimage, mem_singleton_iff, decide_eq_true_eq]
      exact ⟨fun h => (hmem x).elim (fun h' => absurd h (not_lt.2 h'.2.le)) fun h' => h'.1,
        fun h => (hlt 1 _ h).2 rfl⟩
  exact AlgebraicTopology.subsingleton_singularHomology_of_contractibleSpace_fibres _ hl hfib one_ne_zero

/-- **A surface that is not connected.**  Two separate flat discs have the signature `0` and no
other; their Goeritz matrices are empty. -/
theorem isSurfaceSignature_latticeDiscs_iff (k : ℤ) :
    IsSurfaceSignature (latticeDiscs 2) k ↔ k = 0 := by
  have hsub := subsingleton_homology_latticeDiscs
  have hG : IsGordonLitherlandForm (latticeDiscs 2) 0 := by
    refine ⟨⟨2, _, SpanningSurfaceSanity.isSpanningSurface_latticeDiscs.1⟩, fun a b ha hb => ?_⟩
    exact isTransferLinkingNumber_of_flat (fun _ hx => hx.1)
      ⟨ha, fun t => by simp only [Circle.periodic_exp t], fun t => (a _).2⟩
      ⟨hb, fun t => by simp only [Circle.periodic_exp t], fun t => (b _).2⟩
  have h0 : IsSurfaceSignature (latticeDiscs 2) 0 := by
    refine ⟨⟨0, 0, 0, Module.Basis.empty _, hG, fun i => i.elim0⟩, ?_⟩
    rintro m M ⟨-, b, -, -⟩
    have : IsEmpty (Fin m) := ⟨fun i => b.ne_zero i (Subsingleton.elim _ _)⟩
    rw [Subsingleton.elim (M.map _) (Matrix.diagonal 0), Matrix.signature_diagonal]
    simp
  exact ⟨fun hk => h0.unique.1 hk, fun e => e ▸ h0⟩

/-- The round sphere, which has no boundary, has no signature. -/
theorem not_isSurfaceSignature_sphere (k : ℤ) :
    ¬ IsSurfaceSignature (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) k := by
  rintro ⟨⟨-, -, G, -, hG, -⟩, -⟩
  exact GordonLitherlandFormSanity.not_isGordonLitherlandForm_sphere G hG

end FurtherTheorems.GordonLitherland
