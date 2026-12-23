/-
The exponentiated Chern–Simons actions of two connections that agree on the boundary.
-/
import Canon.Lemmas.ChernSimons.ClassicalAction
import Canon.Lemmas.ChernSimons.SectionFormula

/-!
# The change of the action with the connection

Two connections on a bundle over a compact three-manifold that restrict to the same connection on
the boundary have actions in the same line. A map that pulls the universal connection back to the
segment of the two connections gives the quotient of the actions: it is the exponential of the
integral of the Chern–Weil form over the cylinder on a relative fundamental chain.

## Main results

* `ChernSimons.UniversalData.exists_segmentMap`: such maps exist.
* `ChernSimons.UniversalData.segment_comp_apply`: their composites with maps of total spaces.
* `ChernSimons.UniversalData.IsExponentiatedAction.eq_smul_of_segment`: the quotient of the
  actions.
* `ChernSimons.UniversalData.IsExponentiatedAction.ne_zero`: actions do not vanish.
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)

section Segment

variable {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth IX I IP}
  {A₀ A₁ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}

/-- A map that pulls the universal connection back to the segment of two connections over a
manifold of dimension at most three exists, and it has a map of bases. -/
theorem exists_segmentMap [FiniteDimensional ℝ EX] [T2Space X] [SecondCountableTopology X]
    (hdim : Module.finrank ℝ EX ≤ 3)
    (hA₀ : P.IsConnection I IP hP A₀) (hA₁ : P.IsConnection I IP hP A₁) :
    ∃ (K : ℝ × P.E → D.bundle.E) (k : ℝ × X → D.B),
      ContMDiff (𝓘(ℝ, ℝ).prod IP) D.IP ∞ K ∧
      (∀ (g : G) t p, K (t, op g • p) = op g • K (t, p)) ∧
      (∀ q v, D.connection (K q) (mfderiv (𝓘(ℝ, ℝ).prod IP) D.IP K q v) =
        LieGroup.universalConnectionSegment (𝒜 := ⊤) ⟨A₀, AffineSubspace.mem_top _ _ _⟩
          ⟨A₁, AffineSubspace.mem_top _ _ _⟩ q v) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod IX) D.IB ∞ k ∧
      ∀ t p, k (t, P.proj p) = D.bundle.proj (K (t, p)) := by
  have hex : ∃ K : ℝ × P.E → D.bundle.E,
      ContMDiff (𝓘(ℝ, ℝ).prod IP) D.IP ∞ K ∧
      (∀ (g : G) t p, K (t, op g • p) = op g • K (t, p)) ∧
      ∀ q v, D.connection (K q) (mfderiv (𝓘(ℝ, ℝ).prod IP) D.IP K q v) =
        LieGroup.universalConnectionSegment (𝒜 := ⊤) ⟨A₀, AffineSubspace.mem_top _ _ _⟩
          ⟨A₁, AffineSubspace.mem_top _ _ _⟩ q v := by
    let _ := P.prodTotalChartedSpace (H' := HP) (HX := ℝ) ℝ
    have := P.isManifold_prodTotal IP 𝓘(ℝ, ℝ) ℝ
    obtain ⟨K, hK⟩ := D.exists_connectionMap (𝓘(ℝ, ℝ).prod IX)
      (show Module.finrank ℝ (ℝ × EX) ≤ 4 by
        rw [Module.finrank_prod, Module.finrank_self]; omega)
      (𝓘(ℝ, ℝ).prod IP) (P.prod ℝ (Homeomorph.refl _)) (hP.prod 𝓘(ℝ, ℝ) ℝ) _
      (PrincipalBundle.isConnection_universalConnectionSegment hA₀ hA₁)
    exact ⟨K, hK.1, fun g t p => hK.2.1 g (t, p), fun q v => DFunLike.congr_fun (hK.2.2 q) v⟩
  obtain ⟨K, hK, hKg, hKA⟩ := hex
  obtain ⟨k, hk, hkK⟩ := hP.exists_baseMap_prod D.isSmooth hK hKg
  exact ⟨K, k, hK, hKg, hKA, hk, hkK⟩

variable {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Y : Type} [TopologicalSpace Y]
  {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E] {φ : Q.E → P.E}

variable {D} in
omit [ChartedSpace HX X] [IsManifold IX ∞ X] [IsManifold IP ∞ P.E] in
/-- A map that pulls the universal connection back to the segment of two connections, composed
with a map of total spaces, pulls it back to the segment of the two pullbacks. -/
theorem segment_comp_apply {K : ℝ × P.E → D.bundle.E}
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod IP) D.IP ∞ K)
    (hKA : ∀ q v, D.connection (K q) (mfderiv (𝓘(ℝ, ℝ).prod IP) D.IP K q v) =
      LieGroup.universalConnectionSegment (𝒜 := ⊤) ⟨A₀, AffineSubspace.mem_top _ _ _⟩
        ⟨A₁, AffineSubspace.mem_top _ _ _⟩ q v)
    (hφ : ContMDiff IQ IP ∞ φ) (z : ℝ × Q.E) (v : TangentSpace (𝓘(ℝ, ℝ).prod IQ) z) :
    D.connection (K (z.1, φ z.2))
        (mfderiv (𝓘(ℝ, ℝ).prod IQ) D.IP (fun z : ℝ × Q.E => K (z.1, φ z.2)) z v) =
      LieGroup.universalConnectionSegment (𝒜 := ⊤)
        ⟨fun q => A₀ (φ q) ∘L mfderiv IQ IP φ q, AffineSubspace.mem_top _ _ _⟩
        ⟨fun q => A₁ (φ q) ∘L mfderiv IQ IP φ q, AffineSubspace.mem_top _ _ _⟩ z v := by
  have hS : ContMDiff (𝓘(ℝ, ℝ).prod IQ) (𝓘(ℝ, ℝ).prod IP) ∞
      fun z : ℝ × Q.E => (z.1, φ z.2) :=
    contMDiff_fst.prodMk (hφ.comp contMDiff_snd)
  have hd : mfderiv (𝓘(ℝ, ℝ).prod IQ) (𝓘(ℝ, ℝ).prod IP) (fun z : ℝ × Q.E => (z.1, φ z.2)) z v =
      ((v.1, mfderiv IQ IP φ z.2 v.2) : ℝ × EP) := by
    show mfderiv (𝓘(ℝ, ℝ).prod IQ) (𝓘(ℝ, ℝ).prod IP) (fun r => (r.1, (φ ∘ Prod.snd) r)) z v = _
    rw [mfderiv_prodMk (contMDiff_fst.mdifferentiableAt (n := ∞) (by simp))
      ((hφ.comp contMDiff_snd).mdifferentiableAt (by simp)), mfderiv_fst,
      mfderiv_comp z (hφ.mdifferentiableAt (by simp))
        (contMDiff_snd.mdifferentiableAt (n := ∞) (by simp)), mfderiv_snd]
    rfl
  refine (congrArg (D.connection _) ((mfderiv_comp_apply (g := K) z
    (hK.mdifferentiableAt (by simp)) (hS.mdifferentiableAt (by simp)) v).trans
      (congrArg (mfderiv (𝓘(ℝ, ℝ).prod IP) D.IP K (z.1, φ z.2)) hd))).trans ?_
  refine (hKA (z.1, φ z.2) _).trans ?_
  show (AffineMap.lineMap A₀ A₁ z.1 : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G)
    (φ z.2) (mfderiv IQ IP φ z.2 v.2) =
      (AffineMap.lineMap (fun q => A₀ (φ q) ∘L mfderiv IQ IP φ q)
        (fun q => A₁ (φ q) ∘L mfderiv IQ IP φ q) z.1 :
          ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G) z.2 v.2
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
  rfl

variable {D} in
omit [ChartedSpace HX X] [IsManifold IX ∞ X] [IsManifold IP ∞ P.E] in
/-- A map that pulls the universal connection back to the segment of two connections gives, after
a bundle map that pulls both back to one connection, a family for that connection. -/
theorem isConnectionFamily_segment_comp
    {A' : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G} {K : ℝ × P.E → D.bundle.E}
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod IP) D.IP ∞ K)
    (hKg : ∀ (g : G) t p, K (t, op g • p) = op g • K (t, p))
    (hKA : ∀ q v, D.connection (K q) (mfderiv (𝓘(ℝ, ℝ).prod IP) D.IP K q v) =
      LieGroup.universalConnectionSegment (𝒜 := ⊤) ⟨A₀, AffineSubspace.mem_top _ _ _⟩
        ⟨A₁, AffineSubspace.mem_top _ _ _⟩ q v)
    (hφ₀ : φ ∈ PrincipalBundle.connectionMaps A₀ A')
    (hφ₁ : φ ∈ PrincipalBundle.connectionMaps A₁ A') :
    PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A'
      fun z : ℝ × Q.E => K (z.1, φ z.2) := by
  refine ⟨hK.comp (contMDiff_fst.prodMk (hφ₀.1.comp contMDiff_snd)), fun g t q => ?_,
    fun z => ContinuousLinearMap.ext fun v => (segment_comp_apply hK hKA hφ₀.1 z v).trans ?_⟩
  · show K (t, φ (op g • q)) = op g • K (t, φ q)
    rw [hφ₀.2.1, hKg]
  show (AffineMap.lineMap (fun q => A₀ (φ q) ∘L mfderiv IQ IP φ q)
      (fun q => A₁ (φ q) ∘L mfderiv IQ IP φ q) z.1 :
        ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G) z.2 v.2 = _
  rw [AffineMap.lineMap_apply_module]
  show (1 - z.1) • (A₀ (φ z.2) ∘L mfderiv IQ IP φ z.2) v.2 +
    z.1 • (A₁ (φ z.2) ∘L mfderiv IQ IP φ z.2) v.2 = _
  rw [hφ₀.2.2, hφ₁.2.2, ← add_smul, sub_add_cancel, one_smul]
  show _ = A' z.2 (mfderiv (𝓘(ℝ, ℝ).prod IQ) IQ Prod.snd z v)
  rw [mfderiv_snd]
  rfl

end Segment

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E]
  {A₀ A₁ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}

variable {o : Orientation (𝓡∂ 3) X} {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {oY : Orientation (𝓡 2) Y} {j : Y → X}
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  [IsManifold IQ ∞ Q.E] {hQ : Q.IsSmooth (𝓡 2) I IQ}
  {A' : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
  {ψ : Q.E → P.E}

variable {D} in
omit [T2Space X] [IsManifold IP ∞ P.E] in
/-- **The change of the action.** For connections `A₀`, `A₁` that pull back to the same connection
on the boundary the action of `A₁` is the action of `A₀` times the exponential of the integral of
the Chern–Weil form over the cylinder on a relative fundamental chain, pulled back by the map of
bases of a map to the universal bundle for the segment from `A₀` to `A₁`. -/
theorem IsExponentiatedAction.eq_smul_of_segment (hA' : Q.IsConnection I IQ hQ A')
    {hj : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ j} {hbd : oY.IsBoundary j o}
    {hψ₀ : ψ ∈ PrincipalBundle.connectionMaps A₀ A'}
    {hψ₁ : ψ ∈ PrincipalBundle.connectionMaps A₁ A'}
    {hψj : ∀ q, P.proj (ψ q) = j (Q.proj q)} {s₀ s₁ : D.line oY A'}
    (hs₀ : D.IsExponentiatedAction o hj ψ A₀ hbd hψ₀ hψj s₀)
    (hs₁ : D.IsExponentiatedAction o hj ψ A₁ hbd hψ₁ hψj s₁)
    {K : ℝ × P.E → D.bundle.E} (hK : ContMDiff (𝓘(ℝ, ℝ).prod IP) D.IP ∞ K)
    (hKg : ∀ (g : G) t p, K (t, op g • p) = op g • K (t, p))
    (hKA : ∀ q v, D.connection (K q) (mfderiv (𝓘(ℝ, ℝ).prod IP) D.IP K q v) =
      LieGroup.universalConnectionSegment (𝒜 := ⊤) ⟨A₀, AffineSubspace.mem_top _ _ _⟩
        ⟨A₁, AffineSubspace.mem_top _ _ _⟩ q v)
    {k : ℝ × X → D.B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) D.IB ∞ k)
    (hkK : ∀ t p, k (t, P.proj p) = D.bundle.proj (K (t, p)))
    {x : SmoothFundamentalCycle o 3} {y : SmoothFundamentalCycle oY 2}
    (hx : chainBoundary 2 x.chain = pushChain hj 2 y.chain) :
    s₁ = (AddCircle.toCircle ((chainIntegral (𝓘(ℝ, ℝ).prod (𝓡∂ 3))
      (Manifold.pullback (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) D.IB k D.chernWeilForm)
        (crossOne 3 (Finsupp.single SmoothSimplex.unitPath 1) x.chain) : ℝ) :
          AddCircle (1 : ℝ)) : ℂ) • s₀ := by
  let F₀ : PrincipalBundle.connectionMaps D.connection A₀ :=
    ⟨fun p => K (0, p), D.slice_mem_connectionMaps hK hKg hKA 0 (B := A₀) fun p v => by simp⟩
  let F₁ : PrincipalBundle.connectionMaps D.connection A₁ :=
    ⟨fun p => K (1, p), D.slice_mem_connectionMaps hK hKg hKA 1 (B := A₁) fun p v => by simp⟩
  let G₀ : PrincipalBundle.connectionMaps D.connection A' :=
    ⟨F₀.1 ∘ ψ, PrincipalBundle.comp_mem_connectionMaps F₀.2 hψ₀⟩
  let G₁ : PrincipalBundle.connectionMaps D.connection A' :=
    ⟨F₁.1 ∘ ψ, PrincipalBundle.comp_mem_connectionMaps F₁.2 hψ₁⟩
  have hk' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ fun z : ℝ × Y => k (z.1, j z.2) :=
    hk.comp (contMDiff_fst.prodMk (hj.comp contMDiff_snd))
  have hk'K : ∀ t q, k (t, j (Q.proj q)) = D.bundle.proj (K (t, ψ q)) := fun t q => by
    rw [← hψj, hkK]
  have e0 : s₀.1 G₀ y = D.cochainPhase (pushChain (f := fun m => k (0, m))
      (hk.comp (contMDiff_const.prodMk contMDiff_id)) 3 x.chain) :=
    hs₀ F₀ G₀ x y _ _ rfl hx fun p => hkK 0 p
  have e1 : s₁.1 G₁ y = D.cochainPhase (pushChain (f := fun m => k (1, m))
      (hk.comp (contMDiff_const.prodMk contMDiff_id)) 3 x.chain) :=
    hs₁ F₁ G₁ x y _ _ rfl hx fun p => hkK 1 p
  have el : s₀.1 G₁ y = D.cylinderPhase hk' y.chain * s₀.1 G₀ y :=
    s₀.2.1 y G₀ G₁ _ (isConnectionFamily_segment_comp hK hKg hKA hψ₀ hψ₁)
      (fun _ => rfl) (fun _ => rfl) _ hk' hk'K
  have hcyl := PrincipalBundle.cochain_cylinder_comp_bundleMap hj hψj
    (h := (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp D.cochain)
    hk hkK hk' hk'K y.chain
  have hb := congrArg ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp D.cochain)
    (chainBoundary_pushChain_crossOne_three hk x.chain)
  rw [map_add, map_sub, D.cochain_mod_boundary, chainIntegral_pushChain hk, hx, ← hcyl] at hb
  have key : s₁.1 G₁ y = (AddCircle.toCircle ((chainIntegral (𝓘(ℝ, ℝ).prod (𝓡∂ 3))
      (Manifold.pullback (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) D.IB k D.chernWeilForm)
        (crossOne 3 (Finsupp.single SmoothSimplex.unitPath 1) x.chain) : ℝ) :
          AddCircle (1 : ℝ)) : ℂ) * s₀.1 G₁ y := by
    rw [e1, el, e0]
    simp only [cylinderPhase, productPhase, cochainPhase_eq, ← Circle.coe_mul,
      ← AddCircle.toCircle_add]
    refine congrArg (fun a => (AddCircle.toCircle a : ℂ)) ?_
    rw [← add_assoc, hb, sub_add_cancel]
  obtain ⟨u, -, hu1, hspan⟩ := D.exists_line_generator hA' oY
  obtain ⟨c₀, hc₀⟩ := hspan s₀.1 s₀.2
  obtain ⟨c₁, hc₁⟩ := hspan s₁.1 s₁.2
  have hu0 : u G₁ y ≠ 0 := fun h => by simpa [h] using hu1 G₁ y
  refine Subtype.ext ?_
  rw [SetLike.val_smul, hc₀, hc₁, smul_smul]
  refine congrArg (· • u) (mul_right_cancel₀ hu0 ?_)
  rw [hc₀, hc₁] at key
  simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using key

variable {D} in
omit [IsManifold IQ ∞ Q.E] in
/-- An exponentiated action is not zero. -/
theorem IsExponentiatedAction.ne_zero {hP : P.IsSmooth (𝓡∂ 3) I IP}
    {hj : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ j} {hbd : oY.IsBoundary j o}
    {hψ : ψ ∈ PrincipalBundle.connectionMaps A₀ A'} {hψj : ∀ q, P.proj (ψ q) = j (Q.proj q)}
    {s : D.line oY A'} (hs : D.IsExponentiatedAction o hj ψ A₀ hbd hψ hψj s)
    (hA₀ : P.IsConnection I IP hP A₀) : s ≠ 0 := by
  intro h
  obtain ⟨F⟩ := (D.connectionMaps_nonempty_threeManifold hA₀).to_subtype
  obtain ⟨f, hf, hfF⟩ := D.exists_baseMap_threeManifold hP F
  obtain ⟨y⟩ := SmoothFundamentalCycle.nonempty_surface oY
  obtain ⟨x, hx⟩ := y.exists_chainBoundary_eq_push hj hbd
  have e := hs F ⟨F.1 ∘ ψ, PrincipalBundle.comp_mem_connectionMaps F.2 hψ⟩ x y f hf rfl hx hfF
  rw [h] at e
  exact Circle.coe_ne_zero _ e.symm

end ChernSimons.UniversalData

end
