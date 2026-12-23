import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation.Defs
import Canon.Lemmas.CobordismSingularities.Structured.OfFramedLinks

/-!
# Retractions onto the links of a framed shape

The links of a framed shape have straight walls, so banded retractions onto their doubles exist.
Labels are locally constant on the doubles, and so a retraction and its derivative are products in
the bands.

## Main results

* `CobordismSingularities.Extend.nonempty_linkRetraction`: retractions exist.
* `CobordismSingularities.Extend.eventually_mem_linkLabelDouble`,
  `exists_mem_linkLabelDouble_path`: the labels are locally constant.
* `CobordismSingularities.Extend.LinkRetraction.fderiv_eq_self`, `fderiv_mem`: the derivative is
  the identity on the tangents of the double, and its values are tangents.
* `CobordismSingularities.Extend.LinkRetraction.replace`: the products in the bands.
-/

open Bundle Filter HigherBord Set Topology

noncomputable section

namespace CobordismSingularities.Extend

open StrataSmoothing (foldSeq)

variable {n k : ℕ} {X : SingularityShape n k} {i : Fin k}
  {x : (X.toStructured.bundle i.succ).Base} {j : Fin ((i : ℕ) + 1)} {N : ℕ}

/-- **Banded retractions onto the links of a framed shape exist.** -/
theorem nonempty_linkRetraction (hX : ∀ i x, X.IsLink i x) (hn : (i : ℕ) < n) :
    Nonempty (LinkRetraction X.toStructured i x) := by
  have hX' : ∀ α, X.toStructured.IsLinkFibre i α :=
    SingularityShape.isLinkFibre_toStructured hX i
  have hstr : HasStraightWalls X.toStructured i x := by
    rintro m j w ⟨-, -, -, -, -, -, h⟩ -
    exact h
  obtain ⟨M, N₀, hN⟩ := exists_isLinkRoom (x := x) hX' hn
  obtain ⟨-, hroom⟩ := hN N₀ le_rfl
  obtain ⟨c₁, hc₁, hprod, hret⟩ := exists_linkRetraction hX' hstr hn hroom (Fin 0 → ℝ)
  obtain ⟨c₂, hc₂, hwidth⟩ := exists_linkWidth hX' hstr hn
  have hc : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  obtain ⟨O, R, hR⟩ := hret (min c₁ c₂ / 2) (by positivity)
    (by linarith [min_le_left c₁ c₂])
  exact ⟨{
    M := M
    N := N₀
    c := min c₁ c₂
    O := O
    R := R
    pos := hc
    room := hroom
    replace_mem := fun m j hj e he hb b hbe =>
      (hwidth N₀ m j hj e he (hb.trans_le (min_le_right _ _))).2 b hbe
    isProduct := ⟨fun m j hj q hq hb => hprod.proj_mem m j hj q hq
      (lt_of_lt_of_le (b := min c₁ c₂ * 1) hb
        (mul_le_mul_of_nonneg_right (min_le_left _ _) zero_le_one)), hprod.support⟩
    isBandedRetraction := ⟨hR.isOpen, hR.subset, hR.contDiffOn, hR.eq_self, hR.mem,
      fun m j hj q hq hb => ⟨(hR.compat m j hj q hq hb).1, fun h =>
        (hR.compat m j hj q hq hb).2
          ⟨h.1, lt_of_lt_of_le (b := min c₁ c₂ * 1) h.2
            (mul_le_mul_of_nonneg_right (min_le_left _ _) zero_le_one)⟩⟩⟩ }⟩

/-- The values of a retraction onto a deeper stratum lie in its coordinates. -/
theorem LinkRetraction.proj_apply (r : LinkRetraction X.toStructured i x) (m : Fin (i : ℕ))
    {e : (Fin r.N → ℝ) × (Fin 0 → ℝ)} (he : e ∈ r.O m.succ) :
    (linkBandCoords r.N i.isLt).proj m (r.R m.succ e) = r.R m.succ e :=
  r.isProduct.support m _ (r.isBandedRetraction.mem m.succ e he)

/-- **The derivative of a retraction fixes the tangents of the double.** -/
theorem LinkRetraction.fderiv_eq_self (r : LinkRetraction X.toStructured i x)
    {y : Fin r.N → ℝ} (hy : y ∈ linkDouble X.toStructured i x r.N j) {v : Fin r.N → ℝ}
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ (linkDouble X.toStructured i x r.N j) y)) :
    fderiv ℝ (fun e => r.R j (e, 0)) y v = v := by
  have hO : (y, 0) ∈ r.O j := r.isBandedRetraction.subset j hy
  have hd : DifferentiableAt ℝ (fun e => r.R j (e, 0)) y :=
    (((r.isBandedRetraction.contDiffOn j).contDiffAt
      ((r.isBandedRetraction.isOpen j).mem_nhds hO)).differentiableAt (by simp)).comp y
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hid : HasFDerivWithinAt (fun e => r.R j (e, 0)) (ContinuousLinearMap.id ℝ _)
      (linkDouble X.toStructured i x r.N j) y :=
    (hasFDerivWithinAt_id y _).congr (fun e he => r.isBandedRetraction.eq_self j (e, 0) he)
      (r.isBandedRetraction.eq_self j (y, 0) hy)
  exact LinearMap.eqOn_span (f := (fderiv ℝ (fun e => r.R j (e, 0)) y).toLinearMap)
    (g := LinearMap.id) (fun u hu => hd.hasFDerivAt.hasFDerivWithinAt.unique_on hid hu) hv

/-- **The values of the derivative of a retraction are tangents of the double.** -/
theorem LinkRetraction.fderiv_mem (r : LinkRetraction X.toStructured i x)
    {e : Fin r.N → ℝ} (he : (e, 0) ∈ r.O j) (v : Fin r.N → ℝ) :
    fderiv ℝ (fun e => r.R j (e, 0)) e v ∈
      Submodule.span ℝ (tangentConeAt ℝ (linkDouble X.toStructured i x r.N j)
        (r.R j (e, 0))) := by
  have hd : DifferentiableAt ℝ (fun e => r.R j (e, 0)) e :=
    (((r.isBandedRetraction.contDiffOn j).contDiffAt
      ((r.isBandedRetraction.isOpen j).mem_nhds he)).differentiableAt (by simp)).comp e
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hU : (fun e => (e, 0)) ⁻¹' r.O j ∈ 𝓝 e :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      ((r.isBandedRetraction.isOpen j).mem_nhds he)
  have := (hd.hasFDerivAt.hasFDerivWithinAt (s := (fun e => (e, 0)) ⁻¹' r.O j)).mapsTo_tangent_cone
    (show v ∈ tangentConeAt ℝ ((fun e => (e, 0)) ⁻¹' r.O j) e by
      rw [tangentConeAt_of_mem_nhds hU]; exact mem_univ v)
  exact Submodule.subset_span
    (tangentConeAt_mono (by rintro _ ⟨u, hu, rfl⟩; exact r.isBandedRetraction.mem j _ hu) this)

variable {b b' : (X.toStructured.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Base}

/-- A point of a double has one label. -/
theorem eq_of_mem_linkLabelDouble (hX : ∀ i x, X.IsLink i x) (hn : (i : ℕ) < n)
    {e : Fin N → ℝ} (h : e ∈ linkLabelDouble X.toStructured i x N j b)
    (h' : e ∈ linkLabelDouble X.toStructured i x N j b') : b = b' := by
  obtain ⟨v, hv, z, hz, hzx, hzp, rfl⟩ := h
  obtain ⟨v', hv', z', hz', hzx', hzp', rfl⟩ := h'
  obtain rfl := linkEmb_injective i.isLt.le (hv.symm.trans hv')
  exact (isRegularLink_of_isLinkFibre hn (SingularityShape.isLinkFibre_toStructured hX i) j).proj_eq
    z hz z' hz' (hzx.trans hzx'.symm) (hzp.trans hzp'.symm)

/-- **The labels are locally constant on the doubles.** -/
theorem eventually_mem_linkLabelDouble (hX : ∀ i x, X.IsLink i x) (hn : (i : ℕ) < n)
    {e₀ : Fin N → ℝ} (h : e₀ ∈ linkLabelDouble X.toStructured i x N j b) :
    ∀ᶠ e in 𝓝[linkDouble X.toStructured i x N j] e₀,
      e ∈ linkLabelDouble X.toStructured i x N j b := by
  classical
  obtain ⟨α, rfl⟩ := exists_frame (X.toStructured.bundle i.succ) x
  have hX' : ∀ α, X.toStructured.IsLinkFibre i α :=
    SingularityShape.isLinkFibre_toStructured hX i
  let s : ExtSimplex 0 := ExtSimplex.vertex 0
  let P : (Fin N → ℝ) → TotalInf n 0 × ((ℕ → ℝ) × (Fin n → ℝ)) := fun e =>
    ((foldSeq ((i : ℕ) - (j : ℕ)) (linkProj k i (extendZero N e)), (Collar.sliceTime n i, s)),
      ((0 : ℕ → ℝ), (0 : Fin n → ℝ)))
  have hP : Continuous P := by
    refine (Continuous.prodMk ?_ continuous_const).prodMk continuous_const
    refine continuous_pi fun p => ?_
    have hc : Continuous fun e : Fin N → ℝ => linkProj k i (extendZero N e) p := by
      simp only [linkProj, extendZero]
      split_ifs with hp
      · exact continuous_apply _
      · exact continuous_const
    unfold foldSeq
    split_ifs
    · exact continuous_abs.comp hc
    · exact hc
  have : Nonempty ((X.toStructured.truncate i i.isLt.le).bundle j).Base := ⟨b⟩
  obtain ⟨V, hV, hVz⟩ := exists_continuousOn_value ((hX' α).1 j) (0 : Fin 1)
  have hlift : ∀ e ∈ linkDouble X.toStructured i α.proj N j,
      P e ∈ Prod.fst '' X.toStructured.frameCylinder i α j ∧
        e ∈ linkLabelDouble X.toStructured i α.proj N j (V (P e)).proj := by
    rintro e ⟨v, hv, hmem⟩
    obtain ⟨z, hz, he⟩ := (mem_linkVectors_iff_slice (hX' α) s _).1 hmem
    have hz1 : z.1 = P e := by
      rw [he]
      simp only [P, hv, show linkProj k i (linkEmb k i v) = v from
        funext (linkEmb_apply_linkCoord i.isLt.le v)]
    obtain ⟨-, -, b₁, w₁, -, hlink⟩ := id hz
    refine ⟨⟨z, hz, hz1⟩, v, hv, _, hlink, rfl, congrArg (fun y => y.1.1) he, ?_⟩
    rw [← hz1, hVz z hz]
  have hφ : ContinuousOn (fun e => (V (P e)).proj) (linkDouble X.toStructured i α.proj N j) :=
    (FiberBundle.continuous_proj _ _).comp_continuousOn
      (hV.comp hP.continuousOn fun e he => (hlift e he).1)
  have he₀ : e₀ ∈ linkDouble X.toStructured i α.proj N j :=
    (mem_linkDouble_iff hX' hn).2 ⟨b, h⟩
  have hb : (V (P e₀)).proj = b := eq_of_mem_linkLabelDouble hX hn (hlift e₀ he₀).2 h
  have : DiscreteTopology (X.toStructured.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Base :=
    inferInstanceAs (DiscreteTopology (WithDiscreteTopology _))
  filter_upwards [hφ e₀ he₀ ((isOpen_discrete {b}).mem_nhds hb), self_mem_nhdsWithin]
    with e he he'
  exact (mem_singleton_iff.1 he : (V (P e)).proj = b) ▸ (hlift e he').2

/-- **The same label along a path in a double.** -/
theorem exists_mem_linkLabelDouble_path (hX : ∀ i x, X.IsLink i x) (hn : (i : ℕ) < n)
    {γ : ℝ → Fin N → ℝ} (hγ : ContinuousOn γ (Icc 0 1))
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ linkDouble X.toStructured i x N j) :
    ∃ b, ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ linkLabelDouble X.toStructured i x N j b := by
  have hX' : ∀ α, X.toStructured.IsLinkFibre i α :=
    SingularityShape.isLinkFibre_toStructured hX i
  obtain ⟨b, hb⟩ := (mem_linkDouble_iff hX' hn).1 (hmem 0 (left_mem_Icc.2 zero_le_one))
  refine ⟨b, fun t ht => ?_⟩
  refine ((isPreconnected_Icc.induction₂ (fun s t => ∀ b,
    γ s ∈ linkLabelDouble X.toStructured i x N j b ↔
      γ t ∈ linkLabelDouble X.toStructured i x N j b) (fun s hs => ?_)
    (fun s t u _ _ _ h₁ h₂ b => (h₁ b).trans (h₂ b)) (fun s t _ _ h b => (h b).symm)
    (left_mem_Icc.2 zero_le_one) ht) b).1 hb
  obtain ⟨b₁, hb₁⟩ := (mem_linkDouble_iff hX' hn).1 (hmem s hs)
  have hlim : Tendsto γ (𝓝[Icc 0 1] s) (𝓝[linkDouble X.toStructured i x N j] (γ s)) :=
    tendsto_nhdsWithin_iff.2 ⟨hγ s hs, eventually_nhdsWithin_of_forall hmem⟩
  filter_upwards [hlim.eventually (eventually_mem_linkLabelDouble hX hn hb₁)] with t ht b
  exact ⟨fun h => eq_of_mem_linkLabelDouble hX hn hb₁ h ▸ ht,
    fun h => eq_of_mem_linkLabelDouble hX hn ht h ▸ hb₁⟩

/-- **Near a product the retraction is a product, and so is its derivative.** -/
theorem LinkRetraction.replace (hX : ∀ i x, X.IsLink i x) (hn : (i : ℕ) < n)
    (r : LinkRetraction X.toStructured i x) {m : Fin (i : ℕ)} (hj : j ≤ m.castSucc)
    {y z : Fin r.N → ℝ} (hy : y ∈ linkDouble X.toStructured i x r.N j)
    (hr : |(linkBandCoords r.N i.isLt).radial m y| < r.c / 2)
    (hz : (linkBandCoords r.N i.isLt).proj m z = z) (hzO : (z, 0) ∈ r.O m.succ)
    (hyO : ((linkBandCoords r.N i.isLt).replace m y z, 0) ∈ r.O j)
    {b : (X.toStructured.bundle (m.succ.castLE (Nat.succ_le_succ i.isLt.le))).Base}
    (hby : (linkBandCoords r.N i.isLt).proj m y ∈
      linkLabelDouble X.toStructured i x r.N m.succ b)
    (hbz : r.R m.succ (z, 0) ∈ linkLabelDouble X.toStructured i x r.N m.succ b) :
    r.R j ((linkBandCoords r.N i.isLt).replace m y z, 0) =
        (linkBandCoords r.N i.isLt).replace m y (r.R m.succ (z, 0)) ∧
      ∀ v w, v ∈ Submodule.span ℝ (tangentConeAt ℝ (linkDouble X.toStructured i x r.N j) y) →
        (linkBandCoords r.N i.isLt).proj m w = w →
          fderiv ℝ (fun e => r.R j (e, 0)) ((linkBandCoords r.N i.isLt).replace m y z)
              ((linkBandCoords r.N i.isLt).replace m v w) =
            (linkBandCoords r.N i.isLt).replace m v
              (fderiv ℝ (fun e => r.R m.succ (e, 0)) z w) := by
  have hR := r.isBandedRetraction
  set B := linkBandCoords r.N i.isLt
  set S := linkDouble X.toStructured i x r.N
  set L := linkLabelDouble X.toStructured i x r.N m.succ b
  let f : (Fin r.N → ℝ) → Fin r.N → ℝ := fun e => r.R j (e, 0)
  let g : (Fin r.N → ℝ) → Fin r.N → ℝ := fun e => r.R m.succ (e, 0)
  have hval : ∀ e z', e ∈ S j → |B.radial m e| < r.c / 2 → B.proj m z' = z' →
      (z', 0) ∈ r.O m.succ → (B.replace m e z', 0) ∈ r.O j → B.proj m e ∈ L → g z' ∈ L →
      f (B.replace m e z') = B.replace m e (g z') := by
    intro e z' he hre hz' hzO' hO' hbe hbz'
    have hgp : B.proj m (g z') = g z' := r.proj_apply m hzO'
    have hc : |B.radial m e| < r.c := hre.trans (by linarith [r.pos])
    have hband : (B.replace m e z', (0 : Fin 0 → ℝ)) ∈
        B.band (fun _ _ => (1 : ℝ)) (r.c / 2) m := by
      show |B.radial m (B.replace m e z')| < r.c / 2 * 1
      rw [BandCoords.radial_replace m e hz', mul_one]
      exact hre
    have hcomp := (hR.compat m j hj _ hO' hband).2
    simp only [BandCoords.proj_replace m e hz', BandCoords.replace_replace m e hz'] at hcomp
    refine hcomp ⟨r.replace_mem m j hj e he hc b hbe _ hbz', ?_⟩
    show |B.radial m (B.replace m e (g z'))| < r.c * 1
    rw [BandCoords.radial_replace m e hgp, mul_one]
    exact hc
  refine ⟨hval y z hy hr hz hzO hyO hby hbz, fun v w hv hw => ?_⟩
  -- the retractions are differentiable
  have hd : ∀ (j' : Fin ((i : ℕ) + 1)) (e : Fin r.N → ℝ), (e, 0) ∈ r.O j' →
      HasFDerivAt (fun e => r.R j' (e, 0)) (fderiv ℝ (fun e => r.R j' (e, 0)) e) e :=
    fun j' e he => ((((r.isBandedRetraction.contDiffOn j').contDiffAt
      ((r.isBandedRetraction.isOpen j').mem_nhds he)).differentiableAt (by simp)).comp e
      (differentiableAt_id.prodMk (differentiableAt_const _))).hasFDerivAt
  have hev : ∀ (j' : Fin ((i : ℕ) + 1)) {T : Type} [TopologicalSpace T] {l : Filter T}
      {u : T → Fin r.N → ℝ} {e : Fin r.N → ℝ}, Tendsto u l (𝓝 e) → (e, 0) ∈ r.O j' →
      ∀ᶠ t in l, (u t, 0) ∈ r.O j' := fun j' {T} _ {l u e} hu he =>
    (hu.prodMk_nhds tendsto_const_nhds).eventually_mem
      ((r.isBandedRetraction.isOpen j').mem_nhds he)
  -- along the deeper stratum
  have hwd : fderiv ℝ f (B.replace m y z) w = fderiv ℝ g z w := by
    have hline : ∀ a : Fin r.N → ℝ, HasDerivAt (fun t : ℝ => a + t • w) w 0 := fun a => by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add a
    have hlim : ∀ a : Fin r.N → ℝ, Tendsto (fun t : ℝ => a + t • w) (𝓝 0) (𝓝 a) := fun a => by
      simpa using (hline a).continuousAt.tendsto
    have hg : HasDerivAt (fun t : ℝ => g (z + t • w)) (fderiv ℝ g z w) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq 0 (hd m.succ z hzO) (hline z) (by simp)
    have hf : HasDerivAt (fun t : ℝ => f (B.replace m y z + t • w))
        (fderiv ℝ f (B.replace m y z) w) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq 0 (hd j _ hyO) (hline _) (by simp)
    have hO1 : ∀ᶠ t in 𝓝 (0 : ℝ), (z + t • w, 0) ∈ r.O m.succ := hev m.succ (hlim z) hzO
    have hL : ∀ᶠ t in 𝓝 (0 : ℝ), g (z + t • w) ∈ L := by
      have hT : Tendsto (fun t : ℝ => g (z + t • w)) (𝓝 0) (𝓝[S m.succ] (g z)) :=
        tendsto_nhdsWithin_iff.2 ⟨by simpa using hg.continuousAt.tendsto,
          hO1.mono fun t ht => r.isBandedRetraction.mem m.succ _ ht⟩
      exact hT.eventually (eventually_mem_linkLabelDouble hX hn hbz)
    refine hf.unique (((hg.sub_const (B.proj m y)).const_add y).congr_of_eventuallyEq ?_)
    filter_upwards [hO1, hev j (hlim _) hyO, hL] with t ht1 ht2 ht3
    have hrep : B.replace m y (z + t • w) = B.replace m y z + t • w := by
      simp only [BandCoords.replace]
      abel
    rw [← hrep] at ht2 ⊢
    exact hval y _ hy hr (by rw [map_add, map_smul, hz, hw]) ht1 ht2 hby ht3
  -- along the stratum
  have hvd : fderiv ℝ f (B.replace m y z) (v - B.proj m v) = v - B.proj m v := by
    let D := ContinuousLinearMap.id ℝ (Fin r.N → ℝ) - B.proj m
    have hψ : ∀ u : Fin r.N → ℝ, HasFDerivAt (fun e => B.replace m e u) D y := fun u => by
      have h1 := ((hasFDerivAt_id y).sub (B.proj m).hasFDerivAt).add_const u
      have h2 : (fun e => B.replace m e u) = fun e => e - B.proj m e + u := funext fun e => by
        simp only [BandCoords.replace]
        abel
      rw [h2]
      exact h1
    have hL : ∀ᶠ e in 𝓝[S j] y, |B.radial m e| < r.c / 2 ∧ B.proj m e ∈ L := by
      have h1 : ∀ᶠ e in 𝓝[S j] y, |B.radial m e| < r.c / 2 :=
        nhdsWithin_le_nhds ((isOpen_lt (continuous_abs.comp (B.radial m).continuous)
          continuous_const).mem_nhds hr)
      have hT : Tendsto (B.proj m) (𝓝[S j] y) (𝓝[S m.succ] (B.proj m y)) := by
        refine tendsto_nhdsWithin_iff.2
          ⟨(B.proj m).continuous.continuousWithinAt, ?_⟩
        filter_upwards [h1, self_mem_nhdsWithin] with e he he'
        exact r.isProduct.proj_mem m j hj (e, 0) he' (show |B.radial m e| < r.c * 1 by
          linarith [r.pos])
      exact h1.and (hT.eventually (eventually_mem_linkLabelDouble hX hn hby))
    have hO : ∀ᶠ e in 𝓝[S j] y, (B.replace m e z, 0) ∈ r.O j :=
      nhdsWithin_le_nhds (hev j (hψ z).continuousAt hyO)
    have h1 : HasFDerivWithinAt (fun e => f (B.replace m e z))
        ((fderiv ℝ f (B.replace m y z)).comp D) (S j) y :=
      (HasFDerivAt.comp (g := f) y (hd j _ hyO) (hψ z)).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt (fun e => f (B.replace m e z)) D (S j) y := by
      refine (hψ (g z)).hasFDerivWithinAt.congr_of_eventuallyEq ?_
        (hval y z hy hr hz hzO hyO hby hbz)
      filter_upwards [hL, hO, self_mem_nhdsWithin] with e he he' heS
      exact hval e z heS he.1 hz hzO he' he.2 hbz
    exact LinearMap.eqOn_span
      (f := ((fderiv ℝ f (B.replace m y z)).comp D).toLinearMap) (g := D.toLinearMap)
      (fun u hu => h1.unique_on h2 hu) hv
  show fderiv ℝ f (B.replace m y z) (v + (w - B.proj m v)) = v + (fderiv ℝ g z w - B.proj m v)
  rw [show v + (w - B.proj m v) = (v - B.proj m v) + w by abel, map_add, hvd, hwd]
  abel

end CobordismSingularities.Extend
