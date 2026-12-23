/-
Closed runs at the two ends of a slab improve the knot.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Sporadic.LoopCase
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.CircleMap
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.Spanning
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.CornerCopies
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LoopEndgame
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.RunClass
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Chain
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.PuncturedBand
import Canon.Lemmas.Port.Compare.SmoothOrientation
import Canon.Lemmas.Port.Manifold.Open.Submanifold
import Canon.Lemmas.Port.Manifold.ProductLineOrientation
import Canon.Lemmas.Port.Manifold.TopologicalOrientability

/-!
# Closed runs at the ends of a slab

When every run of arcs beside the annuli closes up after one step, the classes of the low and of
the high cap at the two ends of the slab have feet in two faces of the level which meet only at
their ends. Together they are a simple loop, and the knot goes into the level.

## Main results

* `Manifold3.SeifertIsotopy.IsBandPushed.isImprovable_of_loops`
-/

open Set Function Filter Topology AlgebraicTopology Port Surface Bruschlinsky
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {h : M → ℝ} {γ : ℝ → M} {α : ℕ}
  {a : ℝ × ℝ → M} {Θ : ℝ → M → M} {V V' : Set M} {Φ Φ' : C(SolidTorus, M)}
  {ψ ψ' : C(ℝ × ℝ, Cover)} {δ δ' : ℝ} {q q' : ℕ} {κ κ' : ℤ} {c c' d d' T ta t₀ t₁ : ℝ} {η : I}

/-- A level inside the slab of a flow on an oriented manifold is orientable. -/
private theorem isOrientableManifold_level (o : Manifold.Orientation (𝓡 3) M)
    (hΘ : IsKnotFlow h γ Θ c d) (hh : Continuous h) (hta : ta ∈ Ioo c d)
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) {y : M // h y = ta}]
    [Nonempty {y : M // h y = ta}] : Port.IsOrientableManifold 2 {y : M // h y = ta} := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have : SecondCountableTopology {y : M // h y = ta} :=
    IsInducing.subtypeVal.secondCountableTopology
  have hB : IsBandFlow h Θ ta (min (ta - c) (d - ta)) :=
    ⟨lt_min (sub_pos.2 hta.1) (sub_pos.2 hta.2), hΘ.smooth.continuous, hΘ.map_zero, hΘ.map_add,
      fun s x hx hs => by
        obtain ⟨h1, h2⟩ := abs_le.1 hx
        obtain ⟨h3, h4⟩ := abs_le.1 hs
        have := min_le_left (ta - c) (d - ta)
        have := min_le_right (ta - c) (d - ta)
        exact hΘ.height s x ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩⟩
  let e : {y : M // h y = ta} ≃ₜ ↥(h ⁻¹' {ta} \ ∅) :=
    Homeomorph.setCongr (sdiff_empty (s := h ⁻¹' {ta})).symm
  have hf := isClosed_empty.isOpen_compl.isOpenEmbedding_subtypeVal.comp
    ((isOpenEmbedding_levelBand hB (empty_subset _) hh isClosed_empty).comp
      (e.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding)
  exact Port.isOrientableManifold_two_of_prod_real
    (Port.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      Port.manifoldInterior_eq_univ_of_chartedSpace)
    ((Port.isOrientableManifold_of_manifoldOrientation o.toPort).of_isOpenEmbedding hf)

/-- **Closed runs improve the knot.** If the shift of the side with annuli is a multiple of the
number of arcs, then a low and a high cap at gaps of opposite parity, whose classes conjugate the
closed runs at their corners, make the knot go into the level. -/
theorem IsBandPushed.isImprovable_of_loops (o : Manifold.Orientation (𝓡 3) M)
    (B : IsBandMap γ α a) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hp : IsBandPushed h γ Θ a c d T Φ' ψ' c' d' η) (hS : IsStripSide a V Φ ψ δ q κ)
    (hS' : IsStripSide a V' Φ' ψ' δ' q' κ') (hVV : Disjoint V V')
    (hcompl : V ∪ V' = (a '' strip)ᶜ) {m : ℕ} {τ e e' : ℤ} {θ θ' : ℤ → ℝ}
    {u : ℤ → ℝ → ℝ × ℝ} {P : Finset {y : M // h y = ta}}
    {cc : ZMod (α * (2 * m)) → C(I, {y : M // h y = ta})}
    (D : IsDiscGraph γ α a h ta Φ Φ' ψ ψ' δ δ' q κ τ e e' θ θ' u P cc)
    [ConnectedSpace {y : M // h y = ta}] {N : ℕ} (hN : IsHomologyFinite {y : M // h y = ta} N)
    (heuler : (δ - δ') * q * q' + ((κ : ℝ) * q' - κ' * q) ≠ 0) (hta : ta ∈ Icc c' d')
    (hta₀ : ta ∈ Ioo c d) (hdom : ∀ x, h (Φ' (coverMap x)) = ta → x ∈ pushDomain h Φ' c d η)
    (ht : t₀ < t₁) (hc : c ≤ t₀) (hd : t₁ ≤ d) (hT : 2 * T = t₀ + t₁)
    (hreg₀ : IsRegularLevel (h ∘ a) t₀) (hreg₁ : IsRegularLevel (h ∘ a) t₁)
    (hfin : ∀ v ∈ Icc c d, (range γ ∩ h ⁻¹' {v}).Finite)
    (hknot : ∀ s, h (γ s) ∈ Icc t₀ t₁ → deriv (h ∘ γ) s ≠ 0) {U : Set ℝ} (hTU : T ∈ U)
    (hfree : ∀ x, IsFreeGroup (FundamentalGroup (LevelOff h γ T) x))
    {k l : ℤ} (hkl : Even (l - (k + 1))) {e₀ p₀ r₀ e₁ p₁ r₁ : ℝ} {wl wh : ℝ → ℝ × ℝ}
    (hlow : IsSideArc (h ∘ a) t₀ e₀ p₀ r₀ wl)
    (hhigh : IsSideArc (fun z => -(h ∘ a) z) (-t₁) e₁ p₁ r₁ wh)
    {L : Path ((hp.isPushed hS' D.band D.seam' hta).base k)
      ((hp.isPushed hS' D.band D.seam' hta).base (k + 1))}
    {H : Path ((hp.isPushed hS' D.band D.seam' hta).base l)
      ((hp.isPushed hS' D.band D.seam' hta).base (l + 1))}
    (hL : hp.IsArcClass wl (D.band.bandCorner hta k) (D.band.bandCorner hta (k + 1))
      (Path.Homotopic.Quotient.mk L))
    (hH : hp.IsArcClass wh (D.band.bandCorner hta l) (D.band.bandCorner hta (l + 1))
      (Path.Homotopic.Quotient.mk H))
    (hLconj : ∀ (k' : ℕ) (jc : ℤ),
      (k' : ℤ) * (τ + (2 * m : ℕ) * e') = (α * (2 * m) : ℕ) * jc →
      (q' : ℤ) * jc + κ' * k' ≠ 0 →
      ∀ (el : (hp.isPushed hS' D.band D.seam' hta).base k =
          (hp.isPushed hS' D.band D.seam' hta).base (k + k' * (τ + (2 * m : ℕ) * e')))
        (el' : (hp.isPushed hS' D.band D.seam' hta).base (k + 1) =
          (hp.isPushed hS' D.band D.seam' hta).base (k + 1 + k' * (τ + (2 * m : ℕ) * e'))),
      ((L.trans (((hp.isPushed hS' D.band D.seam' hta).run (k + 1) k').cast rfl el')).trans
          L.symm).Homotopic
        (((hp.isPushed hS' D.band D.seam' hta).run k k').cast rfl el))
    (hHconj : ∀ (k' : ℕ) (jc : ℤ),
      (k' : ℤ) * (τ + (2 * m : ℕ) * e') = (α * (2 * m) : ℕ) * jc →
      (q' : ℤ) * jc + κ' * k' ≠ 0 →
      ∀ (el : (hp.isPushed hS' D.band D.seam' hta).base l =
          (hp.isPushed hS' D.band D.seam' hta).base (l + k' * (τ + (2 * m : ℕ) * e')))
        (el' : (hp.isPushed hS' D.band D.seam' hta).base (l + 1) =
          (hp.isPushed hS' D.band D.seam' hta).base (l + 1 + k' * (τ + (2 * m : ℕ) * e'))),
      ((H.trans (((hp.isPushed hS' D.band D.seam' hta).run (l + 1) k').cast rfl el')).trans
          H.symm).Homotopic
        (((hp.isPushed hS' D.band D.seam' hta).run l k').cast rfl el))
    (f : C(LevelOff h γ T, Circle))
    (hf : ∀ k' : ℕ, 0 < k' →
      (∀ i : ℕ, i < k' → ((α * (2 * m) : ℕ) : ℤ) ∣ i * (τ + (2 * m : ℕ) * e') → i = 0) →
      ∀ jc : ℤ, (k' : ℤ) * (τ + (2 * m : ℕ) * e') = (α * (2 * m) : ℕ) * jc →
      ∀ i ∈ ({k, k + 1} : Set ℤ),
      ∀ el : (hp.isPushed hS' D.band D.seam' hta).base i =
        (hp.isPushed hS' D.band D.seam' hta).base (i + k' * (τ + (2 * m : ℕ) * e')),
      IsUnit (Multiplicative.toAdd (loopDegree ((hp.isPushed hS' D.band D.seam' hta).base i) f
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (((hp.isPushed hS' D.band D.seam' hta).run i k').cast rfl el))))))
    (hf₀ : ∀ i : ℤ,
      (∀ j : ℕ, ¬((α * (2 * m) : ℕ) : ℤ) ∣ i + j * (τ + (2 * m : ℕ) * e') - k ∧
        ¬((α * (2 * m) : ℕ) : ℤ) ∣ i + j * (τ + (2 * m : ℕ) * e') - (k + 1)) →
      ∀ (k' : ℕ) (jc : ℤ), (k' : ℤ) * (τ + (2 * m : ℕ) * e') = (α * (2 * m) : ℕ) * jc →
      ∀ el : (hp.isPushed hS' D.band D.seam' hta).base i =
        (hp.isPushed hS' D.band D.seam' hta).base (i + k' * (τ + (2 * m : ℕ) * e')),
      loopDegree ((hp.isPushed hS' D.band D.seam' hta).base i) f
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (((hp.isPushed hS' D.band D.seam' hta).run i k').cast rfl el))) = 1)
    (f' : C(LevelOff h γ T, Circle))
    (hf' : ∀ k' : ℕ, 0 < k' →
      (∀ i : ℕ, i < k' → ((α * (2 * m) : ℕ) : ℤ) ∣ i * (τ + (2 * m : ℕ) * e') → i = 0) →
      ∀ jc : ℤ, (k' : ℤ) * (τ + (2 * m : ℕ) * e') = (α * (2 * m) : ℕ) * jc →
      ∀ i ∈ ({l, l + 1} : Set ℤ),
      ∀ el : (hp.isPushed hS' D.band D.seam' hta).base i =
        (hp.isPushed hS' D.band D.seam' hta).base (i + k' * (τ + (2 * m : ℕ) * e')),
      IsUnit (Multiplicative.toAdd (loopDegree ((hp.isPushed hS' D.band D.seam' hta).base i) f'
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (((hp.isPushed hS' D.band D.seam' hta).run i k').cast rfl el))))))
    (hf₀' : ∀ i : ℤ,
      (∀ j : ℕ, ¬((α * (2 * m) : ℕ) : ℤ) ∣ i + j * (τ + (2 * m : ℕ) * e') - l ∧
        ¬((α * (2 * m) : ℕ) : ℤ) ∣ i + j * (τ + (2 * m : ℕ) * e') - (l + 1)) →
      ∀ (k' : ℕ) (jc : ℤ), (k' : ℤ) * (τ + (2 * m : ℕ) * e') = (α * (2 * m) : ℕ) * jc →
      ∀ el : (hp.isPushed hS' D.band D.seam' hta).base i =
        (hp.isPushed hS' D.band D.seam' hta).base (i + k' * (τ + (2 * m : ℕ) * e')),
      loopDegree ((hp.isPushed hS' D.band D.seam' hta).base i) f'
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (((hp.isPushed hS' D.band D.seam' hta).run i k').cast rfl el))) = 1)
    (hloop : α = 3 ∧ q = 3 ∧ m = 1 ∧
      ((α * (2 * m) : ℕ) : ℤ) ∣ τ + (2 * m : ℕ) * e') :
    IsImprovable h γ U := by
  obtain ⟨hα, hq, hm, jc, hjc⟩ := hloop
  let G := D.band
  let hp' := hp.isPushed hS' G D.seam' hta
  have : NeZero (α * (2 * m)) := ⟨by rw [hα, hm]; norm_num⟩
  have hn2 : ((α * (2 * m) : ℕ) : ℤ) = α * (2 * m : ℕ) := Nat.cast_mul α (2 * m)
  have hk1 : ((1 : ℕ) : ℤ) * (τ + (2 * m : ℕ) * e') = ((α * (2 * m) : ℕ) : ℤ) * jc := by
    rw [Nat.cast_one, one_mul]
    exact hjc
  have hw : (q' : ℤ) * jc + κ' ≠ 0 := by
    simpa using D.winding_ne heuler one_ne_zero (by rw [one_mul]; exact hjc)
  have hshift : ∀ (i b : ℤ) (j : ℕ),
      ((α * (2 * m) : ℕ) : ℤ) ∣ i + j * (τ + (2 * m : ℕ) * e') - b →
        (i : ZMod (α * (2 * m))) = b := fun i b j hd => by
    rw [hjc] at hd
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    have := (dvd_mul_of_dvd_right (dvd_mul_right ((α * (2 * m) : ℕ) : ℤ) jc) (j : ℤ)).sub hd
    rwa [show (j : ℤ) * (((α * (2 * m) : ℕ) : ℤ) * jc) -
      (i + j * (((α * (2 * m) : ℕ) : ℤ) * jc) - b) = b - i by ring] at this
  -- the level
  obtain ⟨_⟩ := D.surface
  have : CompactSpace {y : M // h y = ta} := isCompact_iff_compactSpace.1
    (isClosed_eq hh.continuous continuous_const : IsClosed {y | h y = ta}).isCompact
  have hor := isOrientableManifold_level o hp.flow hh.continuous hta₀
  have hcompl' : V' ∪ V = (a '' strip)ᶜ := (union_comm _ _).trans hcompl
  have hs := hS'.isGraphSide hS G B hh.continuous hVV.symm hcompl' D.seam'
  have hs' := hS.isGraphSide hS' G B hh.continuous hVV hcompl D.seam
  have hcov : ∀ y ∈ graph P cc, ∀ᶠ z : {y : M // h y = ta} in 𝓝 y,
      (z : M) ∈ V' ∪ V ∨ z ∈ graph P cc := fun y hy => by
    filter_upwards [G.eventually_mem_graph B hy] with z hz
    by_cases hband : (z : M) ∈ a '' strip
    · exact Or.inr (hz hband)
    · exact Or.inl (hcompl'.superset hband)
  have hmeet : ∀ x : {y : M // h y = ta}, (connectedComponent x ∩ graph P cc).Nonempty := fun x =>
    ⟨cc 0 0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial,
      Or.inr (mem_iUnion.2 ⟨0, mem_range_self 0⟩)⟩
  -- the corners
  have hodd : ∀ i : ℤ, ¬((2 * m : ℕ) : ℤ) ∣ i + 1 - i := fun i hd => by
    rw [hm] at hd
    push_cast at hd
    omega
  have hne : ∀ i : ℤ, cc i 0 ≠ cc (i + 1 : ℤ) 0 := fun i he => by
    refine hodd i ((G.crossing_eq_iff B D.mono rfl i (i + 1)).1 ?_)
    have h1 := congrArg Subtype.val he
    rwa [G.arcs, G.arcs, Icc.coe_zero, mul_zero, zero_sub, G.family.left, G.family.left] at h1
  have hfoot : ∀ i j : ℤ, hp.foot (G.bandCorner hta i) = hp.foot (G.bandCorner hta j) ↔
      ((2 * m : ℕ) : ℤ) ∣ j - i :=
    hp.foot_bandCorner_eq_iff G B D.mono hta rfl
  have hcor : ∀ i : ℤ, hp.foot (G.bandCorner hta i) = hp'.corner i := fun i => Subtype.ext (by
    show levelProj h Θ T (a (G.bandCorner hta i : ℝ × ℝ)) =
      levelProj h Θ T (Φ' (coverMap (shrinkCover (0 : I) (ψ' (G.bandCorner hta i : ℝ × ℝ)))))
    rw [shrinkCover_zero, hp.lift _ (G.bandCorner hta i).2.1])
  have hmod : ((2 * m : ℕ) : ℤ) ∣ l - (k + 1) := by
    obtain ⟨x, hx⟩ := hkl
    exact ⟨x, by rw [hx, hm]; ring⟩
  have hmid := ((hfoot (k + 1) l).2 hmod).symm
  have hout : hp.foot (G.bandCorner hta k) = hp.foot (G.bandCorner hta (l + 1)) :=
    (hfoot k (l + 1)).2 (by
      obtain ⟨x, hx⟩ := hmod
      exact ⟨x + 1, by rw [hm] at hx ⊢; push_cast at hx ⊢; linarith⟩)
  have hkl' : (l : ZMod (α * (2 * m))) ≠ k := fun he => hodd k (by
    obtain ⟨x, hx⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 he
    obtain ⟨y, hy⟩ := hmod
    exact ⟨-α * x - y, by linear_combination -hx - hy - x * hn2⟩)
  -- the simple loop
  obtain ⟨x, y, hxy, hLx, hHy⟩ := hp'.exists_loopFoot hp.off hs hs' D.arcGraph
    IsEmbedding.subtypeVal (fun v hv => (G.exists_start B hv).elim fun i hi => ⟨_, hi⟩) hVV.symm
    hcov hmeet hor hN D.annuli D.discs (Ioo_subset_Icc_self hta₀) (fun z => z.2) hdom
    (fun z hz => Or.inl ((G.vertices z).2 hz))
    (hS'.hasCircleMap B hS hVV.symm hcompl' G (by rw [hq]; norm_num)) hfree
    (jc := jc) hjc hw (by rw [hα, hm]; norm_num) hkl' (hne k) (hne l)
    (by rw [← hcor, ← hcor, hmid]) L
    (hLconj 1 jc hk1 (by simpa using hw)) f
    (hf 1 one_pos (fun i hi _ => by omega) jc hk1)
    (fun i h1 h2 => hf₀ i (fun j => ⟨fun hd => h1 (hshift i k j hd),
      fun hd => h2 (hshift i (k + 1) j hd)⟩) 1 jc hk1) H
    (hHconj 1 jc hk1 (by simpa using hw)) f'
    (hf' 1 one_pos (fun i hi _ => by omega) jc hk1)
    (fun i h1 h2 => hf₀' i (fun j => ⟨fun hd => h1 (hshift i l j hd),
      fun hd => h2 (hshift i (l + 1) j hd)⟩) 1 jc hk1)
  let z := (x.trans (y.cast (by rw [← hcor, ← hcor, hmid]) rfl)).cast (hcor k) (hcor (l + 1))
  have hsing : {hp.foot (G.bandCorner hta k)} ⊆ {z : {y : M // h y = T} | (z : M) ∈ range γ} := by
    refine singleton_subset_iff.2 ((hp.flow.levelProj_mem_range_iff hp.level ?_).2
      (edge_mem_range B ?_))
    · have := (G.family.arc k).level (-1) (left_mem_Icc.2 (by norm_num))
      simp only [comp_apply] at this
      rw [G.coe_bandCorner, ← G.family.left, this]
      exact Ioo_subset_Icc_self hta₀
    · simp [G.coe_bandCorner]
  have hmidne : hp.foot (G.bandCorner hta (k + 1)) ∉ ({hp.foot (G.bandCorner hta k)} : Set _) :=
    fun he => hodd k ((hfoot k (k + 1)).1 he.symm)
  refine hp.isImprovable_of_germ_loop o B hh ht hc hd hT hreg₀ hreg₁ hfin hknot hTU hlow hhigh
    (pL := L) (pH := H) hL hH hmid hout z hxy ?_
  have hgerm : ∀ {i j : ℤ} {p : Path (hp'.base i) (hp'.base j)}
      {w : Path (hp'.corner i) (hp'.corner j)},
      IsHomotopicOff {z : {y : M // h y = T} | (z : M) ∈ range γ}
        (((hp'.germ i).trans (p.map continuous_subtype_val)).trans (hp'.germ j).symm) w →
      IsHomotopicOff {hp.foot (G.bandCorner hta k)}
        (((hp.germ (G.bandCorner hta i)).trans (p.map continuous_subtype_val)).trans
          (hp.germ (G.bandCorner hta j)).symm) (w.cast (hcor i) (hcor j)) := by
    intro i j p w hh'
    have h2 := funext (trans_apply_congr
      (p := (hp.germ (G.bandCorner hta i)).trans (p.map continuous_subtype_val))
      (q := (hp.germ (G.bandCorner hta j)).symm)
      (p' := (hp'.germ i).trans (p.map continuous_subtype_val)) (q' := (hp'.germ j).symm)
      (trans_apply_congr (fun _ => rfl) fun _ => rfl) fun _ => rfl)
    exact (congrArg (fun A => IsHomotopicOff _ A _) (Path.ext h2)).mpr
      ((hh'.mono hsing).cast (hcor i) (hcor j))
  have key := (hgerm hLx).trans_congr ((hgerm hHy).cast hmid.symm rfl) hmidne
  exact (congrArg (IsHomotopicOff _ _) (Path.ext (funext fun s => (trans_apply_congr
    (fun _ => rfl) (fun _ => rfl) s).symm))).mpr key

end Manifold3.SeifertIsotopy

end
