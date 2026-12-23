import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Restrict
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Affine
import Canon.Lemmas.BordismPresentation.StringNet.Value.Straight
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Boxes and parallelograms in general position

An affine image of a box of a disc is in general position when no corner is on the graph and no
side line passes through a bad point.  A box of given size can be moved a little, and a
parallelogram of given centre turned a little, so that finitely many graphs are in general
position in it; the parallelogram also in both its halves.

## Main definitions

* `BordismPresentation.StringNets.centredBox`: the closed box of half-width `s` round a point.

## Main results

* `BordismPresentation.StringNets.isTransverse_image_box`: what makes a parallelogram generic.
* `BordismPresentation.StringNets.exists_isTransverse_box`: generic boxes are everywhere.
* `BordismPresentation.StringNets.exists_isTransverse_halves`: generic parallelograms round a
  point off the graphs.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

/-- The closed box of half-width `s` round `c`. -/
abbrev centredBox (c : ℂ) (s : ℝ) : Set ℂ :=
  Icc (c.re - s) (c.re + s) ×ℂ Icc (c.im - s) (c.im + s)

theorem isCompact_centredBox (c : ℂ) (s : ℝ) : IsCompact (centredBox c s) :=
  isCompact_Icc.reProdIm isCompact_Icc

theorem interior_centredBox (c : ℂ) (s : ℝ) :
    interior (centredBox c s) = Ioo (c.re - s) (c.re + s) ×ℂ Ioo (c.im - s) (c.im + s) := by
  rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]

theorem isPiece_centredBox {c : ℂ} {s : ℝ} (h : centredBox c s ⊆ unitSquare) :
    IsPiece (centredBox c s) :=
  ⟨(isCompact_centredBox c s).isClosed, ((convex_Icc _ _).linear_preimage Complex.reLm).inter
    ((convex_Icc _ _).linear_preimage Complex.imLm), h⟩

theorem mem_interior_centredBox {c : ℂ} {s : ℝ} (hs : 0 < s) : c ∈ interior (centredBox c s) := by
  rw [interior_centredBox]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem centredBox_subset {c m : ℂ} {s r : ℝ} (hre : |c.re - m.re| + s ≤ r)
    (him : |c.im - m.im| + s ≤ r) : centredBox c s ⊆ centredBox m r := fun z hz => by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  have := abs_le.1 (le_refl |c.re - m.re|)
  have := abs_le.1 (le_refl |c.im - m.im|)
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem centredBox_subset_interior {c m : ℂ} {s r : ℝ} (hre : |c.re - m.re| + r < s)
    (him : |c.im - m.im| + r < s) : centredBox m r ⊆ interior (centredBox c s) := fun z hz => by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  have := abs_le.1 (le_refl |c.re - m.re|)
  have := abs_le.1 (le_refl |c.im - m.im|)
  rw [interior_centredBox]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- At a point of the rim of a rectangle off the corners the rectangle is a half-plane. -/
theorem exists_side_functional {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ < a₂) (hb : b₁ < b₂) {z : ℂ}
    (hz : z ∈ Icc a₁ a₂ ×ℂ Icc b₁ b₂) (hzi : z ∉ interior (Icc a₁ a₂ ×ℂ Icc b₁ b₂))
    (hcorner : ¬ ((z.re = a₁ ∨ z.re = a₂) ∧ (z.im = b₁ ∨ z.im = b₂))) :
    ∃ l : ℂ →ᵃ[ℝ] ℝ, l z = 0 ∧
      (∀ w, l w = 0 → (w.re = a₁ ∨ w.re = a₂) ∨ (w.im = b₁ ∨ w.im = b₂)) ∧
      (∀ w ∈ Icc a₁ a₂ ×ℂ Icc b₁ b₂, l w ≤ 0) ∧
      ∀ᶠ w in 𝓝 z, l w < 0 → w ∈ interior (Icc a₁ a₂ ×ℂ Icc b₁ b₂) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  rw [Complex.interior_reProdIm, interior_Icc, interior_Icc] at hzi ⊢
  have hre : ∀ {a b : ℝ}, a < z.re → z.re < b → ∀ᶠ w in 𝓝 z, w.re ∈ Ioo a b := fun ha hb =>
    Complex.continuous_re.tendsto z (Ioo_mem_nhds ha hb)
  have him : ∀ {a b : ℝ}, a < z.im → z.im < b → ∀ᶠ w in 𝓝 z, w.im ∈ Ioo a b := fun ha hb =>
    Complex.continuous_im.tendsto z (Ioo_mem_nhds ha hb)
  let X : ℂ →ᵃ[ℝ] ℝ := Complex.reLm.toAffineMap
  let Y : ℂ →ᵃ[ℝ] ℝ := Complex.imLm.toAffineMap
  by_cases hR : z.re = a₁ ∨ z.re = a₂
  · have hI : b₁ < z.im ∧ z.im < b₂ :=
      ⟨h3.lt_of_ne fun e => hcorner ⟨hR, .inl e.symm⟩,
        h4.lt_of_ne fun e => hcorner ⟨hR, .inr e⟩⟩
    rcases hR with e | e
    · refine ⟨AffineMap.const ℝ ℂ a₁ - X, by simp [X, e],
        fun w hw => .inl (.inl (by simpa [X, sub_eq_zero, eq_comm] using hw)),
        fun w hw => by simpa [X] using hw.1.1, ?_⟩
      filter_upwards [him hI.1 hI.2, Complex.continuous_re.tendsto z
        (eventually_lt_nhds (show z.re < a₂ by linarith))] with w hw hw' hlt
      exact ⟨⟨by simpa [X] using hlt, hw'⟩, hw⟩
    · refine ⟨X - AffineMap.const ℝ ℂ a₂, by simp [X, e],
        fun w hw => .inl (.inr (by simpa [X, sub_eq_zero] using hw)),
        fun w hw => by simpa [X] using hw.1.2, ?_⟩
      filter_upwards [him hI.1 hI.2, Complex.continuous_re.tendsto z
        (eventually_gt_nhds (show a₁ < z.re by linarith))] with w hw hw' hlt
      exact ⟨⟨hw', by simpa [X] using hlt⟩, hw⟩
  · have hR' : a₁ < z.re ∧ z.re < a₂ :=
      ⟨h1.lt_of_ne fun e => hR (.inl e.symm), h2.lt_of_ne fun e => hR (.inr e)⟩
    by_cases hI : z.im = b₁
    · refine ⟨AffineMap.const ℝ ℂ b₁ - Y, by simp [Y, hI],
        fun w hw => .inr (.inl (by simpa [Y, sub_eq_zero, eq_comm] using hw)),
        fun w hw => by simpa [Y] using hw.2.1, ?_⟩
      filter_upwards [hre hR'.1 hR'.2, Complex.continuous_im.tendsto z
        (eventually_lt_nhds (show z.im < b₂ by linarith))] with w hw hw' hlt
      exact ⟨hw, by simpa [Y] using hlt, hw'⟩
    · have e : z.im = b₂ := by_contra fun e =>
        hzi ⟨hR', h3.lt_of_ne (Ne.symm hI), h4.lt_of_ne e⟩
      refine ⟨Y - AffineMap.const ℝ ℂ b₂, by simp [Y, e],
        fun w hw => .inr (.inr (by simpa [Y, sub_eq_zero] using hw)),
        fun w hw => by simpa [Y] using hw.2.2, ?_⟩
      filter_upwards [hre hR'.1 hR'.2, Complex.continuous_im.tendsto z
        (eventually_gt_nhds (show b₁ < z.im by linarith))] with w hw hw' hlt
      exact ⟨hw, hw', by simpa [Y] using hlt⟩

/-- A nonempty open set is not covered by finitely many closed sets without interior. -/
theorem exists_mem_forall_notMem {O : Set ℂ} (hO : IsOpen O) (hne : O.Nonempty) {J : Type*}
    [Finite J] {F : J → Set ℂ} (hF : ∀ j, IsClosed (F j) ∧ interior (F j) = ∅) :
    ∃ x ∈ O, ∀ j, x ∉ F j := by
  obtain ⟨x, hxO, hx⟩ := (dense_iInter_of_isOpen (fun j => (hF j).1.isOpen_compl)
    fun j => interior_eq_empty_iff_dense_compl.1 (hF j).2).inter_open_nonempty O hO hne
  exact ⟨x, hxO, fun j => mem_iInter.1 hx j⟩

/-- A line is closed and has no interior. -/
theorem isClosed_interior_eq_empty_cross {v : ℂ} (hv : v ≠ 0) (κ : ℝ) :
    IsClosed {x | cross v x = κ} ∧ interior {x | cross v x = κ} = ∅ := by
  have hc : Continuous fun x => cross v x := continuous_cross continuous_const continuous_id
  refine ⟨isClosed_eq hc continuous_const, eq_empty_iff_forall_notMem.2 fun x hx => ?_⟩
  have hd : Tendsto (fun t : ℝ => x + t • (v * Complex.I)) (𝓝[>] 0) (𝓝 x) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous fun t : ℝ => x + t • (v * Complex.I)).tendsto' 0 x (by simp))
  obtain ⟨t, ht, ht0⟩ := ((hd.eventually (isOpen_interior.mem_nhds hx)).and
    self_mem_nhdsWithin).exists
  have h1 : cross v x = κ := interior_subset (s := {x | cross v x = κ}) hx
  have h2 : cross v (x + t • (v * Complex.I)) = κ :=
    interior_subset (s := {x | cross v x = κ}) ht
  have h3 : cross v (x + t • (v * Complex.I)) = cross v x + t * Complex.normSq v := by
    simp [cross, Complex.normSq_apply]
    ring
  exact (mul_pos (mem_Ioi.1 ht0) (Complex.normSq_pos.2 hv)).ne' (by linarith)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U' : Set S} {g : ℂ → S}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- General position in an affine image is general position in the coordinates. -/
theorem IsTransverse.comp_affine {G : GraphData C S} {Q : Set ℂ} (B : ℂ ≃ᵃ[ℝ] ℂ)
    (ht : IsTransverse G g (B '' Q)) : IsTransverse G (g ∘ B) Q := by
  obtain ⟨hi, hv, he⟩ := ht
  refine ⟨?_, fun z hz v => hv (B z) ((affineEquiv_frontier B Q).1 ▸ mem_image_of_mem B hz) v,
    fun e τ hτ z hz hez => ?_⟩
  · rw [(affineEquiv_frontier B Q).2] at hi
    exact hi.of_image
  obtain ⟨d, ς, ε, hε, hς, hgerm⟩ :=
    he e τ hτ (B z) ((affineEquiv_frontier B Q).1 ▸ mem_image_of_mem B hz) hez
  refine ⟨B.linear.symm d, ς, ε, hε, hς, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hgerm x hx
  have hpt : B (z + (x : ℂ) * B.linear.symm d) = B z + (x : ℂ) * d := by
    rw [← Complex.real_smul, ← Complex.real_smul,
      add_comm z, ← vadd_eq_add, B.map_vadd, vadd_eq_add, map_smul, LinearEquiv.apply_symm_apply,
      add_comm]
  rw [← hpt] at h1 h2
  rw [(affineEquiv_frontier B Q).2] at h1
  obtain ⟨y, hy, hye⟩ := h1
  refine ⟨B.injective hye ▸ hy, h2, fun h => h3 ?_⟩
  rwa [image_comp] at h

/-- A disc in affine coordinates of positive determinant. -/
theorem isEmbeddedDisc_comp_affineEquiv (hd : IsEmbeddedDisc σ U g) (B : ℂ ≃ᵃ[ℝ] ℂ)
    (hB : 0 < LinearMap.det (B.linear : ℂ →ₗ[ℝ] ℂ)) (hsub : B '' unitSquare ⊆ openUnitSquare) :
    IsEmbeddedDisc σ U (g ∘ B) :=
  isEmbeddedDisc_comp hd (B : ℂ →ᵃ[ℝ] ℂ).continuous_of_finiteDimensional B.injective
    (fun y hy => openUnitSquare_subset (hsub (mem_image_of_mem B hy)))
    (fun y hy => hsub (mem_image_of_mem B (openUnitSquare_subset hy)))
    fun w => ⟨univ, univ_mem, {(B : ℂ →ᵃ[ℝ] ℂ)}, fun b hb => by
      rw [Finset.mem_singleton.1 hb]
      simpa using hB, fun y _ => ⟨_, Finset.mem_singleton_self _, rfl⟩⟩

/-- **An affine image of a rectangle with no bad point on its lines and no corner on the graph is
in general position.** -/
theorem isTransverse_image_box (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U g)
    {T : Fin G.numEdges → Finset ℝ} (hT : IsCuts G.toGraphData g T) (B : ℂ ≃ᵃ[ℝ] ℂ)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ < a₂) (hb : b₁ < b₂)
    (hsub : B '' (Icc a₁ a₂ ×ℂ Icc b₁ b₂) ⊆ openUnitSquare)
    (hlines : ∀ w : ℂ, B w ∈ badPoints G.toGraphData g T →
      (w.re ≠ a₁ ∧ w.re ≠ a₂) ∧ (w.im ≠ b₁ ∧ w.im ≠ b₂))
    (hcorners : ∀ w : ℂ, (w.re = a₁ ∨ w.re = a₂) → (w.im = b₁ ∨ w.im = b₂) →
      g (B w) ∉ G.support) :
    IsTransverse G.toGraphData g (B '' (Icc a₁ a₂ ×ℂ Icc b₁ b₂)) := by
  set R := Icc a₁ a₂ ×ℂ Icc b₁ b₂ with hR
  have hRc : IsClosed R := (isCompact_Icc.reProdIm isCompact_Icc).isClosed
  have side : ∀ z ∈ frontier (B '' R), g z ∈ G.support → z ∉ badPoints G.toGraphData g T ∧
      ∃ l : ℂ →ᵃ[ℝ] ℝ, l z = 0 ∧ (∀ y ∈ badPoints G.toGraphData g T, l y ≠ 0) ∧
        (∀ y ∈ B '' R, l y ≤ 0) ∧ ∀ᶠ y in 𝓝 z, l y < 0 → y ∈ interior (B '' R) := by
    intro z hz hzs
    rw [(affineEquiv_frontier B R).1] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨l, hl0, hll, hle, hev⟩ := exists_side_functional ha hb (hRc.frontier_subset hw) hw.2
      fun h => hcorners w h.1 h.2 hzs
    have hne : ∀ y ∈ badPoints G.toGraphData g T, l (B.symm y) ≠ 0 := fun y hy hy0 => by
      obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hlines (B.symm y) (by rwa [B.apply_symm_apply])
      rcases hll _ hy0 with (e | e) | e | e
      exacts [n1 e, n2 e, n3 e, n4 e]
    refine ⟨fun hb' => hne _ hb' (by rwa [B.symm_apply_apply]), l.comp (B.symm : ℂ →ᵃ[ℝ] ℂ),
      by simpa using hl0, fun y hy => by simpa using hne y hy, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      simpa using hle u hu
    · rw [(affineEquiv_frontier B R).2]
      have hc := ((B.symm : ℂ →ᵃ[ℝ] ℂ).continuous_of_finiteDimensional).tendsto (B w)
      rw [show (B.symm : ℂ →ᵃ[ℝ] ℂ) (B w) = w from B.symm_apply_apply w] at hc
      filter_upwards [hc.eventually hev] with y hy hlt
      exact ⟨B.symm y, hy hlt, B.apply_symm_apply y⟩
  have hQfr : frontier (B '' R) ⊆ B '' R := by
    rw [(affineEquiv_frontier B R).1]
    exact image_mono hRc.frontier_subset
  have hQsq : B '' R ⊆ unitSquare := hsub.trans openUnitSquare_subset
  refine ⟨?_, fun z hz v hv => ?_, fun e τ hτ z hz he => ?_⟩
  · rw [(affineEquiv_frontier B R).2, hR, Complex.interior_reProdIm, interior_Icc, interior_Icc]
    exact Nonempty.image _ ⟨⟨(a₁ + a₂) / 2, (b₁ + b₂) / 2⟩, ⟨by simp; linarith, by simp; linarith⟩,
      by simp; linarith, by simp; linarith⟩
  · exact (side z hz (.inl ⟨v, hv⟩)).1 ⟨hQsq (hQfr hz), .inl ⟨v, hv⟩⟩
  obtain ⟨hzB, l, hlz, hne, hle, hev⟩ :=
    side z hz (.inr (mem_iUnion.2 ⟨e, τ, Ioo_subset_Icc_self hτ, he⟩))
  obtain ⟨a, a', hgap, hτa, p, q, -, hpz, hpq⟩ :=
    exists_stretch_through G hd hT (hsub (hQfr hz)) hzB (Ioo_subset_Icc_self hτ) he
  have hline : ∀ x : ℝ, l (p + x • q) = (x - τ) * l.linear q := fun x => by
    rw [show p + x • q = (x - τ) • q +ᵥ z by rw [← hpz, vadd_eq_add, sub_smul]; abel, l.map_vadd,
      hlz, vadd_eq_add, add_zero, map_smul, smul_eq_mul]
  have hslope : l.linear q ≠ 0 := fun e0 => by
    have ha' := left_mem_Icc.2 hgap.2.2.1.le
    exact hne (p + a • q) ⟨(hpq a ha').1,
      .inr (mem_iUnion.2 ⟨e, a, hgap.1, (hpq a ha').2⟩)⟩ (by rw [hline, e0, mul_zero])
  obtain ⟨ς, hς, hneg⟩ : ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ ς * l.linear q < 0 := by
    rcases lt_or_gt_of_ne hslope with hl | hg
    · exact ⟨1, .inl rfl, by linarith⟩
    · exact ⟨-1, .inr rfl, by linarith⟩
  have hpt : ∀ x : ℝ, z + (x : ℂ) * (ς • q) = p + (τ + ς * x) • q := fun x => by
    rw [← hpz, Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.ofReal_add,
      Complex.ofReal_mul]
    ring
  have hev' : ∀ᶠ (x : ℝ) in 𝓝[>] (0 : ℝ), τ + ς * x ∈ Ioo a a' ∧ τ - ς * x ∈ Ioo a a' ∧
      (l (z + (x : ℂ) * (ς • q)) < 0 → z + (x : ℂ) * (ς • q) ∈ interior (B '' R)) :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      ((((by fun_prop : Continuous fun x : ℝ => τ + ς * x).tendsto' 0 τ (by simp)).eventually
        (Ioo_mem_nhds hτa.1 hτa.2)).and
      ((((by fun_prop : Continuous fun x : ℝ => τ - ς * x).tendsto' 0 τ (by simp)).eventually
        (Ioo_mem_nhds hτa.1 hτa.2)).and
      (((by fun_prop : Continuous fun x : ℝ => z + (x : ℂ) * (ς • q)).tendsto' 0 z
        (by simp)).eventually hev)))
  obtain ⟨u, hu, hsubu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev'
  refine ⟨ς • q, ς, u / 2, half_pos hu, hς, fun x hx => ?_⟩
  obtain ⟨g1, g2, g3⟩ := hsubu (show x ∈ Ioo 0 u from ⟨hx.1, hx.2.trans_lt (half_lt_self hu)⟩)
  have hdown : x * (ς * l.linear q) < 0 := mul_neg_of_pos_of_neg hx.1 hneg
  refine ⟨g3 ?_, (hpt x).symm ▸ (hpq _ (Ioo_subset_Icc_self g1)).2, ?_⟩
  · rw [hpt, hline]
    linarith
  · rintro ⟨w, hw, hwe⟩
    obtain ⟨g4, g5⟩ := hpq _ (Ioo_subset_Icc_self g2)
    have hle' := hle w hw
    rw [hd.injOn (hQsq hw) g4 (hwe.trans g5), hline] at hle'
    linarith

variable [T2Space S]

/-- The part of the square over a graph is closed and has no interior. -/
theorem isClosed_interior_eq_empty_preimage_support (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U g) :
    IsClosed (unitSquare ∩ g ⁻¹' G.support) ∧ interior (unitSquare ∩ g ⁻¹' G.support) = ∅ :=
  ⟨(continuousOn_disc hd).preimage_isClosed_of_isClosed isCompact_unitSquare.isClosed
    ((finite_range _).isClosed.union (isClosed_iUnion_of_finite fun e =>
      (isCompact_Icc.image_of_continuousOn (continuousOn_graph_edge G e)).isClosed)),
    interior_preimage_support_eq_empty G hd⟩

/-- **Finitely many graphs are in general position in boxes arbitrarily near any box.** -/
theorem exists_isTransverse_box {ι : Type*} [Finite ι]
    (G : ι → ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U g) {m : ℂ} {s δ : ℝ} (hs : 0 < s)
    (hδ : 0 < δ) (hsub : centredBox m (s + δ) ⊆ openUnitSquare) :
    ∃ c : ℂ, |c.re - m.re| < δ ∧ |c.im - m.im| < δ ∧
      ∀ i, IsTransverse (G i).toGraphData g (centredBox c s) := by
  choose T hT using fun i => exists_isCuts (G i) hd
  set Bad := ⋃ i, badPoints (G i).toGraphData g (T i) with hBad
  have : Finite Bad := (finite_iUnion fun i => finite_badPoints hd.injOn (T i)).to_subtype
  let sgn : Bool → ℝ := fun β => cond β s (-s)
  -- a centre with corners off the graphs and lines off the bad points
  obtain ⟨c, ⟨hcre, hcim⟩, hcF⟩ := exists_mem_forall_notMem
    (O := Ioo (m.re - δ) (m.re + δ) ×ℂ Ioo (m.im - δ) (m.im + δ))
    (isOpen_Ioo.reProdIm isOpen_Ioo) ⟨m, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    (F := Sum.elim
      (fun q : ι × Bool × Bool => Homeomorph.addRight (⟨sgn q.2.1, sgn q.2.2⟩ : ℂ) ⁻¹'
        (unitSquare ∩ g ⁻¹' (G q.1).support))
      (Sum.elim
        (fun q : Bad × Bool => {x | cross Complex.I x = -(q.1.1.re - sgn q.2)})
        (fun q : Bad × Bool => {x | cross 1 x = q.1.1.im - sgn q.2}))) fun j => by
    rcases j with q | q | q
    · obtain ⟨h1, h2⟩ := isClosed_interior_eq_empty_preimage_support (G q.1) hd
      exact ⟨h1.preimage (Homeomorph.continuous _),
        by rw [Sum.elim_inl, ← Homeomorph.preimage_interior, h2, preimage_empty]⟩
    · exact isClosed_interior_eq_empty_cross Complex.I_ne_zero _
    · exact isClosed_interior_eq_empty_cross one_ne_zero _
  have hre : |c.re - m.re| < δ := abs_lt.2 ⟨by linarith [hcre.1], by linarith [hcre.2]⟩
  have him : |c.im - m.im| < δ := abs_lt.2 ⟨by linarith [hcim.1], by linarith [hcim.2]⟩
  have hcsub : centredBox c s ⊆ openUnitSquare :=
    (centredBox_subset (by linarith) (by linarith)).trans hsub
  refine ⟨c, hre, him, fun i => ?_⟩
  have H := isTransverse_image_box (G i) hd (hT i) (AffineEquiv.refl ℝ ℂ)
    (a₁ := c.re - s) (a₂ := c.re + s) (b₁ := c.im - s) (b₂ := c.im + s) (by linarith)
    (by linarith) (by simpa using hcsub) (fun w hw => ?_) fun w h1 h2 hws => ?_
  · simpa using H
  · have hw' : w ∈ Bad := mem_iUnion.2 ⟨i, hw⟩
    have hline : ∀ β, w.re ≠ c.re + sgn β ∧ w.im ≠ c.im + sgn β := fun β =>
      ⟨fun e => hcF (.inr (.inl (⟨w, hw'⟩, β))) (by
          show cross Complex.I c = -(w.re - sgn β)
          simp [cross]; linarith),
        fun e => hcF (.inr (.inr (⟨w, hw'⟩, β))) (by
          show cross 1 c = w.im - sgn β
          simp [cross]; linarith)⟩
    exact ⟨⟨fun e => (hline false).1 (by simp [sgn, e, sub_eq_add_neg]), fun e => (hline true).1 e⟩,
      fun e => (hline false).2 (by simp [sgn, e, sub_eq_add_neg]), fun e => (hline true).2 e⟩
  · refine hcF (.inl (i, decide (w.re = c.re + s), decide (w.im = c.im + s)))
      (show c + (⟨sgn (decide (w.re = c.re + s)), sgn (decide (w.im = c.im + s))⟩ : ℂ) ∈
        unitSquare ∩ g ⁻¹' (G i).support from ?_)
    rw [show c + (⟨sgn (decide (w.re = c.re + s)), sgn (decide (w.im = c.im + s))⟩ : ℂ) = w by
      apply Complex.ext <;> simp only [sgn, Complex.add_re, Complex.add_im]
      · by_cases h : w.re = c.re + s
        · simp [h]
        · rw [decide_eq_false h, cond_false, h1.resolve_right h, sub_eq_add_neg]
      · by_cases h : w.im = c.im + s
        · simp [h]
        · rw [decide_eq_false h, cond_false, h2.resolve_right h, sub_eq_add_neg]]
    exact ⟨openUnitSquare_subset (hcsub ⟨by
      rcases h1 with e | e <;> exact ⟨by linarith, by linarith⟩, by
      rcases h2 with e | e <;> exact ⟨by linarith, by linarith⟩⟩), hws⟩

/-- **Finitely many graphs off a point are in general position in a parallelogram round it and in
both its halves.** -/
theorem exists_isTransverse_halves {ι : Type*} [Finite ι] (G : ι → ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U g) {m : ℂ} {s : ℝ} (hs : 0 < s)
    (hsub : centredBox m (3 * s) ⊆ openUnitSquare) (hm : ∀ i, g m ∉ (G i).support) :
    ∃ B : ℂ ≃ᵃ[ℝ] ℂ, 0 < LinearMap.det (B.linear : ℂ →ₗ[ℝ] ℂ) ∧ B squareCentre = m ∧
      B '' unitSquare ⊆ centredBox m (3 * s) ∧ centredBox m s ⊆ B '' openUnitSquare ∧
      ∀ i, IsTransverse (G i).toGraphData g (B '' unitSquare) ∧
        IsTransverse (G i).toGraphData (g ∘ B) (unitSquare ∩ lowerSide Complex.I (1 / 2)) ∧
        IsTransverse (G i).toGraphData (g ∘ B) (unitSquare ∩ upperSide Complex.I (1 / 2)) ∧
        g (B ⟨0, 1 / 2⟩) ∉ (G i).support ∧ g (B ⟨1, 1 / 2⟩) ∉ (G i).support := by
  choose T hT using fun i => exists_isCuts (G i) hd
  set Bad := ⋃ i, badPoints (G i).toGraphData g (T i) with hBad
  have : Finite Bad := (finite_iUnion fun i => finite_badPoints hd.injOn (T i)).to_subtype
  let Z : ι → Set ℂ := fun i => unitSquare ∩ g ⁻¹' (G i).support
  have hZ : ∀ i, IsClosed (Z i) ∧ interior (Z i) = ∅ := fun i =>
    isClosed_interior_eq_empty_preimage_support (G i) hd
  have hbadZ : ∀ y ∈ Bad, ∃ i, y ∈ Z i := fun y hy => by
    obtain ⟨i, hyq, hys⟩ := mem_iUnion.1 hy
    refine ⟨i, hyq, hys.imp_right fun hze => ?_⟩
    obtain ⟨e, τ, hτ, he⟩ := mem_iUnion.1 hze
    exact mem_iUnion.2 ⟨e, τ, ((hT i) e).1 hτ, he⟩
  have hbad : ∀ y ∈ Bad, y - m ≠ 0 := fun y hy e => by
    obtain ⟨i, hi⟩ := hbadZ y hy
    exact hm i (sub_eq_zero.1 e ▸ hi.2)
  let move : Bool → ℂ ≃ₜ ℂ := fun β =>
    cond β (Homeomorph.addLeft m) ((Homeomorph.neg ℂ).trans (Homeomorph.addLeft m))
  have hmove : ∀ x, move true x = m + x ∧ move false x = m - x := fun x =>
    ⟨rfl, (sub_eq_add_neg m x).symm⟩
  have hpre : ∀ (F : ℂ ≃ₜ ℂ) (i : ι), IsClosed (F ⁻¹' Z i) ∧ interior (F ⁻¹' Z i) = ∅ :=
    fun F i => ⟨(hZ i).1.preimage F.continuous,
      by rw [← F.preimage_interior, (hZ i).2, preimage_empty]⟩
  -- the end of the middle line
  obtain ⟨p, ⟨⟨hp1, hp2⟩, hp3, hp4⟩, hpF⟩ := exists_mem_forall_notMem
    (O := Ioo (9 / 5 * s) (11 / 5 * s) ×ℂ Ioo (-(s / 5)) (s / 5))
    (isOpen_Ioo.reProdIm isOpen_Ioo)
    ⟨⟨2 * s, 0⟩, ⟨by simp; linarith, by simp; linarith⟩, by simp; linarith, by simp; linarith⟩
    (F := Sum.elim (fun q : ι × Bool => move q.2 ⁻¹' Z q.1)
      (fun y : Bad => {x | cross (y.1 - m) x = 0})) fun j => by
    rcases j with q | y
    · exact hpre _ _
    · exact isClosed_interior_eq_empty_cross (hbad y y.2) 0
  have hpZ : ∀ i, m + p ∉ Z i ∧ m - p ∉ Z i := fun i =>
    ⟨(hmove p).1 ▸ hpF (.inl (i, true)), (hmove p).2 ▸ hpF (.inl (i, false))⟩
  have hp0 : p ≠ 0 := fun e => by simp [e] at hp1; linarith
  -- a corner
  obtain ⟨r, ⟨⟨hr1, hr2⟩, hr3, hr4⟩, hrF⟩ := exists_mem_forall_notMem
    (O := Ioo (-(s / 5)) (s / 5) ×ℂ Ioo (9 / 5 * s) (11 / 5 * s))
    (isOpen_Ioo.reProdIm isOpen_Ioo)
    ⟨⟨0, 2 * s⟩, ⟨by simp; linarith, by simp; linarith⟩, by simp; linarith, by simp; linarith⟩
    (F := Sum.elim
      (fun q : ι × Bool × Bool =>
        ((Homeomorph.addLeft (cond q.2.1 p (-p))).trans (move q.2.2)) ⁻¹' Z q.1)
      (Sum.elim (fun q : Bad × Bool => {x | cross (q.1.1 - m - cond q.2 p (-p)) x = 0})
        (fun q : Bad × Bool => {x | cross p x = cond q.2 1 (-1) * cross p (q.1.1 - m)})))
    fun j => by
    rcases j with q | ⟨y, β⟩ | q
    · exact hpre _ _
    · refine isClosed_interior_eq_empty_cross (fun e => ?_) 0
      obtain ⟨i, hi⟩ := hbadZ y y.2
      cases β
      · exact (hpZ i).2 (by rwa [show m - p = y.1 by simp at e; linear_combination -e])
      · exact (hpZ i).1 (by rwa [show m + p = y.1 by simp at e; linear_combination -e])
    · exact isClosed_interior_eq_empty_cross hp0 _
  have hd0 : 0 < cross p r := by
    simp only [cross]
    nlinarith
  let A : ℂ →ᵃ[ℝ] ℂ :=
    (Complex.reLm.smulRight (2 * p) + Complex.imLm.smulRight (2 * r)).toAffineMap +
      AffineMap.const ℝ ℂ (m - p - r)
  have hA : ∀ w, A w = m + (2 * w.re - 1) • p + (2 * w.im - 1) • r := fun w => by
    simp [A, sub_smul, mul_comm]; ring
  have hAdet : 0 < LinearMap.det A.linear := by
    rw [det_eq_cross]
    simp [A, cross] at hd0 ⊢
    nlinarith
  obtain ⟨B, hB, hBdet⟩ := exists_affineEquiv A hAdet
  have hBA : ∀ w, B w = m + (2 * w.re - 1) • p + (2 * w.im - 1) • r := fun w =>
    (congrArg (fun F : ℂ →ᵃ[ℝ] ℂ => F w) hB).trans (hA w)
  have hbig : B '' unitSquare ⊆ centredBox m (3 * s) := by
    rintro _ ⟨w, ⟨⟨w1, w2⟩, w3, w4⟩, rfl⟩
    rw [hBA]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> nlinarith
  have hsmall : centredBox m s ⊆ B '' openUnitSquare := by
    intro y hy
    obtain ⟨⟨y1, y2⟩, y3, y4⟩ := hy
    refine ⟨B.symm y, ?_, B.apply_symm_apply y⟩
    set w := B.symm y
    have e := hBA w
    rw [B.apply_symm_apply] at e
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp at e1 e2
    have k1 : (2 * w.re - 1) * cross p r = cross (y - m) r := by
      simp [cross]; linear_combination -r.im * e1 + r.re * e2
    have k2 : (2 * w.im - 1) * cross p r = cross p (y - m) := by
      simp [cross]; linear_combination -p.re * e2 + p.im * e1
    simp [cross] at k1 k2 hd0
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  have hcorner : ∀ (i : ι) (w : ℂ), (w.re = 0 ∨ w.re = 1) →
      (w.im = 0 ∨ w.im = 1 / 2 ∨ w.im = 1) → g (B w) ∉ (G i).support := by
    intro i w h1 h2 hws
    have hmem : B w ∈ Z i := ⟨openUnitSquare_subset (hsub (hbig (mem_image_of_mem B ⟨by
      rcases h1 with e | e <;> simp [e], by rcases h2 with e | e | e <;> norm_num [e]⟩))), hws⟩
    rw [hBA] at hmem
    rcases h2 with e2 | e2 | e2
    · refine hrF (.inl (i, decide (w.re = 0), false))
        (show move false (cond (decide (w.re = 0)) p (-p) + r) ∈ Z i from ?_)
      rw [(hmove _).2]
      convert hmem using 1
      rcases h1 with e1 | e1 <;> simp [e1, e2] <;> ring
    · rcases h1 with e1 | e1
      · exact (hpZ i).2 (by simpa [e1, e2, sub_eq_add_neg] using hmem)
      · exact (hpZ i).1 (by norm_num [e1, e2] at hmem; exact hmem)
    · refine hrF (.inl (i, decide (w.re = 1), true))
        (show move true (cond (decide (w.re = 1)) p (-p) + r) ∈ Z i from ?_)
      rw [(hmove _).1]
      convert hmem using 1
      rcases h1 with e1 | e1 <;> norm_num [e1, e2] <;> ring
  have hlines : ∀ (i : ι) (w : ℂ), B w ∈ badPoints (G i).toGraphData g (T i) →
      (w.re ≠ 0 ∧ w.re ≠ 1) ∧ w.im ≠ 0 ∧ w.im ≠ 1 / 2 ∧ w.im ≠ 1 := by
    intro i w hw
    have hw' : B w ∈ Bad := mem_iUnion.2 ⟨i, hw⟩
    have k1 : cross (B w - m) r = (2 * w.re - 1) * cross p r := by
      rw [hBA]; simp [cross]; ring
    have k2 : cross p (B w - m) = (2 * w.im - 1) * cross p r := by
      rw [hBA]; simp [cross]; ring
    refine ⟨⟨fun e => hrF (.inr (.inl (⟨_, hw'⟩, false))) ?_,
      fun e => hrF (.inr (.inl (⟨_, hw'⟩, true))) ?_⟩,
      fun e => hrF (.inr (.inr (⟨_, hw'⟩, false))) ?_, fun e => hpF (.inr ⟨_, hw'⟩) ?_,
      fun e => hrF (.inr (.inr (⟨_, hw'⟩, true))) ?_⟩
    · show cross (B w - m - -p) r = 0
      simp [e, cross] at k1 ⊢; linarith
    · show cross (B w - m - p) r = 0
      simp [e, cross] at k1 ⊢; linarith
    · show cross p r = -1 * cross p (B w - m)
      rw [k2, e]; ring
    · show cross (B w - m) p = 0
      rw [e] at k2
      simp [cross] at k2 ⊢; linarith
    · show cross p r = 1 * cross p (B w - m)
      rw [k2, e]; ring
  have hrect : ∀ b₁ b₂ : ℝ, b₁ < b₂ → (b₁ = 0 ∨ b₁ = 1 / 2) → (b₂ = 1 / 2 ∨ b₂ = 1) → ∀ i,
      IsTransverse (G i).toGraphData g (B '' (Icc 0 1 ×ℂ Icc b₁ b₂)) := by
    intro b₁ b₂ hlt h1 h2 i
    refine isTransverse_image_box (G i) hd (hT i) B one_pos hlt ?_ (fun w hw => ?_)
      fun w hw hw' => hcorner i w hw ?_
    · refine (image_mono ?_).trans (hbig.trans hsub)
      rintro w ⟨hwre, hwim⟩
      exact ⟨hwre, by rcases h1 with rfl | rfl <;> linarith [hwim.1],
        by rcases h2 with rfl | rfl <;> linarith [hwim.2]⟩
    · obtain ⟨hre, n0, nh, n1⟩ := hlines i w hw
      exact ⟨hre, by rcases h1 with rfl | rfl <;> assumption,
        by rcases h2 with rfl | rfl <;> assumption⟩
    · rcases hw' with e | e <;> [rcases h1 with rfl | rfl; rcases h2 with rfl | rfl] <;> simp [e]
  refine ⟨B, hBdet, by rw [hBA]; norm_num [squareCentre], hbig, hsmall, fun i =>
    ⟨hrect 0 1 one_pos (.inl rfl) (.inr rfl) i, ?_, ?_,
      hcorner i ⟨0, 1 / 2⟩ (.inl rfl) (.inr (.inl rfl)),
      hcorner i ⟨1, 1 / 2⟩ (.inr rfl) (.inr (.inl rfl))⟩⟩
  · have e : unitSquare ∩ lowerSide Complex.I (1 / 2) = Icc 0 1 ×ℂ Icc 0 (1 / 2) :=
      ext fun w => ⟨fun ⟨⟨hre, him⟩, h⟩ => ⟨hre, him.1, by simpa using h⟩,
        fun ⟨hre, him⟩ => ⟨⟨hre, him.1, him.2.trans (by norm_num)⟩, by simpa using him.2⟩⟩
    exact e ▸ IsTransverse.comp_affine B
      (hrect 0 (1 / 2) (by norm_num) (.inl rfl) (.inl rfl) i)
  · have e : unitSquare ∩ upperSide Complex.I (1 / 2) = Icc 0 1 ×ℂ Icc (1 / 2) 1 :=
      ext fun w => ⟨fun ⟨⟨hre, him⟩, h⟩ => ⟨hre, by simpa using h, him.2⟩,
        fun ⟨hre, him⟩ => ⟨⟨hre, le_trans (by norm_num) him.1, him.2⟩, by simpa using him.1⟩⟩
    exact e ▸ IsTransverse.comp_affine B
      (hrect (1 / 2) 1 (by norm_num) (.inr rfl) (.inr rfl) i)

end BordismPresentation.StringNets
