/-
A knot that is the ring of a key chain with knotted ends is a connected sum.
-/
import Canon.Lemmas.Knot.OpenBookUnknot
import Canon.Lemmas.Knot.SeifertOpens
import Canon.FurtherTheorems.GraphKnot.Proofs.BandExtension
import Canon.FurtherTheorems.GraphKnot.Proofs.HalfKeys
import Canon.FurtherTheorems.GraphKnot.Proofs.OpenDiffeo
import Canon.FurtherTheorems.GraphKnot.Proofs.SphereLevel
import Canon.FurtherTheorems.GraphKnot.Proofs.SumWindow

/-!
# Rings of key chains are connected sums

Let the complement of finitely many disjoint continua in the 3-sphere be the complement of the keys
of a key chain, and let a knot be the ring.  A round sphere between two keys meets the ring in two
points, and its image in the 3-sphere exhibits the knot as a connected sum.  The continua are
distributed among the two sides of the sphere.

## Main results

* `FurtherTheorems.GraphKnot.exists_splitting`
* `FurtherTheorems.GraphKnot.hasIntegralJonesSlopes_of_ring_and_keys`
-/

noncomputable section

open Set Topology Metric Function TopologicalSpace
open Canon Canon.SphereThree
open Manifold3 (SeifertFibration)
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphKnot

/-- The carrier of a knot is the range of its parametrisation. -/
theorem carrier_eq (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    K.carrier = range (K 0) :=
  (iUnion_subset fun i => by rw [Subsingleton.elim i 0]).antisymm
    (subset_iUnion (fun i => range (K i)) 0)

/-- A finite set of at least two points of the open disc is separated by a chord. -/
theorem exists_separating_chord {Z : Set ℂ} (hZ : Z.Finite) (hZ1 : ∀ z ∈ Z, ‖z‖ < 1)
    (hZ2 : Z.Nontrivial) :
    ∃ (u : Circle) (s : ℝ), s ^ 2 < 1 ∧ (∀ z ∈ Z, (u * z).re ≠ s) ∧ (∃ z ∈ Z, (u * z).re < s) ∧
      ∃ z ∈ Z, s < (u * z).re := by
  obtain ⟨z₁, h₁, z₂, h₂, hne⟩ := hZ2
  let w := z₂ - z₁
  have hw : 0 < ‖w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  let u : Circle := Circle.exp (-w.arg)
  have hu : (u : ℂ) * w = ‖w‖ := by
    calc (u : ℂ) * w = Complex.exp (-w.arg * Complex.I) *
        (‖w‖ * Complex.exp (w.arg * Complex.I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I, Circle.coe_exp, Complex.ofReal_neg]
      _ = ‖w‖ := by rw [mul_left_comm, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero,
        mul_one]
  have hlt : (u * z₁).re < (u * z₂).re := by
    have h : ((u : ℂ) * z₂ - u * z₁).re = ‖w‖ := by rw [← mul_sub, hu, Complex.ofReal_re]
    rw [Complex.sub_re] at h
    linarith
  obtain ⟨s, hs, hs'⟩ :=
    ((Ioo_infinite hlt).sdiff (hZ.image fun z => ((u : ℂ) * z).re)).nonempty
  have hb (z : ℂ) (hz : z ∈ Z) : |((u : ℂ) * z).re| < 1 :=
    (Complex.abs_re_le_norm _).trans_lt (by rw [norm_mul, u.norm_coe, one_mul]; exact hZ1 z hz)
  refine ⟨u, s, ?_, fun z hz h => hs' ⟨z, hz, h⟩, ⟨z₁, h₁, hs.1⟩, z₂, h₂, hs.2⟩
  rw [sq_lt_one_iff_abs_lt_one, abs_lt]
  exact ⟨(abs_lt.1 (hb z₁ h₁)).1.trans hs.1, hs.2.trans (abs_lt.1 (hb z₂ h₂)).2⟩

/-- **Splitting along a great sphere.**  Let the complement of the continua `F i` in the 3-sphere
be homeomorphic to an open set `N` about the great sphere `x₀ = 0`, so that the knot `K` corresponds
to the great circle `x₂ = x₃ = 0`.  Let the two parts of `N` without the great circle be connected
and reach the ends of `N`.  Then a diffeomorphism `G` of the 3-sphere carries the great sphere to a
sphere that meets `K` in the same way, and separates the continua and the two parts. -/
theorem exists_splitting {ι : Type*} [Finite ι]
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {F : ι → Set SphereThree} (hF : ∀ i, IsClosed (F i)) (hFc : ∀ i, IsPreconnected (F i))
    (hFK : ∀ i, Disjoint (range (K 0)) (F i)) {N : Opens SphereThree}
    (hN : ∀ x : SphereThree, x.1 0 = 0 → x ∈ N)
    (hN' : ∀ x : SphereThree, x.1 2 = 0 ∧ x.1 3 = 0 → x ∈ N) (h : ↥(⋃ i, F i)ᶜ ≃ₜ N)
    (hK : ∀ x, (h x).1.1 2 = 0 ∧ (h x).1.1 3 = 0 ↔ (x : SphereThree) ∈ range (K 0))
    {P : ℝ → Set SphereThree}
    (hP : ∀ σ x, x ∈ P σ ↔ x ∈ N ∧ 0 < σ * x.1 0 ∧ ¬(x.1 2 = 0 ∧ x.1 3 = 0))
    (hPc : ∀ σ ≠ 0, IsPreconnected (P σ)) (hPN : ∀ σ ≠ 0, ¬closure (P σ) ⊆ N) :
    ∃ (G : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (δ : ℝ), 0 < δ ∧
      (∀ x : SphereThree, |x.1 0| < δ → (G x ∈ range (K 0) ↔ x.1 2 = 0 ∧ x.1 3 = 0)) ∧
      ∀ σ ≠ 0, (∀ i, F i ⊆ G '' {x | 0 < σ * x.1 0} ∨ Disjoint (F i) (G '' {x | 0 < σ * x.1 0})) ∧
        (∃ i, Disjoint (F i) (G '' {x | 0 < σ * x.1 0})) ∧
          Nonempty (↥(G '' {x | 0 < σ * x.1 0} \ (range (K 0) ∪ ⋃ i, F i)) ≃ₜ ↥(P σ)) := by
  let U : Opens SphereThree := ⟨(⋃ i, F i)ᶜ, (isClosed_iUnion_of_finite hF).isOpen_compl⟩
  have hKU (i t) : K i t ∈ U := by
    rw [Subsingleton.elim i 0]
    intro h'
    obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    exact disjoint_left.1 (hFK i) ⟨t, rfl⟩ hi
  have hC (x : SphereThree) : x ∈ Knot.unknot.toSphere.carrier ↔ x.1 2 = 0 ∧ x.1 3 = 0 := by
    rw [Knot.OpenBook.carrier_unknot_toSphere, Knot.OpenBook.mem_axis_iff]
  have hCN (i t) : Knot.unknot.toSphere i t ∈ N := hN' _ ((hC _).1 (mem_iUnion.2 ⟨i, t, rfl⟩))
  obtain ⟨D, hD⟩ := exists_diffeomorph_opens (U := U) hKU hCN h (by
    rw [Knot.Link.carrier_restrict, Knot.Link.carrier_restrict, carrier_eq K]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hC _).2 ((hK y).2 hy)
    · intro hx
      exact ⟨h.symm x, (hK _).1 (by rw [h.apply_symm_apply]; exact (hC _).1 hx),
        h.apply_symm_apply x⟩)
  rw [Knot.Link.carrier_restrict, Knot.Link.carrier_restrict, carrier_eq K] at hD
  have hDK (x : N) : (D.symm x : SphereThree) ∈ range (K 0) ↔ x.1.1 2 = 0 ∧ x.1.1 3 = 0 := by
    rw [← hC]
    constructor
    · intro hx
      have h1 := hD.subset ⟨D.symm x, hx, rfl⟩
      rwa [D.apply_symm_apply] at h1
    · intro hx
      obtain ⟨y, hy, rfl⟩ := hD.superset (show x ∈ Subtype.val ⁻¹' _ from hx)
      rwa [D.symm_apply_apply]
  obtain ⟨G, δ, hδ, hG⟩ := exists_diffeomorph_of_opens D.symm hN
  have hG0 (x : SphereThree) (hx : x.1 0 = 0) : ∃ h : x ∈ N, G x = D.symm ⟨x, h⟩ :=
    hG x (by rw [hx, abs_zero]; exact hδ.le)
  have hGo (σ : ℝ) : IsOpen (G '' {x : SphereThree | 0 < σ * x.1 0}) :=
    G.toHomeomorph.isOpenMap _ (isOpen_lt continuous_const (by fun_prop))
  have hGi : Injective G := G.injective
  have hGd (σ : ℝ) : Disjoint (G '' {x : SphereThree | 0 < σ * x.1 0})
      (G '' {x : SphereThree | 0 < -σ * x.1 0}) := by
    rw [disjoint_image_iff hGi]
    refine disjoint_left.2 fun x hx hx' => ?_
    have h1 : 0 < σ * x.1 0 := hx
    have h2 : 0 < -σ * x.1 0 := hx'
    linarith
  have hsign (σ : ℝ) (hσ : σ ≠ 0) (x : SphereThree) (hx : x.1 0 ≠ 0) :
      0 < σ * x.1 0 ∨ 0 < -σ * x.1 0 := by
    rw [neg_mul]
    rcases (mul_ne_zero hσ hx).lt_or_gt with h' | h'
    exacts [.inr (neg_pos.2 h'), .inl h']
  have hcover (σ : ℝ) (hσ : σ ≠ 0) (y : SphereThree)
      (hy : ∀ x : N, x.1.1 0 = 0 → y ≠ D.symm x) :
      y ∈ G '' {x : SphereThree | 0 < σ * x.1 0} ∪ G '' {x : SphereThree | 0 < -σ * x.1 0} := by
    obtain ⟨x, rfl⟩ := G.surjective y
    have hx : x.1 0 ≠ 0 := fun hx => by
      obtain ⟨hxN, hGx⟩ := hG0 x hx
      exact hy ⟨x, hxN⟩ hx hGx
    exact (hsign σ hσ x hx).imp (mem_image_of_mem G) (mem_image_of_mem G)
  -- the two parts lie on the two sides
  have hside (σ : ℝ) (hσ : σ ≠ 0) (x : N) (hx : (x : SphereThree) ∈ P σ) :
      (D.symm x : SphereThree) ∈ G '' {x : SphereThree | 0 < σ * x.1 0} := by
    have hsub : (fun x : N => (D.symm x : SphereThree)) '' (Subtype.val ⁻¹' P σ) ⊆
        G '' {x : SphereThree | 0 < σ * x.1 0} := by
      refine IsPreconnected.subset_left_of_subset_union (hGo σ) (hGo (-σ)) (hGd σ) ?_ ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        refine hcover σ hσ _ fun x' hx' h' => ?_
        obtain rfl := D.symm.injective (Subtype.ext h')
        have h1 := ((hP σ _).1 hx).2.1
        rw [hx', mul_zero] at h1
        exact lt_irrefl _ h1
      · -- a point near the great sphere
        obtain ⟨t, ht, ht1, htσ⟩ : ∃ t : ℝ, |t| ≤ δ ∧ t ^ 2 < 1 ∧ 0 < σ * t := by
          have hm : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
          have hm1 : min δ (1 / 2) ^ 2 < 1 := by nlinarith [min_le_right δ (1 / 2)]
          have hma : |min δ (1 / 2)| ≤ δ := (abs_of_pos hm).trans_le (min_le_left _ _)
          rcases hσ.lt_or_gt with h' | h'
          · exact ⟨-min δ (1 / 2), by rwa [abs_neg], by rwa [neg_sq],
              mul_pos_of_neg_of_neg h' (neg_neg_of_pos hm)⟩
          · exact ⟨min δ (1 / 2), hma, hm1, mul_pos h' hm⟩
        have hr : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
        let x : SphereThree := Knot.sphereMk t 0 √(1 - t ^ 2) 0 (by simp [hr])
        obtain ⟨hxN, hGx⟩ := hG x ht
        exact ⟨G x, ⟨⟨x, hxN⟩, (hP σ x).2 ⟨hxN, htσ, fun h' =>
          (Real.sqrt_pos.2 (by linarith : 0 < 1 - t ^ 2)).ne' h'.1⟩, hGx.symm⟩, x, htσ, rfl⟩
      · refine IsPreconnected.image ?_ _ (by fun_prop)
        exact (hPc σ hσ).preimage_of_isOpenMap Subtype.val_injective N.2.isOpenMap_subtype_val
          fun x hx => ⟨⟨x, ((hP σ x).1 hx).1⟩, rfl⟩
    exact hsub ⟨x, hx, rfl⟩
  have hpart (σ : ℝ) (hσ : σ ≠ 0) (y : U) :
      (y : SphereThree) ∈ G '' {x : SphereThree | 0 < σ * x.1 0} \ range (K 0) ↔
        (D y : SphereThree) ∈ P σ := by
    have hy := hDK (D y)
    rw [D.symm_apply_apply] at hy
    constructor
    · rintro ⟨⟨x, hx, hxy⟩, hyK⟩
      have hx' : 0 < σ * x.1 0 := hx
      rw [hy] at hyK
      have h0 : (D y).1.1 0 ≠ 0 := fun h0 => by
        obtain ⟨hyN, hGy⟩ := hG0 (D y) h0
        have h1 : G (D y) = G x := by
          rw [hGy, hxy]
          exact congrArg Subtype.val (D.symm_apply_apply y)
        rw [← hGi h1, h0, mul_zero] at hx'
        exact lt_irrefl _ hx'
      rcases hsign σ hσ _ h0 with h1 | h1
      · exact (hP σ _).2 ⟨(D y).2, h1, hyK⟩
      · have h2 := hside (-σ) (neg_ne_zero.2 hσ) (D y) ((hP _ _).2 ⟨(D y).2, h1, hyK⟩)
        rw [D.symm_apply_apply] at h2
        exact (disjoint_left.1 (hGd σ) ⟨x, hx, hxy⟩ h2).elim
    · intro h1
      have h2 := hside σ hσ (D y) h1
      rw [D.symm_apply_apply] at h2
      exact ⟨h2, fun h3 => ((hP σ _).1 h1).2.2 (hy.1 h3)⟩
  have hFs (σ : ℝ) (hσ : σ ≠ 0) (i : ι) : F i ⊆ G '' {x : SphereThree | 0 < σ * x.1 0} ∨
      F i ⊆ G '' {x : SphereThree | 0 < -σ * x.1 0} :=
    (hFc i).subset_or_subset (hGo σ) (hGo (-σ)) (hGd σ) fun y hy => hcover σ hσ y fun x _ hyx =>
      (D.symm x).2 (mem_iUnion.2 ⟨i, hyx ▸ hy⟩)
  have hFex (σ : ℝ) (hσ : σ ≠ 0) : ∃ i, F i ⊆ G '' {x : SphereThree | 0 < σ * x.1 0} := by
    -- a side without continua is a compact subset of `U`
    by_contra! hσF
    have hL : IsCompact (G '' {x : SphereThree | 0 ≤ σ * x.1 0}) :=
      (isClosed_le continuous_const (by fun_prop)).isCompact.image G.continuous
    have hLU : G '' {x : SphereThree | 0 ≤ σ * x.1 0} ⊆ U := by
      rintro _ ⟨x, hx, rfl⟩ h'
      obtain ⟨i, hi⟩ := mem_iUnion.1 h'
      obtain ⟨x', hx', h''⟩ := (hFs σ hσ i).resolve_left (hσF i) hi
      have h1 : 0 ≤ σ * x.1 0 := hx
      have h2 : 0 < -σ * x'.1 0 := hx'
      rw [hGi h''] at h2
      linarith
    have hR : IsCompact ((fun y : U => (D y : SphereThree)) ''
        (Subtype.val ⁻¹' (G '' {x : SphereThree | 0 ≤ σ * x.1 0}))) := by
      refine IsCompact.image (Subtype.isCompact_iff.2 ?_) (by fun_prop)
      rwa [image_preimage_eq_of_subset fun y hy => ⟨⟨y, hLU hy⟩, rfl⟩]
    refine hPN σ hσ ((closure_minimal (fun x hx => ?_) hR.isClosed).trans
      (image_subset_iff.2 fun y _ => (D y).2))
    have hxN := ((hP σ x).1 hx).1
    obtain ⟨x', hx', hxx⟩ := hside σ hσ ⟨x, hxN⟩ hx
    exact ⟨D.symm ⟨x, hxN⟩, ⟨x', le_of_lt (show 0 < σ * x'.1 0 from hx'), hxx⟩,
      congrArg Subtype.val (D.apply_symm_apply _)⟩
  refine ⟨G, δ, hδ, fun x hx => ?_, fun σ hσ =>
    ⟨fun i => (hFs σ hσ i).imp_right (hGd σ).symm.mono_left,
      (hFex (-σ) (neg_ne_zero.2 hσ)).imp fun i => (hGd σ).symm.mono_left, ?_⟩⟩
  · obtain ⟨hxN, hGx⟩ := hG x hx.le
    rw [hGx, hDK]
  · obtain ⟨e⟩ := nonempty_homeomorph_diff D.toHomeomorph
      (L := (G '' {x : SphereThree | 0 < σ * x.1 0} \ range (K 0))ᶜ) (L' := (P σ)ᶜ)
      fun y => not_congr (hpart σ hσ y)
    refine ⟨(Homeomorph.setCongr ?_).trans (e.trans (Homeomorph.setCongr ?_))⟩
    · ext y
      simp only [mem_sdiff, mem_union, mem_compl_iff, not_or, not_not]
      tauto
    · rw [Set.sdiff_compl]
      exact inter_eq_right.2 fun x hx => ((hP σ x).1 hx).1

/-- The points of the 3-sphere off finitely many fibres of the second coordinate are dense. -/
theorem mem_closure_secondCoord_mem {A Z : Set ℂ} (hA : IsOpen A) (hZ : Z.Finite)
    {y : SphereThree} (hy : secondCoord y ∈ A) (h0 : firstCoord y ≠ 0) :
    y ∈ closure {y : SphereThree | secondCoord y ∈ A \ Z} := by
  obtain ⟨c, w, rfl⟩ := exists_sphereTube_eq h0
  have hf : Continuous fun w => sphereTube (c, w) :=
    isOpenEmbedding_sphereTube.continuous.comp (by fun_prop)
  have hfin : {w | secondCoord (sphereTube (c, w)) ∈ Z}.Finite :=
    hZ.preimage isOpenEmbedding_unitBall.injective.injOn
  exact map_mem_closure (f := fun w => sphereTube (c, w)) hf
    ((hfin.countable.dense_compl ℝ).open_subset_closure_inter
      (hA.preimage (continuous_secondCoord.comp hf)) hy) fun w hw => hw

/-- **Rings of key chains with knotted ends.**  Let the complement of at least two disjoint continua
`F i` in the 3-sphere be the complement of the keys of a key chain, so that the knot `K` corresponds
to the ring.  If the slopes are under control for the knots whose complement is an open side `B` of
`K`, then also for `K`. -/
theorem hasIntegralJonesSlopes_of_ring_and_keys {ι : Type*} [Finite ι]
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {F : ι → Set SphereThree} (hF : ∀ i, IsClosed (F i)) (hFc : ∀ i, IsPreconnected (F i))
    (hFK : ∀ i, Disjoint (range (K 0)) (F i)) {Z : Set ℂ} (hZ : Z.Finite)
    (hZ1 : ∀ z ∈ Z, ‖z‖ < 1) (hZ2 : Z.Nontrivial)
    (Ψ : ↥(⋃ i, F i)ᶜ ≃ₜ ↥{y : SphereThree | secondCoord y ∉ Z})
    (hΨ : ∀ x, firstCoord (Ψ x) = 0 ↔ (x : SphereThree) ∈ range (K 0))
    (H : ∀ B : Set SphereThree, IsOpen B → (∀ i, F i ⊆ B ∨ Disjoint (F i) B) →
      (∃ i, Disjoint (F i) B) → IsPreconnected (B \ (range (K 0) ∪ ⋃ i, F i)) →
      Nonempty (SeifertFibration ↥(B \ (range (K 0) ∪ ⋃ i, F i))) →
      ∀ K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        Nonempty (↥K'.carrierᶜ ≃ₜ ↥(B \ range (K 0))) → HasIntegralJonesSlopes K') :
    HasIntegralJonesSlopes K := by
  obtain ⟨u, s, hs, hsZ, ⟨z₁, hz₁, hlt⟩, z₂, hz₂, hgt⟩ := exists_separating_chord hZ hZ1 hZ2
  obtain ⟨M, hM1, hM2, hM3⟩ := exists_homeomorph_level u hs
  let N : Opens SphereThree := ⟨M '' {y | secondCoord y ∉ Z},
    M.isOpenMap _ (hZ.isClosed.preimage continuous_secondCoord).isOpen_compl⟩
  have hMN (y : SphereThree) : M y ∈ N ↔ secondCoord y ∉ Z := M.injective.mem_set_image
  -- the two sides of the chord
  let A : ℝ → Set ℂ := fun σ => {w | ‖w‖ < 1 ∧ 0 < σ * ((u * w).re - s)}
  have hA (σ : ℝ) (hσ : σ ≠ 0) :
      ∃ (u' : Circle) (s' : ℝ), s' ^ 2 < 1 ∧ A σ = {w : ℂ | ‖w‖ < 1 ∧ s' < (u' * w).re} := by
    rcases hσ.lt_or_gt with h | h
    · refine ⟨-u, -s, by rwa [neg_sq], ?_⟩
      ext w
      refine and_congr_right fun _ => ?_
      rw [mul_pos_iff, Circle.coe_neg, neg_mul, Complex.neg_re, neg_lt_neg_iff, sub_neg]
      exact ⟨fun h' => h'.elim (fun h' => absurd h'.1 h.not_gt) And.right, fun h' => .inr ⟨h, h'⟩⟩
    · exact ⟨u, s, hs, Set.ext fun w => and_congr_right fun _ =>
        (mul_pos_iff_of_pos_left h).trans sub_pos⟩
  have hAP (σ : ℝ) (hσ : σ ≠ 0) := (hA σ hσ).elim fun u' h => h.elim fun s' h =>
    h.2 ▸ isConnected_halfKeys hZ u' h.1
  have hnorm (y : SphereThree) : firstCoord y ≠ 0 ↔ ‖secondCoord y‖ < 1 := by
    have h := norm_sq_firstCoord_add y
    constructor
    · intro h0
      nlinarith [norm_pos_iff.2 h0, norm_nonneg (secondCoord y)]
    · intro h1 h0
      rw [h0, norm_zero] at h
      nlinarith [norm_nonneg (secondCoord y)]
  let P : ℝ → Set SphereThree := fun σ => M '' {y | secondCoord y ∈ A σ \ Z}
  have hN (x : SphereThree) (hx : x.1 0 = 0) : x ∈ N := by
    obtain ⟨y, rfl⟩ := M.surjective x
    exact (hMN y).2 fun hy => hsZ _ hy (le_antisymm (not_lt.1 fun h => ((hM1 y).2 h).ne' hx)
      (not_lt.1 fun h => ((hM2 y).2 h).ne hx))
  have hN' (x : SphereThree) (hx : x.1 2 = 0 ∧ x.1 3 = 0) : x ∈ N := by
    obtain ⟨y, rfl⟩ := M.surjective x
    exact (hMN y).2 fun hy => (hnorm y).2 (hZ1 _ hy) ((hM3 y).1 hx)
  have hP (σ : ℝ) (x : SphereThree) :
      x ∈ P σ ↔ x ∈ N ∧ 0 < σ * x.1 0 ∧ ¬(x.1 2 = 0 ∧ x.1 3 = 0) := by
    obtain ⟨y, rfl⟩ := M.surjective x
    have h1 : 0 < σ * (M y).1 0 ↔ 0 < σ * ((u * secondCoord y).re - s) := by
      rw [mul_pos_iff, mul_pos_iff, hM1, hM2, sub_pos, sub_neg]
    rw [M.injective.mem_set_image, hMN, h1, hM3]
    show (‖_‖ < 1 ∧ _) ∧ _ ↔ _
    rw [← hnorm]
    tauto
  have hPN (σ : ℝ) (hσ : σ ≠ 0) (h : closure (P σ) ⊆ N) : False := by
    obtain ⟨z, hz, hzσ⟩ : ∃ z ∈ Z, 0 < σ * ((u * z).re - s) := by
      rcases hσ.lt_or_gt with h | h
      exacts [⟨z₁, hz₁, mul_pos_of_neg_of_neg h (sub_neg.2 hlt)⟩,
        ⟨z₂, hz₂, mul_pos h (sub_pos.2 hgt)⟩]
    obtain ⟨y, rfl⟩ : ∃ y : SphereThree, secondCoord y = z :=
      ⟨sphereTube (1, Homeomorph.unitBall.symm ⟨z, mem_ball_zero_iff.2 (hZ1 z hz)⟩),
        congrArg Subtype.val (Homeomorph.unitBall.apply_symm_apply _)⟩
    have hAo : IsOpen (A σ) := (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt
      continuous_const (show Continuous fun w : ℂ => σ * ((u * w).re - s) by fun_prop))
    exact (hMN y).1 (h (map_mem_closure M.continuous (mem_closure_secondCoord_mem hAo hZ
      ⟨hZ1 _ hz, hzσ⟩ ((hnorm y).2 (hZ1 _ hz))) (mapsTo_image M _))) hz
  obtain ⟨G, δ, hδ, hGK, hG⟩ := exists_splitting K hF hFc hFK hN hN' (Ψ.trans (M.image _))
    (fun x => (hM3 _).trans (hΨ x)) hP
    (fun σ hσ => (hAP σ hσ).1.isPreconnected.image M M.continuous.continuousOn) hPN
  -- the knot in the window about the great sphere
  have hJ (x : SphereThree) : x ∈ (K.mapDiffeo G.symm).carrier ↔ G x ∈ range (K 0) := by
    rw [Knot.Link.carrier_mapDiffeo, carrier_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [G.apply_symm_apply]
    · exact fun h => ⟨G x, h, G.symm_apply_apply x⟩
  have key (σ : ℝ) (hσ : σ ≠ 0) (S : Set SphereThree) (hS : S = {x | 0 < σ * x.1 0})
      (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (hK' : Nonempty (↥K'.carrierᶜ ≃ₜ ↥(S \ (K.mapDiffeo G.symm).carrier))) :
      HasIntegralJonesSlopes K' := by
    subst hS
    obtain ⟨φ⟩ := hK'
    obtain ⟨hGF, hGe, ⟨e⟩⟩ := hG σ hσ
    let e' := e.trans (M.image _).symm
    refine H _ (G.toHomeomorph.isOpenMap _ (isOpen_lt continuous_const (by fun_prop))) hGF hGe ?_
      ((Manifold3.nonempty_seifertFibration_congr e').2 (hAP σ hσ).2) K'
      ⟨φ.trans (G.toHomeomorph.subtype fun x => and_congr
        (G.toHomeomorph.injective.mem_set_image).symm (not_congr (hJ x)))⟩
    have := isPreconnected_iff_preconnectedSpace.1 (hAP σ hσ).1.isPreconnected
    have h1 := isPreconnected_range (continuous_subtype_val.comp e'.symm.continuous)
    rwa [e'.symm.surjective.range_comp, Subtype.range_coe] at h1
  exact (hasIntegralJonesSlopes_of_window hδ (fun x hx => (hJ x).trans (hGK x hx))
    (key (-1) (by norm_num) _ (by simp)) (key 1 one_ne_zero _ (by simp))).of_homeomorph_compl
      (G.toHomeomorph.subtype fun x => not_congr ((hJ x).trans (by rw [carrier_eq]; rfl)))

end FurtherTheorems.GraphKnot
