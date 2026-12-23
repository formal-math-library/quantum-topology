/-
The regions of the surface after a bend reach the boundary.
-/
import Canon.Bridge.Proofs.Sutured.Moves.BendModel
import Canon.Lemmas.Manifold.InteriorFlatChart
import Canon.Lemmas.Topology.SuperlevelComponent
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Regions after a change in a disc

A bend changes the surface only inside a disc.  Every point of the changed part is joined, off the
new circles, to a ring around it, and the ring is connected; so every region of the new surface
without one family of circles reaches the boundary when those of the old surface do.

## Main results

* `Sutured.Moves.closure_component_inter_nonempty`: the general statement;
* `Sutured.Moves.room_reaches`: the statement in the room of a bend.
-/

open Set Metric Filter Function Real Canon Canon.BirthModel Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

/-- If two sets agree off a closed set `C` inside the open `O`, the part of the second in `O \ C`
is connected and each component of the second that meets `C` meets it, then the components of the
second reach where those of the first do. -/
theorem closure_component_inter_nonempty {X : Type*} [TopologicalSpace X] {X₁ X₂ O C B : Set X}
    (hC : IsClosed C) (hO : IsOpen O) (hCO : C ⊆ O) (hCB : Disjoint C B)
    (heq : ∀ x ∉ C, x ∈ X₁ ↔ x ∈ X₂) (hring : IsPreconnected (X₂ ∩ (O \ C)))
    (hreach : ∀ x ∈ X₂ ∩ C, (connectedComponentIn X₂ x ∩ (O \ C)).Nonempty)
    (hopen : ∀ x ∈ X₂, ∃ U V, IsOpen U ∧ IsOpen V ∧ U ∩ X₂ = connectedComponentIn X₂ x ∧
      V ∩ X₂ = X₂ \ connectedComponentIn X₂ x)
    (h₁ : ∀ x ∈ X₁, (closure (connectedComponentIn X₁ x) ∩ B).Nonempty) {p : X} (hp : p ∈ X₂) :
    (closure (connectedComponentIn X₂ p) ∩ B).Nonempty := by
  obtain ⟨U, V, hU, hV, hUX, hVX⟩ := hopen p hp
  set A := connectedComponentIn X₂ p
  have hUA : ∀ x ∈ X₂, x ∈ U → x ∈ A := fun x hx hxU => hUX.subset ⟨hxU, hx⟩
  have hVA : ∀ x ∈ X₂, x ∈ V → x ∉ A := fun x hx hxV => (hVX.subset ⟨hxV, hx⟩).2
  have hcover : ∀ x ∈ X₂, x ∈ U ∨ x ∈ V := fun x hx => by
    by_cases h : x ∈ A
    · exact .inl (hUX.symm.subset h).1
    · exact .inr (hVX.symm.subset ⟨hx, h⟩).1
  suffices ∃ q ∈ X₁, connectedComponentIn X₁ q ⊆ A ∪ C by
    obtain ⟨q, hq, hsub⟩ := this
    obtain ⟨x, hx, hxB⟩ := h₁ q hq
    have h := closure_mono hsub hx
    rw [closure_union, hC.closure_eq] at h
    exact ⟨x, h.resolve_right fun hxC => disjoint_left.1 hCB hxC hxB, hxB⟩
  by_cases hmeet : (A ∩ (O \ C)).Nonempty
  · obtain ⟨q, hqA, hqO, hqC⟩ := hmeet
    have hqX : q ∈ X₂ := connectedComponentIn_subset _ _ hqA
    have hringA : X₂ ∩ (O \ C) ⊆ A := by
      rw [show A = connectedComponentIn X₂ q from connectedComponentIn_eq hqA]
      exact hring.subset_connectedComponentIn ⟨hqX, hqO, hqC⟩ inter_subset_left
    refine ⟨q, (heq q hqC).2 hqX, fun x hx => ?_⟩
    have hxX₁ := connectedComponentIn_subset _ _ hx
    by_contra hn
    rw [mem_union, not_or] at hn
    have hxX := (heq x hn.2).1 hxX₁
    have hqX₁ : q ∈ X₁ := (heq q hqC).2 hqX
    obtain ⟨y, hy, hyU, hyV⟩ := isPreconnected_connectedComponentIn ((U \ C) ∪ O) (V \ C)
      ((hU.sdiff hC).union hO) (hV.sdiff hC) (fun y hy => by
        by_cases hyC : y ∈ C
        · exact .inl (.inr (hCO hyC))
        · rcases hcover y ((heq y hyC).1 (connectedComponentIn_subset _ _ hy)) with h | h
          exacts [.inl (.inl ⟨h, hyC⟩), .inr ⟨h, hyC⟩])
      ⟨q, mem_connectedComponentIn hqX₁, .inr hqO⟩
      ⟨x, hx, (hcover x hxX).resolve_left fun h => hn.1 (hUA x hxX h), hn.2⟩
    have hyX := (heq y hyV.2).1 (connectedComponentIn_subset _ _ hy)
    refine hVA y hyX hyV.1 ?_
    rcases hyU with hyU | hyO
    exacts [hUA y hyX hyU.1, hringA ⟨hyX, hyO, hyV.2⟩]
  · have hAC : ∀ x ∈ A, x ∉ C := fun x hx hxC => hmeet <| by
      rw [show A = connectedComponentIn X₂ x from connectedComponentIn_eq hx]
      exact hreach x ⟨connectedComponentIn_subset _ _ hx, hxC⟩
    have hpA : p ∈ A := mem_connectedComponentIn hp
    refine ⟨p, (heq p (hAC p hpA)).2 hp, fun x hx => ?_⟩
    have hxX₁ := connectedComponentIn_subset _ _ hx
    by_contra hn
    rw [mem_union, not_or] at hn
    have hxX := (heq x hn.2).1 hxX₁
    obtain ⟨y, hy, hyU, hyV⟩ := isPreconnected_connectedComponentIn (U \ C) ((V \ C) ∪ O)
      (hU.sdiff hC) ((hV.sdiff hC).union hO) (fun y hy => by
        by_cases hyC : y ∈ C
        · exact .inr (.inr (hCO hyC))
        · rcases hcover y ((heq y hyC).1 (connectedComponentIn_subset _ _ hy)) with h | h
          exacts [.inl ⟨h, hyC⟩, .inr (.inl ⟨h, hyC⟩)])
      ⟨p, mem_connectedComponentIn ((heq p (hAC p hpA)).2 hp), (hUX.symm.subset hpA).1,
        hAC p hpA⟩
      ⟨x, hx, .inl ⟨(hcover x hxX).resolve_left fun h => hn.1 (hUA x hxX h), hn.2⟩⟩
    have hyX := (heq y hyU.2).1 (connectedComponentIn_subset _ _ hy)
    have hyA := hUA y hyX hyU.1
    rcases hyV with hyV | hyO
    exacts [hVA y hyX hyV.1 hyA, hmeet ⟨y, hyA, hyO, hyU.2⟩]

/-- The complement of a closed set of a surface has open components, seen in the ambient space. -/
theorem exists_open_components {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [LocallyConnectedSpace S] {ι : S → X} (hι : Topology.IsEmbedding ι) {F : Set S}
    (hF : IsOpen F) {x : X} (hx : x ∈ ι '' F) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ U ∩ ι '' F = connectedComponentIn (ι '' F) x ∧
      V ∩ ι '' F = ι '' F \ connectedComponentIn (ι '' F) x := by
  obtain ⟨x₀, hx₀, rfl⟩ := hx
  have hA : IsOpen (connectedComponentIn F x₀) := hF.connectedComponentIn
  have hB : IsOpen (F \ connectedComponentIn F x₀) := isOpen_iff_mem_nhds.2 fun y hy =>
    mem_of_superset (hF.connectedComponentIn.mem_nhds (mem_connectedComponentIn hy.1))
      fun z hz => ⟨connectedComponentIn_subset _ _ hz, fun hzx => hy.2 <| by
        rw [connectedComponentIn_eq hzx, ← connectedComponentIn_eq hz]
        exact mem_connectedComponentIn hy.1⟩
  obtain ⟨U, hU, hUA⟩ := hι.isInducing.isOpen_iff.1 hA
  obtain ⟨V, hV, hVB⟩ := hι.isInducing.isOpen_iff.1 hB
  have himg : ∀ (W : Set X) (G : Set S), G ⊆ F → ι ⁻¹' W = G → W ∩ ι '' F = ι '' G :=
    fun W G hGF e => by
      rw [inter_comm, ← image_inter_preimage, e, inter_eq_right.2 hGF]
  refine ⟨U, V, hU, hV, ?_, ?_⟩
  · rw [himg U _ (connectedComponentIn_subset _ _) hUA, hι.image_connectedComponentIn_eq]
  · rw [himg V _ sdiff_subset hVB, image_sdiff hι.injective, hι.image_connectedComponentIn_eq]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M]

/-- In the room of a bend, if the regions of the old surface off the old circles reach the
boundary, so do those of the new one off the old circles and a new one. -/
theorem room_reaches (Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M Space ∞)
    (hroom : bendRoom ⊆ Φ.target) {a : ℝ} (ha : 0 < a) {f₁ f₂ : M → ℝ}
    (h₁ : ∀ z ∈ bendRoom, f₁ (Φ.symm z) = a * flat 1 (-1) z)
    (h₂ : ∀ z ∈ bendRoom, f₂ (Φ.symm z) = a * height 1 (-1) 0 z)
    (hout : ∀ q ∉ Φ.symm '' closedBall 0 46, f₂ q = f₁ q) {S N : Set M}
    (hS : Disjoint S (Φ.symm '' bendRoom))
    (hN : N ⊆ Φ.symm '' {z | ‖z‖ ≤ 3 ∧ (z 1 = 0 ∨ z 2 = 0)})
    (hopen : ∀ x ∈ {q | q ∈ (𝓡∂ 3).interior M ∧ f₂ q = 0} \ (S ∪ N), ∃ U V,
      IsOpen U ∧ IsOpen V ∧
      U ∩ ({q | q ∈ (𝓡∂ 3).interior M ∧ f₂ q = 0} \ (S ∪ N)) =
        connectedComponentIn ({q | q ∈ (𝓡∂ 3).interior M ∧ f₂ q = 0} \ (S ∪ N)) x ∧
      V ∩ ({q | q ∈ (𝓡∂ 3).interior M ∧ f₂ q = 0} \ (S ∪ N)) =
        ({q | q ∈ (𝓡∂ 3).interior M ∧ f₂ q = 0} \ (S ∪ N)) \
          connectedComponentIn ({q | q ∈ (𝓡∂ 3).interior M ∧ f₂ q = 0} \ (S ∪ N)) x)
    (hreach₁ : ∀ x ∈ {q | q ∈ (𝓡∂ 3).interior M ∧ f₁ q = 0} \ S,
      (closure (connectedComponentIn ({q | q ∈ (𝓡∂ 3).interior M ∧ f₁ q = 0} \ S) x) ∩
        (𝓡∂ 3).boundary M).Nonempty)
    {p : M} (hp : p ∈ {q | q ∈ (𝓡∂ 3).interior M ∧ f₂ q = 0} \ (S ∪ N)) :
    (closure (connectedComponentIn ({q | q ∈ (𝓡∂ 3).interior M ∧ f₂ q = 0} \ (S ∪ N)) p) ∩
      (𝓡∂ 3).boundary M).Nonempty := by
  set X₂ := {q | q ∈ (𝓡∂ 3).interior M ∧ f₂ q = 0} \ (S ∪ N)
  set Cz : Set Space := {z | |flat 1 (-1) z| ≤ 100 ∧ z 1 ^ 2 + z 2 ^ 2 ≤ 2500}
  set Oz : Set Space := {z | |flat 1 (-1) z| < 200 ∧ z 1 ^ 2 + z 2 ^ 2 < 3600}
  have hρc : Continuous fun z : Space => z 1 ^ 2 + z 2 ^ 2 := by fun_prop
  have hCzR : Cz ⊆ bendRoom := fun z hz =>
    ⟨hz.1.trans (by norm_num), hz.2.trans (by norm_num)⟩
  have hOzR : Oz ⊆ bendRoom := fun z hz =>
    ⟨hz.1.le.trans (by norm_num), hz.2.le.trans (by norm_num)⟩
  have hCz : IsCompact Cz := isCompact_bendRoom.of_isClosed_subset
    ((isClosed_le (contDiff_flat 1 (-1)).continuous.abs continuous_const).inter
      (isClosed_le hρc continuous_const)) hCzR
  set C := Φ.symm '' Cz
  set O := Φ.source ∩ Φ ⁻¹' Oz
  have hC : IsClosed C := (hCz.image_of_continuousOn
    (Φ.symm.contMDiffOn.continuousOn.mono (hCzR.trans hroom))).isClosed
  have hO : IsOpen O := Φ.contMDiffOn.continuousOn.isOpen_inter_preimage Φ.open_source
    ((isOpen_lt (contDiff_flat 1 (-1)).continuous.abs continuous_const).inter
      (isOpen_lt hρc continuous_const))
  have hright : ∀ z ∈ bendRoom, Φ (Φ.symm z) = z := fun z hz => Φ.right_inv' (hroom hz)
  have hsrc : ∀ z ∈ bendRoom, Φ.symm z ∈ Φ.source := fun z hz => Φ.map_target' (hroom hz)
  have hmemC : ∀ z ∈ bendRoom, Φ.symm z ∈ C → z ∈ Cz := fun z hz ⟨z', hz', e⟩ => by
    have h := congrArg Φ e
    rw [hright z' (hCzR hz'), hright z hz] at h
    exact h ▸ hz'
  have hN' : N ⊆ C := fun q hq => by
    obtain ⟨z, ⟨hz, -⟩, rfl⟩ := hN hq
    have hsum : z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2) ≤ 9 := by
      rw [← norm_sq_eq_sum]; nlinarith [norm_nonneg z]
    refine mem_image_of_mem _ ⟨?_, by nlinarith⟩
    rw [flat, abs_le]
    constructor <;> nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2),
      sq_nonneg (z 0 - 1), sq_nonneg (z 0 + 1)]
  have hbig : ∀ z : Space, 2500 < z 1 ^ 2 + z 2 ^ 2 →
      height 1 (-1) 0 z = flat 1 (-1) z := fun z hz => height_zero_eq_flat 1 (-1) (by
    rw [norm_sq_eq_sum]; nlinarith [sq_nonneg (z 0)])
  have hsame : ∀ q ∉ C, f₂ q = 0 ↔ f₁ q = 0 := fun q hq => by
    by_cases h46 : q ∈ Φ.symm '' closedBall (0 : Space) 46
    · obtain ⟨z, hz, rfl⟩ := h46
      have hzn := mem_closedBall_zero_iff.1 hz
      have hzR : z ∈ bendRoom := interior_subset (mem_interior_bendRoom (by linarith))
      have hρ : z 1 ^ 2 + z 2 ^ 2 ≤ 2500 := by
        nlinarith [norm_sq_eq_sum z, norm_nonneg z, sq_nonneg (z 0)]
      rw [h₁ z hzR, h₂ z hzR, mul_eq_zero, mul_eq_zero]
      simp only [ha.ne', false_or]
      exact ⟨fun h => absurd (mem_image_of_mem _ (show z ∈ Cz from
          ⟨((abs_flat_le_of_height_eq_zero h
            (hρ.trans (by norm_num))).2).trans (by norm_num), hρ⟩)) hq,
        fun h => absurd (mem_image_of_mem _ (show z ∈ Cz from ⟨by simp [h], hρ⟩)) hq⟩
    · rw [hout q h46]
  have hCi : ∀ q ∈ C, q ∈ (𝓡∂ 3).interior M := fun q ⟨z, hz, e⟩ =>
    e ▸ isInteriorPoint_of_mem_flat_source (hsrc z (hCzR hz))
  refine closure_component_inter_nonempty (O := O) (C := C) hC hO ?_
    (disjoint_left.2 fun q hq hb => ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1
      (hCi q hq) hb) (fun q hq => ?_) ?_ (fun q hq => ?_) hopen hreach₁ hp
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨hsrc z (hCzR hz), ?_⟩
    rw [mem_preimage, hright z (hCzR hz)]
    exact ⟨hz.1.trans_lt (by norm_num), hz.2.trans_lt (by norm_num)⟩
  · exact ⟨fun h => ⟨⟨h.1.1, (hsame q hq).2 h.1.2⟩, fun hu => hu.elim h.2 fun hn => hq (hN' hn)⟩,
      fun h => ⟨⟨h.1.1, (hsame q hq).1 h.1.2⟩, fun hs => h.2 (.inl hs)⟩⟩
  · -- the ring is connected
    set g : ℝ × ℝ → M := fun x => Φ.symm
      ((flatCoord 1 (-1)).symm !₂[0, x.1 * cos x.2, x.1 * sin x.2])
    have hring : ∀ x ∈ Ioo (50 : ℝ) 60 ×ˢ (univ : Set ℝ),
        (flatCoord 1 (-1)).symm !₂[0, x.1 * cos x.2, x.1 * sin x.2] ∈ Oz ∧
        2500 < ((flatCoord 1 (-1)).symm !₂[0, x.1 * cos x.2, x.1 * sin x.2]) 1 ^ 2 +
          ((flatCoord 1 (-1)).symm !₂[0, x.1 * cos x.2, x.1 * sin x.2]) 2 ^ 2 ∧
        flat 1 (-1) ((flatCoord 1 (-1)).symm !₂[0, x.1 * cos x.2, x.1 * sin x.2]) = 0 := by
      rintro x ⟨⟨h1, h2⟩, -⟩
      have hflat : flat 1 (-1) ((flatCoord 1 (-1)).symm
          !₂[0, x.1 * cos x.2, x.1 * sin x.2]) = 0 := by
        rw [← flatCoord_apply_zero, Homeomorph.apply_symm_apply]; simp
      have hs : ((flatCoord 1 (-1)).symm !₂[0, x.1 * cos x.2, x.1 * sin x.2]) 1 ^ 2 +
          ((flatCoord 1 (-1)).symm !₂[0, x.1 * cos x.2, x.1 * sin x.2]) 2 ^ 2 = x.1 ^ 2 := by
        simp [mul_pow]
        linear_combination x.1 ^ 2 * cos_sq_add_sin_sq x.2
      exact ⟨⟨by rw [hflat]; norm_num, by rw [hs]; nlinarith⟩, by rw [hs]; nlinarith, hflat⟩
    have hcont : ContinuousOn g (Ioo (50 : ℝ) 60 ×ˢ univ) := by
      refine Φ.symm.contMDiffOn.continuousOn.comp ((flatCoord 1 (-1)).symm.continuous.comp ?_
        ).continuousOn fun x hx => hroom (hOzR (hring x hx).1)
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    convert ((isPreconnected_Ioo (a := (50 : ℝ)) (b := 60)).prod
      isPreconnected_univ).image g hcont
    ext q
    constructor
    · rintro ⟨⟨⟨-, hq0⟩, -⟩, ⟨hqs, hqO⟩, hqC⟩
      set z := Φ q
      have e : Φ.symm z = q := Φ.left_inv' hqs
      rw [← e, h₂ z (hOzR hqO), mul_eq_zero, or_iff_right ha.ne'] at hq0
      have hfl : |flat 1 (-1) z| ≤ 50 :=
        (abs_flat_le_of_height_eq_zero hq0 (hqO.2.le.trans (by norm_num))).2
      have hρ : 2500 < z 1 ^ 2 + z 2 ^ 2 := by
        by_contra! hle
        exact hqC ⟨z, ⟨hfl.trans (by norm_num), hle⟩, e⟩
      rw [hbig z hρ] at hq0
      set c : ℂ := ⟨z 1, z 2⟩
      have hc : ‖c‖ ^ 2 = z 1 ^ 2 + z 2 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [c]; ring
      refine ⟨(‖c‖, c.arg), ⟨⟨?_, ?_⟩, trivial⟩, ?_⟩
      · nlinarith [norm_nonneg c]
      · nlinarith [norm_nonneg c, hqO.2]
      · show Φ.symm _ = q
        rw [← e]
        congr 1
        rw [Homeomorph.symm_apply_eq]
        ext i
        fin_cases i
        · simpa using hq0.symm
        · simp [c]
        · simp [c]
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hO', hρ, hfl⟩ := hring x hx
      set z := (flatCoord 1 (-1)).symm !₂[0, x.1 * cos x.2, x.1 * sin x.2]
      have hnC : Φ.symm z ∉ C := fun h => (hmemC z (hOzR hO') h).2.not_gt hρ
      refine ⟨⟨⟨isInteriorPoint_of_mem_flat_source (hsrc z (hOzR hO')), ?_⟩,
        fun hu => hu.elim (fun hs => disjoint_left.1 hS hs (mem_image_of_mem _ (hOzR hO')))
          fun hn => hnC (hN' hn)⟩, ⟨hsrc z (hOzR hO'), ?_⟩, hnC⟩
      · rw [h₂ z (hOzR hO'), hbig z hρ, hfl, mul_zero]
      · rw [mem_preimage, hright z (hOzR hO')]; exact hO'
  · -- a point of the disc is joined to the ring
    obtain ⟨hqX, z, hz, rfl⟩ := hq
    have hz0 : height 1 (-1) 0 z = 0 := by
      have h := hqX.1.2
      rw [h₂ z (hCzR hz), mul_eq_zero, or_iff_right ha.ne'] at h
      exact h
    obtain ⟨c, hc, hc0, hclev, hc1, hcne⟩ := exists_levelPath hz0 hz.2
    have hcR : ∀ τ ∈ Icc (0 : ℝ) 1, c τ ∈ bendRoom := fun τ hτ =>
      ⟨(abs_flat_le_of_height_eq_zero (hclev τ hτ).1 ((hclev τ hτ).2.trans (by norm_num))).2.trans
        (by norm_num), (hclev τ hτ).2.trans (by norm_num)⟩
    have hsub : (fun τ => Φ.symm (c τ)) '' Icc 0 1 ⊆ X₂ := by
      rintro _ ⟨τ, hτ, rfl⟩
      refine ⟨⟨isInteriorPoint_of_mem_flat_source (hsrc _ (hcR τ hτ)),
        by rw [h₂ _ (hcR τ hτ), (hclev τ hτ).1, mul_zero]⟩, fun hu => hu.elim
          (fun hs => disjoint_left.1 hS hs (mem_image_of_mem _ (hcR τ hτ))) fun hn => ?_⟩
      rcases hτ.1.eq_or_lt with rfl | hτ0
      · simp only [hc0] at hn
        exact hqX.2 (.inr hn)
      · obtain ⟨z', ⟨hz'n, hz'⟩, e⟩ := hN hn
        have hz'R : z' ∈ bendRoom := interior_subset (mem_interior_bendRoom (by linarith))
        have h := congrArg Φ e
        rw [hright z' hz'R, hright _ (hcR τ hτ)] at h
        subst h
        exact hz'.elim (hcne τ ⟨hτ0, hτ.2⟩).1 (hcne τ ⟨hτ0, hτ.2⟩).2
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    refine ⟨Φ.symm (c 1), (isPreconnected_Icc.image _ (Φ.symm.contMDiffOn.continuousOn.comp hc
      fun τ hτ => hroom (hcR τ hτ))).subset_connectedComponentIn
        ⟨0, left_mem_Icc.2 zero_le_one, by simp [hc0]⟩ hsub ⟨1, h1, rfl⟩, ⟨hsrc _ (hcR 1 h1), ?_⟩,
      fun h => ?_⟩
    · rw [mem_preimage, hright _ (hcR 1 h1)]
      exact ⟨(abs_flat_le_of_height_eq_zero (hclev 1 h1).1
        ((hclev 1 h1).2.trans (by norm_num))).2.trans_lt (by norm_num),
        by rw [hc1]; norm_num⟩
    · have := (hmemC _ (hcR 1 h1) h).2
      rw [hc1] at this
      norm_num at this

end Sutured.Moves

end
