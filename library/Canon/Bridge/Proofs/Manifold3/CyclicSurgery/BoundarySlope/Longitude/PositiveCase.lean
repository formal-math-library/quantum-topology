/-
Two halves with a handle bound the distance.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Assembly.Coordinates
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Assembly.Export
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.DoubledBandHom
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.DoubledStages
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.HalfSign
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.PositiveBand
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.PositiveHalves
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.StableLetter.SecondPiece
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.StableLetter.Setting
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.StableLetter.Strands
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.Step
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.SurfaceInjective
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.TubeSplitPieces
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.DoubledShift

/-!
# Halves with a handle

When the capped surface of some tube is injective, the split along that tube has the stable letter
of the band, the letters and bases of the halves, and the tower of a doubled surface kills any
slope at distance two or more, so that filling is not cyclic.  Otherwise both capped halves are
injective and the filling along the slope of the class is not cyclic.

## Main results

* `CyclicSurgery.Split.IsDoubled.not_isCyclic_filling_of_band`
* `Manifold3.CyclicSurgery.slopeDistance_le_one_of_handle`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology FundamentalGroup
open scoped Manifold ContDiff
open Surface Port.SurfaceWord Fin.NatCast
open Monoid (Coprod)
open CyclicSurgery.Compress
open Manifold3.CyclicSurgery.Tower

noncomputable section

namespace CyclicSurgery.Split

/-- A group mapped onto the free product of two copies of a closed surface group with a handle
is not commutative. -/
theorem exists_mul_ne_mul {g : ℕ} (hg : g ≠ 0) {B : Type} [Group B]
    {p : B →* Coprod (PresentedGroup {orientableWord g}) (PresentedGroup {orientableWord g})}
    (hp : Surjective p) : ∃ x y : B, x * y ≠ y * x := by
  classical
  let e : FreeGroup (Fin g × Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun _ => Multiplicative.ofAdd 1
  have he : ∀ r ∈ ({orientableWord g} : Set (FreeGroup (Fin g × Fin 2))), e r = 1 := by
    rintro _ rfl
    exact MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker e
      (SurfaceDegree.orientableWord_mem_commutator g))
  let ab : PresentedGroup {orientableWord g} →* Multiplicative ℤ := PresentedGroup.toGroup he
  let perm : Fin 2 → Equiv.Perm (Fin 3) := ![Equiv.swap 0 1, Equiv.swap 1 2]
  let F := Coprod.lift ((zpowersHom (Equiv.Perm (Fin 3)) (perm 0)).comp ab)
    ((zpowersHom (Equiv.Perm (Fin 3)) (perm 1)).comp ab)
  let z : PresentedGroup {orientableWord g} := PresentedGroup.of (⟨0, Nat.pos_of_ne_zero hg⟩, 0)
  obtain ⟨x, hx⟩ := hp (Coprod.inl z)
  obtain ⟨y, hy⟩ := hp (Coprod.inr z)
  refine ⟨x, y, fun h => ?_⟩
  have h' := congrArg (fun w => F (p w)) h
  simp [hx, hy, F, z, ab, perm, PresentedGroup.toGroup.of] at h'
  revert h'
  decide

/-- A product along strands with the strands moved by elements that pass the letter. -/
theorem strandWord_eq_conj_telescope {G : Type*} [Group G] {t : G} {A B s s' : ℕ → G} (n : ℕ)
    (hs : ∀ k < n, s' k = (A (k + 1))⁻¹ * s k * B k) (hAB : ∀ k, t * A k = B k * t) :
    strandWord s (fun _ => t) n = B n * strandWord s' (fun _ => t) n * (B 0)⁻¹ := by
  induction n with
  | zero => simp [strandWord]
  | succ n ih =>
    show t * s n * strandWord s (fun _ => t) n = B (n + 1) * (t * s' n * _) * (B 0)⁻¹
    rw [ih fun k hk => hs k (by omega), hs n n.lt_succ_self,
      show B (n + 1) = t * A (n + 1) * t⁻¹ by rw [hAB]; group]
    group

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
  (H : P.DoubledHalves)

include hM hirr C hvol hr hrank hφ h hsmall in
/-- **A band.** When the capped surface along a tube is injective and has sections, the fillings
at distance two or more from the slope are not cyclic. -/
theorem IsDoubled.not_isCyclic_filling_of_band (hg : H.genus ≠ 0) (hn : 2 ≤ P.num) {i : ℕ}
    (hi : i < P.num)
    (hstage : ∀ [PathConnectedSpace (P.tubeSplit (odd_two_mul_add_one i) hn).surface]
      (x : (P.tubeSplit (odd_two_mul_add_one i) hn).surface),
      ((P.tubeSplit (odd_two_mul_add_one i) hn).circleKernel
          (Set.inclusion (inter_subset_left :
            (P.tubeSplit (odd_two_mul_add_one i) hn).surface ⊆ _) x) univ).comap
          ((P.tubeSplit (odd_two_mul_add_one i) hn).surfaceHomOne x) ≤
        (P.tubeSplit (odd_two_mul_add_one i) hn).circleKernel x univ ∧
      HasSections (QuotientGroup.mk' ((P.tubeSplit (odd_two_mul_add_one i) hn).circleKernel
          (Set.inclusion (inter_subset_left :
            (P.tubeSplit (odd_two_mul_add_one i) hn).surface ⊆ _) x) univ))
        fun j : Fin (P.tubeSplit (odd_two_mul_add_one i) hn).num =>
          (P.tubeSplit (odd_two_mul_add_one i) hn).pieceLoop x j)
    {a b : ℤ} (hab : IsCoprime a b) (hb : 2 ≤ b.natAbs) {W : Type} [TopologicalSpace W]
    (hW : Manifold3.IsDehnFilling M (fun _ : Unit => range P.torus)
      (fun _ u => P.torus (u ^ a, u ^ b)) W) :
    ∃ w : W, ¬ IsCyclic (FundamentalGroup W w) := by
  obtain ⟨m, hm⟩ : ∃ m, P.num = m + 1 := ⟨P.num - 1, by omega⟩
  lift i to Fin (m + 1) using hm ▸ hi
  obtain ⟨δ, hδ⟩ := H.exists_coherentBasis
    (Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM) h.range_torus h.flat hm true
  have hMt : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.IsTopologicalManifold.of_chartedSpace
  have : LocallyPathConnectedSpace M := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hl : Odd (2 * (i : ℕ) + 1) := odd_two_mul_add_one _
  let S := P.tubeSplit hl hn
  have hconn := h.isPathConnected_tubedAt (2 * (i : ℕ) + 1)
  have : PathConnectedSpace S.surface := isPathConnected_iff_pathConnectedSpace.1
    (P.isPathConnected_tubeSplit_surface hl hn hconn)
  let x₀ : S.surface := S.circleMap 0 1
  have hx₀ : (x₀ : M) ∈ range P.torus := P.range_tubeSplit_torus hl hn ▸ ⟨_, rfl⟩
  obtain ⟨hx₀A, u₀, k₀, hk₀, hxk⟩ := IsBandSplit.mem_tubedAt_of_mem_torus x₀.2 hx₀
  -- the letters
  obtain ⟨U, _, idx, hJ, hidx, hmod, hpair, hadj, hone, hdef, hlet, hrange, hstrand, hcirc⟩ :=
    h.exists_bandHom hM T C hvol hr hrank hφ hsmall hl hn x₀
  obtain ⟨hcap, hsec⟩ := hstage x₀
  have hinj : Injective hJ := S.injective_surfaceLettersHom x₀ hidx hmod hpair hJ hdef hlet hcirc
    hcap hsec
  -- the stable letter and the bases
  obtain ⟨K, -, hD, hKE, -, -, -⟩ := h.exists_isBandSplit
  have hS : IsPathConnected K.surface := hKE ▸ h.isPathConnected
  have hKinj : Canon.IsPi1Injective K.surface := hKE ▸ h.isPi1Injective
  obtain ⟨s, τm, τp, jm, jp, θ, hconj, hm', hp', hjm, hjp, -, -, hml, hpl', hθ, hinj', hlift⟩ :=
    hD.exists_stableLetter hx₀ hMt hKinj hS hconn
  obtain ⟨e₀, y, e, pr, q, hpr, he, htrue, hfalse⟩ :=
    hD.exists_halfBases H hS hKinj s hm δ hδ
  obtain ⟨hx, θB, p, jb, σl, hθB, hker, hpl, hpr', hjbT, hjbF, hσ, -, hnone, hsome, hpath⟩ :=
    H.exists_doubledData y hm e δ (fun j f hf => (htrue j f hf).1) hfalse i hn x₀ hk₀ hxk idx hidx
      hmod hadj hone hJ hdef hrange hcirc hinj
  -- the copies in the data are the two levels
  have hlink : ∀ b, ∃ w, ∀ d, hJ (jb b (e₀ d)) = hJ w * cond b jp jm d * (hJ w)⁻¹ := by
    intro b
    obtain ⟨q', hq'⟩ := hpath b
    have key : ∀ {ε : ℝ}, ε = -1 ∨ ε = 1 → (∀ z, K.collar (pr b z, ε) = R (z : M)) →
        ∀ (τs : Path.Homotopic.Quotient (x₀ : M) (K.collar (s, ε))),
        IsTubed K R (P.tubedAt (2 * (i : ℕ) + 1)) τs →
        ∀ jj : FundamentalGroup K.surface s →*
          FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀),
        (∀ d, S.pieceHomOne x₀ (jj d) =
          FundamentalGroup.fromPath ((τs.trans (levelClass K ε d.toPath)).trans τs.symm)) →
        ∃ w, ∀ d, hJ (jb b (e₀ d)) = hJ w * jj d * (hJ w)⁻¹ := fun hε hpr τs hτ jj hjj => by
      obtain ⟨u, hu, hu'⟩ := hD.exists_conj_levelClass hx₀
        (ι := H.halfIncl b (2 * (i : ℕ) + 1)) (fun _ => rfl) hx hε (pr b) hpr (q b) q' hτ
      rw [IsBandSplit.loopsIn_tubedAt_eq hx₀] at hu
      obtain ⟨z, hz, rfl⟩ := hu
      obtain ⟨w, rfl⟩ : z ∈ hJ.range := hrange ▸ hz
      refine ⟨w⁻¹, fun d => hinj' ?_⟩
      rw [map_mul, map_mul, map_inv, map_inv, inv_inv, hq', hu', hjj]
      have ed : fundamentalGroupMulEquivOfPath (q b)
          (FundamentalGroup.map (pr b) (y b) ((e b).symm (e₀ d))) = d := e₀.injective (by
        rw [← he, MulEquiv.apply_symm_apply])
      rw [ed]
      rfl
    cases b
    · exact key (.inl rfl) (hpr false) _ hm' jm hjm
    · exact key (.inr rfl) (hpr true) _ hp' jp hjp
  choose wJ hwJ using hlink
  -- the strands
  obtain ⟨c, st, B₀, hB₀, hcn, hrep, hst, hsj, hlast, hper⟩ :=
    hD.exists_strands hx₀ hm' hp' hS hconn hinj' hjm hjp
  rw [hm] at hcn hst hlast hper hrep hsj
  let c' : ℕ → FundamentalGroup K.surface s := fun k =>
    e₀.symm (peripheralWord H.genus m (i + 1 + (k : Fin (m + 1))) ^ (δ : ℤ))
  have hc'n : c' (m + 1) = c' 0 := by simp [c']
  have hconjc : ∀ k ≤ m + 1, ∃ d, d * c' k * d⁻¹ = c k := by
    have key : ∀ k, 1 ≤ k → k ≤ m + 1 → ∃ d, d * c' k * d⁻¹ = c k := by
      intro k h1 h2
      let j : Fin (m + 1) := i + (k : Fin (m + 1))
      have hj : P.circle (2 * (j : ℕ) + 2) = P.circle (2 * k + (2 * (i : ℕ) + 1) + 1) := by
        refine P.circle_eq_of_modEq ?_
        have hmodEq : (j : ℕ) ≡ (i : ℕ) + k [MOD m + 1] := by
          simp [j, Fin.val_add, Nat.ModEq, Fin.val_natCast]
        rw [hm]
        have := (hmodEq.mul_left' 2).add_right 2
        rwa [show 2 * ((i : ℕ) + k) + 2 = 2 * k + (2 * (i : ℕ) + 1) + 1 by ring] at this
      have hmem : ∀ u, P.circle (2 * (j : ℕ) + 2) u ∈ H.half false := fun u => by
        have h := H.circle_mem (2 * (j : ℕ) + 2) u
        rwa [decide_eq_false (by simp [parity_simps])] at h
      let g : C(Circle, H.half false) :=
        ⟨fun u => ⟨_, hmem u⟩, (P.circle _).continuous.subtype_mk _⟩
      have hw := ((hfalse j g fun _ => rfl).map (pr false))
      rw [← representsLoop_mulEquivOfPath_iff (q false),
        show fundamentalGroupMulEquivOfPath (q false)
          (FundamentalGroup.map (pr false) (y false)
            ((e false).symm (peripheralWord H.genus m (j + 1) ^ (δ : ℤ)))) = c' k from
        e₀.injective (by
          rw [← he, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
          simp only [j, add_right_comm])] at hw
      exact isConj_iff.1 (hw.isConj (hrep k h1 h2 _ fun u => by
        rw [← hj]
        exact hpr false (g u)))
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | h1
    · obtain ⟨d, hd⟩ := key (m + 1) (by omega) le_rfl
      exact ⟨d, by rw [← hc'n, ← hcn, hd]⟩
    · exact key k h1 hk
  choose! d hd using hconjc
  let d' : ℕ → FundamentalGroup K.surface s := fun k => if k = m + 1 then d 0 else d k
  have hd' : ∀ k ≤ m + 1, d' k * c' k * (d' k)⁻¹ = c k := fun k hk => by
    simp only [d']
    split_ifs with h
    · rw [h, hc'n, hcn, hd 0 (by omega)]
    · exact hd k hk
  have hstJ : ∀ k, k < m + 1 → st k ∈ hJ.range := fun k hk => by
    by_cases h : k < m
    · obtain ⟨a', ha', b', hb', e', -⟩ := hsj k (by omega)
      rw [e']
      exact mul_mem (mul_mem (hrange ▸ ha') (hstrand k)) (inv_mem (hrange ▸ hb'))
    · obtain rfl : k = m := by omega
      simpa [hrange] using hlast
  have hs'' : ∀ k, ∃ u, k < m + 1 → hJ u = (jm (d' (k + 1)))⁻¹ * st k * jp (d' k) := fun k => by
    by_cases hk : k < m + 1
    · obtain ⟨u, hu⟩ := mul_mem (mul_mem (inv_mem (hrange ▸ hml ⟨d' (k + 1), rfl⟩)) (hstJ k hk))
        (hrange ▸ hpl' ⟨d' k, rfl⟩ : jp (d' k) ∈ hJ.range)
      exact ⟨u, fun _ => hu⟩
    · exact ⟨1, fun h => absurd h hk⟩
  choose sJ hsJ using hs''
  -- the periods
  let t := crossClass K τm τp
  let v := (S.pieceHomOne x₀ B₀)⁻¹ * S.pieceHomOne x₀ (jp (d' 0))
  have hrel : ∀ g, t * S.pieceHomOne x₀ (jm g) = S.pieceHomOne x₀ (jp g) * t := fun g => by
    rw [hconj ⟨jm g, g, rfl⟩, hθ]
  have hword : Manifold3.CyclicSurgery.Tower.strandWord
      (fun j => S.pieceHomOne x₀ (st j)) (fun _ => t) (m + 1) =
      S.pieceHomOne x₀ (jp (d' 0)) * Manifold3.CyclicSurgery.Tower.strandWord
        (fun j => S.pieceHomOne x₀ (hJ (sJ j))) (fun _ => t) (m + 1) *
        (S.pieceHomOne x₀ (jp (d' 0)))⁻¹ := by
    have h := strandWord_eq_conj_telescope (t := t)
      (A := fun k => S.pieceHomOne x₀ (jm (d' k))) (B := fun k => S.pieceHomOne x₀ (jp (d' k)))
      (s := fun j => S.pieceHomOne x₀ (st j))
      (s' := fun j => S.pieceHomOne x₀ (hJ (sJ j))) (m + 1)
      (fun k hk => by rw [hsJ k hk, map_mul, map_mul, map_inv]) fun k => hrel (d' k)
    simpa [d'] using h
  have hperiod : ∀ u w : ℤ, S.periodHom x₀ (.ofAdd (u, w)) =
      v * (Manifold3.CyclicSurgery.Tower.strandWord
        (fun j => S.pieceHomOne x₀ (hJ (sJ j))) (fun _ => t) (m + 1) ^ w *
          S.pieceHomOne x₀ (jp (c' 0)) ^ u) * v⁻¹ := fun u w => by
    have h := hper u w
    rw [hword, conj_zpow, show S.pieceHomOne x₀ (jp (c 0)) =
        S.pieceHomOne x₀ (jp (d' 0)) * S.pieceHomOne x₀ (jp (c' 0)) *
          (S.pieceHomOne x₀ (jp (d' 0)))⁻¹ by
      rw [← hd' 0 (by omega)]; simp only [map_mul, map_inv], conj_zpow] at h
    calc S.periodHom x₀ (.ofAdd (u, w)) = (S.pieceHomOne x₀ B₀)⁻¹ * (S.pieceHomOne x₀ B₀ *
          S.periodHom x₀ (.ofAdd (u, w)) * (S.pieceHomOne x₀ B₀)⁻¹) * S.pieceHomOne x₀ B₀ := by
            group
      _ = _ := by rw [h]; simp only [v]; group
  -- the filling
  obtain ⟨Ψ', hΨ', hΨh⟩ := P.exists_tubeSplit_torus hl hn
  have hW' : Manifold3.IsDehnFilling M (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u ^ a, u ^ b)) W := by
    refine Manifold3.IsDehnFilling.monomial_of_homotopic
      (S.isOpenEmbedding_collar.isEmbedding.comp (isEmbedding_prodMkLeft 0)) hab
      (δ := (Ψ'.symm : C(Circle × Circle, Circle × Circle)).comp
        ⟨fun u : Circle => (u ^ a, u ^ b), by fun_prop⟩) (.inl ?_) ?_
    · have hsymm : (Ψ'.symm : C(Circle × Circle, Circle × Circle)).Homotopic (.id _) := by
        have h := (ContinuousMap.Homotopic.refl
          (Ψ'.symm : C(Circle × Circle, Circle × Circle))).comp hΨh
        rw [ContinuousMap.comp_id, Homeomorph.symm_comp_toContinuousMap] at h
        exact h.symm
      simpa using hsymm.comp (ContinuousMap.Homotopic.refl
        (⟨fun u : Circle => (u ^ a, u ^ b), by fun_prop⟩ : C(Circle, Circle × Circle)))
    · rw [P.range_tubeSplit_torus hl hn]
      simpa [hΨ', S] using hW
  obtain ⟨jW, gW, hgW⟩ := Manifold3.IsDehnFilling.exists_gluing hW'
  obtain ⟨o⟩ := id hM
  obtain ⟨x, z, hxz⟩ := exists_mul_ne_mul hg (surjective_doubled
    (PresentedGroup.mk_surjective {orientableWord H.genus}) hpl hpr')
  refine ⟨jW x₀, S.not_isCyclic_filling_of_doubled x₀ (jm := jm) (jp := jp) (φ := θ)
    (hconj := hconj) o.toOther hirr
    (by
      rw [P.range_tubeSplit_torus hl hn, h.range_torus, TopManifold.boundary_eq_modelBoundary,
        ← Canon.manifoldBoundary_eq_boundary])
    hab (P.isPathConnected_tubeSplit_pieceOne hl hn h.isPathConnected_pieceOne)
    (P.isPathConnected_tubeSplit_pieceTwo hl hn h.isPathConnected_pieceTwo)
    (P.tubeSplit_flat hl hn h.range_torus h.flat) hW' hgW hlift hθ hml hpl'
    (hD.pieceHomTwo_range_le hx₀ hS hconn hm' hp') hJ hinj hrange hstrand e₀ jb wJ hwJ
    c' sJ (n := m + 1) (fun k hk => ?_) (e := 1) (.inl rfl) (v := v) ?_ ?_ ?_ ?_
    (by omega) hxz⟩
  · have h := hst k hk
    rw [← hd' k hk.le, ← hd' (k + 1) hk] at h
    simp only [map_mul, map_inv] at h
    rw [hsJ k hk]
    calc _ = (jm (d' (k + 1)))⁻¹ * (st k * (jp (d' k) * jp (c' k) * (jp (d' k))⁻¹) * (st k)⁻¹) *
          jm (d' (k + 1)) := by group
      _ = _ := by rw [h]; group
  · refine mul_mem (inv_mem ?_) ?_ <;> refine Subgroup.mem_sup_left ?_ <;>
      rw [MonoidHom.range_comp]
    · exact Subgroup.mem_map_of_mem _ (hrange ▸ hB₀)
    · exact Subgroup.mem_map_of_mem _ (hrange ▸ hpl' ⟨_, rfl⟩)
  · simpa using hperiod 0 1
  · simpa using hperiod 1 0
  · intro s' hs' k hk
    refine exists_injective_doubled_shift hθB hker hpl hpr' (Nat.one_le_iff_ne_zero.2 hg) jb
      hjbT hjbF hσ hnone hsome (i + 1) δ (c := fun k => e₀ (c' k)) (fun k => ?_) s' hs' hb hk
    simp [c']

end CyclicSurgery.Split

namespace Manifold3.CyclicSurgery

open _root_.CyclicSurgery (Split collarBand HasNoSmallSeparating)

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **Halves with a handle.** When small separating surfaces are boundary parallel and the halves
have a handle, two cyclic fillings, one along the slope, are at
distance at most one. -/
theorem slopeDistance_le_one_of_handle (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : IsIrreducible M) (T : BoundaryTori M 1)
    (hrank : ∀ a b : FundamentalGroup M (T.torus 0 (1, 1)), ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      a ^ m * b ^ n ∈ commutator (FundamentalGroup M (T.torus 0 (1, 1))))
    (C : Hyperbolic.CompleteStructure ((𝓡∂ 3).interior M)) (hvol : C.volume < ⊤)
    {r₁ r₂ : ℤ × ℤ} (h₁ : IsCoprime r₁.1 r₁.2) (h₂ : IsCoprime r₂.1 r₂.2)
    {W₁ W₂ : Type} [TopologicalSpace W₁] [TopologicalSpace W₂]
    (hW₁ : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₁.1 r₁.2) W₁)
    (hW₂ : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₂.1 r₂.2) W₂)
    (x₁ : W₁) [IsCyclic (FundamentalGroup W₁ x₁)] (x₂ : W₂) [IsCyclic (FundamentalGroup W₂ x₂)]
    {φ : FundamentalGroup M (T.torus 0 (1, 1)) →* Multiplicative ℤ} (hφ : Surjective φ)
    {E : Canon.TwoSidedCut M} {f : C(M, Circle)} {R : C(M, M)}
    {Ψ : Circle × Circle ≃ₜ Circle × Circle} {P : Split M} (H : P.DoubledHalves)
    (hP : P.IsDoubled ⟨T.torus 0, (T.isEmbedding 0).continuous⟩ r₁ φ E f R Ψ) (hn : 2 ≤ P.num)
    (hH : ∀ b, ∃ s : ℝ, H.half b = R ⁻¹' collarBand E {s}) (hg : H.genus ≠ 0)
    (hsmall : HasNoSmallSeparating (T.torus 0) r₁ P.num) :
    slopeDistance r₁ r₂ ≤ 1 := by
  have hne : (range P.torus).Nonempty := range_nonempty _
  obtain ⟨a, b, hab, hb, hfill₁, hfill₂⟩ :=
    exists_fillings_of_coordinates P (τ := T.torus 0) hP.torus_eq h₁ h₂ hP.coordinates hW₁ hW₂
  by_contra hd
  have hb2 : 2 ≤ b.natAbs := by omega
  rcases hP.exists_stages hM T C hvol h₁ hrank hφ hsmall H hH
    (fun L hL i hi hiL hroom hinj hn' => H.injectiveAt_insert
      (Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM) hP.range_torus
      hP.isPathConnected_pieceOne hP.flat hL hi hiL hroom hinj hn') hg hn with
    ⟨i, hi, hstage⟩ | hinj
  · obtain ⟨w, hw⟩ := hP.not_isCyclic_filling_of_band hM hirr T C hvol h₁ hrank hφ hsmall H
      hg hn hi hstage hab hb2 hfill₂
    exact hw (isCyclic_filling hne hfill₂ x₂ w)
  · exact hP.not_isCyclic_filling_of_injectiveAt H hg hn hinj hfill₁
      (isCyclic_filling hne hfill₁ x₁)

end Manifold3.CyclicSurgery

end
