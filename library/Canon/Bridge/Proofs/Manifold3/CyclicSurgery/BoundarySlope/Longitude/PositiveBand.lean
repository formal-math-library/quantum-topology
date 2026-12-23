/-
A band of two halves makes the filling off the slope not cyclic.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.DoubledData
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.Extension
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.HalfBases
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.StableLetter.Bands
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Extension.SurfaceInBand
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Extension.TubesRange
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Doubled

/-!
# The filling across a band of two halves

Along a tube with injective capped surface the group of the new surface is that of two halves
joined along one circle with a letter for each other strand, and it holds the two copies of the
group of the surface of the class.  The tower of these data is a homomorphism that keeps closed
surface groups and a value of the stable letter at which the slope dies, so the filling is not
cyclic.

## Main results

* `CyclicSurgery.IsBandSplit.exists_conj_levelClass`: the loops of a half as a copy.
* `CyclicSurgery.Split.not_isCyclic_filling_of_doubled`: the filling from the tower.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology FundamentalGroup
open scoped Manifold ContDiff unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open Monoid (Coprod)
open CyclicSurgery.Compress
open Manifold3.CyclicSurgery (Tower.strandWord)

noncomputable section

namespace CyclicSurgery

/-- A product along strands in conjugates. -/
theorem strandWord_eq_conj {G : Type*} [Group G] {s s' : ℕ → G} {t t' u : G}
    (h : ∀ j, t * s j = u * (t' * s' j) * u⁻¹) :
    ∀ n, Tower.strandWord s (fun _ => t) n = u * Tower.strandWord s' (fun _ => t') n * u⁻¹
  | 0 => by simp [Manifold3.CyclicSurgery.Tower.strandWord]
  | n + 1 => by
    show t * s n * Tower.strandWord s (fun _ => t) n = u * (t' * s' n * _) * u⁻¹
    rw [strandWord_eq_conj h n, h n]
    group

namespace IsBandSplit

variable {M : Type} [TopologicalSpace M] {P : Split M} {C : Canon.TwoSidedCut M} {R : C(M, M)}
  (hD : IsBandSplit P C R) {l : ℕ} {x₀ : M} (hxT : x₀ ∈ range P.torus)

include hD hxT in
/-- **The loops of a half as a copy.** Carried to the base point along the tubed surface, the
loops of a set over a level are those of the copy of the surface there, conjugated by one loop
of the tubed surface. -/
theorem exists_conj_levelClass {A : Set M} {ι : C(A, P.tubedAt l)} (hι : ∀ z, (ι z : M) = z)
    (hx : x₀ ∈ P.tubedAt l) {ε : ℝ} (hε : ε = -1 ∨ ε = 1) (pr : C(A, C.surface))
    (hpr : ∀ z, C.collar (pr z, ε) = R (z : M)) {y : A} {s : C.surface} (q₀ : Path (pr y) s)
    (q : Path (ι y) ⟨x₀, hx⟩) {τs : Quotient x₀ (C.collar (s, ε))}
    (hσ : IsTubed C R (P.tubedAt l) τs) :
    ∃ u ∈ loopsIn hx, ∀ w : FundamentalGroup A y,
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(P.tubedAt l, M)) ⟨x₀, hx⟩
          (fundamentalGroupMulEquivOfPath q (FundamentalGroup.map ι y w)) =
        u⁻¹ * closeUp τs (levelClass C ε
          (fundamentalGroupMulEquivOfPath q₀ (FundamentalGroup.map pr y w)).toPath) τs * u := by
  have hR0 : R x₀ = x₀ := by
    obtain ⟨z, rfl⟩ := hxT
    exact hD.map_torus z
  let q' : Path x₀ (ι y : M) := (q.map continuous_subtype_val).symm
  have hy : C.collar (pr y, ε) = R (ι y : M) := by rw [hι, hpr]
  let η : Path x₀ (C.collar (pr y, ε)) := (q'.map R.continuous).cast hR0.symm hy
  have hη : IsTubed C R (P.tubedAt l) (qmk η) :=
    ⟨_, q', η, fun t => (q.symm t).2, fun _ => rfl, rfl⟩
  let τ' := (qmk η).trans (levelClass C ε (qmk q₀))
  refine ⟨closeUp τ' (.refl _) τs, ?_, fun w => ?_⟩
  · rw [closeUp, Path.Homotopic.Quotient.trans_refl]
    exact hD.mem_loopsIn_of_isTubed hx hxT hε (hD.isTubed_trans hε hη _) hσ
  induction w using Path.Homotopic.Quotient.ind with | mk p => ?_
  have e := hD.qmk_eq_of_map hxT ((q'.trans ((p.map ι.continuous).map continuous_subtype_val)).trans
      q'.symm)
    ((η.trans (((p.map pr.continuous).prod (Path.refl ε)).map
      C.isOpenEmbedding.continuous)).trans η.symm) fun t => by
      simp only [η, Path.trans_apply, Path.symm_apply, Path.cast_coe, Path.map_coe,
        Function.comp_apply]
      split_ifs <;> first | rfl | exact (hpr _).trans (congrArg R (hι _)).symm
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at e
  have hleft : FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(P.tubedAt l, M))
        ⟨x₀, hx⟩ (fundamentalGroupMulEquivOfPath q (FundamentalGroup.map ι y
          (FundamentalGroup.fromPath (qmk p)))) =
      closeUp (qmk q') (qmk ((p.map ι.continuous).map continuous_subtype_val)) (qmk q') := by
    have hq : (qmk q').symm = qmk (q.map continuous_subtype_val) := by
      rw [← Path.Homotopic.Quotient.mk_symm]
      exact congrArg qmk (Path.symm_symm _)
    show qmk ((q.symm.trans ((p.map ι.continuous).trans q)).map continuous_subtype_val) = _
    rw [closeUp, hq, Path.map_trans, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans]
    exact (Path.Homotopic.Quotient.trans_assoc (qmk q') _ _).symm
  have hright : closeUp τs (levelClass C ε (fundamentalGroupMulEquivOfPath q₀
        (FundamentalGroup.map pr y (FundamentalGroup.fromPath (qmk p)))).toPath) τs =
      closeUp τs (((levelClass C ε (qmk q₀)).symm.trans (levelClass C ε
        (qmk (p.map pr.continuous)))).trans (levelClass C ε (qmk q₀))) τs := by
    rw [fundamentalGroupMulEquivOfPath_apply, ← levelClass_symm, ← levelClass_trans,
      ← levelClass_trans]
    refine congrArg (fun z => closeUp τs (levelClass C ε z) τs) ?_
    exact (Path.Homotopic.Quotient.trans_assoc _ _ _).symm
  refine hleft.trans (Eq.trans ?_ (congrArg (fun z => _ * z * _) hright.symm))
  refine (congrArg FundamentalGroup.fromPath e.symm).trans ?_
  rw [closeUp_inv, closeUp_mul, closeUp_mul]
  have hc : ∀ {z : M} (X : Quotient (C.collar (pr y, ε)) z),
      (levelClass C ε (qmk q₀)).trans ((levelClass C ε (qmk q₀)).symm.trans X) = X := fun X => by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  have hrefl : ∀ z : M, (Path.Homotopic.Quotient.refl z).symm = Path.Homotopic.Quotient.refl z :=
    fun z => by rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm,
      Path.refl_symm]
  simp only [closeUp, τ', hrefl, symm_trans', Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.refl_trans, hc]
  rfl

end IsBandSplit

namespace Split

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] (S : Split M)
  [PathConnectedSpace S.surface] (x₀ : S.surface) {B U D D₀ : Type} [Group B] [Group D] [Group D₀]
  {jm jp : D₀ →* FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀)}
  {φ : jm.range ≃* jp.range} {t : FundamentalGroup M (x₀ : M)}
  {hconj : ∀ a : jm.range, t * S.pieceHomOne x₀ a = S.pieceHomOne x₀ (φ a : _) * t}

/-- **The filling from the tower.** Let the group of the surface be `B * F(U)` and hold, up to
conjugation by it, two copies of a group, and let the second period be conjugate to a product
along strands with the stable letter and the first to a circle in the copy above.  A tower of
these data keeps closed surface groups and kills the slope, so the filling is not cyclic. -/
theorem not_isCyclic_filling_of_doubled {W : Type} [TopologicalSpace W] {a b : ℤ} {j : M → W}
    {g : Unit → Metric.closedBall (0 : ℂ) 1 × Circle → W} (o : Canon.ManifoldOrientation (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hbd : range S.torus ⊆ Canon.manifoldBoundary 3 M)
    (hab : IsCoprime a b)
    (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
    (hW : Manifold3.IsDehnFilling M (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u ^ a, u ^ b)) W)
    (hg : Manifold3.IsDehnFillingGluing j g (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u ^ a, u ^ b)))
    (hlift : Bijective (HNNExtension.lift (S.pieceHomOne x₀) t hconj))
    (hφ : ∀ d, φ ⟨jm d, d, rfl⟩ = ⟨jp d, d, rfl⟩)
    (hm : jm.range ≤ (S.surfaceHomOne x₀).range) (hp : jp.range ≤ (S.surfaceHomOne x₀).range)
    (hP : (S.pieceHomTwo x₀).range ≤
      (S.surfaceHomOne x₀).range.map (S.pieceHomOne x₀) ⊔ Subgroup.zpowers t)
    (h : Coprod B (FreeGroup U) →*
      FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀))
    (hh : Injective h) (hrange : h.range = (S.surfaceHomOne x₀).range)
    (hstrand : ∀ j, S.strandOne x₀ j ∈ h.range)
    (θ₀ : D₀ ≃* D) (jb : Bool → D →* Coprod B (FreeGroup U)) (w : Bool → Coprod B (FreeGroup U))
    (hlink : ∀ b d, h (jb b (θ₀ d)) = h (w b) * cond b jp jm d * (h (w b))⁻¹)
    {n : ℕ} (c : ℕ → D₀) (sJ : ℕ → Coprod B (FreeGroup U))
    (hs : ∀ i < n, h (sJ i) * jp (c i) * (h (sJ i))⁻¹ = jm (c (i + 1)))
    {e : ℤ} (he : e = 1 ∨ e = -1) {v : FundamentalGroup M (x₀ : M)}
    (hv : v ∈ ((S.pieceHomOne x₀).comp h).range ⊔ Subgroup.zpowers t)
    (h01 : S.periodHom x₀ (.ofAdd (0, 1)) =
      v * Tower.strandWord (fun i => S.pieceHomOne x₀ (h (sJ i))) (fun _ => t) n * v⁻¹)
    (h10 : S.periodHom x₀ (.ofAdd (1, 0)) = v * S.pieceHomOne x₀ (jp (c 0)) ^ e * v⁻¹)
    (htower : ∀ s : ℕ → Coprod B (FreeGroup U),
      (∀ i < n, s i * jb true (θ₀ (c i)) * (s i)⁻¹ = jb false (θ₀ (c (i + 1)))) →
        ∀ k : ℤ, IsCoprime k (b.natAbs : ℤ) →
          ∃ (V : Type) (_ : Group V) (ψ : Coprod B (FreeGroup U) →* V) (T : V),
            (∀ d, T * ψ (jb false d) * T⁻¹ = ψ (jb true d)) ∧
            Tower.strandWord (fun i => ψ (s i)) (fun _ => T) n ^ b.natAbs *
              ψ (jb true (θ₀ (c 0))) ^ k = 1 ∧
            Injective (ψ.comp Coprod.inl))
    (hb : b ≠ 0) {x y : B} (hxy : x * y ≠ y * x) :
    ¬ IsCyclic (FundamentalGroup W (j x₀)) := by
  have hcopy : ∀ b' d, cond b' jp jm d = h ((w b')⁻¹ * jb b' (θ₀ d) * w b') := fun b' d => by
    rw [map_mul, map_mul, map_inv, hlink]
    group
  let s' : ℕ → Coprod B (FreeGroup U) := fun i => w false * sJ i * (w true)⁻¹
  have hs' : ∀ i < n, s' i * jb true (θ₀ (c i)) * (s' i)⁻¹ = jb false (θ₀ (c (i + 1))) :=
    fun i hi => by
    apply hh
    rw [map_mul, map_mul, map_inv, hlink, hlink, map_mul, map_mul, map_inv]
    simp only [cond_true, cond_false, ← hs i hi]
    group
  obtain ⟨V, _, ψ, T', hT', hword, hψ⟩ := htower s' hs' (e * b.sign * a) (by
    have h1 : IsCoprime (e * b.sign) (b.natAbs : ℤ) := by
      rcases he with rfl | rfl <;> rcases hb.lt_or_gt with hb' | hb' <;>
        simp [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, hb', isCoprime_one_left,
          isCoprime_one_left.neg_left]
    refine h1.mul_left ?_
    rw [Int.natCast_natAbs]
    rcases abs_choice b with h | h <;> rw [h]
    exacts [hab, hab.neg_right])
  -- the value of the stable letter between the copies
  set T : V := (ψ (w true))⁻¹ * T' * ψ (w false)
  set H := ((S.pieceHomOne x₀).comp h).range ⊔ Subgroup.zpowers t
  have hz : ∀ u, S.pieceHomOne x₀ (h u) ∈ H := fun u => Subgroup.mem_sup_left ⟨u, rfl⟩
  have htH : t ∈ H := Subgroup.mem_sup_right (Subgroup.mem_zpowers t)
  let X : H := Tower.strandWord (fun i => ⟨S.pieceHomOne x₀ (h (sJ i)), hz _⟩)
    (fun _ => ⟨t, htH⟩) n
  have hX : (X : FundamentalGroup M (x₀ : M)) =
      Tower.strandWord (fun i => S.pieceHomOne x₀ (h (sJ i))) (fun _ => t) n :=
    map_strandWord_of_eq H.subtype n (fun _ _ => rfl) fun _ _ => rfl
  let c' := (w true)⁻¹ * jb true (θ₀ (c 0)) * w true
  let Y : H := ⟨S.pieceHomOne x₀ (h c'), hz _⟩
  have hY : h c' = jp (c 0) := (hcopy true (c 0)).symm
  have hper : S.periodHom x₀ (.ofAdd (a, b)) ^ b.sign =
      v * ((X : FundamentalGroup M (x₀ : M)) ^ b.natAbs * (Y : FundamentalGroup M (x₀ : M)) ^
        (e * b.sign * a)) * v⁻¹ := by
    have hsplit : S.periodHom x₀ (.ofAdd (a, b)) ^ b.sign =
        S.periodHom x₀ (.ofAdd (0, 1)) ^ b.natAbs *
          S.periodHom x₀ (.ofAdd (1, 0)) ^ (b.sign * a) := by
      rw [← map_pow (S.periodHom x₀), ← map_zpow (S.periodHom x₀), ← map_zpow (S.periodHom x₀),
        ← map_mul]
      congr 1
      apply Multiplicative.toAdd.injective
      simp [mul_comm]
    rw [hsplit, h01, h10, ← hX, show ((Y : H) : FundamentalGroup M (x₀ : M)) =
      S.pieceHomOne x₀ (jp (c 0)) from congrArg _ hY, conj_pow, conj_zpow, ← zpow_mul,
      mul_assoc e]
    group
  have hmem : S.periodHom x₀ (.ofAdd (a, b)) ∈ H := by
    have h := mul_mem (mul_mem hv (mul_mem (pow_mem X.2 b.natAbs) (zpow_mem Y.2 (e * b.sign * a))))
      (inv_mem hv)
    rw [← hper] at h
    rcases hb.lt_or_gt with hb' | hb' <;>
      simpa [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, hb'] using h
  refine S.not_isCyclic_filling_of_stableLetter x₀ o hirr hbd hab h₁ h₂ hflat hW hg hlift h hh
    (hm.trans_eq hrange.symm) (hp.trans_eq hrange.symm) ?_ ?_ ψ T ?_ hmem (fun f hf hft => ?_)
    (fun k hk κ hκ => injective_comp_of_injective_inl ψ hψ hk κ hκ) (x := Coprod.inl x)
    (y := Coprod.inl y) ?_
  · rw [MonoidHom.range_comp]
    exact S.loopsIn_tubesOne_le x₀ _ (fun d => hrange ▸ ⟨d, rfl⟩) hstrand
  · rwa [MonoidHom.range_comp, hrange]
  · intro u v hu huv
    obtain ⟨d, hd⟩ := id hu
    have hu' : u = (w false)⁻¹ * jb false (θ₀ d) * w false :=
      hh (hd.symm.trans (hcopy false d))
    have hv' : v = (w true)⁻¹ * jb true (θ₀ d) * w true := hh (huv.trans (Eq.trans (by
      rw [show (⟨h u, hu⟩ : jm.range) = ⟨jm d, d, rfl⟩ from Subtype.ext hd.symm, hφ]
      rfl) (hcopy true d)))
    simp only [hu', hv', map_mul, map_inv, T, ← hT' (θ₀ d)]
    group
  · -- the slope dies
    have hfX : f X = Tower.strandWord (fun i => ψ (sJ i)) (fun _ => T) n :=
      map_strandWord_of_eq f n (fun i _ => hf _ _) fun _ _ => hft _
    have hfY : f Y = ψ c' := hf _ _
    have hSW : Tower.strandWord (fun i => ψ (sJ i)) (fun _ => T) n =
        (ψ (w true))⁻¹ * Tower.strandWord (fun i => ψ (s' i)) (fun _ => T') n *
          ((ψ (w true))⁻¹)⁻¹ :=
      strandWord_eq_conj (fun i => by simp only [T, s', map_mul, map_inv]; group) n
    have hXY : f (X ^ b.natAbs * Y ^ (e * b.sign * a)) = 1 := by
      rw [map_mul, map_pow, map_zpow, hfX, hfY, hSW, conj_pow,
        show ψ c' = (ψ (w true))⁻¹ * ψ (jb true (θ₀ (c 0))) * ((ψ (w true))⁻¹)⁻¹ by
          simp [c', map_mul, map_inv],
        conj_zpow]
      calc _ = (ψ (w true))⁻¹ * (Tower.strandWord (fun i => ψ (s' i)) (fun _ => T') n ^ b.natAbs *
            ψ (jb true (θ₀ (c 0))) ^ (e * b.sign * a)) * ψ (w true) := by group
        _ = 1 := by rw [hword]; group
    have hpow : f (⟨_, hmem⟩ ^ b.sign) = 1 := by
      rw [show (⟨_, hmem⟩ : H) ^ b.sign = ⟨v, hv⟩ * (X ^ b.natAbs * Y ^ (e * b.sign * a)) *
        ⟨v, hv⟩⁻¹ from Subtype.ext (by simpa using hper), map_mul, map_mul, hXY, mul_one, map_inv,
        mul_inv_cancel]
    rcases hb.lt_or_gt with hb' | hb' <;>
      simpa [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, hb'] using hpow
  · intro hcomm
    exact hxy (hψ (by simpa using hcomm))

end Split

end CyclicSurgery

end
