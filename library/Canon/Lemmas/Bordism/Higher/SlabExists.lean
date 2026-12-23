import Canon.Lemmas.Bordism.Higher.SlabClass
import Canon.Lemmas.Bordism.Unoriented.ShrinkCollars
import Canon.Lemmas.Manifold.ClosedCriticalValues
import Canon.Lemmas.Manifold.EmbeddedCollar
import Canon.Lemmas.Manifold.RegularSuperlevelSubdomain
import Canon.Lemmas.FurtherNotions.SingularManifold.SubmanifoldCharts

/-!
# Slabs are bordisms

The part of a manifold in `ℝ^r × ℝ` between two regular levels, if compact, is a bordism between the
levels: a regular superlevel set of a function on a manifold without boundary.

## Main results

* `HigherBord.exists_isPlaced`: a compact submanifold is a closed manifold.
* `HigherBord.IsRegularSlab.exists_isSlab`: slabs are bordisms.
-/

open Set Function CategoryTheory Topology
open scoped Manifold ContDiff

namespace HigherBord

open Unoriented.BordismB (ClosedManifold)
open Unoriented (BordismB)

/-- A local equation of a set is one of the part of the set where it is a submanifold. -/
theorem IsLocalEquation.submanifoldPart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d c : ℕ} {T : Set E} {x : E} {F : E → Fin c → ℝ} (hF : IsLocalEquation T x F)
    (hc : c + d = Module.finrank ℝ E) :
    IsLocalEquation {y | y ∈ T ∧ ∃ (c : ℕ) (F : E → Fin c → ℝ),
      c + d = Module.finrank ℝ E ∧ IsLocalEquation T y F} x F := by
  obtain ⟨hFs, hsurj, U, hU, hxU, hTU⟩ := hF
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1
    ((hFs.continuous_fderiv (by simp)).continuousAt.eventually
      (ClosedCriticalValues.eventually_surjective hsurj))
  refine ⟨hFs, hsurj, U ∩ V, hU.inter hVo, ⟨hxU, hxV⟩, Set.ext fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨hy, -⟩, hyU, hyV⟩
    exact ⟨(hTU.le ⟨hy, hyU⟩).1, hyU, hyV⟩
  · rintro ⟨hy, hyU, hyV⟩
    exact ⟨⟨(hTU.ge ⟨hy, hyU⟩).1, c, F, hc, hFs, hV hyV, U, hU, hyU, hTU⟩, hyU, hyV⟩

variable {k r : ℕ} {M N : ClosedManifold k}

/-- A compact submanifold of dimension `k` is a closed manifold. -/
theorem exists_isPlaced {F : Set (Fin r → ℝ)} (hc : IsCompact F) (hF : IsSubmanifold k F) :
    ∃ (M : ClosedManifold k) (e : M.carrier → Fin r → ℝ), IsPlaced F e := by
  have : CompactSpace F := isCompact_iff_compactSpace.1 hc
  obtain ⟨_, _, hs, hd, -⟩ := exists_chartedSpace_of_isSubmanifold (X := F) .subtypeVal
    (by rwa [Subtype.range_coe])
  exact ⟨⟨F⟩, Subtype.val, ⟨hs, Subtype.val_injective, hd⟩, Subtype.range_coe⟩

/-- **Slabs are bordisms.** The part of a manifold between two regular levels, if compact, is a
bordism between the levels. -/
theorem IsRegularSlab.exists_isSlab {T : Set ((Fin r → ℝ) × ℝ)} {u v : ℝ} (huv : u < v)
    (h : IsRegularSlab k T u v) {e : M.carrier → Fin r → ℝ} {e' : N.carrier → Fin r → ℝ}
    (he : IsPlaced {x | (x, u) ∈ T} e) (he' : IsPlaced {x | (x, v) ∈ T} e') :
    ∃ f : M ⟶ N, IsSlab T u v e e' f := by
  let S : Set ((Fin r → ℝ) × ℝ) := {y | y ∈ T ∧ ∃ (c : ℕ) (F : (Fin r → ℝ) × ℝ → Fin c → ℝ),
    c + (k + 1) = Module.finrank ℝ ((Fin r → ℝ) × ℝ) ∧ IsLocalEquation T y F}
  have hS : ∀ y ∈ T, y.2 ∈ Icc u v → y ∈ S := fun y hy hy' => by
    obtain ⟨c, F, hc, hF, -⟩ := h.equation y hy hy'
    exact ⟨hy, c, F, by simp; omega, hF⟩
  have hr : range (Subtype.val : S → (Fin r → ℝ) × ℝ) = S := Subtype.range_coe
  obtain ⟨_, _, hι, hιd, hιt, -⟩ := exists_chartedSpace_of_isSubmanifold (X := S) (d := k + 1)
    .subtypeVal (by
      rw [hr]
      rintro y ⟨-, c, F, hc, hF⟩
      exact ⟨c, F, hc, hF.submanifoldPart hc⟩)
  let g : (Fin r → ℝ) × ℝ → ℝ := fun y => (y.2 - u) * (v - y.2)
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_snd.sub contDiff_const).mul (contDiff_const.sub contDiff_snd)
  have hg' : ∀ y z, fderiv ℝ g y z = (u + v - 2 * y.2) * z.2 := fun y z => by
    have h1 : HasFDerivAt (fun y : (Fin r → ℝ) × ℝ => y.2)
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ℝ) y := hasFDerivAt_snd
    rw [show fderiv ℝ g y = _ from ((h1.sub_const u).mul (h1.const_sub v)).fderiv]
    simp
    ring
  have hg0 : ∀ y : (Fin r → ℝ) × ℝ, g y = 0 ↔ y.2 = u ∨ y.2 = v := fun y => by
    rw [mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_comm (a := v)]
  let K : Set S := {y | y.1.2 ∈ Icc u v}
  obtain ⟨_, _, hK, hKd, hKb, -⟩ := Manifold.exists_manifold_superlevel (M := S)
    (H := fun y => g y) (K := K) (hg.contMDiff.comp hι) (fun y => by
      refine ⟨fun h => mul_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 h.2), fun h0 => ?_⟩
      by_contra hy
      rcases not_and_or.1 hy with hy | hy
      · exact h0.not_gt (mul_neg_of_neg_of_pos (by linarith) (by linarith))
      · exact h0.not_gt (mul_neg_of_pos_of_neg (by linarith) (by linarith))) fun y hy => by
      have hy' := (hg0 _).1 hy
      obtain ⟨c, F, hc, hF, hw⟩ := h.equation y y.2.1 (by
        rcases hy' with h | h
        · exact ⟨h.ge, h.le.trans huv.le⟩
        · exact ⟨huv.le.trans h.ge, h.le⟩)
      obtain ⟨w, hw0, hw1⟩ := hw hy'
      have hF' : IsLocalEquation (range (Subtype.val : S → (Fin r → ℝ) × ℝ)) y F := by
        rw [hr]
        exact hF.submanifoldPart (by simp; omega)
      obtain ⟨w', hw'⟩ := (hιt y w).1 (by
        rw [tangentSpace_eq_ker hF' ⟨y, rfl⟩]
        exact hw0)
      have hd : mfderiv (𝓡 (k + 1)) 𝓘(ℝ, ℝ) (fun y : S => g y) y w' = u + v - 2 * y.1.2 := by
        have h1 := mfderiv_comp y (g := g) (f := (Subtype.val : S → (Fin r → ℝ) × ℝ))
          (hg.contMDiff.mdifferentiableAt (by simp)) (hι.mdifferentiableAt (by simp))
        refine (DFunLike.congr_fun h1 w').trans ?_
        refine (congrArg (mfderiv 𝓘(ℝ, (Fin r → ℝ) × ℝ) 𝓘(ℝ, ℝ) g y) hw').trans ?_
        rw [mfderiv_eq_fderiv]
        exact (hg' y w).trans (by rw [hw1, mul_one]; rfl)
      have hne : u + v - 2 * y.1.2 ≠ 0 := by
        rcases hy' with h | h <;> rw [h] <;> intro h' <;> linarith
      exact fun s : ℝ => ⟨(s / (u + v - 2 * y.1.2)) • w', (map_smul _ _ _).trans
        ((congrArg _ hd).trans (div_mul_cancel₀ (G₀ := ℝ) s hne))⟩
  let J : K → (Fin r → ℝ) × ℝ := fun y => y.1.1
  have hJ : ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × ℝ) ∞ J := hι.comp hK
  have hJi : Injective J := Subtype.val_injective.comp Subtype.val_injective
  have hJd : ∀ y, Injective (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × ℝ) J y) := fun y => by
    have h1 := mfderiv_comp y (g := (Subtype.val : S → (Fin r → ℝ) × ℝ))
      (f := (Subtype.val : K → S)) (hι.mdifferentiableAt (by simp)) (hK.mdifferentiableAt (by simp))
    rw [show mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × ℝ) J y = _ from h1]
    exact (hιd _).comp (hKd y).1
  have hJr : range J = T ∩ {y | y.2 ∈ Icc u v} := by
    refine Set.ext fun y => ⟨?_, fun ⟨hy, hy'⟩ => ⟨⟨⟨y, hS y hy hy'⟩, hy'⟩, rfl⟩⟩
    rintro ⟨y, rfl⟩
    exact ⟨y.1.2.1, y.2⟩
  have : CompactSpace K := ⟨by
    have hJe : IsInducing J := IsInducing.subtypeVal.comp IsInducing.subtypeVal
    rw [hJe.isCompact_iff, image_univ, hJr]
    exact h.isCompact⟩
  have hend : ∀ {Q : ClosedManifold k} {t : ℝ} {a : Q.carrier → Fin r → ℝ}, t = u ∨ t = v →
      IsPlaced {x | (x, t) ∈ T} a → ∃ c : EuclideanHalfSpace 1 × Q.carrier → K,
        IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 k)) (𝓡∂ (k + 1)) ∞ c ∧ Injective c ∧
        (∀ x, J (c (Manifold.halfLineMk 0, x)) = (a x, t)) ∧
        c '' {p | p.1.1 0 = 0} = {y | (J y).2 = t} := by
    rintro Q t a ht ⟨⟨has, hai, had⟩, har⟩
    have htI : t ∈ Icc u v := by
      rcases ht with rfl | rfl
      · exact ⟨le_rfl, huv.le⟩
      · exact ⟨huv.le, le_rfl⟩
    let j : Q.carrier → K := fun x =>
      ⟨⟨(a x, t), hS _ (har.le (mem_range_self x)) htI⟩, htI⟩
    have hat : ContMDiff (𝓡 k) 𝓘(ℝ, (Fin r → ℝ) × ℝ) ∞ fun x => (a x, t) :=
      has.prodMk_space contMDiff_const
    have hj : ContMDiff (𝓡 k) (𝓡∂ (k + 1)) ∞ j :=
      Manifold.contMDiff_of_comp_eq_of_injective_mfderiv hJ hJi hJd hat fun _ => rfl
    obtain ⟨c, hc, hci, hc0⟩ := Manifold.exists_collar_of_embedding hj
      (fun x y h => hai (congrArg (fun z => (J z).1) h))
      (fun x => hKb.ge ((hg0 _).2 ht)) fun x => by
        have h1 := mfderiv_comp x (g := Prod.fst ∘ J) (f := j)
          ((contDiff_fst.contMDiff.comp hJ).mdifferentiableAt (by simp))
          (hj.mdifferentiableAt (by simp))
        have h2 := had x
        rw [show mfderiv (𝓡 k) 𝓘(ℝ, Fin r → ℝ) a x = _ from h1] at h2
        exact Injective.of_comp h2
    refine ⟨c, hc, hci, fun x => congrArg J (hc0 x), Set.ext fun y => ⟨?_, fun hy => ?_⟩⟩
    · rintro ⟨p, hp, rfl⟩
      rw [show p = (Manifold.halfLineMk 0, p.2) from
        Prod.ext ((Manifold.halfLineMk_coord p.1).symm.trans (congrArg _ hp)) rfl, hc0]
      rfl
    · obtain ⟨x, hx⟩ := har.ge (show (J y).1 ∈ {x | (x, t) ∈ T} from hy ▸ y.1.2.1)
      exact ⟨(Manifold.halfLineMk 0, x), Manifold.halfLineCoord_mk_of_nonneg le_rfl,
        (hc0 x).trans (hJi (Prod.ext hx hy.symm))⟩
  obtain ⟨c, hc, hci, hc0, hcb⟩ := hend (.inl rfl) he
  obtain ⟨d, hd, hdi, hd0, hdb⟩ := hend (.inr rfl) he'
  obtain ⟨W, ψ, ε, hε, hin, hout⟩ := Unoriented.BordismB.exists_eq_collars_near_boundary hc hci hd
    hdi (fun x y h => huv.ne (congrArg (fun z : (Fin r → ℝ) × ℝ => z.2)
      ((hc0 x).symm.trans ((congrArg J h).trans (hd0 y))))) (by
      rw [hcb, hdb, hKb]
      exact Set.ext fun y => hg0 _)
  have hz : (Manifold.halfLineMk 0).1 0 < ε :=
    (Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε
  refine ⟨Unoriented.BordismB.Hom.mk W, W, J ∘ ψ, ⟨⟨hJ.comp ψ.contMDiff, hJi.comp ψ.injective,
    fun x => ?_⟩, ?_, fun x => (congrArg J (hin _ hz)).trans (hc0 x),
    fun y => (congrArg J (hout _ hz)).trans (hd0 y)⟩, rfl⟩
  · rw [mfderiv_comp x (hJ.mdifferentiableAt (by simp)) (ψ.contMDiff.mdifferentiableAt (by simp))]
    exact (hJd _).comp (ψ.mfderivToContinuousLinearEquiv (by simp) x).injective
  · rw [Surjective.range_comp (f := ψ) (fun q => ⟨ψ.symm q, ψ.apply_symm_apply q⟩) J, hJr]

end HigherBord
