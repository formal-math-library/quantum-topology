import Canon.CobordismSingularities.Structured.Proofs.Extend.BandFacts
import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.Family
import Canon.CobordismSingularities.Structured.Proofs.Extend.Reidentify.Defs
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.FibreCharts
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibreSubmanifold

/-!
# Families of maps of the vectors of a link

Replacing the part at a shorter link is linear; cut off by a function of a smooth family it gives
smooth families of maps of the points of a link, with the derivatives as the maps of vectors.  The
points of a link form a compact part of a submanifold with the vectors of the link tangent.

## Main results

* `CobordismSingularities.Extend.exists_replaceMap`: replacing, in finitely many coordinates.
* `CobordismSingularities.Extend.isSmoothFamily_cutoffShift`: the cut off maps.
* `CobordismSingularities.Extend.exists_fibre_submanifold`: the points of a link.
-/

open Bundle Function HigherBord Set Canon Canon.Bordism
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

/-- Replacing the part at a shorter link changes a sequence linearly. -/
theorem exists_replaceMap {i I : ℕ} (hi : i ≤ I) (R R' : ℕ) :
    ∃ L : ((Fin R' → ℝ) × (Fin R → ℝ)) →L[ℝ] (Fin R → ℝ), ∀ (e u : Fin R → ℝ) (v v' : Fin R' → ℝ),
      ((fun c : Fin R => (newSource i I (extendZero R e, extendZero R u)
          (extendZero R' v, extendZero R' v')).1 c) = e + L (v, e)) ∧
      (fun c : Fin R => (newSource i I (extendZero R e, extendZero R u)
          (extendZero R' v, extendZero R' v')).2 c) = u + L (v', u) := by
  let f : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ := fun x y =>
    if I = i then x - y else linkEmb I i (x - linkProj I i y)
  have hf : ∀ x y x' y', newSource i I (y, y') (x, x') = (y + f x y, y' + f x' y') :=
    fun x y x' y' => by
      simp only [newSource, f]
      split_ifs
      · simp
      · rfl
  let g : ((Fin R' → ℝ) × (Fin R → ℝ)) →ₗ[ℝ] (Fin R → ℝ) :=
    { toFun := fun x c => f (extendZero R' x.1) (extendZero R x.2) c
      map_add' := fun x y => by
        funext c
        by_cases h : I = i
        · simp only [f, h, if_true, Pi.sub_apply, Pi.add_apply, Prod.fst_add, Prod.snd_add,
            extendZero]
          split_ifs <;> ring
        · simp only [f, h, if_false]
          by_cases hc : ∃ q, linkCoord I i q = c
          · obtain ⟨q, hq⟩ := hc
            simp only [← hq, Pi.add_apply, linkEmb_apply_linkCoord hi, linkProj, Pi.sub_apply,
              Prod.fst_add, Prod.snd_add, extendZero]
            split_ifs <;> ring
          · simp only [Pi.add_apply, linkEmb_eq_zero fun q hq => hc ⟨q, hq⟩, add_zero]
      map_smul' := fun a x => by
        funext c
        by_cases h : I = i
        · simp only [f, h, if_true, Pi.sub_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
            extendZero, RingHom.id_apply]
          split_ifs <;> ring
        · simp only [f, h, if_false]
          by_cases hc : ∃ q, linkCoord I i q = c
          · obtain ⟨q, hq⟩ := hc
            simp only [← hq, Pi.smul_apply, linkEmb_apply_linkCoord hi, linkProj, Pi.sub_apply,
              Prod.smul_fst, Prod.smul_snd, extendZero, RingHom.id_apply]
            split_ifs <;> ring
          · simp only [Pi.smul_apply, linkEmb_eq_zero fun q hq => hc ⟨q, hq⟩, smul_zero,
              RingHom.id_apply] }
  refine ⟨LinearMap.toContinuousLinearMap g, fun e u v v' => ?_⟩
  rw [hf]
  constructor <;> funext c <;>
    simp [g, extendZero, c.isLt]

variable {A : Type} [TopologicalSpace A] {R R' R'' : ℕ} {U : Set A}
  {Ψ : A → (Fin R → ℝ) → (Fin R' → ℝ)} {Φ : A → (Fin R → ℝ) → (Fin R'' → ℝ)}

/-- **A cut off linear change.** A linear change of the values of one family, cut off by a
coordinate of another, added to the identity is a smooth family. -/
theorem isSmoothFamily_cutoffShift (hΨ : IsSmoothFamily U Ψ) (hΦ : IsSmoothFamily U Φ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (c : Fin R')
    (L : ((Fin R'' → ℝ) × (Fin R → ℝ)) →L[ℝ] (Fin R → ℝ)) :
    IsSmoothFamily U (fun a e => e + χ (Ψ a e c) • L (Φ a e, e)) ∧
      ∀ a ∈ U, ∀ e u, fderiv ℝ (fun e => e + χ (Ψ a e c) • L (Φ a e, e)) e u =
        u + χ (Ψ a e c) • L (fderiv ℝ (Φ a) e u, u) +
          (deriv χ (Ψ a e c) * fderiv ℝ (Ψ a) e u c) • L (Φ a e, e) := by
  have hg : ContDiff ℝ ∞ fun x : (Fin R' → ℝ) × (Fin R'' → ℝ) × (Fin R → ℝ) =>
      x.2.2 + χ (x.1 c) • L x.2 :=
    (contDiff_snd.comp contDiff_snd).add
      ((hχ.comp ((contDiff_apply ℝ ℝ c).comp contDiff_fst)).smul (L.contDiff.comp contDiff_snd))
  refine ⟨isSmoothFamily_iff_subtype.2 ?_, fun a ha e u => ?_⟩
  · have h1 : IsSmoothAlongFibres
        (fun q : (Fin R → ℝ) × U => (Ψ q.2 q.1, Φ q.2 q.1, q.1)) univ :=
      isSmoothAlongFibres_iff_forall.2 fun t =>
        ((isSmoothFamily_iff_subtype.1 hΨ).contDiffAlongFibres t).prodMk
          (((isSmoothFamily_iff_subtype.1 hΦ).contDiffAlongFibres t).prodMk
            ((IsSmoothAlongFibres.of_contDiff contDiff_id).contDiffAlongFibres t))
    exact (IsSmoothAlongFibres.of_contDiff (P := U) (U := univ) hg).comp h1 isOpen_univ
      isOpen_univ (mapsTo_univ _ _)
  · have hd1 := ((hΨ.1 a ha).differentiable (by simp) e).hasFDerivAt
    have hd2 := ((hΦ.1 a ha).differentiable (by simp) e).hasFDerivAt
    have hc : HasFDerivAt (fun e => χ (Ψ a e c)) (deriv χ (Ψ a e c) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin R' => ℝ) c).comp
          (fderiv ℝ (Ψ a) e)) e :=
      ((hχ.differentiable (by simp) (Ψ a e c)).hasDerivAt).comp_hasFDerivAt e
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin R' => ℝ) c).hasFDerivAt.comp e hd1)
    have hl : HasFDerivAt (fun e => L (Φ a e, e))
        (L.comp ((fderiv ℝ (Φ a) e).prod (ContinuousLinearMap.id ℝ _))) e :=
      L.hasFDerivAt.comp e (hd2.prodMk (hasFDerivAt_id e))
    have hd : HasFDerivAt (fun e => e + χ (Ψ a e c) • L (Φ a e, e)) _ e :=
      (hasFDerivAt_id e).add (hc.smul hl)
    rw [hd.fderiv]
    simp [add_assoc]

/-- **The points of a link** form a compact part of a submanifold, whose tangent vectors there are
the vectors of the link. -/
theorem exists_fibre_submanifold {n k : ℕ} {X : StructuredShape n k} {I : Fin k}
    (hX : ∀ α, X.IsLinkFibre I α) (hn : (I : ℕ) < n) (J : Fin ((I : ℕ) + 1))
    (x : (X.bundle I.succ).Base) {N : ℕ}
    (hN : ∀ q, (x, q) ∈ X.linkVectors I J → ∀ p, N ≤ p → q.1 p = 0 ∧ q.2 p = 0) :
    ∃ (d : ℕ) (S K : Set (Fin N → ℝ)), Canon.IsSubmanifold d S ∧ IsCompact K ∧ K ⊆ S ∧
      ∀ e u, (x, (extendZero N e, extendZero N u)) ∈ X.linkVectors I J ↔
        e ∈ K ∧ u ∈ Submodule.span ℝ (tangentConeAt ℝ S e) := by
  obtain ⟨hc, hsub, hT⟩ := StrataSmoothing.isFibrewiseSubmanifold_fibreDouble X I J hX hn hN
  set S := StrataSmoothing.fibreDouble X I J N x
  let K : Set (Fin N → ℝ) :=
    S ∩ {e | ∀ p : Fin N, (p : ℕ) < (I : ℕ) - (J : ℕ) → 0 ≤ e p}
  refine ⟨_, S, K, hsub.isSubmanifold_fibre (ExtSimplex.vertex 0), hc.inter_right ?_,
    inter_subset_left, fun e u => ⟨fun h => ?_, fun ⟨⟨he, hpos⟩, hu⟩ => (hT e he hpos u).1 hu⟩⟩
  · simp only [ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_apply p)
  have hpos : ∀ p : Fin N, (p : ℕ) < (I : ℕ) - (J : ℕ) → 0 ≤ e p := fun p hp => by
    simpa [extendZero] using StrataSmoothing.radial_nonneg_of_mem_linkVectors hX h hp
  have he : e ∈ S := by
    show (x, (StrataSmoothing.foldSeq _ (extendZero N e), (0 : ℕ → ℝ))) ∈ X.linkVectors I J
    have hfold : StrataSmoothing.foldSeq ((I : ℕ) - (J : ℕ)) (extendZero N e) = extendZero N e :=
      funext fun p => by
        simp only [StrataSmoothing.foldSeq, extendZero]
        split_ifs with h1 h2
        · exact abs_of_nonneg (hpos ⟨p, h2⟩ h1)
        all_goals simp
    rw [hfold]
    exact (isRegularLink_of_isLinkFibre hn hX J).zero_mem h
  exact ⟨⟨he, hpos⟩, (hT e he hpos u).2 h⟩

end CobordismSingularities.Extend
