import Canon.Lemmas.ComplementaryLemmas.FormalHeight.FirstHeight
import Canon.Lemmas.ComplementaryLemmas.FormalHeight.NilpotentPoints

/-!
# Isomorphic formal group laws have the same height

## Main results

* `ComplementaryLemmas.FormalGroup.hasHeightAtLeast_iff_of_iso`: the height is invariant.
* `ComplementaryLemmas.FormalGroup.hasHeightAtLeast_iff_of_points`: formal group laws with isomorphic
  functors of nilpotent points have the same height.
-/

universe u

open CategoryTheory MvPowerSeries

namespace ComplementaryLemmas.FormalGroup

variable {R : Type*} [CommRing R] {F G : FormalGroup R}

/-- The `n`-series of isomorphic formal group laws are conjugate. -/
theorem nSeries_eq_subst (α : F.Hom G) (β : G.Hom F)
    (h : α.toPowerSeries.subst β.toPowerSeries = PowerSeries.X) (n : ℕ) :
    G.nSeries n = α.toPowerSeries.subst ((F.nSeries n).subst β.toPowerSeries) := by
  have hX : pointOfHom (FormalGroup.Hom.id G) = homPoint α Unit (pointOfHom β) := Subtype.ext h.symm
  rw [nSeries_eq, hX, ← map_nsmul, val_homPoint, ← evalPoint_nsmul_id, val_evalPoint, nSeries_eq]
  rfl

variable {p : ℕ} [hp : Fact p.Prime]

/-- If `p = 0`, then the power `p ^ n` of a series is a series in `X ^ (p ^ n)`. -/
theorem exists_pow_eq_expand (h0 : (p : R) = 0) (n : ℕ) (f : PowerSeries R) :
    ∃ g : PowerSeries R,
      f ^ p ^ n = PowerSeries.expand (p ^ n) (pow_ne_zero n hp.out.ne_zero) g := by
  obtain _ | _ := subsingleton_or_nontrivial R
  · exact ⟨0, Subsingleton.elim _ _⟩
  have := (CharP.charP_iff_prime_eq_zero hp.out).2 h0
  exact ⟨PowerSeries.map (iterateFrobenius R p n) f, by
    rw [← PowerSeries.map_expand]
    exact (map_iterateFrobenius_expand p hp.out.ne_zero f n).symm⟩

/-- An isomorphism of formal group laws preserves the height. -/
theorem hasHeightAtLeast_of_iso {F G : FormalGroup.FGL R} (e : FormalGroup.Iso F.toFormalGroup
    G.toFormalGroup) {n : ℕ} (h : F.HasHeightAtLeast p n) : G.HasHeightAtLeast p n := fun hn => by
  obtain ⟨h0, T, hT⟩ := h hn
  refine ⟨h0, ?_⟩
  have hq : p ^ n ≠ 0 := pow_ne_zero n hp.out.ne_zero
  have hi := PowerSeries.HasSubst.of_constantCoeff_zero' e.constantCoeff_inv
  obtain ⟨g, hg⟩ := exists_pow_eq_expand (hp := hp) h0 n e.inv
  have h1 := nSeries_eq_subst ⟨e.hom, e.constantCoeff_hom, e.map_hom⟩
    ⟨e.inv, e.constantCoeff_inv, e.map_inv⟩ e.hom_subst_inv p
  have h2 : (PowerSeries.expand (p ^ n) hq T).subst e.inv = T.subst (e.inv ^ p ^ n) := by
    rw [PowerSeries.expand_apply, PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.X_pow hq) hi, PowerSeries.subst_pow hi, PowerSeries.subst_X hi]
  have hg0 : g.constantCoeff = 0 := by
    rw [← PowerSeries.constantCoeff_expand _ hq g, ← hg, map_pow, e.constantCoeff_inv, zero_pow hq]
  have hT0 : T.constantCoeff = 0 := by
    rw [← PowerSeries.constantCoeff_expand _ hq T, ← hT, nSeries_eq]
    exact (coeff_nsmul_of_constantCoeff F.toFormalGroup (constantCoeff_pointOfHom _) p).1
  have hg1 := PowerSeries.HasSubst.of_constantCoeff_zero' hg0
  have hTg := PowerSeries.HasSubst.of_constantCoeff_zero'
    (PowerSeries.constantCoeff_subst_eq_zero hg0 T hT0)
  refine ⟨e.hom.subst (T.subst g), h1.trans ?_⟩
  rw [hT, h2, hg]
  exact ((PowerSeries.expand_subst _ hq hTg e.hom).trans (congrArg (PowerSeries.subst · e.hom)
    (PowerSeries.expand_subst _ hq hg1 T))).symm

/-- Isomorphic formal group laws have the same height. -/
theorem hasHeightAtLeast_iff_of_iso {F G : FormalGroup.FGL R} (e : FormalGroup.Iso F.toFormalGroup
    G.toFormalGroup) {n : ℕ} : F.HasHeightAtLeast p n ↔ G.HasHeightAtLeast p n :=
  ⟨hasHeightAtLeast_of_iso e, hasHeightAtLeast_of_iso e.symm⟩

/-- The height depends only on the functor of nilpotent points. -/
theorem hasHeightAtLeast_iff_of_points {A : Type u} [CommRing A] {F G : FormalGroup.FGL A}
    (η : F.toFormalGroup.nilpotentPointFunctor ≅
      (G.toFormalGroup.nilpotentPointFunctor : CommAlgCat.{u} A ⥤ AddMonCat.{u})) {n : ℕ} :
    F.HasHeightAtLeast p n ↔ G.HasHeightAtLeast p n :=
  (nonempty_iso η).elim fun e => hasHeightAtLeast_iff_of_iso e

end ComplementaryLemmas.FormalGroup
