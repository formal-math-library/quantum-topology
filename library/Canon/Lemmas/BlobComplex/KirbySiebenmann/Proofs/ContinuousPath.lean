/-
A path of homeomorphisms of the torus whose end is not isotopic to the identity.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.ClosedTorus
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.Periodic
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Proofs.Cobordism
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Proofs.NotFlattening
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Regrouping.Torus
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Telescope
import Canon.Lemmas.BlobComplex.KirbySiebenmann.TorusDescent
import Canon.Lemmas.BlobComplex.KirbySiebenmann.TorusManifold

/-!
# Continuous paths of homeomorphisms of the torus

A continuous path of piecewise-linear homeomorphisms need not be piecewise linear as a family.  By a
theorem of Kirby and Siebenmann such a path can lead from the identity of the five-dimensional torus
to a homeomorphism that is not isotopic to the identity, that is, no piecewise-linear family joins
the two.

## Main results

* `KirbySiebenmann.exists_continuous_not_isIsotopicToId`: the path.
-/

open Function Set Topology PLBlob PLTopology

noncomputable section

namespace KirbySiebenmann

/-- Without boundary the manifold is the torus. -/
theorem nonempty_torusManifold_homeomorph (k : ℕ) :
    Nonempty (torusManifold (univ : Set (Fin k)) ≃ₜ UnitAddTorus (Fin k)) := by
  have hq := isTorusCovering_toTorus (univ : Set (Fin k))
  let p : C(strip (univ : Set (Fin k)), UnitAddTorus (Fin k)) :=
    ⟨fun x i => (x.1 i : UnitAddCircle), continuous_pi fun i =>
      (AddCircle.continuous_mk' 1).comp ((continuous_apply i).comp continuous_subtype_val)⟩
  have h (x y) : toTorus univ x = toTorus univ y ↔ p x = p y := by
    simp [hq.apply_eq_iff, funext_iff, Classical.skolem, p, QuotientAddGroup.eq,
      AddSubgroup.mem_zmultiples_iff, eq_neg_add_iff_add_eq, eq_comm]
  have hf : IsQuotientMap (⟨toTorus univ, hq.isCoveringMap.continuous⟩ : C(_, _)) :=
    hq.isCoveringMap.isQuotientMap hq.surjective
  have hl (x) := DFunLike.congr_fun (hf.lift_comp p fun x y => (h x y).1) x
  refine ⟨(isHomeomorph_iff_continuous_bijective.2 ⟨(hf.lift p fun x y => (h x y).1).continuous,
    hf.surjective.forall₂.2 fun x y hxy => (h x y).2 ((hl x).symm.trans (hxy.trans (hl y))),
    fun y => ?_⟩).homeomorph⟩
  choose x hx using fun i => QuotientAddGroup.mk_surjective (y i)
  exact ⟨toTorus _ ⟨x, fun i hi => (hi (mem_univ i)).elim⟩, (hl _).trans (funext hx)⟩

/-- **Kirby–Siebenmann.**  A continuous path of homeomorphisms leads from the identity of the
five-dimensional torus to a homeomorphism that is not isotopic to the identity. -/
theorem exists_continuous_not_isIsotopicToId :
    ∃ (X : Manifold 5) (F : Icc (0 : ℝ) 1 → X.Homeo X), Nonempty (X ≃ₜ UnitAddTorus (Fin 5)) ∧
      Continuous (fun z : Icc (0 : ℝ) 1 × X => F z.1 z.2) ∧ (∀ x, F 0 x = x) ∧
        (∀ t, ∀ x ∈ X.rim, F t x = x) ∧ ¬ IsIsotopicToId (F 1) := by
  obtain ⟨n, W, P, hW, _, h2, hP, hPW⟩ := exists_isTorusManifold
  obtain ⟨φ, R, hφ⟩ := hW.exists_isStretching h2
  obtain ⟨f, hf, hk⟩ := hφ.exists_mem_torusGroup hW.toIsFlatOutside
  obtain ⟨k, h1⟩ := exists_isJoined_one hf
  obtain ⟨g, hg, hg1, hg'⟩ := exists_mem_torusGroup_univ (toCover_mem (isCovering_twice_pow _ k) hf)
    (h1 k le_rfl) fun h =>
      let ⟨e, he⟩ := hk k h
      not_isFlattening hP hPW e he
  obtain ⟨F, hF, h0, hb, hi⟩ := (isTorusCovering_toTorus univ).exists_path hg hg1
  exact ⟨_, F, nonempty_torusManifold_homeomorph 5, hF, h0, hb, fun h => hg' (hi h).symm⟩

end KirbySiebenmann

end
