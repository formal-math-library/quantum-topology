/-
Seifert fibred spaces in the form of the source.
-/
import Canon.Lemmas.Checks.Seifert.FibredTube

/-!
# Seifert fibrations as collections of circles

Purcell (*Hyperbolic knot theory*, Definition 8.19) gives a Seifert fibration by the collection of
its circles and by glued cylinders around them.  `Manifold3.SeifertFibration M` has an equivalence
relation on `M` in place of the collection, and the tori `D² × S¹` in place of the cylinders.  The
two notions agree.

## Main result

* `Checks.exists_seifertFibration_iff`: the collections of circles in the sense of the source are
  the collections of classes of the Seifert fibrations.
-/

open Set Metric Manifold3 Checks.FibredTube
open scoped Topology

namespace Checks

variable {M : Type*} [TopologicalSpace M] {F : Set (Set M)}

/-- **Seifert fibrations of the source.**  The members of `F` are the fibres of a Seifert fibration
of `M` exactly when `M` is an orientable 3-manifold, `F` partitions it into circles, and around
each of them lies a copy of a glued cylinder, of some type `(p, q)`, whose fibres are members
of `F`. -/
theorem exists_seifertFibration_iff :
    (∃ S : SeifertFibration M, S.fibres.classes = F) ↔
      IsOrientableManifold M ∧ F.PairwiseDisjoint id ∧ ⋃₀ F = univ ∧
        ∀ c ∈ F, Nonempty (c ≃ₜ Circle) ∧ ∃ N ∈ 𝓝ˢ c, ∃ p q : ℤ, IsCoprime p q ∧ q ≠ 0 ∧
          ∃ e : SolidTorus p q ≃ₜ N, ∀ f ∈ (fibration p q).classes,
            (fun u => (e u : M)) '' f ∈ F := by
  constructor
  · rintro ⟨S, rfl⟩
    have hpart := Setoid.isPartition_classes S.fibres
    refine ⟨S.isOrientableManifold, hpart.pairwiseDisjoint, hpart.sUnion_eq_univ, fun c hc =>
      ⟨S.isCircle c hc, ?_⟩⟩
    obtain ⟨N, p, q, e, hN, hsat, hpq, hq, h⟩ := S.exists_fibredSolidTorus c hc
    refine ⟨N, hN, p, q, hpq, hq, (homeomorph p hq).trans e.symm, ?_⟩
    rintro _ ⟨v, rfl⟩
    have hrel : ∀ u, fibration p q u v ↔
        S.fibres (e.symm (homeomorph p hq u)) (e.symm (homeomorph p hq v)) := fun u => by
      rw [fibration_eq_comap hq, ← Setoid.comap_rel Subtype.val, h]
      simp only [Setoid.comap_rel, e.apply_symm_apply]
    refine ⟨e.symm (homeomorph p hq v), Set.ext fun m => ⟨?_, fun hm => ?_⟩⟩
    · rintro ⟨u, hu, rfl⟩
      exact (hrel u).1 hu
    · have hmN : m ∈ N := hsat _ ⟨_, rfl⟩ ⟨_, S.fibres.refl' _, (e.symm _).2⟩ hm
      exact ⟨(homeomorph p hq).symm (e ⟨m, hmN⟩), (hrel _).2 (by simpa using hm), by simp⟩
  · rintro ⟨hM, hdisj, hunion, h⟩
    have hpart : Setoid.IsPartition F := by
      refine ⟨fun h0 => ?_, fun m => ?_⟩
      · obtain ⟨e⟩ := (h ∅ h0).1
        exact (e.symm 1).2
      · obtain ⟨c, hc, hm⟩ : m ∈ ⋃₀ F := hunion ▸ mem_univ m
        exact ⟨c, ⟨hc, hm⟩, fun d hd => hdisj.elim_set hd.1 hc m hd.2 hm⟩
    have hclass : (Setoid.mkClasses F hpart.2).classes = F := Setoid.classes_mkClasses F hpart
    refine ⟨{ isOrientableManifold := hM
              fibres := Setoid.mkClasses F hpart.2
              isCircle := fun c hc => (h c (hclass ▸ hc)).1
              exists_fibredSolidTorus := fun c hc => ?_ }, hclass⟩
    obtain ⟨N, hN, p, q, hpq, hq, e, he⟩ := (h c (hclass ▸ hc)).2
    have hmem : ∀ u v, (e u : M) ∈ (fun w => (e w : M)) '' {w | fibration p q w v} ↔
        fibration p q u v := fun u v =>
      (Subtype.val_injective.comp e.injective).mem_set_image
    refine ⟨N, p, q, e.symm.trans (homeomorph p hq), hN, fun d hd => ?_, hpq, hq,
      Setoid.ext fun a b => ?_⟩
    · rintro ⟨m, hmd, hmN⟩
      obtain ⟨v, hv⟩ := e.surjective ⟨m, hmN⟩
      have hm : m = e v := by rw [hv]
      rw [hdisj.elim_set (hclass ▸ hd) (he _ ⟨v, rfl⟩) m hmd
        (hm ▸ (hmem v v).2 ((fibration p q).refl' v))]
      exact image_subset_iff.2 fun u _ => (e u).2
    · obtain ⟨u, rfl⟩ := e.surjective a
      obtain ⟨v, rfl⟩ := e.surjective b
      have hv := Setoid.eq_eqv_class_of_mem hpart.2 (he _ ⟨v, rfl⟩)
        ((hmem v v).2 ((fibration p q).refl' v))
      have huv := hmem u v
      rw [hv, fibration_eq_comap hq] at huv
      simpa [Setoid.comap_rel] using huv

end Checks
