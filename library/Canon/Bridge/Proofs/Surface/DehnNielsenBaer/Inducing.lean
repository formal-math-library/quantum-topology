/-
Automorphisms of the fundamental group of a closed surface are induced by homeomorphisms.
-/
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique.RelatorAutomorphism
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnNielsenBaer
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SurfaceType

/-!
# Surjectivity in the theorem of Dehn, Nielsen and Baer

Every automorphism of the fundamental group of a closed orientable surface of positive genus is,
up to an inner automorphism, induced by a homeomorphism fixing the base point.

Route: on the model surface `Canon.exists_homeomorph_inducing` gives a homeomorphism up to a path,
and an isotopy brings the base point back.

## Main results

* `Surface.nontrivial_fundamentalGroup_closedModel`
* `Surface.IsOfType.exists_homeomorph_map_eq_conj`
-/

open scoped unitInterval
open FundamentalGroup

noncomputable section

namespace Surface

/-- The model surface of positive genus has a nontrivial fundamental group. -/
theorem nontrivial_fundamentalGroup_closedModel {g : ℕ} (hg : 1 ≤ g)
    (x : Canon.HandlebodyProfile.Surface g) :
    Nontrivial (FundamentalGroup (Canon.HandlebodyProfile.Surface g) x) := by
  have hT := Canon.StandardSurface.isSurfaceOfType g
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  obtain ⟨a⟩ := hT.firstHomology x
  have : Nontrivial (Fin (2 * g + (0 - 1)) → ℤ) :=
    have : Nonempty (Fin (2 * g + (0 - 1))) := ⟨⟨0, by omega⟩⟩
    inferInstance
  have := a.symm.injective.nontrivial
  have : Subsingleton (Abelianization (FundamentalGroup (Canon.HandlebodyProfile.Surface g) x)) :=
    Function.Surjective.subsingleton (f := Abelianization.of) (Quotient.mk''_surjective)
  exact not_subsingleton (Canon.AbelianizedFundamentalGroup _ x) inferInstance

/-- Every automorphism of the fundamental group of the model surface of positive genus is, up to an
inner automorphism, induced by a homeomorphism fixing the base point. -/
private theorem exists_homeomorph_map_eq_conj_of_model {g : ℕ} (hg : 1 ≤ g)
    {x : Canon.HandlebodyProfile.Surface g}
    (φ : MulAut (FundamentalGroup (Canon.HandlebodyProfile.Surface g) x)) :
    ∃ (f : Canon.HandlebodyProfile.Surface g ≃ₜ Canon.HandlebodyProfile.Surface g) (hx : f x = x)
      (b : FundamentalGroup (Canon.HandlebodyProfile.Surface g) x), ∀ a,
        mapOfEq (f : C(Canon.HandlebodyProfile.Surface g, Canon.HandlebodyProfile.Surface g)) hx a =
          MulAut.conj b (φ a) := by
  have hT := Canon.StandardSurface.isSurfaceOfType g
  have hC : Canon.IsClosedTopologicalManifold 2 (Canon.HandlebodyProfile.Surface g) :=
    ⟨inferInstance, inferInstance,
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) _,
      Canon.manifoldInterior_eq_univ_of_chartedSpace⟩
  have := nontrivial_fundamentalGroup_closedModel hg x
  obtain ⟨h, q, hq⟩ := Canon.exists_homeomorph_inducing hC hC hT.orientable hT.orientable φ
  obtain ⟨H, k, hH, h0, h1, hk⟩ := Canon.CassonHeegaard.exists_isotopy_apply_eq hC (h x) x
  let K : ContinuousMap.Homotopy (ContinuousMap.id (Canon.HandlebodyProfile.Surface g))
      (k : C(Canon.HandlebodyProfile.Surface g, Canon.HandlebodyProfile.Surface g)) :=
    ⟨H, h0, h1⟩
  let r : Path (h x) x := (K.evalAt (h x)).cast rfl hk.symm
  obtain ⟨l, hl⟩ : ∃ l, l = q.symm.trans r := ⟨_, rfl⟩
  refine ⟨h.trans k, hk, fromPath (Path.Homotopic.Quotient.mk l), fun a => ?_⟩
  rw [← fundamentalGroupMulEquivOfPath_loop, hl, fundamentalGroupMulEquivOfPath_trans]
  rw [← hq a, fundamentalGroupMulEquivOfPath_symm_apply]
  refine (mapOfEq_apply _ _ _).trans ?_
  have h2 := map_eq_mulEquivOfPath_evalAt K (h x)
    (map (h : C(Canon.HandlebodyProfile.Surface g, Canon.HandlebodyProfile.Surface g)) x a)
  rw [map_id_apply] at h2
  have key : ∀ z (p : Path (h x) z) (e : z = x) (c : FundamentalGroup _ (h x)),
      ((fundamentalGroupMulEquivOfPath p c).toPath.cast e.symm e.symm) =
        fundamentalGroupMulEquivOfPath (p.cast rfl e.symm) c := by
    rintro z p rfl c
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  exact (congrArg (fun c => (toPath c).cast hk.symm hk.symm)
    ((map_comp_apply _ _ x a).trans h2)).trans (key _ _ hk _)

/-- **Surjectivity in the theorem of Dehn, Nielsen and Baer.** Every automorphism of the
fundamental group of a closed orientable surface of positive genus is, up to an inner
automorphism, induced by a homeomorphism fixing the base point. -/
theorem IsOfType.exists_homeomorph_map_eq_conj {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : IsOfType S g 0 0) (hg : 1 ≤ g) {x : S} (φ : MulAut (FundamentalGroup S x)) :
    ∃ (f : S ≃ₜ S) (hx : f x = x) (b : FundamentalGroup S x), ∀ a,
      mapOfEq (f : C(S, S)) hx a = MulAut.conj b (φ a) := by
  obtain ⟨e⟩ := hS.nonempty_homeomorph_closedModel
  let E := MulEquiv.ofBijective (map (e : C(S, Canon.HandlebodyProfile.Surface g)) x)
    (map_homeomorph_bijective e x)
  obtain ⟨f, hx, b, hb⟩ :=
    exists_homeomorph_map_eq_conj_of_model hg (MulAut.congr E φ)
  have hfx : (e.trans (f.trans e.symm)) x = x := (congrArg e.symm hx).trans (e.symm_apply_apply x)
  refine ⟨e.trans (f.trans e.symm), hfx, E.symm b, fun a => E.injective ?_⟩
  have h1 : E (mapOfEq ((e.trans (f.trans e.symm) : S ≃ₜ S) : C(S, S)) hfx a) =
      mapOfEq (f : C(Canon.HandlebodyProfile.Surface g, Canon.HandlebodyProfile.Surface g)) hx
        (E a) := by
    induction a using Path.Homotopic.Quotient.ind with | mk α => ?_
    simp only [E, MulEquiv.ofBijective_apply, mapOfEq_apply]
    simp only [FundamentalGroup.map_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg _ (Path.ext (funext fun t => e.apply_symm_apply _))
  rw [h1, hb]
  simp only [MulAut.conj_apply, map_mul, map_inv, MulEquiv.apply_symm_apply]
  rw [show (MulAut.congr E φ) (E a) = E (φ (E.symm (E a))) from rfl, E.symm_apply_apply]

end Surface
