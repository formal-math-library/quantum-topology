/-
Equivalent complexes triangulate isomorphic manifolds.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Isomorphisms
import Canon.Lemmas.DefectTQFT.Bord.TopIsoComp
import Canon.Lemmas.OrientedStratified.OrientationClosed
import Canon.Lemmas.OrientedStratified.Proofs.StrataSmoothing

/-!
# Equivalent complexes triangulate isomorphic manifolds

A complex determines the decorated manifold with smooth strata that it triangulates, up to dimension
three.

## Main results

* `OrientedStratified.Stratification.isOrientedIsoAt_of_isTopOriented`
* `DefectTQFT.StratifiedComplex.IsDecoratedTriangulation.equivalent`,
  `DefectTQFT.StratifiedComplex.IsDecoratedTriangulation.equivalent_of_le_one`
-/

open Set Filter Topology OrientedStratified OrientedStratified.Stratification SignedModel

noncomputable section

universe u v

namespace OrientedStratified.Stratification

variable {n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {S : Stratification fullSpace n X} {S' : Stratification fullSpace n Y}

/-- A homeomorphism that is an isomorphism on all strata preserves the orientations of the manifolds
if these are the orientations of the strata of top dimension. -/
theorem isOrientedIsoAt_of_isTopOriented (hS : S.IsTopOriented) (hS' : S'.IsTopOriented)
    (f : X ≃ₜ Y) (hf : ∀ x, S.IsIsoAt S' f x) (x : X) : S.IsOrientedIsoAt S' f x := by
  refine ⟨MaximalAtlas.isIsoAt_of_frequently f.continuous f.injective ?_, hf x⟩
  refine (mem_closure_iff_frequently.1 (S.dense_stratum_self x)).mono fun y hy => ?_
  obtain ⟨φ, hφ, hφi⟩ := (hf y).2 n hy
  have hφc := hφi.continuousAt
  obtain ⟨e, he, e', he', hye, hm, heq⟩ := hφi
  obtain ⟨d, hd, hyd, hde⟩ := hS e he _ hye
  obtain ⟨d', hd', hyd', hde'⟩ := hS' e' he' _ (hm hye)
  have key : ∀ᶠ z : S.stratum n in 𝓝 ⟨y, hy⟩, f z ∈ d'.source ∧ d' (f z) = d z := by
    filter_upwards [hφ, hde, hφc.eventually hde', e.open_source.mem_nhds hye,
      (continuous_subtype_val.continuousAt.comp hφc).preimage_mem_nhds
        (d'.open_source.mem_nhds hyd')] with z h1 h2 h3 h4 h5
    rw [← h1]
    exact ⟨h5, h3.trans ((heq h4).trans h2.symm)⟩
  have key' := (eventually_nhds_subtype_iff (S.stratum n) ⟨y, hy⟩
    fun z => f z ∈ d'.source ∧ d' (f z) = d z).1 key
  rw [nhdsWithin_eq_nhds.2 (S.isOpen_stratum_self.mem_nhds hy)] at key'
  obtain ⟨U, hU, hUo, hyU⟩ := _root_.eventually_nhds_iff.1 key'
  refine ⟨d.restr U, S.orientation.restr_mem hd hUo, d', hd', ?_⟩
  rw [d.restr_source' U hUo]
  exact ⟨⟨hyd, hyU⟩, fun z hz => (hU z hz.2).1, fun z hz => (hU z hz.2).2⟩

end OrientedStratified.Stratification

namespace DefectTQFT.StratifiedComplex.IsDecoratedTriangulation

variable {n : ℕ} {L : Fin (n + 1) → Type u} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {M : Decorated fullSpace L X} {M' : Decorated fullSpace L Y} {P P' : StratifiedComplex L 0}
  {h : P.Space ≃ₜ X} {h' : P'.Space ≃ₜ Y}

/-- **Equivalent complexes triangulate isomorphic manifolds**, up to dimension three. -/
theorem equivalent (hn : n ≤ 3) [CompactSpace X] (hM : M.IsTopOriented) (hM' : M'.IsTopOriented)
    (hp : ∀ x, M.IsProductAt x) (hh : P.IsDecoratedTriangulation M h)
    (hh' : P'.IsDecoratedTriangulation M' h') (e : Equivalent P P') : M.Equivalent M' := by
  obtain ⟨e⟩ := e
  have hh'' := hh'.trans_isTopIso e.isTopIso
  let f : X ≃ₜ Y := h.symm.trans (e.toHomeomorph.trans h')
  have hl : ∀ x, M'.label (f x) = M.label x := fun x => Option.some_inj.1
    ((hh''.labelAt_eq (h.symm x)).symm.trans ((hh.labelAt_eq (h.symm x)).trans
      (congrArg (fun y => some (M.label y)) (h.apply_symm_apply x))))
  have hf : ∀ x, M.IsTopIsoAt M'.toStratification f x :=
    hh.isTopIsoAt (exists_mem_stratum M) hh'' (exists_mem_stratum M') fun j x y _ =>
      iff_of_true (mem_interiorPoints_fullSpace _ x) (mem_interiorPoints_fullSpace _ y)
  obtain ⟨Φ, hΦ, -, hi⟩ := exists_isotopy_isIsoAt hn f hf isClosed_empty (by simp) fun x _ => hp x
  -- the labels are constant along the isotopy
  have hs : ∀ x, M.label (Φ.slice 1 x) = M.label x := fun x => by
    let γ (t : unitInterval) : M.stratum (M.label x).1 :=
      ⟨Φ.slice t x, (mem_stratum_iff (fun i => hΦ t i x) _).2 (M.mem_stratum x)⟩
    have hγ : Continuous γ :=
      (Φ.track.continuous.comp (Continuous.prodMk_left x)).snd.subtype_mk _
    have h1 := ((M.isLocallyConstant _).comp_continuous hγ).apply_eq_of_preconnectedSpace 1 0
    exact h1.trans (congrArg M.label (Φ.slice_zero x))
  exact ⟨(Φ.slice 1).trans f, fun x => ⟨isOrientedIsoAt_of_isTopOriented hM hM' _ hi x,
    (hl _).trans (hs x)⟩⟩

/-- In dimensions zero and one every decorated manifold is a product along its strata. -/
theorem equivalent_of_le_one (hn : n ≤ 1) [CompactSpace X] (hM : M.IsTopOriented)
    (hM' : M'.IsTopOriented) (hh : P.IsDecoratedTriangulation M h)
    (hh' : P'.IsDecoratedTriangulation M' h') (e : Equivalent P P') : M.Equivalent M' :=
  hh.equivalent (by omega) hM hM' (fun x => isProductAt_of_eq
    (by have := (M.label x).1.is_le; omega) (M.mem_stratum x)) hh' e

end DefectTQFT.StratifiedComplex.IsDecoratedTriangulation

end
