import Canon.Lemmas.Bordism.HaloGluing
import Canon.Lemmas.Bordism.HalationSum

/-!
# Germs of halations as partial maps

## Main definitions

* `germMap`: a germ, as a partial map of the ambient manifolds.

## Main results

* `isHaloMapAt_germMap`, `carriesNormal_of_preservesCoorientation`: a germ over a local
  diffeomorphism that preserves coorientations is a local diffeomorphism of halations.
-/

open CategoryTheory Set Topology Manifold Module TopologicalSpace SmoothManifoldCat
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas

section Germ

variable {X X' Y : SmoothManifoldCat} {k : ℕ} {h : X.CoorientedHalation k}
  {h' : X'.CoorientedHalation k}

open Classical in
/-- A germ of a map of halations, as a partial map. -/
def germMap {f : X.M → Y.M} (ψ : h.Germ Y f) (y : Option h.Y.M) : Option Y.M :=
  y.bind fun y => if hy : y ∈ ψ.nbhd.1 then some (ψ.toEmb.toFun ⟨y, hy⟩) else none

/-- The partial map of a germ where the germ is defined. -/
theorem germMap_some {f : X.M → Y.M} (ψ : h.Germ Y f) {y : h.Y.M} (hy : y ∈ ψ.nbhd.1) :
    germMap ψ (some y) = some (ψ.toEmb.toFun ⟨y, hy⟩) := by
  simp [germMap, hy]

/-- The smooth map of a germ. -/
def germHom {f : X.M → Y.M} (ψ : h.Germ Y f) : h.Y.ofOpens ψ.nbhd.1 ⟶ Y := ψ.toEmb.toHom

/-- A germ whose derivative respects coorientations is a local diffeomorphism of halations. -/
theorem isHaloMapAt_germMap {f : X.M → X'.M} (ψ : h.Germ h'.Y (h'.emb.toFun ∘ f)) {x : X.M}
    (hx : CarriesNormal h h' x (f x) (mfderiv h.Y.I h'.Y.I (ψ.toEmb.toFun : ψ.nbhd.1 → h'.Y.M)
      ⟨h.emb.toFun x, ψ.nbhd.2.1 ⟨x, rfl⟩⟩)) : IsHaloMapAt h h' (germMap ψ) x (f x) := by
  let p : ψ.nbhd.1 := ⟨h.emb.toFun x, ψ.nbhd.2.1 ⟨x, rfl⟩⟩
  have hv : IsLocalDiffeomorphAt h.Y.I h.Y.I ∞ (Subtype.val : ψ.nbhd.1 → h.Y.M) p :=
    Manifold.isLocalDiffeomorph_subtype_val ψ.nbhd.1 p
  have hψ : IsLocalDiffeomorphAt h.Y.I h'.Y.I ∞ (ψ.toEmb.toFun : ψ.nbhd.1 → h'.Y.M) p :=
    ψ.isSmoothEmbedding_toEmb.isLocalDiffeomorph_of_isOpen_range (ψ.isOpen_range h'.dim_eq) p
  have hp : hv.localInverse (h.emb.toFun x) = p :=
    hv.localInverse_left_inv hv.localInverse_mem_target
  have hr : ∀ᶠ y in 𝓝 (h.emb.toFun x), (hv.localInverse y : h.Y.M) = y :=
    hv.localInverse_eventuallyEq_right
  refine ⟨ψ.toEmb.toFun ∘ hv.localInverse,
    hv.localInverse_isLocalDiffeomorphAt.comp h'.Y.I h'.Y.M (hp.symm ▸ hψ), ?_, ?_, ?_⟩
  · exact (congrArg ψ.toEmb.toFun hp).trans (ψ.apply_emb x)
  · filter_upwards [hr] with y hy
    exact (congrArg (fun y => germMap ψ (some y)) hy).symm.trans
      (germMap_some ψ (hv.localInverse y).2)
  · have hd : MDifferentiableAt h.Y.I h.Y.I hv.localInverse (h.emb.toFun x) :=
      hv.localInverse_mdifferentiableAt (by simp)
    have h₁ := mfderiv_comp_of_eq (hψ.mdifferentiableAt (by simp)) hd hp
    have h₂ := mfderiv_comp_of_eq (hv.mdifferentiableAt (by simp)) hd hp
    have h₃ : mfderiv h.Y.I h.Y.I (Subtype.val ∘ hv.localInverse) (h.emb.toFun x) =
        .id ℝ _ := (Filter.EventuallyEq.mfderiv_eq hr).trans mfderiv_id
    rw [h₃, Manifold.mfderiv_opens_subtype_val] at h₂
    have h₄ : (mfderiv h.Y.I h.Y.I hv.localInverse (h.emb.toFun x) : h.Y.E →L[ℝ] h.Y.E) =
      .id ℝ _ := h₂.symm
    have h₅ := mfderiv_congr_base (Y := h.Y.ofOpens ψ.nbhd.1) (Y' := h'.Y) ψ.toEmb.toFun hp
    have h₆ : (mfderiv h.Y.I h'.Y.I (ψ.toEmb.toFun ∘ hv.localInverse) (h.emb.toFun x) :
        h.Y.E →L[ℝ] h'.Y.E) = mfderiv h.Y.I h'.Y.I (ψ.toEmb.toFun : ψ.nbhd.1 → h'.Y.M) p :=
      h₁.trans ((congrArg₂ ContinuousLinearMap.comp h₅ h₄).trans (ContinuousLinearMap.comp_id _))
    exact h₆ ▸ hx

/-- A germ over a local diffeomorphism that preserves coorientations induces an isomorphism of the
normal spaces with their orientations. -/
theorem carriesNormal_of_preservesCoorientation (f : X ⟶ X')
    {ψ : h.Germ h'.Y (h'.emb.toFun ∘ f.1)} (hψ : ψ.PreservesCoorientation) {x : X.M}
    (hf : IsLocalDiffeomorphAt X.I X'.I ∞ f.1 x) :
    CarriesNormal h h' x (f.1 x) (mfderiv h.Y.I h'.Y.I (ψ.toEmb.toFun : ψ.nbhd.1 → h'.Y.M)
      ⟨h.emb.toFun x, ψ.nbhd.2.1 ⟨x, rfl⟩⟩) := by
  have hc : h.emb.codim = h'.emb.codim := by
    rw [codim_eq_sub h (hf.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.finrank_eq]
    exact (codim_eq_sub h' rfl).symm
  obtain ⟨Q, hQ⟩ := exists_normalEquiv_of_piece (e := h.emb) (e' := h'.emb) (U := ψ.nbhd)
    (germHom ψ) f hf
    (ψ.isSmoothEmbedding_toEmb.isLocalDiffeomorph_of_isOpen_range (ψ.isOpen_range h'.dim_eq) _)
    ψ.apply_emb
  obtain ⟨b, c, hb, hco, hbc⟩ := hψ x
  refine ⟨hc, Q, hQ, ?_⟩
  rw [← hb, ← hco, ← Basis.orientation_map, ← Basis.orientation_reindex]
  congr 1
  refine Basis.eq_of_apply_eq fun j => ?_
  obtain ⟨v, hv, hv'⟩ := hbc (Fin.cast hc.symm j) j rfl
  rw [Basis.reindex_apply, Basis.map_apply, hv']
  exact (congrArg Q hv).trans (hQ v)

/-- A germ that induces isomorphisms of the normal spaces with their orientations preserves
coorientations. -/
theorem preservesCoorientation_of_carriesNormal {f : X.M → X'.M}
    {ψ : h.Germ h'.Y (h'.emb.toFun ∘ f)} (hψ : ∀ x, CarriesNormal h h' x (f x)
      (mfderiv h.Y.I h'.Y.I (ψ.toEmb.toFun : ψ.nbhd.1 → h'.Y.M)
        ⟨h.emb.toFun x, ψ.nbhd.2.1 ⟨x, rfl⟩⟩)) : ψ.PreservesCoorientation := by
  intro x
  obtain ⟨hc, Q, hQ, ho⟩ := hψ x
  obtain ⟨V, hV, _, -, -, hb⟩ := h.coorientation.exists_frame x
  obtain ⟨b, -, hbo⟩ := hb x (mem_of_mem_nhds hV)
  refine ⟨b, (b.map Q).reindex (finCongr hc), hbo, ?_, fun i j hij => ?_⟩
  · rw [Basis.orientation_reindex, Basis.orientation_map, hbo, ho]
  · obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (b i)
    refine ⟨v, hv.symm, ?_⟩
    rw [Basis.reindex_apply, Basis.map_apply]
    have hi : (finCongr hc).symm j = i := Fin.ext hij.symm
    rw [hi, ← hv]
    exact hQ v

end Germ

end AdditionalLemmas
