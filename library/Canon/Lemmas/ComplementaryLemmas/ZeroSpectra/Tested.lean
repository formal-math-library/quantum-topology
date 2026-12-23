import Canon.AlgebraicTopology.Spectrum.Tested
import Canon.Lemmas.ComplementaryLemmas.ZeroSpectra.LSpectra
import Canon.Lemmas.Topology.CocountableSetNat
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Tested spectra over the zero inner product space

## Main results

* `ComplementaryLemmas.ZeroUniverse.isTested_ofBased`: compact Hausdorff spaces are tested.
* `ComplementaryLemmas.ZeroUniverse.isLocallyConstant_of_continuous`: compact Hausdorff spaces do not see
  the cocountable topology.
-/

open CategoryTheory CoordinateFree OnePoint
open CoordinateFree.IndexingSet (mapIsometry)

noncomputable section

namespace ComplementaryLemmas.ZeroUniverse

attribute [local instance] subsingleton_zero subsingleton_univ

theorem isTested_ofBased (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] (z : Z) :
    IsTested (ofBased Z z).obj := fun _ _ _ _ h V => h V Z (.id Z)

/-- Over the zero space a map `T ⋉ (X₁ ∧ ⋯ ∧ Xₙ) → Y` is continuous along compact Hausdorff spaces
over `T × X₁ × ⋯ × Xₙ`. -/
theorem continuous_family {T : Type} [TopologicalSpace T] {n : ℕ}
    {ξ : C(T, LinearIsometrySpace (PiLp 2 fun _ : Fin n => Zero) Zero)}
    {X : Fin n → Prespectrum.{0, 0} (IndexingSet.univ : IndexingSet Zero)}
    {Y : Prespectrum.{0, 0} (IndexingSet.univ : IndexingSet Zero)} (θ : SmashFamily ξ X Y)
    {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] (t : C(K, T)) (V) (W)
    (hW : ∀ k, W.1 = (IndexingSet.imageLevel (ξ (t k)) V).1) (x : C(K, ∀ i, (X i).space (V i))) :
    Continuous fun k => θ.map (t k) V W (hW k) (x k) := by
  have hc : Continuous fun k : K => (OnePoint.some ⟨(k, 0), zero_mem _⟩ :
      OnePoint {p : K × W.1 // (p.2 : Zero) ∈ (IndexingSet.imageLevel (ξ (t p.1)) V).1ᗮ}) :=
    OnePoint.continuous_coe.comp ((continuous_id.prodMk continuous_const).subtype_mk _)
  refine ((θ.continuous_map K t V W (fun k => (hW k).ge) x).comp hc).congr fun k => ?_
  have h (W') (hW') (h) (a) : Y.structureMap W' W h (θ.map (t k) V W' hW' (x k), OnePoint.some a) =
      θ.map (t k) V W (hW k) (x k) := by
    obtain rfl : W' = W := Subsingleton.elim _ _
    obtain rfl : a = 0 := Subtype.ext (Subsingleton.elim _ _)
    exact Y.structureMap_self W' _
  exact h _ rfl _ _

section Maps

variable {𝕃 : LinearIsometriesMonad.{0, 0} Zero} {X : LSpectrum 𝕃} {Z : Type} [TopologicalSpace Z]
  {z : Z}

/-- Over the zero space every map of spectra is a map of `𝕃`-spectra. -/
def lSpectrumHom (f : X.A ⟶ ofBased Z z) : X ⟶ lSpectrum Z z 𝕃 where
  f := f
  h := by
    refine FoundationalLemmas.RelativeSmash.ext_ι fun g V x => ?_
    obtain rfl : g = ⟨LinearIsometry.id⟩ := Subsingleton.elim _ _
    refine ((congrArg ((structureHom Z z 𝕃).hom.map _) (𝕃.map_ι f _ V x)).trans
      (structureHom_ι Z z 𝕃 _ V _)).trans ?_
    have h := map_eq_of_heq (X.a ≫ f) (𝕃.η_eq X.A V x)
    exact (congrArg (fun g : X.A ⟶ X.A => (f.hom.map V (g.hom.map V x) : Z)) X.unit.symm).trans h

/-- Over the zero space a based function from a tested `𝕃`-spectrum that is continuous along compact
Hausdorff spaces is a map. -/
def ofTested (hX : IsTested X.A.obj) (f : X.A.obj.space point → Z)
    (h₀ : f (X.A.obj.base point) = z)
    (hf : ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K]
      (x : C(K, X.A.obj.space point)), Continuous fun k => f (x k)) : X ⟶ lSpectrum Z z 𝕃 :=
  have hb (V) : f ((toBased X.A).hom.map V (X.A.obj.base V)) = z :=
    (congrArg f ((toBased X.A).hom.map_base V)).trans h₀
  have hs (V W h x a) : f ((toBased X.A).hom.map W (X.A.obj.structureMap V W h (x, a))) =
      (ofBased Z z).obj.structureMap V W h (f ((toBased X.A).hom.map V x), a) := by
    refine (congrArg f ((toBased X.A).hom.map_structureMap V W h (x, a))).trans ?_
    induction a using OnePoint.rec with
    | infty => exact h₀
    | coe a => rfl
  lSpectrumHom (ObjectProperty.homMk
    { map := fun V => ⟨fun x => f ((toBased X.A).hom.map V x), hX (ofBased Z z)
        (fun V x => f ((toBased X.A).hom.map V x)) hb hs
        (fun V K _ _ _ x => hf K (((toBased X.A).hom.map V).comp x)) V⟩
      map_base := hb
      map_structureMap := fun V W h p => hs V W h p.1 p.2 })

theorem ofTested_apply (hX : IsTested X.A.obj) (f : X.A.obj.space point → Z) (h₀ hf)
    (x : X.A.obj.space point) : (ofTested (z := z) hX f h₀ hf).f.hom.map point x = f x :=
  congrArg f (toBased_apply X.A x)

end Maps

section Cocountable

open CocountableSetNat (topology finite_of_isCompact isClosed_of_countable)

attribute [local instance] topology

/-- A continuous function from a compact Hausdorff space to the cocountable topology is locally
constant. -/
theorem isLocallyConstant_of_continuous {K : Type} [TopologicalSpace K] [CompactSpace K]
    {f : K → Set (ULift.{0} ℕ)} (hf : Continuous f) : IsLocallyConstant f := by
  refine fun S => isClosed_compl_iff.1 ?_
  have h : (f ⁻¹' S)ᶜ = f ⁻¹' (Sᶜ ∩ Set.range f) := by
    ext k
    simp
  rw [h]
  exact (isClosed_of_countable (((finite_of_isCompact (isCompact_range hf)).subset
    Set.inter_subset_right).countable)).preimage hf

end Cocountable

end ComplementaryLemmas.ZeroUniverse
