/-
The bundle associated with a torsor and a representation is a vector bundle.
-/
import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.Invariant
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Bundle
import Canon.Lemmas.ClassicalLanglands.FrameRank
import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedPairing
import Canon.Lemmas.ClassicalLanglands.SquareRoot.ProjectiveDescent
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TorsorSections
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Associated bundles of torsors are vector bundles

For a torsor and a representation `V` of dimension `n` there are, near every point of the base,
`n` equivariant sections that span `B ⊗ V` over the functions `B` on the preimage: over an affine
open set the equivariant elements form a finite projective module of rank `n` whose base change
is `B ⊗ V`, and such a module has `n` elements spanning it near a given prime. These sections
form a frame, so the associated bundle is locally free of rank `n`.

## Main results

* `ClassicalLanglands.IsTorsorAction.exists_frame`
* `ClassicalLanglands.IsTorsorAction.isLocallyFreeOfRank_associatedBundle`
* `ClassicalLanglands.IsTorsorAction.isQuasicoherent_associatedBundle`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace TensorProduct AlgebraicGeometry Opposite

namespace Module

/-- A finite projective module has, near a prime, as many generators as its rank there. -/
theorem exists_smul_mem_span_of_rankAtStalk {A M : Type u} [CommRing A] [AddCommGroup M]
    [Module A M] [Module.Finite A M] [Module.Projective A M] (p : PrimeSpectrum A) :
    ∃ (m : Fin (Module.rankAtStalk M p) → M) (s : A), s ∉ p.asIdeal ∧
      ∀ x : M, s • x ∈ Submodule.span A (Set.range m) := by
  classical
  let S := p.asIdeal.primeCompl
  have : Module.Free (Localization S) (LocalizedModule S M) := free_of_flat_of_isLocalRing
  let b : Module.Basis (Fin (Module.rankAtStalk M p)) (Localization S) (LocalizedModule S M) :=
    Module.finBasisOfFinrankEq (Localization S) (LocalizedModule S M) rfl
  choose ms hms using fun i => LocalizedModule.induction_on (S := S)
    (β := fun z => ∃ mt : M × S, LocalizedModule.mk mt.1 mt.2 = z)
    (fun m t => ⟨(m, t), rfl⟩) (b i)
  let m := fun i => (ms i).1
  have hx (x : M) : ∃ t : A, t ∈ S ∧ t • x ∈ Submodule.span A (Set.range m) := by
    have h : ∀ z ∈ Submodule.span (Localization S) (Set.range b),
        ∃ t : S, ∃ w ∈ Submodule.span A (Set.range m),
          (t : A) • z = LocalizedModule.mk w 1 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        refine ⟨(ms i).2, m i, Submodule.subset_span ⟨i, rfl⟩, ?_⟩
        rw [← hms i, LocalizedModule.smul'_mk]
        exact LocalizedModule.mk_cancel _ _
      | zero => exact ⟨1, 0, zero_mem _, by simp⟩
      | add z z' _ _ hz hz' =>
        obtain ⟨t, w, hw, ht⟩ := hz
        obtain ⟨t', w', hw', ht'⟩ := hz'
        refine ⟨t * t', (t' : A) • w + (t : A) • w', add_mem (Submodule.smul_mem _ _ hw)
          (Submodule.smul_mem _ _ hw'), ?_⟩
        rw [Submonoid.coe_mul, smul_add, mul_smul, mul_smul, smul_comm (t : A) (t' : A) z, ht, ht',
          LocalizedModule.smul'_mk, LocalizedModule.smul'_mk, LocalizedModule.mk_add_mk]
        simp
      | smul c z _ hz =>
        obtain ⟨t, w, hw, ht⟩ := hz
        obtain ⟨⟨a, u⟩, hu⟩ := IsLocalization.surj S c
        refine ⟨u * t, a • w, Submodule.smul_mem _ _ hw, ?_⟩
        rw [Submonoid.coe_mul, mul_smul, smul_comm (t : A) c z, ht,
          ← IsScalarTower.algebraMap_smul (Localization S) (u : A), ← mul_smul,
          mul_comm _ c, hu, IsScalarTower.algebraMap_smul, LocalizedModule.smul'_mk]
    obtain ⟨t, w, hw, ht⟩ := h (LocalizedModule.mk x 1) (b.span_eq.symm ▸ Submodule.mem_top)
    rw [LocalizedModule.smul'_mk, LocalizedModule.mk_eq] at ht
    obtain ⟨c, hc⟩ := ht
    refine ⟨c * t, S.mul_mem c.2 t.2, ?_⟩
    simp only [one_smul, Submonoid.smul_def] at hc
    rw [mul_smul, hc]
    exact Submodule.smul_mem _ _ hw
  choose t htS ht using hx
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := A) (M := M)
  refine ⟨m, ∏ g ∈ G, t g, S.prod_mem fun g _ => htS g, fun x => ?_⟩
  induction (hG.symm ▸ Submodule.mem_top : x ∈ Submodule.span A (G : Set M)) using
    Submodule.span_induction with
  | mem g hg =>
    rw [← Finset.prod_erase_mul G t hg, mul_smul]
    exact Submodule.smul_mem _ _ (ht g)
  | zero => rw [smul_zero]; exact zero_mem _
  | add z z' _ _ hz hz' => rw [smul_add]; exact add_mem hz hz'
  | smul c z _ hz => rw [smul_comm]; exact Submodule.smul_mem _ _ hz

end Module

namespace ClassicalLanglands.IsTorsorAction

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y P : Scheme.{u}} {f : Y ⟶ Spec (.of k)} {π : P ⟶ Y}
  {α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P}
  {hα : α ≫ π = pullback.fst _ _ ≫ π} (hT : IsTorsorAction f π α hα)

include hT

/-- Invariant functions on a torsor come uniquely from the base. -/
theorem existsUnique_toTotal (U : Y.Opens) (a : totalSections f π U)
    (ha : projMap (H := H) f π U a = actMap f π α hα U a) :
    ∃! r : Γ(Y, U), SquareRoot.toTotal f π U r = a :=
  have := hT.flat
  have := hT.surjective
  have := hT.locallyOfFinitePresentation
  existsUnique_app_eq_of_projMap_eq_actMap f π α hα hT.isPullback ha

attribute [local instance] totalAlgebra

/-- **Local frames**: near every point, `dim V` equivariant sections span the functions on the
preimage with values in `V`. -/
theorem exists_frame (V : FDComod.{u, u} k H) (y : Y) :
    ∃ (U : Y.Opens) (e : Fin (Module.finrank k V) → equivariantSections f π α hα V U),
      y ∈ U ∧ Submodule.span (totalSections f π U) (Set.range fun i => (e i).1) = ⊤ := by
  have := hT.isAffineHom
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
  have := hT.faithfullyFlat_totalSections hU
  let δ := comodOfFDComod V
  let ρ := coactionMap f π α hα hU
  obtain ⟨hfin, hproj⟩ := δ.finite_projective_equivariantElements ρ
    (hT.assoc_rTensor_coactionMap hU) (hT.rid_counit_coactionMap hU) (hT.bijective_shearMap hU)
  let p : PrimeSpectrum (overSections f U) := hU.primeIdealOf ⟨y, hyU⟩
  -- the rank at `p` is that of `B ⊗ V` at a prime over it
  obtain ⟨p', hp'⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat
    (A := overSections f U) (B := totalSections f π U) p
  have hbij := δ.bijective_liftBaseChange_equivariantElements ρ
    (hT.assoc_rTensor_coactionMap hU) (hT.rid_counit_coactionMap hU) (hT.bijective_shearMap hU)
  have hrank : Module.rankAtStalk (δ.equivariantElements ρ) p = Module.finrank k V := by
    have : Nontrivial (totalSections f π U) := p'.nontrivial
    rw [← hp', ← Module.rankAtStalk_baseChange,
      Module.rankAtStalk_eq_of_equiv (LinearEquiv.ofBijective _ hbij),
      Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id,
      Module.finrank_baseChange]
  obtain ⟨m, s, hs, hm⟩ := hrank ▸ Module.exists_smul_mem_span_of_rankAtStalk
    (M := δ.equivariantElements ρ) p
  let U' : Y.Opens := Y.basicOpen (show Γ(Y, U) from s)
  have hU' : U' ≤ U := Y.basicOpen_le _
  have hy : y ∈ U' := by
    have : p ∈ hU.fromSpec ⁻¹ᵁ U' := by
      rw [IsAffineOpen.fromSpec_preimage_basicOpen]
      exact hs
    exact (congrArg (· ∈ U') (hU.fromSpec_primeIdealOf ⟨y, hyU⟩)).mp this
  refine ⟨U', fun i => equivariantRes f π α hα V hU'
    ⟨(m i).1, (mem_equivariantSections_iff f π α hα hU V _).2 (m i).2⟩, hy, ?_⟩
  let S := Submodule.span (totalSections f π U') (Set.range fun i =>
    (totalRes f π hU').toLinearMap.rTensor V (m i).1)
  change S = ⊤
  let res := (totalRes f π hU').toLinearMap.rTensor V
  have hspan : ∀ x ∈ Submodule.span (overSections f U) (Set.range m),
      res (x : totalSections f π U ⊗[k] V) ∈ S := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp [res]
    | add x x' _ _ hx hx' => simpa [res] using add_mem hx hx'
    | smul c x _ hx =>
      rw [Submodule.coe_smul, ← algebraMap_smul (totalSections f π U) c]
      exact (totalRes_smul f π V hU' _ _).symm ▸ Submodule.smul_mem _ _ hx
  have hunit : IsUnit (totalRes f π hU' (algebraMap (overSections f U) (totalSections f π U) s)) :=
    by
    have e : totalRes f π hU' (algebraMap (overSections f U) (totalSections f π U) s) =
        (π.app U').hom ((Y.presheaf.map (homOfLE hU').op).hom s) :=
      (congrArg _ (baseMap_apply f π U s)).trans (totalRes_app f π hU' s)
    rw [e]
    exact (RingedSpace.isUnit_res_basicOpen _ (show Γ(Y, U) from s)).map (π.app U').hom
  have hM : ∀ x : δ.equivariantElements ρ, res x.1 ∈ S := fun x => by
    have h := hspan _ (hm x)
    rw [Submodule.coe_smul, ← algebraMap_smul (totalSections f π U) s] at h
    refine (Submodule.smul_mem_iff_of_isUnit S hunit).1 ?_
    exact (totalRes_smul f π V hU' _ _) ▸ h
  have hall : ∀ w, res w ∈ S := fun w => by
    obtain ⟨z, rfl⟩ := hbij.2 w
    induction z using TensorProduct.induction_on with
    | zero => simp [res]
    | add a b ha hb => simpa only [map_add] using add_mem ha hb
    | tmul b x =>
      rw [LinearMap.liftBaseChange_tmul]
      exact (totalRes_smul f π V hU' _ _).symm ▸ Submodule.smul_mem _ _ (hM x)
  refine eq_top_iff.2 ?_
  rintro w -
  induction w using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | tmul b v =>
    have hv : b ⊗ₜ[k] v = b • res (1 ⊗ₜ v) := by
      simp [res, TensorProduct.smul_tmul']
    rw [hv]
    exact Submodule.smul_mem _ _ (hall _)

/-- **The bundle associated with a torsor and a representation is locally free**, of rank the
dimension of the representation. -/
theorem isLocallyFreeOfRank_associatedBundle (V : FDComod.{u, u} k H) :
    Scheme.Modules.IsLocallyFreeOfRank (Module.finrank k V) (associatedBundle f π α hα V) := by
  refine Scheme.Modules.isLocallyFreeOfRank_of_frames fun y => ?_
  obtain ⟨U, e, hy, he⟩ := hT.exists_frame V y
  refine ⟨U, e, hy, fun W hW => ?_⟩
  obtain ⟨b, hb⟩ := SquareRoot.exists_basis_of_frame f π α hα hT.existsUnique_toTotal
    (SquareRoot.span_equivariantRes f π α hα he hW)
  have h := b.equivFun.symm.bijective
  convert! h using 1
  funext c
  rw [Module.Basis.equivFun_symm_apply, hb]
  rfl

/-- The bundle associated with a torsor is quasi-coherent. -/
theorem isQuasicoherent_associatedBundle (V : FDComod.{u, u} k H) :
    (associatedBundle f π α hα V).IsQuasicoherent :=
  (hT.isLocallyFreeOfRank_associatedBundle V).isVectorBundle.isQuasicoherent

end ClassicalLanglands.IsTorsorAction
