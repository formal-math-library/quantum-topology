import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.SphereModule

/-!
# Tests for the comparison of orthogonal spectra and equivariant S-modules

The tests give the universal property of the Thom spectra `M_V`.
-/

namespace ComplementaryLemmas.SModuleComparisonSanity

open CategoryTheory CoordinateFree CoordinateFreeOrthogonalSpectrum GLSpectrum

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}
  (e : FixedUnitVector 𝒰)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
/-- Every universe has a fixed unit vector. -/
theorem nonempty_fixedUnitVector : Nonempty (FixedUnitVector 𝒰) := by
  obtain ⟨v, h0, hfix⟩ := 𝒰.exists_fixed
  refine ⟨⟨‖v‖⁻¹ • v, ?_, fun g => ?_⟩⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  · rw [map_smul, hfix]

/-- The maps out of the Thom spectrum `M_V` are the families of points of the pairs `(f, w)`. -/
theorem bijective_thom (V : GInnerProductSpace.{0, 0} G) (Z : GLSpectrum 𝒰) :
    Function.Bijective fun f : e.thom V ⟶ Z => (e.thomFamily V).postcomp f.hom :=
  ⟨fun _ _ => e.thom_hom_ext, fun k => ⟨e.thomLift k, e.thomFamily_lift k⟩⟩

/-- The maps of `𝕃`-spectra from the spectrification of `ℙX` to `E` are the maps of prespectra
`ℙX → E` that commute with the linear isometries. -/
theorem nonempty_ofOrthogonal_equiv (F : OrthogonalGSpectrum.PrespectrumForget 𝒰)
    (X : OrthogonalGSpectrum.{0} G) (E : GLSpectrum 𝒰) :
    Nonempty ((spectrification.obj ((underlyingGLPrespectrum F).obj X) ⟶ E) ≃
      {f : (F.functor.obj X).toPrespectrum ⟶ E.obj.toPrespectrum //
        ∀ {V W : 𝒰.indexingSet} (p : ThomPoint V.1 W.1) (x : (F.functor.obj X).space V),
          f.map W (((underlyingGLPrespectrum F).obj X).isom p x) = E.obj.isom p (f.map V x)}) :=
  ⟨(spectrificationAdjunction.homEquiv _ E).trans
    { toFun f := ⟨f.toHom, f.map_isom⟩
      invFun f := ⟨f.1, f.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }⟩

end ComplementaryLemmas.SModuleComparisonSanity
