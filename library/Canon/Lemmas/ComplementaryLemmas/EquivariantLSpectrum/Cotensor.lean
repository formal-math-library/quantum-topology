/-
The spectra of maps from a compact space to an equivariant spectrum with an action of the linear
isometries.
-/
import Canon.AlgebraicTopology.Spectrum.Equivariant.LSpectrum

/-!
# Cotensors of `𝕃`-prespectra with compact spaces

For a compact Hausdorff space `Q` and an `𝕃`-prespectrum `X` the maps from `Q` to the spaces of `X`
form an `𝕃`-prespectrum, with all structure pointwise (`ComplementaryLemmas.GLPrespectrum.cotensor`). It
maps to `X` by the values at the points of `Q` (`ComplementaryLemmas.GLPrespectrum.cotensorEval`), and it
is an `𝕃`-spectrum when `X` is one (`ComplementaryLemmas.GLPrespectrum.isSpectrum_cotensor`).
-/

open CategoryTheory CoordinateFree OnePoint

noncomputable section

namespace ComplementaryLemmas

/-- Maps from `Q` to the based maps from `S` to `Z` are based maps from `S` to the maps from `Q` to
`Z`, for locally compact spaces `Q` and `S`: if `j` is a homeomorphism from `Y` to the based maps
from `S` to `Z`, the map `s ↦ (a ↦ (q ↦ j (s q) a))` is a homeomorphism from the maps `Q → Y`. -/
theorem isHomeomorph_of_apply_apply {Q S Y Z : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [TopologicalSpace Y] [TopologicalSpace Z] [LocallyCompactSpace Q] [LocallyCompactSpace S]
    {s₀ : S} {z₀ : Z} {j : Y → ContinuousMap.BasedMap s₀ z₀} (hj : IsHomeomorph j)
    (J : C(Q, Y) → ContinuousMap.BasedMap s₀ (ContinuousMap.const Q z₀))
    (hJ : ∀ s a q, (J s).1 a q = (j (s q)).1 a) : IsHomeomorph J := by
  let e := hj.homeomorph
  have he : ∀ y, e y = j y := fun _ => rfl
  let K : ContinuousMap.BasedMap s₀ (ContinuousMap.const Q z₀) × Q → ContinuousMap.BasedMap s₀ z₀ :=
    fun r => ⟨⟨fun a => r.1.1 a r.2, by fun_prop⟩, by
      rw [ContinuousMap.coe_mk, r.1.2, ContinuousMap.const_apply]⟩
  have hK : Continuous K := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    show Continuous fun r : (ContinuousMap.BasedMap s₀ (ContinuousMap.const Q z₀) × Q) × S =>
      r.1.1.1 r.2 r.1.2
    fun_prop
  refine isHomeomorph_iff_exists_inverse.2 ⟨?_, fun F => ⟨fun q => e.symm (K (F, q)), ?_⟩,
    fun s => ContinuousMap.ext fun q => ?_, fun F => Subtype.ext (ContinuousMap.ext fun a =>
      ContinuousMap.ext fun q => ?_), ?_⟩
  · refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _
      (ContinuousMap.continuous_of_continuous_uncurry _ ?_))
    have e1 : Continuous fun r : (C(Q, Y) × S) × Q => (j (r.1.1 r.2)).1 r.1.2 := by
      have := hj.continuous
      fun_prop
    exact e1.congr fun r => (hJ _ _ _).symm
  · exact e.symm.continuous.comp (hK.comp (by fun_prop))
  · rw [ContinuousMap.coe_mk, e.symm_apply_eq, he]
    exact Subtype.ext (ContinuousMap.ext fun a => hJ s a q)
  · exact (hJ _ a q).trans (congrArg (fun g : ContinuousMap.BasedMap s₀ z₀ => g.1 a)
      (e.apply_symm_apply (K (F, q))))
  · exact ContinuousMap.continuous_of_continuous_uncurry _ (e.symm.continuous.comp hK)

namespace GLPrespectrum

variable {G : Type} [Group G] [TopologicalSpace G]
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

/-- The map `X_V → X_W` of one pair `(f, w)` is continuous. -/
theorem continuous_isom_apply (X : GLPrespectrum 𝒰) {V W : 𝒰.indexingSet} (p : ThomPoint V.1 W.1) :
    Continuous (X.isom p) := by
  let o : OnePoint {q : ThomPoint V.1 W.1 // q.isometry ∈ ({p.isometry} : Set _)} :=
    .some ⟨p, rfl⟩
  exact (X.continuous_isom V W {p.isometry} isCompact_singleton).comp
    (continuous_const.prodMk continuous_id : Continuous fun x => (o, x))

/-- The cotensor of an `𝕃`-prespectrum `X` with a compact Hausdorff space `Q`: its spaces are the
spaces of maps `Q → X_V` with the compact-open topology, and all structure is pointwise. -/
def cotensor (Q : Type) [TopologicalSpace Q] [CompactSpace Q] [T2Space Q] (X : GLPrespectrum 𝒰) :
    GLPrespectrum 𝒰 where
  space V := C(Q, X.space V)
  base V := .const Q (X.base V)
  structureMap V W h :=
    ⟨fun p => ⟨fun q => X.structureMap V W h (p.1 q, p.2),
        (X.structureMap V W h).continuous.comp (p.1.continuous.prodMk continuous_const)⟩,
      ContinuousMap.continuous_of_continuous_uncurry _ (by
        show Continuous fun r : (C(Q, X.space V) × OnePoint ↥(W.1 ⊓ V.1ᗮ)) × Q =>
          X.structureMap V W h (r.1.1 r.2, r.1.2)
        fun_prop)⟩
  structureMap_base V W h a := ContinuousMap.ext fun q => X.structureMap_base V W h a
  structureMap_infty V W h s := ContinuousMap.ext fun q => X.structureMap_infty V W h (s q)
  structureMap_self V s := ContinuousMap.ext fun q => X.structureMap_self V (s q)
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ s a b :=
    ContinuousMap.ext fun q => X.structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ (s q) a b
  act V g s := ⟨fun q => X.act V g (s q),
    (X.continuous_act V).comp (continuous_const.prodMk s.continuous)⟩
  continuous_act V := ContinuousMap.continuous_of_continuous_uncurry _ (by
    show Continuous fun r : (G × C(Q, X.space V)) × Q => X.act V r.1.1 (r.1.2 r.2)
    exact (X.continuous_act V).comp (f := fun r : (G × C(Q, X.space V)) × Q =>
      (r.1.1, r.1.2 r.2)) (by fun_prop))
  act_one V s := ContinuousMap.ext fun q => X.act_one V (s q)
  act_mul V g k s := ContinuousMap.ext fun q => X.act_mul V g k (s q)
  act_base V g := ContinuousMap.ext fun _ => X.act_base V g
  structureMap_act V W h g s a b hab :=
    ContinuousMap.ext fun q => X.structureMap_act V W h g (s q) a b hab
  isom p s := ⟨fun q => X.isom p (s q), (X.continuous_isom_apply p).comp s.continuous⟩
  isom_base p := ContinuousMap.ext fun _ => X.isom_base p
  isom_translation h a s := ContinuousMap.ext fun q => X.isom_translation h a (s q)
  isom_comp r p s := ContinuousMap.ext fun q => X.isom_comp r p (s q)
  isom_conj g p s := ContinuousMap.ext fun q => X.isom_conj g p (s q)
  continuous_isom V W K hK := ContinuousMap.continuous_of_continuous_uncurry _ (by
    have e := (X.continuous_isom V W K hK).comp (f := fun r : (OnePoint {p : ThomPoint V.1 W.1 //
      p.isometry ∈ K} × C(Q, X.space V)) × Q => (r.1.1, r.1.2 r.2)) (by fun_prop)
    refine e.congr fun r => ?_
    obtain ⟨⟨o, s⟩, q⟩ := r
    induction o using OnePoint.rec <;> rfl)

/-- The value at the point `q` of `Q`, a map from the cotensor to `X`. -/
def cotensorEval {Q : Type} [TopologicalSpace Q] [CompactSpace Q] [T2Space Q] (X : GLPrespectrum 𝒰)
    (q : Q) : X.cotensor Q ⟶ X where
  toHom :=
    { map V := ⟨fun s : C(Q, X.space V) => s q, by fun_prop⟩
      map_base _ := rfl
      map_structureMap _ _ _ _ := rfl }
  map_isom _ _ := rfl

/-- The cotensor of an `𝕃`-spectrum is an `𝕃`-spectrum. -/
theorem isSpectrum_cotensor {Q : Type} [TopologicalSpace Q] [CompactSpace Q] [T2Space Q]
    {X : GLPrespectrum 𝒰} (hX : Prespectrum.IsSpectrum X.toPrespectrum) :
    Prespectrum.IsSpectrum (X.cotensor Q).toPrespectrum := by
  intro V W h
  have hW : FiniteDimensional ℝ W.1 := W.2.1
  have hWV : FiniteDimensional ℝ ↥(W.1 ⊓ V.1ᗮ) := .of_injective
    (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective _)
  exact isHomeomorph_of_apply_apply (hX V W h) _ fun _ _ _ => rfl

end GLPrespectrum

end ComplementaryLemmas
