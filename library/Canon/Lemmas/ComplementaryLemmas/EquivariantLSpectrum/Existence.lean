import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.Universal

/-!
# Free 𝕃-spectra and spectrifications exist

## Main results

* `ComplementaryLemmas.exists_free`: every `G`-prespectrum has a free `𝕃`-spectrum.
* `ComplementaryLemmas.exists_spectrification`: every `𝕃`-prespectrum has a spectrification.
-/

open CategoryTheory CoordinateFree OnePoint Topology

noncomputable section

namespace ComplementaryLemmas

variable {G : Type} [Group G] [TopologicalSpace G]
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

/-- The action of `G` on the points of a level of a `G`-prespectrum. -/
@[instance_reducible]
def levelAction (E : GPrespectrum.{0, 0, 0} 𝒰) (V : 𝒰.indexingSet) : MulAction G (E.space V) where
  smul := E.act V
  one_smul := E.act_one V
  mul_smul := E.act_mul V

/-- The families that come from maps of prespectra. -/
def IsPrespectrumMap (E : GPrespectrum.{0, 0, 0} 𝒰) (Y : GLSpectrum 𝒰)
    (φ : ∀ V, E.space V → Y.obj.space V) : Prop :=
  (∀ V, Continuous (φ V)) ∧ (∀ V, φ V (E.base V) = Y.obj.base V) ∧
    ∀ V W h p, φ W (E.structureMap V W h p) = Y.obj.structureMap V W h (φ V p.1, p.2)

/-- The map of prespectra that such a family is. -/
def IsPrespectrumMap.hom {E : GPrespectrum.{0, 0, 0} 𝒰} {Y : GLSpectrum 𝒰}
    {φ : ∀ V, E.space V → Y.obj.space V} (h : IsPrespectrumMap E Y φ) :
    E.toPrespectrum ⟶ Y.obj.toPrespectrum :=
  ⟨fun V => ⟨φ V, h.1 V⟩, h.2.1, h.2.2⟩

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

/-- The families that come from maps of prespectra are a stable property. -/
theorem isStableProperty_isPrespectrumMap (E : GPrespectrum.{0, 0, 0} 𝒰) :
    letI := levelAction E; IsStableProperty (IsPrespectrumMap E) := by
  let := levelAction E
  refine ⟨fun Y φ h => ⟨fun V => continuous_pi fun i => (h i).1 V, fun V => funext fun i =>
    (h i).2.1 V, fun V W hVW p => funext fun i => (h i).2.2 V W hVW p⟩, fun {Y Z} j hj φ h =>
    ⟨fun V => (hj V).continuous_iff.2 (h.1 V), fun V => (hj V).injective ?_,
      fun V W hVW p => (hj W).injective ?_⟩, fun {Y φ} h => ?_⟩
  · exact (h.2.1 V).trans (j.hom.toHom.map_base V).symm
  · exact (h.2.2 V W hVW p).trans (j.hom.toHom.map_structureMap V W hVW (φ V p.1, p.2)).symm
  · have hc (V) : Continuous fun q : E.space V × G => φ V (E.act V q.2 q.1) :=
      (h.1 V).comp ((E.continuous_act V).comp continuous_swap)
    refine ⟨fun V x => (hc V).comp (continuous_const.prodMk continuous_id), fun V => ?_,
      fun V => ?_, fun V W hVW p => ?_⟩
    · exact (ContinuousMap.curry ⟨_, hc V⟩).continuous
    · exact ContinuousMap.ext fun g => (congrArg (φ V) (E.act_base V g)).trans (h.2.1 V)
    · refine ContinuousMap.ext fun g => ?_
      obtain ⟨x, a⟩ := p
      refine (congrArg (φ W) ?_).trans (h.2.2 V W hVW (E.act V g x, a.map (actComplement 𝒰 V W g)))
      induction a using OnePoint.rec with
      | infty =>
        exact (congrArg (E.act W g) (E.structureMap_infty V W hVW x)).trans
          ((E.act_base W g).trans (E.structureMap_infty V W hVW _).symm)
      | coe a => exact (E.structureMap_act V W hVW g x a _ rfl).symm

/-- Every `G`-prespectrum `E` has a free `𝕃`-spectrum. -/
theorem exists_free (E : GPrespectrum.{0, 0, 0} 𝒰) :
    ∃ (Y : GLSpectrum 𝒰) (η : E.toPrespectrum ⟶ Y.obj.toPrespectrum),
      (∀ V g x, η.map V (E.act V g x) = Y.obj.act V g (η.map V x)) ∧
      IsGeneratedBy Y (fun V x => η.map V x) ∧
        ∀ (Z : GLSpectrum 𝒰) (f : E.toPrespectrum ⟶ Z.obj.toPrespectrum),
          ∃! φ : Y ⟶ Z, η ≫ φ.hom.toHom = f := by
  let := levelAction E
  obtain ⟨Y, u, hu, hG, hgen, huniv⟩ := exists_universal (isStableProperty_isPrespectrumMap E)
  refine ⟨Y, hu.hom, hG, hgen, fun Z f => ?_⟩
  obtain ⟨φ, hφ, hφ'⟩ := huniv Z (fun V => f.map V) ⟨fun V => (f.map V).continuous, f.map_base,
    f.map_structureMap⟩
  exact ⟨φ, Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext (hφ V)), fun ψ hψ =>
    hφ' ψ fun V x => congrArg (fun k => k.map V x) hψ⟩

/-- The families that come from maps of `𝕃`-prespectra are a stable property. -/
theorem isStableProperty_isLMap (D : GLPrespectrum 𝒰) :
    letI := levelAction D.toGPrespectrum
    IsStableProperty fun (Y : GLSpectrum 𝒰) (φ : ∀ V, D.space V → Y.obj.space V) =>
      IsPrespectrumMap D.toGPrespectrum Y φ ∧
        ∀ {V W : 𝒰.indexingSet} (p : ThomPoint V.1 W.1) x,
          φ W (D.isom p x) = Y.obj.isom p (φ V x) := by
  let := levelAction D.toGPrespectrum
  have hs := isStableProperty_isPrespectrumMap D.toGPrespectrum
  refine ⟨fun Y φ h => ⟨hs.pi Y φ fun i => (h i).1, fun p x => funext fun i => (h i).2 p x⟩,
    fun {Y Z} j hj φ h => ⟨hs.of_isEmbedding j hj φ h.1, fun {V W} p x => (hj W).injective ?_⟩,
    fun {Y φ} h => ?_⟩
  · exact (h.2 p x).trans (j.hom.map_isom p _).symm
  · obtain ⟨hc, h'⟩ := hs.coinduced h.1
    refine ⟨hc, h', fun {V W} p x => ContinuousMap.ext fun g => ?_⟩
    exact (congrArg (φ W) (D.isom_conj g p x).symm).trans (h.2 _ _)

/-- Every `𝕃`-prespectrum `D` has a spectrification: an `𝕃`-spectrum with a map from `D` that is
equivariant and commutes with the linear isometries, and through which every map of `𝕃`-prespectra
from `D` to an `𝕃`-spectrum factors uniquely. -/
theorem exists_spectrification (D : GLPrespectrum 𝒰) :
    ∃ (Y : GLSpectrum 𝒰) (η : D ⟶ Y.obj),
      (∀ V g x, η.toHom.map V (D.act V g x) = Y.obj.act V g (η.toHom.map V x)) ∧
      IsGeneratedBy Y (fun V x => η.toHom.map V x) ∧
        ∀ (Z : GLSpectrum 𝒰) (f : D ⟶ Z.obj), ∃! φ : Y ⟶ Z, η ≫ φ.hom = f := by
  let := levelAction D.toGPrespectrum
  obtain ⟨Y, u, hu, hG, hgen, huniv⟩ := exists_universal (isStableProperty_isLMap D)
  refine ⟨Y, ⟨hu.1.hom, hu.2⟩, hG, hgen, fun Z f => ?_⟩
  obtain ⟨φ, hφ, hφ'⟩ := huniv Z (fun V => f.toHom.map V) ⟨⟨fun V => (f.toHom.map V).continuous,
    f.toHom.map_base, f.toHom.map_structureMap⟩, f.map_isom⟩
  exact ⟨φ, GLPrespectrum.Hom.ext (Prespectrum.Hom.ext (funext fun V =>
    ContinuousMap.ext (hφ V))), fun ψ hψ => hφ' ψ fun V x => congrArg (fun k => k.toHom.map V x) hψ⟩

end ComplementaryLemmas
