import Canon.AlgebraicTopology.Spectrum.Basic


universe u v w w'

open CategoryTheory OnePoint Topology

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

@[ext]
structure SuspensionHom {A : IndexingSet U} {X : Type v} [TopologicalSpace X] (x₀ : X)
    (Y : Prespectrum.{u, w} A) where
  map : ∀ V : A, C(OnePoint ↥V.1 × X, Y.space V)
  map_infty : ∀ V x, map V (∞, x) = Y.base V
  map_base : ∀ V v, map V (v, x₀) = Y.base V
  map_structureMap : ∀ (V W : A) (h : V.1 ≤ W.1) (v : ↥V.1) (a : ↥(W.1 ⊓ V.1ᗮ)) (x : X),
    map W (OnePoint.some ⟨v.1 + a.1, add_mem (h v.2) a.2.1⟩, x) =
      Y.structureMap V W h (map V (OnePoint.some v, x), OnePoint.some a)

structure SuspensionSpectrum (A : IndexingSet U) {X : Type v} [TopologicalSpace X] (x₀ : X) where
  spectrum : Spectrum.{u, w} A
  unit : SuspensionHom x₀ spectrum.obj
  universal : ∀ (Y : Spectrum.{u, w} A) (g : SuspensionHom x₀ Y.obj),
    ∃! f : spectrum ⟶ Y, ∀ V, (f.hom.map V).comp (unit.map V) = g.map V

@[ext]
structure SphereHom {A : IndexingSet U} (V : A) (Y : Prespectrum.{u, w} A) where
  map : ∀ W : A, V.1 ≤ W.1 → C(OnePoint ↥(W.1 ⊓ V.1ᗮ), Y.space W)
  map_infty : ∀ W h, map W h ∞ = Y.base W
  map_structureMap : ∀ (W W' : A) (h : V.1 ≤ W.1) (h' : W.1 ≤ W'.1) (p : ↥(W.1 ⊓ V.1ᗮ))
    (a : ↥(W'.1 ⊓ W.1ᗮ)),
    map W' (h.trans h') (OnePoint.some ⟨p.1 + a.1, add_mem (h' p.2.1) a.2.1,
        add_mem p.2.2 (Submodule.orthogonal_le h a.2.2)⟩) =
      Y.structureMap W W' h' (map W h (OnePoint.some p), OnePoint.some a)

structure SphereSpectrum {A : IndexingSet U} (V : A) where
  spectrum : Spectrum.{u, w} A
  unit : SphereHom V spectrum.obj
  universal : ∀ (Y : Spectrum.{u, w} A) (g : SphereHom V Y.obj),
    ∃! f : spectrum ⟶ Y, ∀ W h, (f.hom.map W).comp (unit.map W h) = g.map W h

/-- A map of prespectra out of `(K ⊗ X)_pre`, level by level `K₊ ∧ X_V → Y_V`: the part of the
tensor `K ⊗ X` that its universal property is stated with (`CoordinateFree.Tensor`).

Convention: the part defined is the maps out of `(K ⊗ X)_pre`, the datum in the universal property of `K ⊗ X`: a based map `K₊ ∧ X_V → Y_V` is given as a map `K × X_V → Y_V` taking `K × {base}` to the base point, and compatibility with the structure maps is that of a map of prespectra. -/
@[ext]
structure TensorHom {A : IndexingSet U} (K : Type v) [TopologicalSpace K]
    (X : Prespectrum.{u, w} A) (Y : Prespectrum.{u, w'} A) where
  map : ∀ V : A, C(K × X.space V, Y.space V)
  map_base : ∀ V k, map V (k, X.base V) = Y.base V
  map_structureMap : ∀ (V W : A) (h : V.1 ≤ W.1) (k : K) (p : X.space V × OnePoint ↥(W.1 ⊓ V.1ᗮ)),
    map W (k, X.structureMap V W h p) = Y.structureMap V W h (map V (k, p.1), p.2)

structure Tensor {A : IndexingSet U} (K : Type v) [TopologicalSpace K] (X : Spectrum.{u, w} A) where
  spectrum : Spectrum.{u, w'} A
  unit : TensorHom K X.obj spectrum.obj
  universal : ∀ (Y : Spectrum.{u, w'} A) (g : TensorHom K X.obj Y.obj),
    ∃! f : spectrum ⟶ Y, ∀ V, (f.hom.map V).comp (unit.map V) = g.map V

def Prespectrum.cotensor {A : IndexingSet U} (X : Prespectrum.{u, w} A) (K : Type v)
    [TopologicalSpace K] : Prespectrum.{u, max v w} A where
  space V := C(K, X.space V)
  base V := .const K (X.base V)
  structureMap V W h :=
    { toFun := fun p => ⟨fun k => X.structureMap V W h (p.1 k, p.2),
        (X.structureMap V W h).continuous.comp (p.1.continuous.prodMk continuous_const)⟩
      continuous_toFun := by
        refine ContinuousMap.continuous_compactOpen.2 fun C hC O hO =>
          isOpen_iff_forall_mem_open.2 ?_
        rintro ⟨f, a⟩ hfa
        obtain ⟨s, t, hs, ht, hfs, hat, hst⟩ := generalized_tube_lemma (hC.image f.continuous)
          isCompact_singleton (hO.preimage (X.structureMap V W h).continuous)
          (by rintro ⟨_, _⟩ ⟨⟨k, hk, rfl⟩, rfl⟩; exact hfa hk)
        refine ⟨{g : C(K, X.space V) | Set.MapsTo g C s} ×ˢ t, ?_,
          (ContinuousMap.isOpen_setOfPred_mapsTo hC hs).prod ht,
          ⟨fun k hk => hfs ⟨k, hk, rfl⟩, hat rfl⟩⟩
        rintro ⟨g, b⟩ ⟨hg, hb⟩ k hk
        exact hst ⟨hg hk, hb⟩ }
  structureMap_base V W h a := ContinuousMap.ext fun _ => X.structureMap_base V W h a
  structureMap_infty V W h f := ContinuousMap.ext fun k => X.structureMap_infty V W h (f k)
  structureMap_self V f := ContinuousMap.ext fun k => X.structureMap_self V (f k)
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ f a b :=
    ContinuousMap.ext fun k => X.structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ (f k) a b

end CoordinateFree
