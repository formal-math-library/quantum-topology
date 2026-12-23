import Canon.Lemmas.ComplementaryLemmas.FunctionSpectrum.Universal

/-!
# The tested spectrum of a spectrum

Every spectrum `X` has a finer topology for which it is a spectrum that is tested by compact
Hausdorff spaces. The maps from tested prespectra to `X` are continuous for the finer topology.

## Main definitions

* `ComplementaryLemmas.FunctionSpectrum.tested X`: the spectrum `X` with the finer topology.
* `ComplementaryLemmas.FunctionSpectrum.fromTested X`: its map to `X`, the identity on points.

## Main results

* `ComplementaryLemmas.FunctionSpectrum.isTested_tested`: it is tested.
* `ComplementaryLemmas.FunctionSpectrum.existsUnique_fromTested`: the universal property.
-/

universe u

open CategoryTheory OnePoint Topology CoordinateFree

noncomputable section

namespace ComplementaryLemmas.FunctionSpectrum

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- A function from a prespectrum `Z` to a spectrum that respects base points and structure maps and
is continuous along compact Hausdorff spaces. -/
structure TestedFunction (Z : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)) where
  /-- The spectrum. -/
  target : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)
  /-- The function on a level. -/
  map : ∀ V, Z.space V → target.obj.space V
  map_base : ∀ V, map V (Z.base V) = target.obj.base V
  map_structureMap : ∀ V W h z a,
    map W (Z.structureMap V W h (z, a)) = target.obj.structureMap V W h (map V z, a)
  continuous_comp : ∀ V (P : Type u) [TopologicalSpace P] [CompactSpace P] [T2Space P]
    (z : C(P, Z.space V)), Continuous fun p => map V (z p)

/-- The identity of a spectrum. -/
def TestedFunction.id (X : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)) :
    TestedFunction X.obj where
  target := X
  map _ x := x
  map_base _ := rfl
  map_structureMap _ _ _ _ _ := rfl
  continuous_comp _ _ _ _ _ z := z.continuous

variable (X : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U))

/-- A point of the level `V` of `X`, for the finer topology. -/
@[ext]
structure TestedLevel (V : (IndexingSet.univ : IndexingSet U)) where
  /-- The point. -/
  val : X.obj.space V

/-- The coarsest topology for which all functions to spectra that are continuous along compact
Hausdorff spaces are continuous. -/
instance (V : (IndexingSet.univ : IndexingSet U)) : TopologicalSpace (TestedLevel X V) :=
  ⨅ φ : TestedFunction X.obj, .induced (fun x => φ.map V x.val) inferInstance

variable {X} {V : (IndexingSet.univ : IndexingSet U)}

/-- The functions to spectra that are continuous along compact Hausdorff spaces are continuous for
the finer topology. -/
theorem TestedFunction.continuous_map (φ : TestedFunction X.obj) :
    Continuous fun x : TestedLevel X V => φ.map V x.val :=
  continuous_component (e := fun φ (x : TestedLevel X V) => φ.map V x.val) rfl φ

/-- The finer topology is finer. -/
theorem continuous_val : Continuous fun x : TestedLevel X V => x.val :=
  (TestedFunction.id X).continuous_map

/-- A function from a compact Hausdorff space is continuous for the finer topology when it is so for
the topology of `X`. -/
theorem continuous_testedLevel {P : Type u} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    {z : P → TestedLevel X V} (hz : Continuous fun p => (z p).val) : Continuous z :=
  continuous_of_initial (e := fun (φ : TestedFunction X.obj) (x : TestedLevel X V) => φ.map V x.val)
    rfl fun φ => φ.continuous_comp V P ⟨_, hz⟩

variable (X) in
/-- The prespectrum of the finer topology. -/
def testedObj : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U) where
  space := TestedLevel X
  base V := ⟨X.obj.base V⟩
  structureMap V W h := ⟨fun p => ⟨X.obj.structureMap V W h (p.1.val, p.2)⟩,
    continuous_of_initial
      (e := fun (φ : TestedFunction X.obj) (x : TestedLevel X W) => φ.map W x.val) rfl fun φ => by
        simp only [φ.map_structureMap]
        exact (φ.target.obj.structureMap V W h).continuous.comp
          ((φ.continuous_map.comp continuous_fst).prodMk continuous_snd)⟩
  structureMap_base V W h a := TestedLevel.ext (X.obj.structureMap_base V W h a)
  structureMap_infty V W h x := TestedLevel.ext (X.obj.structureMap_infty V W h x.val)
  structureMap_self V x := TestedLevel.ext (X.obj.structureMap_self V x.val)
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b :=
    TestedLevel.ext (X.obj.structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x.val a b)

variable (X) in
/-- The finer topology makes `X` a spectrum. -/
theorem isSpectrum_testedObj : Prespectrum.IsSpectrum (testedObj X) := by
  intro V W h
  have : FiniteDimensional ℝ W.1 := W.2
  have : FiniteDimensional ℝ ↥(W.1 ⊓ V.1ᗮ) := Submodule.finiteDimensional_of_le inf_le_left
  refine isHomeomorph_of_initial ∞ rfl rfl (⟨X.obj.base W⟩ : TestedLevel X W)
    (e := fun (φ : TestedFunction X.obj) (x : TestedLevel X V) => φ.map V x.val)
    (e' := fun (φ : TestedFunction X.obj) (x : TestedLevel X W) => φ.map W x.val)
    (fun φ => φ.map_base W) _ (fun φ => (φ.target.property V W h).homeomorph)
    (fun φ x a => φ.map_structureMap V W h x.val a) ⟨fun x y e => ?_, fun g => ?_⟩
  · refine TestedLevel.ext ((X.property V W h).injective
      (Subtype.ext (ContinuousMap.ext fun a => ?_)))
    exact congrArg (fun g : ContinuousMap.BasedMap _ (⟨X.obj.base W⟩ : TestedLevel X W) =>
      (g.1 a).val) e
  · obtain ⟨x, hx⟩ := (X.property V W h).surjective
      ⟨(⟨_, continuous_val⟩ : C(TestedLevel X W, X.obj.space W)).comp g.1,
        congrArg TestedLevel.val g.2⟩
    refine ⟨⟨x⟩, Subtype.ext (ContinuousMap.ext fun a => TestedLevel.ext ?_)⟩
    exact congrArg (fun g : ContinuousMap.BasedMap _ (X.obj.base W) => g.1 a) hx

variable (X)

/-- The spectrum `X` with the finer topology. -/
def tested : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U) :=
  ⟨testedObj X, isSpectrum_testedObj X⟩

/-- The map from the spectrum with the finer topology to `X`. -/
def fromTested : (tested X).obj ⟶ X.obj where
  map _ := ⟨TestedLevel.val, continuous_val⟩
  map_base _ := rfl
  map_structureMap _ _ _ _ := rfl

/-- The spectrum with the finer topology is tested by compact Hausdorff spaces. -/
theorem isTested_tested : IsTested (tested X).obj := fun Y φ hb hs hc _ =>
  let ψ : TestedFunction X.obj := ⟨Y, fun V x => φ V ⟨x⟩, hb, fun V W h x a => hs V W h ⟨x⟩ a,
    fun V P _ _ _ z => hc V P ⟨fun p => ⟨z p⟩, continuous_testedLevel z.continuous⟩⟩
  ψ.continuous_map

variable {X} in
/-- The maps from a tested prespectrum to `X` are those to the spectrum with the finer topology. -/
theorem existsUnique_fromTested {Z : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)}
    (hZ : IsTested Z) (f : Z ⟶ X.obj) : ∃! g : Z ⟶ (tested X).obj, g ≫ fromTested X = f := by
  refine ⟨⟨fun V => ⟨fun z => ⟨f.map V z⟩, hZ (tested X) (fun V z => ⟨f.map V z⟩)
    (fun V => TestedLevel.ext (f.map_base V))
    (fun V W h z a => TestedLevel.ext (f.map_structureMap V W h (z, a)))
    (fun V P _ _ _ z => continuous_testedLevel ((f.map V).continuous.comp z.continuous)) V⟩,
    fun V => TestedLevel.ext (f.map_base V),
    fun V W h p => TestedLevel.ext (f.map_structureMap V W h p)⟩, rfl, fun g hg => ?_⟩
  subst hg
  rfl

end ComplementaryLemmas.FunctionSpectrum
