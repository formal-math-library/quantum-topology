import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelEquivalence

/-!
# The space of maps between two spectra of simplicial sets

A homotopy coherent map from a spectrum `E` to a spectrum `F` consists of based maps `E_n → F_n`
and, for every `n`, a based homotopy between the two composites `S¹ ∧ E_n → F_(n+1)` that they
form with the structure maps.  With a parameter simplicial set in place of a point these form the
space of coherent maps, the homotopy limit of the spaces of based maps `E_n → F_n` over the
structure maps.  Only when `F` is an Ω-spectrum of Kan complexes does it stand for the derived
mapping space of spectra, every based simplicial set being cofibrant, so the mapping space takes
such targets alone; the coherent maps of an arbitrary pair are the tool for computing with it.

## Main definitions

* `CobordismProgram.CoherentSpectrumMap E F K`: families of coherent maps parametrised by `K`.
* `CobordismProgram.coherentMapsSpace E F`: the simplicial set of coherent maps.
* `CobordismProgram.spectrumMappingSpace E F`: the homotopy limit of the spaces of based maps into
  an Ω-spectrum `F` of Kan complexes.
* `CobordismProgram.coherentMapsSpace.zero E F`: the base point, the zero map.
* `CobordismProgram.coherentMapsSpace.map E g`: postcomposition with a map of spectra `g`.
* `CobordismProgram.coherentMapsSpace.ofHom f`: the vertex of a map of spectra `f`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace CobordismProgram

variable (E F : SSet.Spectrum.{u})

/-- A family of homotopy coherent maps from `E` to `F` parametrised by `K`: based maps
`E_n × K → F_n` and homotopies `(E_n × K × Δ[1]) × Δ[1] → F_(n+1)`, the first interval being the
coordinate of the circle, from the composite of the structure map of `E` with the map of the next
level to the composite of the map of the level with the structure map of `F`; the homotopies are
constant on the base point and on the two ends of the first interval.

See more: freed-hopkins-reflection-positivity-invertible-phases p.41
Convention: one simplex of the homotopy limit (6.9) of spaces of based maps, with simplicial sets for spaces and a map into a loop space written as a map out of the product with the interval; defined for all spectra, the derived type for Ω-spectrum targets of Kan complexes. -/
structure CoherentSpectrumMap (K : SSet.{u}) where
  /-- The based maps of the levels. -/
  app : ∀ n, E.X n ⊗ K ⟶ F.X n
  /-- The maps of the levels keep the base point. -/
  app_base : ∀ n, (E.base n ▷ K) ≫ app n = toUnit _ ≫ F.base n
  /-- The homotopies between the two composites. -/
  homotopy : ∀ n, ((E.X n ⊗ K) ⊗ Δ[1]) ⊗ Δ[1] ⟶ F.X (n + 1)
  /-- A homotopy starts at the structure map of `E` followed by the map of the next level. -/
  homotopy_zero : ∀ n, SSet.ι₀ ≫ homotopy n =
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ E.σ n) (fst _ _ ≫ snd _ _) ≫ app (n + 1)
  /-- A homotopy ends at the map of the level followed by the structure map of `F`. -/
  homotopy_one : ∀ n, SSet.ι₁ ≫ homotopy n = (app n ▷ Δ[1]) ≫ F.σ n
  /-- A homotopy is constant on the base point. -/
  homotopy_base : ∀ n,
    (E.base n ▷ K ▷ Δ[1] ▷ Δ[1]) ≫ homotopy n = toUnit _ ≫ F.base (n + 1)
  /-- A homotopy is constant on the ends of the suspension coordinate. -/
  homotopy_boundary : ∀ n,
    (((E.X n ⊗ K) ◁ (∂Δ[1]).ι) ▷ Δ[1]) ≫ homotopy n = toUnit _ ≫ F.base (n + 1)

namespace CoherentSpectrumMap

variable {E F} {K K' : SSet.{u}}

/-- Coherent families are equal when their maps and their homotopies are. -/
@[ext]
theorem ext {f g : CoherentSpectrumMap E F K} (h : f.app = g.app) (h' : f.homotopy = g.homotopy) :
    f = g := by
  cases f; cases g; cases h; cases h'; rfl

/-- Restriction of a family along a map of the parameters. -/
noncomputable def precomp (g : K' ⟶ K) (f : CoherentSpectrumMap E F K) :
    CoherentSpectrumMap E F K' where
  app n := E.X n ◁ g ≫ f.app n
  app_base n := by
    rw [← whisker_exchange_assoc, f.app_base, ← Category.assoc, comp_toUnit]
  homotopy n := ((E.X n ◁ g) ▷ Δ[1] ▷ Δ[1]) ≫ f.homotopy n
  homotopy_zero n := by
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, f.homotopy_zero n]
    rfl
  homotopy_one n := by
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, f.homotopy_one n, comp_whiskerRight]
    rfl
  homotopy_base n := by
    rw [← Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight, ← whisker_exchange,
      comp_whiskerRight, comp_whiskerRight, Category.assoc, f.homotopy_base n, ← Category.assoc,
      comp_toUnit]
  homotopy_boundary n := by
    rw [← Category.assoc, ← comp_whiskerRight, whisker_exchange, comp_whiskerRight,
      Category.assoc, f.homotopy_boundary n, ← Category.assoc, comp_toUnit]

/-- A family followed by a map of spectra. -/
noncomputable def postcomp {F' : SSet.Spectrum.{u}} (g : F ⟶ F') (f : CoherentSpectrumMap E F K) :
    CoherentSpectrumMap E F' K where
  app n := f.app n ≫ g.app n
  app_base n := by rw [reassoc_of% (f.app_base n), g.base]
  homotopy n := f.homotopy n ≫ g.app (n + 1)
  homotopy_zero n := by rw [reassoc_of% (f.homotopy_zero n)]
  homotopy_one n := by
    rw [reassoc_of% (f.homotopy_one n), g.σ, comp_whiskerRight, Category.assoc]
  homotopy_base n := by rw [reassoc_of% (f.homotopy_base n), g.base]
  homotopy_boundary n := by rw [reassoc_of% (f.homotopy_boundary n), g.base]

end CoherentSpectrumMap

/-- The simplicial set of coherent maps between two spectra of simplicial sets: its `k`-simplices
are the homotopy coherent maps from `E` to `F` parametrised by `Δ[k]`, that is, based maps
`E_n × Δ[k] → F_n` with based homotopies between the two composites `S¹ ∧ E_n → F_(n+1)`.  For an
arbitrary pair it is no mapping space of spectra. -/
noncomputable def coherentMapsSpace : SSet.{u} where
  obj k := CoherentSpectrumMap E F (SSet.stdSimplex.obj k.unop)
  map θ := ↾CoherentSpectrumMap.precomp (SSet.stdSimplex.map θ.unop)
  map_id k := by
    refine ConcreteCategory.hom_ext _ _ fun f => ?_
    refine CoherentSpectrumMap.ext (funext fun n => ?_) (funext fun n => ?_)
    · change E.X n ◁ SSet.stdSimplex.map (𝟙 k.unop) ≫ f.app n = f.app n
      erw [CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    · change ((E.X n ◁ SSet.stdSimplex.map (𝟙 k.unop)) ▷ Δ[1] ▷ Δ[1]) ≫ f.homotopy n = f.homotopy n
      erw [CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id, id_whiskerRight,
        Category.id_comp]
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun f => ?_
    refine CoherentSpectrumMap.ext (funext fun n => ?_) (funext fun n => ?_)
    · change E.X n ◁ SSet.stdSimplex.map (θ'.unop ≫ θ.unop) ≫ f.app n =
        E.X n ◁ SSet.stdSimplex.map θ'.unop ≫ E.X n ◁ SSet.stdSimplex.map θ.unop ≫ f.app n
      erw [CategoryTheory.Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    · change ((E.X n ◁ SSet.stdSimplex.map (θ'.unop ≫ θ.unop)) ▷ Δ[1] ▷ Δ[1]) ≫ f.homotopy n =
        ((E.X n ◁ SSet.stdSimplex.map θ'.unop) ▷ Δ[1] ▷ Δ[1]) ≫
          ((E.X n ◁ SSet.stdSimplex.map θ.unop) ▷ Δ[1] ▷ Δ[1]) ≫ f.homotopy n
      erw [CategoryTheory.Functor.map_comp, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
        comp_whiskerRight, Category.assoc]

/-- The base point of the space of maps: the zero map, with constant homotopies. -/
noncomputable def coherentMapsSpace.zero : (coherentMapsSpace E F) _⦋0⦌ where
  app n := toUnit _ ≫ F.base n
  app_base n := by rw [← Category.assoc, comp_toUnit]
  homotopy n := toUnit _ ≫ F.base (n + 1)
  homotopy_zero n := by
    rw [← Category.assoc, comp_toUnit, ← Category.assoc, comp_toUnit]
  homotopy_one n := by
    rw [comp_whiskerRight, Category.assoc, F.σ_base, ← Category.assoc, comp_toUnit,
      ← Category.assoc, comp_toUnit]
  homotopy_base n := by rw [← Category.assoc, comp_toUnit]
  homotopy_boundary n := by rw [← Category.assoc, comp_toUnit]

variable {F}

/-- Postcomposition with a map of spectra, on the spaces of maps. -/
noncomputable def coherentMapsSpace.map {F' : SSet.Spectrum.{u}} (g : F ⟶ F') :
    coherentMapsSpace E F ⟶ coherentMapsSpace E F' where
  app _ := ↾CoherentSpectrumMap.postcomp g
  naturality _ _ _ := by
    refine ConcreteCategory.hom_ext _ _ fun f => ?_
    exact CoherentSpectrumMap.ext (funext fun _ => Category.assoc _ _ _)
      (funext fun _ => Category.assoc _ _ _)

/-- The space of maps out of a fixed spectrum, as a functor of the target. -/
noncomputable def coherentMapsFunctor : SSet.Spectrum.{u} ⥤ SSet.{u} where
  obj F := coherentMapsSpace E F
  map g := coherentMapsSpace.map E g
  map_id F := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun f => ?_)
    exact CoherentSpectrumMap.ext (funext fun _ => Category.comp_id _)
      (funext fun _ => Category.comp_id _)
  map_comp g g' := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun f => ?_)
    exact CoherentSpectrumMap.ext (funext fun _ => (Category.assoc _ _ _).symm)
      (funext fun _ => (Category.assoc _ _ _).symm)

/-- The **space of maps into an Ω-spectrum**: formula (6.9), the homotopy limit of the spaces
of based maps `E_n → F_n` over the structure maps, for an Ω-spectrum `F` of Kan complexes, whose
adjoint structure maps `F_n → ΩF_(n+1)` are weak equivalences.  Its `k`-simplices are the homotopy
coherent maps from `E` to `F` parametrised by `Δ[k]`, so its vertices need not all be maps of
spectra.

See more: freed-hopkins-reflection-positivity-invertible-phases p.41
Convention: this is the homotopy limit (6.9), not the Map(X, Y) of (6.8), which it models for Ω-spectrum targets of Kan complexes only, so no other target is allowed; spectra are sequential spectra of pointed simplicial sets, all cofibrant; the circle is the interval with ends collapsed. -/
noncomputable abbrev spectrumMappingSpace (F : SSet.Spectrum.OmegaSpectrum.{u}) : SSet.{u} :=
  coherentMapsSpace E F.obj

/-- The space of maps out of a fixed spectrum, as a functor of the Ω-spectrum target. -/
noncomputable def spectrumMappingSpaceFunctor : SSet.Spectrum.OmegaSpectrum.{u} ⥤ SSet.{u} :=
  SSet.Spectrum.IsOmegaSpectrum.ι ⋙ coherentMapsFunctor E

variable {E}

/-- The vertex of the space of maps given by a map of spectra, with constant homotopies. -/
noncomputable def coherentMapsSpace.ofHom (f : E ⟶ F) : (coherentMapsSpace E F) _⦋0⦌ where
  app n := fst _ _ ≫ f.app n
  app_base n := by rw [whiskerRight_fst_assoc, f.base]; rfl
  homotopy n := fst _ _ ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ E.σ n ≫ f.app (n + 1)
  homotopy_zero n := by
    rw [← Category.assoc, SSet.ι₀_fst, Category.id_comp, lift_fst_assoc, Category.assoc]
  homotopy_one n := by
    rw [← Category.assoc, SSet.ι₁_fst, Category.id_comp, f.σ]
    rfl
  homotopy_base n := by
    rw [whiskerRight_fst_assoc]
    have h := reassoc_of% (E.σ_base n)
    rw [← f.base (n + 1)]
    exact congrArg (fun φ => (fst _ Δ[1] ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) :
      ((𝟙_ SSet.{u} ⊗ Δ[0]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ 𝟙_ SSet.{u} ⊗ Δ[1]) ≫ φ) (h (f.app (n + 1)))
  homotopy_boundary n := by
    rw [whiskerRight_fst_assoc]
    have h := reassoc_of% (E.σ_boundary n)
    rw [← f.base (n + 1)]
    exact congrArg (fun φ => (fst _ Δ[1] ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) :
      ((E.X n ⊗ Δ[0]) ⊗ (∂Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ E.X n ⊗ (∂Δ[1] : SSet.{u})) ≫ φ)
      (h (f.app (n + 1)))

end CobordismProgram
