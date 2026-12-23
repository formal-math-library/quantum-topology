import Canon.CobordismProgram.SpectrumRealisation
import Canon.CobordismProgram.SpectrumMappingSpace.Sanity
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.Indiscrete
import Canon.Lemmas.InfinityCat.SingularKan

/-!
# Tests of realisation and singular complex of spectra

* The structure map of a realisation moves a vertex along the edge that the structure map of the
  simplicial spectrum assigns to it, from the parameter `0` to the parameter `1`.
* The structure map of the singular complex assigns to a point the path that the structure map
  of the spectrum traces out, in the same direction.
* Every spectrum of simplicial sets maps to the singular complex of its realisation by the
  characteristic maps of its simplices, and so realisation is left adjoint to the singular complex.
* Out of the spectrum of two points in level `0`, the coherent maps of singular complexes into a
  space in level `0` are its singular simplices, and their homotopies are data of a vertex.
* Different maps of spectra of spaces give different coherent maps of singular complexes.
* The components of a singular level are those of the space, the vertices its points, and the
  counit evaluates, with the triangle identity.
* For a real spectrum with asymmetric loops both structure maps leave the base point, with the
  value `3/64` at one quarter.
-/

namespace CobordismProgram

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open scoped unitInterval
open IndiscreteSpectrum (indiscrete bumpEdge bumpEdge_ends_ne homEquiv_symm_apply
  const_mem_boundary)

universe u

namespace SpectrumRealisationSanity

/-- The whole interval as an edge of `Δ[1]`. -/
abbrev interval : (Δ[1] : SSet.{u}) _⦋1⦌ :=
  SSet.stdSimplex.objEquiv.symm (𝟙 _)

/-- A point of the `1`-simplex is weighted by its parameter on the whole interval. -/
theorem intervalWeight_interval (z : _root_.stdSimplex ℝ (Fin 2)) :
    intervalWeight interval.{u} z = stdSimplexHomeomorphUnitInterval z := by
  have h : (SSet.stdSimplex.asOrderHom interval.{u} : Fin 2 → Fin 2) = id := rfl
  simp only [intervalWeight, ContinuousMap.comp_apply, ContinuousMap.coe_mk, h]
  exact congrArg _ (_root_.stdSimplex.map_id_apply z)

/-- All of a simplex at the vertex `i` of `Δ[1]` has weight `i`. -/
theorem intervalWeight_const (i : Fin 2) (k : SimplexCategoryᵒᵖ)
    (z : _root_.stdSimplex ℝ (Fin (k.unop.len + 1))) :
    (intervalWeight (SSet.stdSimplex.const.{u} 1 i k) z : ℝ) = (i : ℕ) := by
  have hc : (SSet.stdSimplex.asOrderHom (SSet.stdSimplex.const.{u} 1 i k) :
      Fin (k.unop.len + 1) → Fin 2) = fun _ => i := rfl
  change _root_.stdSimplex.map
    (SSet.stdSimplex.asOrderHom (SSet.stdSimplex.const.{u} 1 i k)) z 1 = _
  rw [hc, _root_.stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  fin_cases i <;> simp [_root_.stdSimplex.sum_eq_one z]

/-- The inverse coordinates at the realisation of a simplex of a product with the interval. -/
theorem prodInterval_symm_toTopSimplexMap (Y : SSet.{u}) {k : SimplexCategory} (x : Y.obj (op k))
    (e : (Δ[1] : SSet.{u}).obj (op k)) (z : _root_.stdSimplex ℝ (Fin (k.len + 1))) :
    (Realization.prodInterval Y).symm (SSet.toTopSimplexMap x z, intervalWeight e z) =
      SSet.toTopSimplexMap ((x, e) : (Y ⊗ Δ[1]).obj (op k)) z :=
  (Homeomorph.symm_apply_eq _).2 (Prod.ext
    (Realization.base_toTopSimplexMap (Y := Y) ((x, e) : (Y ⊗ Δ[1]).obj (op k)) z).symm
    (Realization.height_toTopSimplexMap (Y := Y) ((x, e) : (Y ⊗ Δ[1]).obj (op k)) z).symm)

/-- The structure map of the realisation on a point of a simplex and the weight of a simplex of
the interval. -/
theorem structMap_realisation_simplex (E : SSet.Spectrum.{u}) (n : ℕ) {k : SimplexCategory}
    (x : (E.X n).obj (op k)) (e : (Δ[1] : SSet.{u}).obj (op k))
    (z : _root_.stdSimplex ℝ (Fin (k.len + 1))) :
    (spectrumRealisation.obj E).structMap n (intervalWeight e z, SSet.toTopSimplexMap x z) =
      SSet.toTopSimplexMap ((E.σ n).app (op k) (x, e)) z := by
  change SSet.toTop.map (E.σ n) ((Realization.prodInterval (E.X n)).symm
    (SSet.toTopSimplexMap x z, intervalWeight e z)) = _
  exact (congrArg (fun q => SSet.toTop.map (E.σ n) q)
    (prodInterval_symm_toTopSimplexMap (E.X n) x e z)).trans
      (SSet.toTop_map_toTopSimplexMap (E.σ n) _ z)

/-- At a vertex, the structure map of the realisation is the characteristic map of the edge that
the simplicial structure map assigns to it. -/
theorem structMap_realisation_vertex (E : SSet.Spectrum.{u}) (n : ℕ) (x : (E.X n) _⦋0⦌)
    (z : _root_.stdSimplex ℝ (Fin 2)) :
    (spectrumRealisation.obj E).structMap n
        (stdSimplexHomeomorphUnitInterval z,
          SSet.toTopSimplexMap x (_root_.stdSimplex.vertex (0 : Fin 1))) =
      SSet.toTopSimplexMap
        ((E.σ n).app (op ⦋1⦌)
          ((E.X n).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x, interval)) z := by
  rw [← structMap_realisation_simplex, intervalWeight_interval, SSet.toTopSimplexMap_map]
  exact congrArg (fun w => (spectrumRealisation.obj E).structMap n
    (stdSimplexHomeomorphUnitInterval z, SSet.toTopSimplexMap x w))
      (Subsingleton.elim (α := _root_.stdSimplex ℝ (Fin 1)) _ _)

/-- The singular structure map assigns to a point the path traced out by the structure map. -/
theorem singular_σ_point (X : SequentialSpectrum.{u}) (n : ℕ) (x : X.space n)
    (z : _root_.stdSimplex ℝ (Fin 2)) :
    TopCat.toSSetObjEquiv _ (op ⦋1⦌)
        (((singularSpectrum.obj X).σ n).app (op ⦋1⦌)
          ((TopCat.toSSetObjEquiv (TopCat.of (X.space n)) (op ⦋1⦌)).symm (ContinuousMap.const _ x),
            interval)) z =
      X.structMap n (stdSimplexHomeomorphUnitInterval z, x) :=
  congrArg (fun t => X.structMap n (t, x)) (intervalWeight_interval z)

/-- The characteristic maps of the simplices, a map to the singular complex of the realisation. -/
noncomputable def unit (E : SSet.Spectrum.{u}) :
    E ⟶ singularSpectrum.obj (spectrumRealisation.obj E) :=
  SSet.Spectrum.Hom.mk
    (fun n =>
      { app := fun k => ↾fun x => (TopCat.toSSetObjEquiv _ k).symm
          ⟨fun z => SSet.toTopSimplexMap x z, (SSet.toTopSimplexMap x).continuous⟩
        naturality := fun k l θ => ConcreteCategory.hom_ext _ _ fun x => by
          apply (TopCat.toSSetObjEquiv _ l).injective
          ext z
          exact SSet.toTopSimplexMap_map θ.unop x z })
    (fun n => by
      ext k p
      apply (TopCat.toSSetObjEquiv _ k).injective
      ext z
      let f : k.unop ⟶ ⦋0⦌ := SimplexCategory.const k.unop ⦋0⦌ 0
      have hx : (E.base n).app k p = (E.X n).map f.op ((E.base n).app (op ⦋0⦌) PUnit.unit) :=
        NatTrans.naturality_apply (E.base n) f.op PUnit.unit
      change SSet.toTopSimplexMap ((E.base n).app k p) z = realisedBase E n
      rw [hx, SSet.toTopSimplexMap_map]
      exact congrArg _ (Subsingleton.elim (α := _root_.stdSimplex ℝ (Fin 1)) _ _))
    fun n => by
      ext k p
      apply (TopCat.toSSetObjEquiv _ k).injective
      ext z
      exact (structMap_realisation_simplex E n p.1 p.2 z).symm

/-- The space of coherent maps between singular complexes, before stabilisation of the target. -/
noncomputable abbrev singularMaps (X Y : SequentialSpectrum.{u}) : SSet.{u} :=
  coherentMapsSpace (singularSpectrum.obj X) (singularSpectrum.obj Y)

/-- Different maps of spectra of spaces give different vertices of the space of coherent maps of
their singular complexes. -/
theorem ofHom_map_injective (X Y : SequentialSpectrum.{u}) :
    Function.Injective (fun f : X ⟶ Y =>
      (coherentMapsSpace.ofHom (singularSpectrum.map f) : (singularMaps X Y) _⦋0⦌)) := by
  intro f g h
  have h' := SpectrumMappingSpaceSanity.ofHom_injective _ _ h
  refine SequentialSpectrum.hom_ext fun n x => ?_
  exact congrArg (fun φ : singularSpectrum.obj X ⟶ singularSpectrum.obj Y =>
    TopCat.toSSetObjEquiv _ (op ⦋0⦌) ((SSet.Spectrum.Hom.app φ n).app (op ⦋0⦌)
      ((TopCat.toSSetObjEquiv (TopCat.of (X.space n)) (op ⦋0⦌)).symm (ContinuousMap.const _ x)))
      (_root_.stdSimplex.vertex (0 : Fin 1))) h'

/-- The spectrum of one-point spaces. -/
def point : SequentialSpectrum.{0} where
  space _ := PUnit.{1}
  base _ := PUnit.unit
  structMap _ := ContinuousMap.const _ PUnit.unit
  structMap_zero _ _ := rfl
  structMap_one _ _ := rfl
  structMap_base _ _ := rfl

/-- Into a spectrum of points there is one simplex in every degree. -/
theorem nonempty_unique_maps_singular_point (X : SequentialSpectrum.{0}) (k : SimplexCategoryᵒᵖ) :
    Nonempty (Unique ((singularMaps X point).obj k)) := by
  have hsub : ∀ (n : ℕ) (l : SimplexCategoryᵒᵖ),
      Subsingleton (((singularSpectrum.obj point).X n).obj l) := fun n l =>
    ⟨fun a b => (TopCat.toSSetObjEquiv _ l).injective
      (ContinuousMap.ext fun _ => Subsingleton.elim (α := PUnit.{1}) _ _)⟩
  have hhom : ∀ (n : ℕ) (K : SSet.{0}) (a b : K ⟶ (singularSpectrum.obj point).X n), a = b :=
    fun n K a b => NatTrans.ext (funext fun l => ConcreteCategory.hom_ext _ _ fun x =>
      (hsub n l).elim _ _)
  exact ⟨{
    default :=
      { app := fun n => toUnit _ ≫ (singularSpectrum.obj point).base n
        app_base := fun n => hhom n _ _ _
        homotopy := fun n => toUnit _ ≫ (singularSpectrum.obj point).base (n + 1)
        homotopy_zero := fun n => hhom (n + 1) _ _ _
        homotopy_one := fun n => hhom (n + 1) _ _ _
        homotopy_base := fun n => hhom (n + 1) _ _ _
        homotopy_boundary := fun n => hhom (n + 1) _ _ _ }
    uniq := fun f => CoherentSpectrumMap.ext (funext fun n => hhom n _ _ _)
      (funext fun n => hhom (n + 1) _ _ _) }⟩

/-- The spectrum with level `0` a pointed space and one point above. -/
abbrev atZero (A : Type) [TopologicalSpace A] (x : A) : SequentialSpectrum.{0} where
  space n := {a : A // n = 0 ∨ a = x}
  base _ := ⟨x, Or.inr rfl⟩
  structMap _ := ContinuousMap.const _ ⟨x, Or.inr rfl⟩
  structMap_zero _ _ := rfl
  structMap_one _ _ := rfl
  structMap_base _ _ := rfl

/-- Maps into a singular level above `0` of such a spectrum are unique. -/
theorem subsingleton_hom_succ {A : Type} [TopologicalSpace A] {x : A} (K : SSet.{0}) (n : ℕ) :
    Subsingleton (K ⟶ (singularSpectrum.obj (atZero A x)).X (n + 1)) :=
  ⟨fun f g => NatTrans.ext (funext fun l => ConcreteCategory.hom_ext _ _ fun p =>
    (TopCat.toSSetObjEquiv _ l).injective (ContinuousMap.ext fun z => Subtype.ext
      (((TopCat.toSSetObjEquiv _ l (f.app l p) z).2.resolve_left (Nat.succ_ne_zero n)).trans
        ((TopCat.toSSetObjEquiv _ l (g.app l p) z).2.resolve_left (Nat.succ_ne_zero n)).symm)))⟩

/-- The parameter at `true`, zero at `false`. -/
def pathAtTrue : C(Bool × I, I) :=
  ⟨fun p => if p.1 then p.2 else 0, continuous_prod_of_discrete_left.2 fun b => by
    cases b
    · exact continuous_const
    · exact continuous_id⟩

/-- The path stays in the levels. -/
theorem pathAtTrue_mem {n : ℕ} (b : (atZero Bool false).space n) (t : I) :
    n = 0 ∨ pathAtTrue (b.1, t) = 0 :=
  b.2.imp_right fun h => by rw [h]; rfl

/-- The levels of the path. -/
noncomputable def pathApp (n : ℕ) :
    (singularSpectrum.obj (atZero Bool false)).X n ⊗ Δ[1] ⟶
      (singularSpectrum.obj (atZero I 0)).X n :=
    { app := fun l => ↾fun p => (TopCat.toSSetObjEquiv _ l).symm
        ⟨fun z => ⟨pathAtTrue ((TopCat.toSSetObjEquiv _ l p.1 z).1, intervalWeight p.2 z),
            pathAtTrue_mem (TopCat.toSSetObjEquiv _ l p.1 z) _⟩,
          (pathAtTrue.continuous.comp ((continuous_subtype_val.comp
            (TopCat.toSSetObjEquiv _ l p.1).continuous).prodMk
              (intervalWeight p.2).continuous)).subtype_mk
                fun z => pathAtTrue_mem (TopCat.toSSetObjEquiv _ l p.1 z) _⟩
      naturality := fun l l' θ => by
        ext p
        apply (TopCat.toSSetObjEquiv _ l').injective
        ext z
        exact congrArg (fun t : I => ((pathAtTrue ((TopCat.toSSetObjEquiv _ l p.1
          (_root_.stdSimplex.map θ.unop z)).1, t) : I) : ℝ)) (intervalWeight_map θ p.2 z) }

/-- The path from the zero map of two points to the map to the end `1` of the interval. -/
noncomputable def pathEdge : (singularMaps (atZero Bool false) (atZero I 0)) _⦋1⦌ where
  app := pathApp
  app_base n := by
    ext l p
    apply (TopCat.toSSetObjEquiv _ l).injective
    ext z
    rfl
  homotopy n := toUnit _ ≫ (singularSpectrum.obj (atZero I 0)).base (n + 1)
  homotopy_zero n := by
    refine @Subsingleton.elim _ ?_ _ _
    exact subsingleton_hom_succ _ n
  homotopy_one n := by
    refine @Subsingleton.elim _ ?_ _ _
    exact subsingleton_hom_succ _ n
  homotopy_base n := by
    refine @Subsingleton.elim _ ?_ _ _
    exact subsingleton_hom_succ _ n
  homotopy_boundary n := by
    refine @Subsingleton.elim _ ?_ _ _
    exact subsingleton_hom_succ _ n

/-- The two ends of the path differ. -/
theorem pathEdge_ends_ne :
    (singularMaps (atZero Bool false) (atZero I 0)).map
        (SimplexCategory.δ (0 : Fin 2)).op pathEdge ≠
      (singularMaps (atZero Bool false) (atZero I 0)).map
        (SimplexCategory.δ (1 : Fin 2)).op pathEdge := by
  intro h
  have h' := congrArg (fun f : (singularMaps (atZero Bool false) (atZero I 0)) _⦋0⦌ =>
    ((TopCat.toSSetObjEquiv _ (op ⦋0⦌) ((f.app 0).app (op ⦋0⦌)
      ((TopCat.toSSetObjEquiv (TopCat.of ((atZero Bool false).space 0)) (op ⦋0⦌)).symm
          (ContinuousMap.const _ ⟨true, Or.inl rfl⟩),
        SSet.stdSimplex.objEquiv.symm (𝟙 _))) (_root_.stdSimplex.vertex (0 : Fin 1))).1 : I)) h
  have hw : ∀ i : Fin 2, ((intervalWeight ((SSet.stdSimplex.map (SimplexCategory.δ i)).app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 _)) : (Δ[1] : SSet.{0}) _⦋0⦌))
        (_root_.stdSimplex.vertex (0 : Fin 1)) : ℝ) = if i = 0 then 1 else 0 := by
    intro i
    simp only [intervalWeight, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      _root_.stdSimplex.map_vertex]
    fin_cases i
    · simp [stdSimplexHomeomorphUnitInterval]; rfl
    · simp [stdSimplexHomeomorphUnitInterval]; rfl
  have h'' := congrArg Subtype.val h'
  have h0 := hw 0
  have h1 := hw 1
  rw [if_pos rfl] at h0
  rw [if_neg (show ¬(1 : Fin 2) = 0 by decide)] at h1
  exact one_ne_zero (α := ℝ) ((h0.symm.trans h'').trans h1)

/-- The space of maps is a space: the two maps from two points to the interval that send the
second point to an end are joined by an edge. -/
theorem exists_edge_singular :
    ∃ e : (singularMaps (atZero Bool false) (atZero I 0)) _⦋1⦌,
      (singularMaps (atZero Bool false) (atZero I 0)).map (SimplexCategory.δ (0 : Fin 2)).op e ≠
        (singularMaps (atZero Bool false) (atZero I 0)).map (SimplexCategory.δ (1 : Fin 2)).op e :=
  ⟨pathEdge, pathEdge_ends_ne⟩

/-- The map of one level that a map to a singular complex gives. -/
noncomputable def transposeLevel {E : SSet.Spectrum.{u}} {X : SequentialSpectrum.{u}}
    (g : E ⟶ singularSpectrum.obj X) (n : ℕ) : C(|E.X n|, X.space n) :=
  ((sSetTopAdj.homEquiv (E.X n) (TopCat.of (X.space n))).symm (g.app n)).hom

/-- That map on the points of a simplex. -/
theorem transposeLevel_apply {E : SSet.Spectrum.{u}} {X : SequentialSpectrum.{u}}
    (g : E ⟶ singularSpectrum.obj X) (n : ℕ) {k : SimplexCategory} (x : (E.X n).obj (op k))
    (z : _root_.stdSimplex ℝ (Fin (k.len + 1))) :
    transposeLevel g n (SSet.toTopSimplexMap x z) =
      TopCat.toSSetObjEquiv (TopCat.of (X.space n)) (op k) ((g.app n).app (op k) x) z :=
  homEquiv_symm_apply (T := TopCat.of (X.space n)) (g.app n) x z

/-- The map out of a realisation that a map to a singular complex gives. -/
noncomputable def transpose {E : SSet.Spectrum.{u}} {X : SequentialSpectrum.{u}}
    (g : E ⟶ singularSpectrum.obj X) : spectrumRealisation.obj E ⟶ X where
  app := transposeLevel g
  app_base n := by
    change transposeLevel g n (realisedBase E n) = X.base n
    rw [realisedBase, transposeLevel_apply]
    have h : (g.app n).app (op ⦋0⦌) ((E.base n).app (op ⦋0⦌) PUnit.unit) =
        ((singularSpectrum.obj X).base n).app (op ⦋0⦌) PUnit.unit := by rw [← g.base n]; rfl
    rw [h]
    rfl
  app_structMap n t q := by
    obtain ⟨k, ⟨x, e⟩, z, h⟩ :=
      SSet.exists_toTopSimplexMap_eq ((Realization.prodInterval (E.X n)).symm (q, t))
    have hp := congrArg (Realization.prodInterval (E.X n)) h
    rw [Homeomorph.apply_symm_apply] at hp
    obtain ⟨hq, ht⟩ := Prod.ext_iff.1 hp
    obtain rfl : SSet.toTopSimplexMap x z = q :=
      (Realization.base_toTopSimplexMap (Y := E.X n) (x, e) z).symm.trans hq
    obtain rfl : intervalWeight e z = t :=
      (Realization.height_toTopSimplexMap (Y := E.X n) (x, e) z).symm.trans ht
    rw [structMap_realisation_simplex]
    refine (transposeLevel_apply g (n + 1) _ z).trans ?_
    refine (congrArg (fun φ : E.X n ⊗ Δ[1] ⟶ (singularSpectrum.obj X).X (n + 1) =>
      TopCat.toSSetObjEquiv _ (op k) (φ.app (op k) (x, e)) z) (g.σ n)).trans ?_
    exact congrArg (fun a => X.structMap n (intervalWeight e z, a))
      (transposeLevel_apply g n x z).symm

/-- Realisation is left adjoint to the singular complex. -/
theorem nonempty_adjunction :
    Nonempty (spectrumRealisation.{u} ⊣ singularSpectrum.{u}) :=
  ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun E X =>
        { toFun := fun f => unit E ≫ singularSpectrum.map f
          invFun := transpose
          left_inv := fun f => SequentialSpectrum.hom_ext fun n q => by
            obtain ⟨k, x, z, rfl⟩ := SSet.exists_toTopSimplexMap_eq q
            exact transposeLevel_apply _ n x z
          right_inv := fun g => SSet.Spectrum.Hom.ext (funext fun n => by
            ext k x
            apply (TopCat.toSSetObjEquiv _ k).injective
            ext z
            exact transposeLevel_apply g n x z) }
      homEquiv_naturality_left_symm := fun {E' E X} f g =>
        SequentialSpectrum.hom_ext fun n q => by
          obtain ⟨k, x, z, rfl⟩ := SSet.exists_toTopSimplexMap_eq q
          refine (transposeLevel_apply _ n x z).trans ?_
          refine Eq.trans ?_
            (congrArg (transposeLevel g n) (SSet.toTop_map_toTopSimplexMap (f.app n) x z)).symm
          exact (transposeLevel_apply g n _ z).symm
      homEquiv_naturality_right := fun f g => by
        change unit _ ≫ singularSpectrum.map (f ≫ g) = (unit _ ≫ singularSpectrum.map f) ≫ _
        rw [Functor.map_comp, Category.assoc] }⟩

section

variable {A : Type} [TopologicalSpace A] {x : A} {m : SimplexCategoryᵒᵖ}

/-- The simplex `g` over `true`, the base point over `false`. -/
def atTrue (g : C(_root_.stdSimplex ℝ (Fin (m.unop.len + 1)), A)) (x : A) :
    C(Bool × _root_.stdSimplex ℝ (Fin (m.unop.len + 1)), A) :=
  ⟨fun p => if p.1 then g p.2 else x, continuous_prod_of_discrete_left.2 fun b => by
    cases b
    · exact continuous_const
    · exact g.continuous⟩

/-- That map stays in the levels. -/
theorem atTrue_mem (g : C(_root_.stdSimplex ℝ (Fin (m.unop.len + 1)), A)) {n : ℕ}
    (b : (atZero Bool false).space n) (w : _root_.stdSimplex ℝ (Fin (m.unop.len + 1))) :
    n = 0 ∨ atTrue g x (b.1, w) = x :=
  b.2.imp_right fun h => by rw [h]; rfl

/-- The levels of the family of maps of a singular simplex. -/
noncomputable def simplexApp (g : C(_root_.stdSimplex ℝ (Fin (m.unop.len + 1)), A)) (n : ℕ) :
    (singularSpectrum.obj (atZero Bool false)).X n ⊗ SSet.stdSimplex.obj m.unop ⟶
      (singularSpectrum.obj (atZero A x)).X n where
  app l := ↾fun p => (TopCat.toSSetObjEquiv _ l).symm
    ⟨fun z => ⟨atTrue g x ((TopCat.toSSetObjEquiv _ l p.1 z).1,
        _root_.stdSimplex.map (SSet.stdSimplex.asOrderHom p.2) z),
        atTrue_mem g (TopCat.toSSetObjEquiv _ l p.1 z) _⟩,
      ((atTrue g x).continuous.comp ((continuous_subtype_val.comp
        (TopCat.toSSetObjEquiv _ l p.1).continuous).prodMk
          (_root_.stdSimplex.continuous_map _))).subtype_mk
            fun z => atTrue_mem g (TopCat.toSSetObjEquiv _ l p.1 z) _⟩
  naturality l l' θ := by
    ext p
    apply (TopCat.toSSetObjEquiv _ l').injective
    ext z
    refine congrArg (fun w => atTrue g x ((TopCat.toSSetObjEquiv _ l p.1
      (_root_.stdSimplex.map θ.unop z)).1, w)) ?_
    exact (_root_.stdSimplex.map_comp_apply θ.unop.toOrderHom
      (SSet.stdSimplex.asOrderHom p.2 : _ → _) z).symm

/-- The family of maps given by a singular simplex. -/
noncomputable def ofSingular (g : C(_root_.stdSimplex ℝ (Fin (m.unop.len + 1)), A)) :
    (singularMaps (atZero Bool false) (atZero A x)).obj m where
  app := simplexApp g
  app_base n := by
    ext l p
    apply (TopCat.toSSetObjEquiv _ l).injective
    ext z
    rfl
  homotopy n := toUnit _ ≫ (singularSpectrum.obj (atZero A x)).base (n + 1)
  homotopy_zero n := by
    refine @Subsingleton.elim _ ?_ _ _
    exact subsingleton_hom_succ _ n
  homotopy_one n := by
    refine @Subsingleton.elim _ ?_ _ _
    exact subsingleton_hom_succ _ n
  homotopy_base n := by
    refine @Subsingleton.elim _ ?_ _ _
    exact subsingleton_hom_succ _ n
  homotopy_boundary n := by
    refine @Subsingleton.elim _ ?_ _ _
    exact subsingleton_hom_succ _ n

/-- The constant simplex at a point of the two. -/
noncomputable def copy (b : Bool) (l : SimplexCategoryᵒᵖ) :
    ((singularSpectrum.obj (atZero Bool false)).X 0).obj l :=
  (TopCat.toSSetObjEquiv _ l).symm (ContinuousMap.const _ ⟨b, Or.inl rfl⟩)

/-- The simplices of the space of maps out of two points in level `0` are the singular simplices
of the level `0` of the target. -/
theorem nonempty_simplices_atZero (A : Type) [TopologicalSpace A] (x : A)
    (m : SimplexCategoryᵒᵖ) :
    Nonempty ((singularMaps (atZero Bool false) (atZero A x)).obj m ≃
      C(_root_.stdSimplex ℝ (Fin (m.unop.len + 1)), A)) := by
  refine ⟨
    { toFun := fun f => (⟨Subtype.val, continuous_subtype_val⟩ : C(_, A)).comp
        (TopCat.toSSetObjEquiv _ m ((f.app 0).app m
          (copy true m, SSet.stdSimplex.objEquiv.symm (𝟙 m.unop))))
      invFun := ofSingular
      left_inv := fun f => ?_
      right_inv := fun g => ?_ }⟩
  · refine CoherentSpectrumMap.ext (funext fun n => ?_)
      (funext fun n => @Subsingleton.elim _ (subsingleton_hom_succ _ n) _ _)
    match n with
    | n + 1 => exact @Subsingleton.elim _ (subsingleton_hom_succ _ n) _ _
    | 0 =>
      ext l ⟨s, q⟩
      apply (TopCat.toSSetObjEquiv _ l).injective
      ext z
      let c : C(_root_.stdSimplex ℝ (Fin (l.unop.len + 1)), Bool) :=
        (⟨Subtype.val, continuous_subtype_val⟩ : C(_, Bool)).comp (TopCat.toSSetObjEquiv _ l s)
      obtain ⟨b, hb⟩ : ∃ b, ∀ w, c w = b :=
        ⟨c z, fun w => PreconnectedSpace.constant inferInstance c.continuous⟩
      obtain rfl : s = copy b l := (TopCat.toSSetObjEquiv _ l).injective
        (ContinuousMap.ext fun w => Subtype.ext (hb w))
      cases b
      · exact (congrArg (fun φ : 𝟙_ SSet.{0} ⊗ SSet.stdSimplex.obj m.unop ⟶
            (singularSpectrum.obj (atZero A x)).X 0 =>
          (TopCat.toSSetObjEquiv _ l (φ.app l (PUnit.unit, q)) z).1) (f.app_base 0)).symm
      · obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective q
        have hq : (f.app 0).app l (copy true l, SSet.stdSimplex.objEquiv.symm θ) =
            ((singularSpectrum.obj (atZero A x)).X 0).map θ.op
              ((f.app 0).app m (copy true m, SSet.stdSimplex.objEquiv.symm (𝟙 m.unop))) := by
          refine Eq.trans ?_ (NatTrans.naturality_apply (f.app 0) θ.op
            (show ((singularSpectrum.obj (atZero Bool false)).X 0 ⊗
              SSet.stdSimplex.obj m.unop).obj m from
                (copy true m, SSet.stdSimplex.objEquiv.symm (𝟙 m.unop))))
          exact congrArg (fun q => (f.app 0).app l (copy true l, q))
            (congrArg SSet.stdSimplex.objEquiv.symm (Category.comp_id θ).symm)
        refine Eq.trans ?_ (congrArg (fun y : ((singularSpectrum.obj (atZero A x)).X 0).obj l =>
          ((TopCat.toSSetObjEquiv _ l y : C(_, (atZero A x).space 0)) z).1) hq).symm
        rfl
  · ext z
    exact congrArg g (_root_.stdSimplex.map_id_apply z)

end

/-- The spectrum with level `1` a pointed space and one point elsewhere. -/
abbrev atOne (A : Type) [TopologicalSpace A] (x : A) : SequentialSpectrum.{0} where
  space n := {a : A // n = 1 ∨ a = x}
  base _ := ⟨x, Or.inr rfl⟩
  structMap _ := ContinuousMap.const _ ⟨x, Or.inr rfl⟩
  structMap_zero _ _ := rfl
  structMap_one _ _ := rfl
  structMap_base _ _ := rfl

/-- At stage `0` a hill over the square at `true`, zero at `false` and at the other stages. -/
def hill (n : ℕ) : C(Bool × I × I, I) :=
  match n with
  | 0 => ⟨fun p => if p.1 then p.2.1 * unitInterval.symm p.2.1 *
      (p.2.2 * unitInterval.symm p.2.2) else 0,
      continuous_prod_of_discrete_left.2 fun b => by
        cases b
        · exact continuous_const
        · simp only [if_true]
          exact ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp
            (unitInterval.continuous_symm.comp continuous_fst))).mul
              ((continuous_subtype_val.comp continuous_snd).mul (continuous_subtype_val.comp
                (unitInterval.continuous_symm.comp continuous_snd))) |>.subtype_mk _⟩
  | _ + 1 => ContinuousMap.const _ 0

/-- The hill stays in the levels. -/
theorem hill_mem (n : ℕ) (p : Bool × I × I) : n + 1 = 1 ∨ hill n p = 0 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n => exact Or.inr rfl

/-- The hill vanishes at `false` and on the boundary of the square. -/
theorem hill_eq_zero (n : ℕ) (b : Bool) (s t : I)
    (h : b = false ∨ (s = 0 ∨ s = 1) ∨ t = 0 ∨ t = 1) : hill n (b, s, t) = 0 := by
  cases n with
  | succ n => rfl
  | zero =>
    cases b
    · rfl
    · change s * unitInterval.symm s * (t * unitInterval.symm t) = 0
      rcases h.resolve_left Bool.noConfusion with (h | h) | h | h <;> subst h <;> simp

/-- The homotopies over the hill. -/
noncomputable def hillHomotopy (n : ℕ) :
    (((singularSpectrum.obj (atZero Bool false)).X n ⊗ Δ[0]) ⊗ Δ[1]) ⊗ Δ[1] ⟶
      (singularSpectrum.obj (atOne I 0)).X (n + 1) where
  app l := ↾fun p => (TopCat.toSSetObjEquiv _ l).symm
    ⟨fun z => ⟨hill n ((TopCat.toSSetObjEquiv _ l p.1.1.1 z).1, intervalWeight p.1.2 z,
        intervalWeight p.2 z), hill_mem n _⟩,
      ((hill n).continuous.comp ((continuous_subtype_val.comp
        (TopCat.toSSetObjEquiv _ l p.1.1.1).continuous).prodMk
          ((intervalWeight p.1.2).continuous.prodMk (intervalWeight p.2).continuous))).subtype_mk
            fun _ => hill_mem n _⟩
  naturality l l' θ := by
    ext p
    apply (TopCat.toSSetObjEquiv _ l').injective
    ext z
    exact congrArg₂ (fun s t => ((hill n ((TopCat.toSSetObjEquiv _ l p.1.1.1
      (_root_.stdSimplex.map θ.unop z)).1, s, t) : I) : ℝ))
        (intervalWeight_map θ p.1.2 z) (intervalWeight_map θ p.2 z)

/-- The vertex given by the homotopies over the hill: every map of levels is the base one. -/
noncomputable def hillVertex : (singularMaps (atZero Bool false) (atOne I 0)) _⦋0⦌ where
  app n := toUnit _ ≫ (singularSpectrum.obj (atOne I 0)).base n
  app_base n := by
    ext l p
    apply (TopCat.toSSetObjEquiv _ l).injective
    ext z
    rfl
  homotopy := hillHomotopy
  homotopy_zero n := by
    ext l p
    apply (TopCat.toSSetObjEquiv _ l).injective
    ext z
    exact congrArg Subtype.val (hill_eq_zero n _ _ _ (Or.inr (Or.inr
      (intervalWeight_boundary _ (const_mem_boundary 0 l) z))))
  homotopy_one n := by
    ext l p
    apply (TopCat.toSSetObjEquiv _ l).injective
    ext z
    exact congrArg Subtype.val (hill_eq_zero n _ _ _ (Or.inr (Or.inr
      (intervalWeight_boundary _ (const_mem_boundary 1 l) z))))
  homotopy_base n := by
    ext l p
    apply (TopCat.toSSetObjEquiv _ l).injective
    ext z
    exact congrArg Subtype.val (hill_eq_zero n _ _ _ (Or.inl rfl))
  homotopy_boundary n := by
    ext l p
    apply (TopCat.toSSetObjEquiv _ l).injective
    ext z
    exact congrArg Subtype.val (hill_eq_zero n _ _ _ (Or.inr (Or.inl
      (intervalWeight_boundary _ p.1.2.2 z))))

/-- The homotopies between the composites with the structure maps are data: although every map
of levels from two points at stage `0` to the interval at stage `1` is the base map, there is
more than one vertex. -/
theorem not_subsingleton_maps_singular_atOne :
    ¬ Subsingleton ((singularMaps (atZero Bool false) (atOne I 0)) _⦋0⦌) := by
  intro h
  let g : (singularMaps (atZero Bool false) (atOne I 0)) _⦋0⦌ :=
    { hillVertex with
      homotopy := fun n => toUnit _ ≫ (singularSpectrum.obj (atOne I 0)).base (n + 1)
      homotopy_zero := fun n => by
        ext l p
        apply (TopCat.toSSetObjEquiv _ l).injective
        ext z
        rfl
      homotopy_one := fun n => by
        ext l p
        apply (TopCat.toSSetObjEquiv _ l).injective
        ext z
        rfl
      homotopy_base := fun n => by
        ext l p
        apply (TopCat.toSSetObjEquiv _ l).injective
        ext z
        rfl
      homotopy_boundary := fun n => by
        ext l p
        apply (TopCat.toSSetObjEquiv _ l).injective
        ext z
        rfl }
  have h' := congrArg (fun v : (singularMaps (atZero Bool false) (atOne I 0)) _⦋0⦌ =>
    ((TopCat.toSSetObjEquiv _ (op ⦋1⦌) ((v.homotopy 0).app (op ⦋1⦌)
      ((((TopCat.toSSetObjEquiv (TopCat.of ((atZero Bool false).space 0)) (op ⦋1⦌)).symm
          (ContinuousMap.const _ ⟨true, Or.inl rfl⟩), SSet.stdSimplex.const 0 0 _), interval),
        interval)) (stdSimplexHomeomorphUnitInterval.symm ⟨2⁻¹, by norm_num⟩)).1 : ℝ))
    (h.elim hillVertex g)
  let t := stdSimplexHomeomorphUnitInterval.symm ⟨2⁻¹, by norm_num⟩
  have h'' : ((hill 0 (true, intervalWeight interval t, intervalWeight interval t) : I) : ℝ) = 0 :=
    h'
  norm_num [t, intervalWeight_interval, hill] at h''

/-- The components of a level of the singular complex are the path components of the space. -/
theorem nonempty_π₀_singular (X : SequentialSpectrum.{u}) (n : ℕ) :
    Nonempty (((singularSpectrum.obj X).X n).π₀ ≃ ZerothHomotopy (X.space n)) :=
  ⟨TopCat.zerothHomotopyEquiv.symm⟩

/-- The singular complex of the spectrum of two points in level `0` has two vertices there and
one simplex in every degree above. -/
theorem card_singular_atZero :
    Nat.card (((singularSpectrum.obj (atZero Bool false)).X 0) _⦋0⦌) = 2 ∧
      ∀ (n : ℕ) (l : SimplexCategoryᵒᵖ),
        Subsingleton (((singularSpectrum.obj (atZero Bool false)).X (n + 1)).obj l) := by
  refine ⟨?_, fun n l => ⟨fun a b => (TopCat.toSSetObjEquiv _ l).injective (ContinuousMap.ext
    fun z => Subtype.ext (((TopCat.toSSetObjEquiv _ l a z).2.resolve_left
      (Nat.succ_ne_zero n)).trans ((TopCat.toSSetObjEquiv _ l b z).2.resolve_left
        (Nat.succ_ne_zero n)).symm))⟩⟩
  refine (Nat.card_congr (TopCat.toSSetObj₀Equiv.trans
    (Equiv.subtypeUnivEquiv fun a : Bool => Or.inl rfl))).trans ?_
  exact Nat.card_eq_two_iff.2 ⟨false, true, Bool.false_ne_true, by ext b; cases b <;> simp⟩

/-- The counit, the transpose of the identity, evaluates singular simplices, and the triangle
identity holds: the unit followed by it is the identity of the singular complex. -/
theorem unit_comp_counit (X : SequentialSpectrum.{u}) :
    (∀ (n : ℕ) {k : SimplexCategory} (x : ((singularSpectrum.obj X).X n).obj (op k))
        (z : _root_.stdSimplex ℝ (Fin (k.len + 1))),
        SequentialSpectrum.Hom.app (transpose (𝟙 (singularSpectrum.obj X))) n
          (SSet.toTopSimplexMap x z) = TopCat.toSSetObjEquiv _ (op k) x z) ∧
      unit (singularSpectrum.obj X) ≫ singularSpectrum.map (transpose (𝟙 _)) = 𝟙 _ := by
  have h : ∀ (n : ℕ) {k : SimplexCategory} (x : ((singularSpectrum.obj X).X n).obj (op k))
      (z : _root_.stdSimplex ℝ (Fin (k.len + 1))),
      SequentialSpectrum.Hom.app (transpose (𝟙 (singularSpectrum.obj X))) n
        (SSet.toTopSimplexMap x z) = TopCat.toSSetObjEquiv _ (op k) x z :=
    fun n k x z => transposeLevel_apply (𝟙 (singularSpectrum.obj X)) n x z
  refine ⟨h, SSet.Spectrum.Hom.ext (funext fun n => ?_)⟩
  ext k x
  apply (TopCat.toSSetObjEquiv _ k).injective
  ext z
  exact h n x z

/-- The real spectrum with the loop `t ↦ t² (1 - t) x` in every level. -/
noncomputable def line : SequentialSpectrum.{0} where
  space _ := ℝ
  base _ := 0
  structMap _ := ⟨fun p => (p.1 : ℝ) * p.1 * (1 - (p.1 : ℝ)) * p.2, by fun_prop⟩
  structMap_zero _ x := by simp
  structMap_one _ x := by simp
  structMap_base _ t := by simp

/-- The parameter one quarter. -/
noncomputable def quarter : I :=
  ⟨1 / 4, by norm_num, by norm_num⟩

/-- The singular structure map of `line` takes the point `1` to an edge with value `3/64` at one
quarter, and the realised structure map of its singular complex takes that point, at one quarter,
away from the base point. -/
theorem values_line :
    (TopCat.toSSetObjEquiv _ (op ⦋1⦌) (((singularSpectrum.obj line).σ 0).app (op ⦋1⦌)
        ((TopCat.toSSetObjEquiv (TopCat.of (line.space 0)) (op ⦋1⦌)).symm
          (ContinuousMap.const _ (1 : ℝ)), interval))
        (stdSimplexHomeomorphUnitInterval.symm quarter) = (3 / 64 : ℝ)) ∧
      (spectrumRealisation.obj (singularSpectrum.obj line)).structMap 0
          (quarter, SSet.toTopSimplexMap (TopCat.toSSetObj₀Equiv.symm (1 : ℝ) :
              ((singularSpectrum.obj line).X 0).obj (op ⦋0⦌))
            (_root_.stdSimplex.vertex (0 : Fin 1))) ≠
        (spectrumRealisation.obj (singularSpectrum.obj line)).base 1 := by
  have hv : line.structMap 0 (quarter, (1 : ℝ)) = (3 / 64 : ℝ) := by
    change ((1 : ℝ) / 4) * (1 / 4) * (1 - 1 / 4) * 1 = 3 / 64
    norm_num
  refine ⟨(singular_σ_point line 0 (1 : ℝ) _).trans
    ((congrArg (fun t => line.structMap 0 (t, (1 : ℝ))) (Homeomorph.apply_symm_apply _ _)).trans
      hv), fun h => ?_⟩
  have h' := congrArg (SequentialSpectrum.Hom.app (transpose (𝟙 (singularSpectrum.obj line))) 1) h
  replace h' : line.structMap 0 (quarter, (1 : ℝ)) = (0 : ℝ) :=
    ((((transpose (𝟙 (singularSpectrum.obj line))).app_structMap 0 _ _).trans
      (congrArg (fun a => line.structMap 0 (quarter, a))
        ((unit_comp_counit line).1 0 _ _))).symm.trans h').trans
      ((transpose (𝟙 (singularSpectrum.obj line))).app_base 1)
  exact (show (3 / 64 : ℝ) ≠ 0 by norm_num) (hv.symm.trans h')

end SpectrumRealisationSanity

end CobordismProgram
