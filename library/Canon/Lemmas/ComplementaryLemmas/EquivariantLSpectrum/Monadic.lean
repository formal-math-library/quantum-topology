import Canon.AlgebraicTopology.Spectrum.Equivariant.SModule.Basic
import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# The 𝕃-spectra are the algebras of the monad 𝕃

An algebra `ξ : 𝕃E → E` of the `G`-monad `𝕃` gives an action of the linear isometries on the
spectrum `E`: a linear isometry acts on a point of `E` as on its image in the free `𝕃`-spectrum
`𝕃E`, followed by `ξ`.

## Main results

* `ComplementaryLemmas.GLSpectrum.isEquivalence_toAlgebra`: the category of `𝕃`-spectra is equivalent to
  the category of algebras of the `G`-monad `𝕃`.
-/

open CategoryTheory CoordinateFree OnePoint

noncomputable section

namespace ComplementaryLemmas.GLSpectrum

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

variable (𝒰) in
/-- An `𝕃`-spectrum as an algebra of the `G`-monad `𝕃`. -/
def toAlgebra : GLSpectrum 𝒰 ⥤ (monad 𝒰).Algebra where
  obj E :=
    { toAlgebra := (Monad.comparison freeAdjunction).obj E
      smul_a g := congrArg (forget 𝒰).map
        (smul_counit freeAdjunction (fun _ _ _ _ => rfl) smul_unit_free g E) }
  map f := (Monad.comparison freeAdjunction).map f
  map_id E := (Monad.comparison freeAdjunction).map_id E
  map_comp f g := (Monad.comparison freeAdjunction).map_comp f g

variable (A : (monad 𝒰).Algebra)

/-- The points of the free `𝕃`-spectrum on `A` that come from `A`. -/
def unitPoint (E : GSpectrumArrows 𝒰) {V : 𝒰.indexingSet} (x : E.obj.toGPrespectrum.space V) :
    (free.obj E).obj.space V :=
  (freeAdjunction.unit.app E).hom.map V x

/-- The structure map `ξ : 𝕃A → A` at points. -/
def algebraPoint {V : 𝒰.indexingSet} (y : (free.obj A.A).obj.space V) :
    A.A.obj.toGPrespectrum.space V :=
  A.a.hom.map V y

theorem algebraPoint_unitPoint {V : 𝒰.indexingSet} (x : A.A.obj.toGPrespectrum.space V) :
    algebraPoint A (unitPoint A.A x) = x :=
  congrArg (fun f : A.A ⟶ A.A => f.hom.map V x) A.unit

theorem algebraPoint_isom {V W : 𝒰.indexingSet} (p : ThomPoint V.1 W.1)
    (y : (free.obj A.A).obj.space V) :
    algebraPoint A ((free.obj A.A).obj.isom p (unitPoint A.A (algebraPoint A y))) =
      algebraPoint A ((free.obj A.A).obj.isom p y) := by
  let F := free.obj A.A
  let a : (forget 𝒰).obj F ⟶ A.A := A.a
  have h₁ : unitPoint A.A (algebraPoint A y) =
      (free.map a).hom.toHom.map V (unitPoint ((forget 𝒰).obj F) y) :=
    congrArg (fun f : (forget 𝒰).obj F ⟶ (forget 𝒰).obj F => f.hom.map V y)
      (freeAdjunction.unit.naturality a)
  have h₂ (w : (free.obj ((forget 𝒰).obj F)).obj.space W) :
      algebraPoint A ((free.map a).hom.toHom.map W w) =
        algebraPoint A ((freeAdjunction.counit.app F).hom.toHom.map W w) :=
    congrArg (fun f : (forget 𝒰).obj (free.obj ((forget 𝒰).obj F)) ⟶ A.A => f.hom.map W w)
      A.assoc.symm
  have h₃ : (freeAdjunction.counit.app F).hom.toHom.map V (unitPoint ((forget 𝒰).obj F) y) = y :=
    congrArg (fun f : (forget 𝒰).obj F ⟶ (forget 𝒰).obj F => f.hom.map V y)
      (freeAdjunction.right_triangle_components F)
  let c : free.obj ((forget 𝒰).obj F) ⟶ F := freeAdjunction.counit.app F
  rw [h₁, ← (free.map a).hom.map_isom, h₂]
  exact congrArg (algebraPoint A) ((c.hom.map_isom p _).trans (congrArg (F.obj.isom p) h₃))

theorem algebraPoint_base (V : 𝒰.indexingSet) :
    algebraPoint A ((free.obj A.A).obj.base V) = A.A.obj.toGPrespectrum.base V :=
  A.a.hom.map_base V

theorem algebraPoint_act {V : 𝒰.indexingSet} (g : G) (y : (free.obj A.A).obj.space V) :
    algebraPoint A ((free.obj A.A).obj.act V g y) =
      A.A.obj.toGPrespectrum.act V g (algebraPoint A y) := by
  have h := congrArg (fun f : (forget 𝒰).obj (free.obj A.A) ⟶ A.A =>
    f.hom.map V ((free.obj A.A).obj.act V g y)) (A.smul_a g)
  refine h.symm.trans (congrArg (fun y => A.A.obj.toGPrespectrum.act V g (algebraPoint A y)) ?_)
  change (free.obj A.A).obj.act V g⁻¹ ((free.obj A.A).obj.act V g y) = y
  rw [← (free.obj A.A).obj.act_mul, inv_mul_cancel, (free.obj A.A).obj.act_one]

theorem unitPoint_act (E : GSpectrumArrows 𝒰) {V : 𝒰.indexingSet} (g : G)
    (x : E.obj.toGPrespectrum.space V) :
    unitPoint E (E.obj.toGPrespectrum.act V g x) = (free.obj E).obj.act V g (unitPoint E x) := by
  have h := congrArg (fun f : E ⟶ (forget 𝒰).obj (free.obj E) =>
    f.hom.map V (E.obj.toGPrespectrum.act V g x)) (smul_unit_free g E)
  refine h.symm.trans (congrArg (fun x => (free.obj E).obj.act V g (unitPoint E x)) ?_)
  change E.obj.toGPrespectrum.act V g⁻¹ (E.obj.toGPrespectrum.act V g x) = x
  rw [← E.obj.toGPrespectrum.act_mul, inv_mul_cancel, E.obj.toGPrespectrum.act_one]

/-- The `𝕃`-spectrum of an algebra of the monad `𝕃`. -/
def ofAlgebra : GLSpectrum 𝒰 where
  obj :=
    { toGPrespectrum := A.A.obj.toGPrespectrum
      isom p x := algebraPoint A ((free.obj A.A).obj.isom p (unitPoint A.A x))
      isom_base {V W} p := (congrArg (fun x => algebraPoint A ((free.obj A.A).obj.isom p x))
        ((freeAdjunction.unit.app A.A).hom.map_base V)).trans
          ((congrArg (algebraPoint A) ((free.obj A.A).obj.isom_base p)).trans
            (algebraPoint_base A W))
      isom_translation {V W} h a x := by
        refine (congrArg (algebraPoint A) ((free.obj A.A).obj.isom_translation h a _)).trans ?_
        refine (A.a.hom.map_structureMap V W h (unitPoint A.A x, .some a)).trans ?_
        exact congrArg (fun x => A.A.obj.toGPrespectrum.structureMap V W h (x, .some a))
          (algebraPoint_unitPoint A x)
      isom_comp q p x := by
        rw [algebraPoint_isom, (free.obj A.A).obj.isom_comp]
      isom_conj g p x := by
        rw [unitPoint_act, (free.obj A.A).obj.isom_conj, algebraPoint_act]
      continuous_isom V W K hK := by
        refine ((A.a.hom.map W).continuous.comp (((free.obj A.A).obj.continuous_isom V W K hK).comp
          (continuous_fst.prodMk (((freeAdjunction.unit.app A.A).hom.map V).continuous.comp
            continuous_snd)))).congr fun q => ?_
        obtain ⟨q, x⟩ := q
        induction q using OnePoint.rec with
        | infty => exact algebraPoint_base A W
        | coe q => rfl }
  property := A.A.property

/-- The structure map of an algebra as a map of `𝕃`-spectra. -/
def algebraHom : free.obj A.A ⟶ ofAlgebra A :=
  ObjectProperty.homMk ⟨A.a.hom, fun p y => (algebraPoint_isom A p y).symm⟩

theorem counit_ofAlgebra : freeAdjunction.counit.app (ofAlgebra A) = algebraHom A := by
  exact (freeAdjunction.homEquiv A.A (ofAlgebra A)).injective
    ((freeAdjunction.homEquiv_unit _ _ _).trans
      (((freeAdjunction.right_triangle_components (ofAlgebra A)).trans A.unit.symm).trans
        (freeAdjunction.homEquiv_unit A.A (ofAlgebra A) (algebraHom A)).symm))

theorem toAlgebra_ofAlgebra : ((toAlgebra 𝒰).obj (ofAlgebra A)).a = A.a :=
  congrArg (forget 𝒰).map (counit_ofAlgebra A)

instance : (toAlgebra 𝒰).EssSurj where
  mem_essImage A := ⟨ofAlgebra A, ⟨{
    hom := ⟨𝟙 A.A, (congrArg (· ≫ A.a) ((monad 𝒰).toMonad.map_id A.A)).trans
      ((Category.id_comp A.a).trans ((toAlgebra_ofAlgebra A).symm.trans (Category.comp_id _).symm))⟩
    inv := ⟨𝟙 A.A, (congrArg (· ≫ ((toAlgebra 𝒰).obj (ofAlgebra A)).a)
      ((monad 𝒰).toMonad.map_id A.A)).trans ((Category.id_comp _).trans
        ((toAlgebra_ofAlgebra A).trans (Category.comp_id A.a).symm))⟩
    hom_inv_id := Monad.Algebra.Hom.ext (Category.comp_id (𝟙 A.A))
    inv_hom_id := Monad.Algebra.Hom.ext (Category.comp_id (𝟙 A.A)) }⟩⟩

theorem counit_isom (E : GLSpectrum 𝒰) {V W : 𝒰.indexingSet} (p : ThomPoint V.1 W.1)
    (x : E.obj.space V) : (freeAdjunction.counit.app E).hom.toHom.map W
      ((free.obj ((forget 𝒰).obj E)).obj.isom p (unitPoint ((forget 𝒰).obj E) x)) =
        E.obj.isom p x := by
  let c : free.obj ((forget 𝒰).obj E) ⟶ E := freeAdjunction.counit.app E
  exact (c.hom.map_isom p _).trans (congrArg (E.obj.isom p)
    (congrArg (fun f : (forget 𝒰).obj E ⟶ (forget 𝒰).obj E => f.hom.map V x)
      (freeAdjunction.right_triangle_components E)))

instance : (toAlgebra 𝒰).Faithful where
  map_injective {E E' _ _} h := InducedCategory.hom_ext (GLPrespectrum.Hom.ext
    (congrArg (fun k : (toAlgebra 𝒰).obj E ⟶ (toAlgebra 𝒰).obj E' => k.f.hom) h))

instance : (toAlgebra 𝒰).Full where
  map_surjective {E E'} h := by
    refine ⟨ObjectProperty.homMk ⟨h.f.hom, fun {V W} p x => ?_⟩, rfl⟩
    let f : (forget 𝒰).obj E ⟶ (forget 𝒰).obj E' := h.f
    have h₁ (w : (free.obj ((forget 𝒰).obj E)).obj.space W) :
        (freeAdjunction.counit.app E').hom.toHom.map W ((free.map f).hom.toHom.map W w) =
          f.hom.map W ((freeAdjunction.counit.app E).hom.toHom.map W w) :=
      congrArg (fun k : (forget 𝒰).obj (free.obj ((forget 𝒰).obj E)) ⟶ (forget 𝒰).obj E' =>
        k.hom.map W w) h.h
    have h₂ : unitPoint ((forget 𝒰).obj E') (f.hom.map V x) =
        (free.map f).hom.toHom.map V (unitPoint ((forget 𝒰).obj E) x) :=
      congrArg (fun k : (forget 𝒰).obj E ⟶ (forget 𝒰).obj (free.obj ((forget 𝒰).obj E')) =>
        k.hom.map V x) (freeAdjunction.unit.naturality f)
    refine (congrArg (f.hom.map W) (counit_isom E p x).symm).trans ((h₁ _).symm.trans
      (Eq.trans ?_ (counit_isom E' p (f.hom.map V x))))
    rw [h₂, ← (free.map f).hom.map_isom]

/-- The `𝕃`-spectra are the algebras of the `G`-monad `𝕃`. -/
theorem isEquivalence_toAlgebra : (toAlgebra 𝒰).IsEquivalence where

end ComplementaryLemmas.GLSpectrum
