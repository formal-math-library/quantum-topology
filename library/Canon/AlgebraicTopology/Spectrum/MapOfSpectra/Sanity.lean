import Canon.AlgebraicTopology.Spectrum.MapOfSpectra
import Canon.Lemmas.AlgebraicTopology.LoopSpectrum
import Canon.Models.ZeroUniverseSpectra

/-!
# Tests for maps of coordinate-free spectra

* The condition on a map of spectra in terms of the structure maps `E V ∧ S^{W - V} → E W`.
* The link with the morphisms of the category `CoordinateFree.Spectrum`: maps of spectra are
  the morphisms of that category, with the same identities and composition.
* Identity and composition: the laws of a category.
* Examples: the trivial map between any two spectra, with its absorption laws; over the zero
  inner product space, where a spectrum is a based space, the maps of spectra between discrete
  based sets are the based maps, and a map that moves the base point is not one.
* Examples over the line `ℝ`, whose indexing spaces are `0` and `ℝ`, so that the complement
  `ℝ - 0` is not zero: the loop spectrum of a based space `X` has the levels `Ω X` and `X`. A
  based map `X → Y` induces a map of loop spectra, compatibly with composition; a map of loop
  spectra is determined by its level at `ℝ`; reversal of loops, a based family which is the
  identity at the level `ℝ` and commutes with the structure homeomorphisms for `V = W`, is not a
  map of the loop spectrum of the circle.
-/

namespace CoordinateFree.Spectrum.MapTests

universe u v

open CategoryTheory OnePoint

section General

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}
  {E E' E'' E''' : Spectrum.{u, v} A}

/-- The identity map of a spectrum is the identity at every level. -/
theorem id_toFun (V : A) (x : E.obj.space V) : (Map.id E).toFun V x = x :=
  rfl

/-- The composite of two maps of spectra is the composite at every level. -/
theorem comp_toFun (g : Map E' E'') (f : Map E E') (V : A) (x : E.obj.space V) :
    (g.comp f).toFun V x = g.toFun V (f.toFun V x) :=
  rfl

/-- The identity map is a left unit for composition. -/
theorem id_comp (f : Map E E') : (Map.id E').comp f = f :=
  rfl

/-- The identity map is a right unit for composition. -/
theorem comp_id (f : Map E E') : f.comp (Map.id E) = f :=
  rfl

/-- Composition of maps of spectra is associative. -/
theorem comp_assoc (h : Map E'' E''') (g : Map E' E'') (f : Map E E') :
    (h.comp g).comp f = h.comp (g.comp f) :=
  rfl

/-- A map of spectra commutes with the structure maps `σ : E V ∧ S^{W - V} → E W`:
`f_W (σ (x, a)) = σ' (f_V x, a)`. -/
theorem map_structureMap (f : Map E E') (V W : A) (h : V.1 ≤ W.1) (x : E.obj.space V)
    (a : OnePoint ↥(W.1 ⊓ V.1ᗮ)) :
    f.toFun W (E.obj.structureMap V W h (x, a)) = E'.obj.structureMap V W h (f.toFun V x, a) :=
  (DFunLike.congr_fun (f.comm V W h x) a).symm

/-- The morphism of the category of spectra given by a map of spectra. -/
def toHom (f : Map E E') : E ⟶ E' :=
  ObjectProperty.homMk
    ⟨f.toFun, f.map_base, fun V W h p => map_structureMap f V W h p.1 p.2⟩

/-- The map of spectra given by a morphism of the category of spectra. -/
def ofHom (φ : E ⟶ E') : Map E E' where
  toFun := φ.hom.map
  map_base := φ.hom.map_base
  comm V W h x := ContinuousMap.ext fun a => (φ.hom.map_structureMap V W h (x, a)).symm

/-- Maps of spectra are the morphisms of the category `CoordinateFree.Spectrum`, whose morphisms
are the families of based maps commuting with the structure maps `E V ∧ S^{W - V} → E W`. -/
theorem bijective_toHom : Function.Bijective (toHom : Map E E' → (E ⟶ E')) :=
  Function.bijective_iff_has_inverse.2 ⟨ofHom, fun _ => rfl, fun _ => rfl⟩

/-- The identity map of a spectrum is the identity morphism of the category of spectra. -/
theorem toHom_id : toHom (Map.id E) = 𝟙 E :=
  rfl

/-- The composite of maps of spectra is the composite in the category of spectra. -/
theorem toHom_comp (g : Map E' E'') (f : Map E E') : toHom (g.comp f) = toHom f ≫ toHom g :=
  rfl

/-- The trivial map between two spectra: every level is sent to the base point. -/
def trivial (E E' : Spectrum.{u, v} A) : Map E E' where
  toFun V := ContinuousMap.const _ (E'.obj.base V)
  map_base _ := rfl
  comm V W h _ := ContinuousMap.ext fun a => E'.obj.structureMap_base V W h a

/-- Composing with the trivial map on the left gives the trivial map. -/
theorem trivial_comp (f : Map E E') : (trivial E' E'').comp f = trivial E E'' :=
  rfl

/-- Composing with the trivial map on the right gives the trivial map, because maps of spectra
preserve base points. -/
theorem comp_trivial (g : Map E' E'') : g.comp (trivial E E') = trivial E E'' :=
  Map.ext (funext fun V => ContinuousMap.ext fun _ => g.map_base V)

end General

section ZeroUniverse

open ZeroUniverseSpectra

variable (Z Z' : Type) [TopologicalSpace Z] [DiscreteTopology Z] [TopologicalSpace Z']
  [DiscreteTopology Z'] (z : Z) (z' : Z')

/-- Over the zero inner product space a spectrum is a based space.  For the spectra of two
discrete based sets `(Z, z)` and `(Z', z')`, the maps of spectra are the based maps `Z → Z'`:
taking the level of a map at the zero subspace is a bijection onto the maps sending `z` to
`z'`. -/
theorem bijective_level_discSpec :
    Function.Bijective fun f : Map (discSpec Z z) (discSpec Z' z') =>
      (⟨fun x => f.toFun ⟨⊥, inferInstanceAs (FiniteDimensional ℝ (⊥ : Submodule ℝ R0))⟩ x,
        f.map_base _⟩ : {g : Z → Z' // g z = z'}) := by
  constructor
  · intro f f' hff'
    refine Map.ext (funext fun V => ContinuousMap.ext fun x => ?_)
    obtain rfl : V = ⟨⊥, inferInstanceAs (FiniteDimensional ℝ (⊥ : Submodule ℝ R0))⟩ :=
      Subsingleton.elim _ _
    exact congrFun (congrArg Subtype.val hff') x
  · rintro ⟨g, hg⟩
    refine ⟨⟨fun _ => ⟨g, continuous_of_discreteTopology⟩, fun _ => hg, fun V W h x =>
      ContinuousMap.ext fun a => ?_⟩, rfl⟩
    induction a using OnePoint.rec with
    | infty => exact hg.symm
    | coe a => rfl

/-- The map exchanging the two points of the based set `({false, true}, false)` moves the base
point, so it is not a level of a map of spectra. -/
theorem not_exists_map_discSpec_not :
    ¬ ∃ f : Map (discSpec Bool false) (discSpec Bool false), ∀ V b, f.toFun V b = !b :=
  fun ⟨f, hf⟩ => Bool.noConfusion
    ((hf ⟨⊥, inferInstanceAs (FiniteDimensional ℝ (⊥ : Submodule ℝ R0))⟩ false).symm.trans
      (f.map_base _))

end ZeroUniverse

section Line

open LoopSpectrum

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x₀ : X} {y₀ : Y} {z₀ : Z}

/-- The map of loop spectra over the line induced by a based map `φ : X → Y`: composition of
loops with `φ`, that is `Ω φ : Ω X → Ω Y` at the level `0` and `φ` at the level `ℝ`. -/
noncomputable def loopMap (φ : C(X, Y)) (hφ : φ x₀ = y₀) :
    Map (loopSpec x₀) (loopSpec y₀) where
  toFun := loopPush _ φ hφ
  map_base := loopPush_base _ φ hφ
  comm := loopPush_comm _ φ hφ

/-- The induced map composes loops with `φ` at each level. -/
theorem loopMap_toFun_apply (φ : C(X, Y)) (hφ : φ x₀ = y₀) (V : (IndexingSet.univ : IndexingSet ℝ))
    (γ : (loopSpec x₀).obj.space V) (a : OnePoint ↥(⊤ ⊓ V.1ᗮ)) :
    ((loopMap φ hφ).toFun V γ).1 a = φ (γ.1 a) :=
  rfl

/-- The maps induced by based maps compose as the based maps do. -/
theorem loopMap_comp (ψ : C(Y, Z)) (hψ : ψ y₀ = z₀) (φ : C(X, Y)) (hφ : φ x₀ = y₀) :
    (loopMap ψ hψ).comp (loopMap φ hφ) = loopMap (ψ.comp φ) ((congrArg ψ hφ).trans hψ) :=
  rfl

/-- The identity of `X` induces the identity map of the loop spectrum. -/
theorem loopMap_id : loopMap (ContinuousMap.id X) rfl = Map.id (loopSpec x₀) :=
  rfl

/-- Over the line a map of loop spectra is determined by its level at `ℝ`: its level at `0` is
forced by the structure homeomorphisms `Ω X ≅ Ω^ℝ X` and `Ω Y ≅ Ω^ℝ Y`, for the pair `0 ⊂ ℝ`. -/
theorem ext_of_toFun_topIdx {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (x₀ : X)
    (y₀ : Y) (f g : Map (loopSpec x₀) (loopSpec y₀)) (h : f.toFun topIdx = g.toFun topIdx) :
    f = g := by
  refine Map.ext (funext fun V => ?_)
  rcases eq_botIdx_or_eq_topIdx V with rfl | rfl
  · refine ContinuousMap.ext fun γ =>
      ((loopSpec y₀).property botIdx topIdx botIdx_le_topIdx).injective (Subtype.ext ?_)
    rw [f.comm, g.comm, h]
  · exact h

/-- Reversal of loops, `γ ↦ (a ↦ γ (-a))` at each level, preserves the base points and is the
identity at the level `ℝ`, but it is not a map of the loop spectrum of the circle: at the level
`0` it is not `Ω` of the identity, and the condition for the pair `0 ⊂ ℝ` fails. -/
theorem not_exists_map_loopReverse :
    ¬ ∃ f : Map (loopSpec (∞ : LineCircle)) (loopSpec (∞ : LineCircle)),
      ∀ V, f.toFun V = loopReverse _ _ V := fun ⟨f, hf⟩ =>
  loopReverse_idLoop_ne ((DFunLike.congr_fun (hf botIdx) idLoop).symm.trans
    (congrArg (fun k : Map (loopSpec (∞ : LineCircle)) (loopSpec (∞ : LineCircle)) =>
      k.toFun botIdx idLoop)
      (ext_of_toFun_topIdx _ _ f (Map.id _) ((hf topIdx).trans (loopReverse_topIdx _)))))

end Line

end CoordinateFree.Spectrum.MapTests
