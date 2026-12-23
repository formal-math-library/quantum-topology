import Canon.AlgebraicTopology.Spectrum.SModule.Algebra
import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

universe w w' v u

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra

namespace CategoryTheory.Monad

variable {C : Type u} [Category.{v} C] (T : Monad C) {ι : Type w'} {A B : ι → C}

/-- A *relative cell `T`-algebra* `f : X ⟶ Y` for the cells `i k : A k ⟶ B k`: `Y = colim Yₙ` with
`Y₀ = X` and `Yₙ₊₁` the pushout of a coproduct of free cells `T (i k) : T A_k ⟶ T B_k` along
attaching maps to `Yₙ` (Mathlib's `RelativeCellComplex` of shape `ℕ`). For EKMM's monads on spectra
`i` is `S^q → CS^q`, on `R`-modules `S^q_R → CS^q_R`; a *cell `T`-algebra* is the case `X` initial.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 4.11.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, Definition 4.5.1(i);
Mandell, Operads and operadic algebras in homotopy theory, arXiv:1912.13047.
Catalogue: ht-def-relative-cell-complex. -/
abbrev RelativeCellAlgebra (i : ∀ k, A k ⟶ B k) {X Y : T.Algebra} (f : X ⟶ Y) :=
  RelativeCellComplex.{w} (J := ℕ) (fun _ k => T.free.map (i k)) f

/-- The *Cofibration Hypothesis* on `T` for the cells `i` and the cofibrations `cof` of `C`:
(1) every pushout of `T`-algebras of a coproduct of free cells `∐ T (i k)` (EKMM's `TE → TCE`,
`E` a wedge of spheres) is a cofibration of underlying objects; (2) the forgetful functor
preserves the colimit of every sequence of `T`-algebras whose maps are underlying cofibrations.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §4.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra and Thom spectra, arXiv:0810.4535,
§3, Proposition 3.7 ff.; Basterra–Mandell, Homology and cohomology of E∞ ring spectra,
arXiv:math/0407209, §8.
Catalogue: ht-def-the-cofibration-hypothesis-on-a-monad-t. -/
structure CofibrationHypothesis (i : ∀ k, A k ⟶ B k) (cof : MorphismProperty C) : Prop where
  /-- The pushout of `∐ T (i k)` along an attaching map is an underlying cofibration. -/
  pushout : (MorphismProperty.coproducts.{w} (MorphismProperty.ofHoms fun k => T.free.map (i k))
    ).pushouts ≤ cof.inverseImage T.forget
  /-- Colimits of sequences of underlying cofibrations are computed in `C`. -/
  sequence : ∀ F : ℕ ⥤ T.Algebra,
    (∀ n : ℕ, cof (T.forget.map (F.map (homOfLE n.le_succ)))) → PreservesColimit F T.forget

/-- The *Serre fibrations* (q-fibrations) of `T`-algebras for the generating acyclic cells
`j k : A k ⟶ B k` of `C`: the maps with the right lifting property against every free map
`T (j k)`. For EKMM's `T` on spectra, `j` is `Σ^∞_q CSⁿ → Σ^∞_q (CSⁿ ∧ I₊)`, `i₀`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §4.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, §6, before
Theorem 6.8; Theorem 6.8.
Catalogue: ht-def-serre-fibration-2. -/
def serreFibrations (j : ∀ k, A k ⟶ B k) : MorphismProperty T.Algebra :=
  (MorphismProperty.ofHoms fun k => T.free.map (j k)).rlp

end CategoryTheory.Monad

namespace SimplexCategory

/-- The proper degeneracy operators out of `[q]`, EKMM's `D_{q-1}` under `[q]`: the surjections
`σ : [q] ↠ [p]` with `p < q`, as objects of `Under [q]` (morphisms `τ` with `τ ∘ σ = σ'`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 2.1.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra and Thom spectra, arXiv:0810.4535,
§3.1, after Definition 3.15; Goerss–Schemmerhorn, Model Categories and Simplicial Methods,
arXiv:math/0609537, Definition 5.1.
Catalogue: ht-def-proper-simplicial-object. -/
def properDegeneracies (q : ℕ) : ObjectProperty (Under ⦋q⦌) :=
  fun σ => Epi σ.hom ∧ σ.right.len < q

/-- The category of proper degeneracy operators out of `[q]`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 2.1.
See more: Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra and Thom spectra,
arXiv:0810.4535, §3.1, after Definition 3.15; Goerss–Schemmerhorn, Model Categories and Simplicial
Methods, arXiv:math/0609537, Definition 5.1.
Catalogue: ht-def-proper-simplicial-object. -/
abbrev ProperDegeneracy (q : ℕ) := (properDegeneracies q).FullSubcategory

end SimplexCategory

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C] (K : SimplicialObject C) (q : ℕ)

/-- The diagram `σ ↦ K_p` (`σ : [q] ↠ [p]`, `p < q`) whose colimit is `sK_q`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 2.1.
See more: Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra and Thom spectra,
arXiv:0810.4535, §3.1, after Definition 3.15; Goerss–Schemmerhorn, Model Categories and Simplicial
Methods, arXiv:math/0609537, Definition 5.1.
Catalogue: ht-def-proper-simplicial-object. -/
abbrev degeneracyDiagram : (SimplexCategory.ProperDegeneracy q)ᵒᵖ ⥤ C :=
  (SimplexCategory.properDegeneracies q).ι.op ⋙ (Under.forget _).op ⋙ K

/-- The cocone `σ^* : K_p ⟶ K_q` on the degeneracy diagram, with vertex `K_q`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 2.1.
See more: Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra and Thom spectra,
arXiv:0810.4535, §3.1, after Definition 3.15; Goerss–Schemmerhorn, Model Categories and Simplicial
Methods, arXiv:math/0609537, Definition 5.1.
Catalogue: ht-def-proper-simplicial-object. -/
def degeneracyCocone : Cocone (K.degeneracyDiagram q) where
  pt := K.obj (op ⦋q⦌)
  ι :=
    { app σ := K.map σ.unop.obj.hom.op
      naturality σ σ' g := by
        dsimp only [Functor.comp_obj, Functor.op_obj, ObjectProperty.ι_obj, Under.forget_obj,
          Functor.const_obj_obj, Functor.comp_map, Functor.op_map, ObjectProperty.ι_map,
          Quiver.Hom.unop_op, Under.forget_map, Functor.const_obj_map]
        rw [Category.comp_id, ← K.map_comp, ← op_comp, Under.w g.unop.hom] }

/-- The degenerate part `sK_q = ⋃_{j < q} s_j K_{q-1}`: the colimit of `K_p` over the proper
degeneracies `[q] ↠ [p]` (EKMM's coend over `D_{q-1}`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 2.1.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra and Thom spectra, arXiv:0810.4535,
§3.1, after Definition 3.15; Goerss–Schemmerhorn, Model Categories and Simplicial Methods,
arXiv:math/0609537, Definition 5.1.
Catalogue: ht-def-proper-simplicial-object. -/
noncomputable abbrev degeneracyObject [HasColimit (K.degeneracyDiagram q)] : C :=
  colimit (K.degeneracyDiagram q)

/-- The canonical map `sK_q ⟶ K_q`, equal to `σ^*` on the summand of `σ : [q] ↠ [p]`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 2.1.
See more: Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra and Thom spectra,
arXiv:0810.4535, §3.1, after Definition 3.15; Goerss–Schemmerhorn, Model Categories and Simplicial
Methods, arXiv:math/0609537, Definition 5.1.
Catalogue: ht-def-proper-simplicial-object. -/
noncomputable def degeneracyInclusion [HasColimit (K.degeneracyDiagram q)] :
    K.degeneracyObject q ⟶ K.obj (op ⦋q⦌) :=
  colimit.desc _ (K.degeneracyCocone q)

/-- A simplicial object `K` is *proper* for a class `cof` of cofibrations if `sK_q ⟶ K_q` is in
`cof` for every `q ≥ 0`. With `C` the `𝕃`-spectra, resp. `R`-modules, and `cof` their
cofibrations, these are EKMM's proper simplicial `𝕃`-spectra, resp. `R`-modules.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 2.1.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra and Thom spectra, arXiv:0810.4535,
§3.1, after Definition 3.15; Goerss–Schemmerhorn, Model Categories and Simplicial Methods,
arXiv:math/0609537, Definition 5.1.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 2.2.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra and Thom spectra, arXiv:0810.4535,
§3.1, after Definition 3.15; Dugger, A primer on homotopy colimits; Schwede, Global homotopy theory,
arXiv:1802.09382, Definition 1.2.36.
Catalogue: ht-def-proper-simplicial-object, ht-def-proper-simplicial-object-2. -/
def IsProperFor (cof : MorphismProperty C) [∀ q, HasColimit (K.degeneracyDiagram q)] : Prop :=
  ∀ q, cof (K.degeneracyInclusion q)

end CategoryTheory.SimplicialObject

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- A simplicial spectrum `K` is *proper* if every `sK_q ⟶ K_q` is a cofibration of spectra.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 2.1.
See more: Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra and Thom spectra,
arXiv:0810.4535, §3.1, after Definition 3.15; Goerss–Schemmerhorn, Model Categories and Simplicial
Methods, arXiv:math/0609537, Definition 5.1.
Catalogue: ht-def-proper-simplicial-object. -/
def Spectrum.IsProperSimplicial (K : SimplicialObject (Spectrum.{u, v} A))
    [∀ q, HasColimit (K.degeneracyDiagram q)] : Prop :=
  K.IsProperFor fun _ _ i => Spectrum.IsCofibration i

end CoordinateFree
