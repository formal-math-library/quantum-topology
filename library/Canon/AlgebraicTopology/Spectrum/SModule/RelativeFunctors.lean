/-
The functors `E ∧_R −` and `F_R(−, E)` on modules over an S-algebra.
-/
import Canon.AlgebraicTopology.Spectrum.SModule.Bimodule

/-!
# Relative smash products and function spectra as functors

For an S-algebra `R` the relative smash product `E ∧_R M` of a right and a left `R`-module is a
functor of `M`, and the spectrum `F_R(M, E)` of maps of left `R`-modules is a contravariant one.

## Main definitions

* `ComplementaryLemmas.relativeSmash E`: the functor `E ∧_R −`.
* `ComplementaryLemmas.relativeFunction E`: the functor `F_R(−, E)`.
-/

universe u v

open CategoryTheory Limits Opposite CoordinateFree LSmashStructure.SAlgebra

noncomputable section

namespace ComplementaryLemmas

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}
  {R : L.SAlgebra}

/-- The functor `E ∧_R −` from left `R`-modules to `𝕃`-spectra, for a right `R`-module `E`. -/
def relativeSmash [HasCoequalizers 𝕃.Algebra] (E : R.RightMod) : R.Mod ⥤ 𝕃.Algebra where
  obj M := relSmash E M
  map f := relSmashMap E f
  map_id M := by
    refine coequalizer.hom_ext ?_
    change relSmashπ E M ≫ relSmashMap E (𝟙 M) = relSmashπ E M ≫ 𝟙 _
    rw [relSmashπ_relSmashMap, Category.comp_id]
    exact (congrArg (· ≫ relSmashπ E M) (CategoryTheory.Functor.map_id _ _)).trans
      (Category.id_comp _)
  map_comp {M N P} f g := by
    refine coequalizer.hom_ext ?_
    change relSmashπ E M ≫ relSmashMap E (f ≫ g) =
      relSmashπ E M ≫ relSmashMap E f ≫ relSmashMap E g
    rw [relSmashπ_relSmashMap, relSmashπ_relSmashMap_assoc, relSmashπ_relSmashMap]
    exact (congrArg (· ≫ relSmashπ E P) (Functor.map_comp _ f.hom.hom g.hom.hom)).trans
      (Category.assoc _ _ _)

section Function

/-- The map `F(h, P)` of function spectra, evaluated: evaluation after `h`. -/
private theorem map_function_counit {N N' : 𝕃.Algebra} (h : N ⟶ N') (P : 𝕃.Algebra) :
    (L.smash.map ((L.function.map h.op).app P)).app N ≫ (L.adj N).counit.app P =
      (L.smash.obj ((L.function.obj (op N')).obj P)).map h ≫ (L.adj N').counit.app P := by
  have hc := conjugateEquiv_counit (L.adj N') (L.adj N) (L.smash.flip.map h) P
  rw [L.conjugateEquiv_flip_map] at hc
  exact hc

/-- The action of `R` on the functions out of `M` through `M` is natural in `M`. -/
private theorem map_functionLeft {M M' : R.Mod} (g : M ⟶ M') (E : R.Mod) :
    (L.function.map g.hom.hom.op).app E.obj.carrier ≫ R.functionLeft M E =
      R.functionLeft M' E ≫
        (L.function.map ((L.smash.obj R.carrier.obj).map g.hom.hom).op).app E.obj.carrier := by
  unfold LSmashStructure.SAlgebra.functionLeft
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
    ← op_comp, ← op_comp, g.hom.comm]

/-- The exchange of two factors is natural in the third. -/
private theorem map_shuffle (X P : 𝕃.Algebra) {Q Q' : 𝕃.Algebra} (h : Q ⟶ Q') :
    (L.smash.obj X).map ((L.smash.obj P).map h) ≫ L.shuffle X P Q' =
      L.shuffle X P Q ≫ (L.smash.obj P).map ((L.smash.obj X).map h) := by
  have h1 : (L.smash.obj X).map ((L.smash.obj P).map h) ≫ (L.assoc X P Q').inv =
      (L.assoc X P Q).inv ≫ (L.smash.obj ((L.smash.obj X).obj P)).map h := by
    rw [Iso.comp_inv_eq, Category.assoc, L.assoc_naturality_right, Iso.inv_hom_id_assoc]
  simp only [LSmashStructure.shuffle, Category.assoc]
  rw [reassoc_of% h1, (L.smash.map (L.braid X P).hom).naturality_assoc h,
    L.assoc_naturality_right]

/-- The exchange of two factors is natural in the first. -/
private theorem shuffle_map {X X' : 𝕃.Algebra} (g : X ⟶ X') (P Q : 𝕃.Algebra) :
    (L.smash.map g).app ((L.smash.obj P).obj Q) ≫ L.shuffle X' P Q =
      L.shuffle X P Q ≫ (L.smash.obj P).map ((L.smash.map g).app Q) := by
  have h1 : (L.smash.map g).app ((L.smash.obj P).obj Q) ≫ (L.assoc X' P Q).inv =
      (L.assoc X P Q).inv ≫ (L.smash.map ((L.smash.map g).app P)).app Q := by
    rw [Iso.comp_inv_eq, Category.assoc, L.assoc_naturality_left, Iso.inv_hom_id_assoc]
  have h2 : (L.smash.map ((L.smash.map g).app P)).app Q ≫ (L.smash.map (L.braid X' P).hom).app Q =
      (L.smash.map (L.braid X P).hom).app Q ≫ (L.smash.map ((L.smash.obj P).map g)).app Q := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, L.braid_naturality_left, Functor.map_comp,
      NatTrans.comp_app]
  simp only [LSmashStructure.shuffle, Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, L.assoc_naturality_middle]

/-- The action of `R` on the functions out of `M` through the target is natural in `M`. -/
private theorem map_functionRight {M M' : R.Mod} (g : M ⟶ M') (E : R.Mod) :
    (L.function.map g.hom.hom.op).app E.obj.carrier ≫ R.functionRight M E =
      R.functionRight M' E ≫
        (L.function.map ((L.smash.obj R.carrier.obj).map g.hom.hom).op).app E.obj.carrier := by
  apply ((L.adj _).homEquiv _ _).symm.injective
  have h1 : ((L.adj ((L.smash.obj R.carrier.obj).obj M.obj.carrier)).homEquiv _ _).symm
      (R.functionRight M' E ≫
        (L.function.map ((L.smash.obj R.carrier.obj).map g.hom.hom).op).app E.obj.carrier) =
      (L.smash.obj ((L.function.obj (op M'.obj.carrier)).obj E.obj.carrier)).map
          ((L.smash.obj R.carrier.obj).map g.hom.hom) ≫
        ((L.adj ((L.smash.obj R.carrier.obj).obj M'.obj.carrier)).homEquiv _ _).symm
          (R.functionRight M' E) := by
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
    have h := map_function_counit (L := L) ((L.smash.obj R.carrier.obj).map g.hom.hom)
      E.obj.carrier
    refine (congrArg (_ ≫ ·) h).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((L.smash.map (R.functionRight M' E)).naturality _).symm).trans (Category.assoc _ _ _))
  rw [h1, Adjunction.homEquiv_naturality_left_symm, LSmashStructure.SAlgebra.functionRight,
    LSmashStructure.SAlgebra.functionRight, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have h2 := map_function_counit (L := L) g.hom.hom E.obj.carrier
  have h3 := congrArg (fun f => (L.smash.obj R.carrier.obj).map f ≫ E.obj.act) h2
  simp only [Functor.map_comp, Category.assoc] at h3
  refine ((reassoc_of% (shuffle_map ((L.function.map g.hom.hom.op).app E.obj.carrier)
    R.carrier.obj M.obj.carrier)) _).trans ?_
  rw [h3]
  exact ((reassoc_of% (map_shuffle ((L.function.obj (op M'.obj.carrier)).obj E.obj.carrier)
    R.carrier.obj g.hom.hom)) _).symm

variable [HasEqualizers 𝕃.Algebra]

/-- The map `F_R(M', E) → F_R(M, E)` of spectra of all maps of `R`-modules, before the smash product
with `S`, that a map `M → M'` of `R`-modules induces. -/
private def functionEqMap {M M' : R.Mod} (g : M ⟶ M') (E : R.Mod) :
    R.functionEq M' E ⟶ R.functionEq M E :=
  equalizer.lift (R.functionEqι M' E ≫ (L.function.map g.hom.hom.op).app E.obj.carrier) (by
    rw [Category.assoc, Category.assoc, map_functionLeft, map_functionRight, ← Category.assoc,
      ← Category.assoc]
    exact congrArg (· ≫ _) (equalizer.condition (R.functionLeft M' E) (R.functionRight M' E)))

/-- The induced map commutes with the inclusions in the spectra of all maps. -/
private theorem functionEqMap_ι {M M' : R.Mod} (g : M ⟶ M') (E : R.Mod) :
    functionEqMap g E ≫ R.functionEqι M E =
      R.functionEqι M' E ≫ (L.function.map g.hom.hom.op).app E.obj.carrier :=
  equalizer.lift_ι _ _

/-- Maps into the spectrum of maps of `R`-modules agree if they agree as maps into the spectrum of
all maps. -/
private theorem functionEq_hom_ext {M E : R.Mod} {X : 𝕃.Algebra} {a b : X ⟶ R.functionEq M E}
    (h : a ≫ R.functionEqι M E = b ≫ R.functionEqι M E) : a = b :=
  equalizer.hom_ext h

/-- The functor `F_R(−, E)` from left `R`-modules to `𝕃`-spectra, for a left `R`-module `E`. -/
def relativeFunction (E : R.Mod) : R.Modᵒᵖ ⥤ 𝕃.Algebra where
  obj M := R.functionSModule M.unop E
  map f := (L.smash.obj L.sphere).map (functionEqMap f.unop E)
  map_id M := by
    have h : functionEqMap (𝟙 M.unop) E = 𝟙 _ := functionEq_hom_ext (by
      rw [functionEqMap_ι, Category.id_comp]
      exact (congrArg (fun a => R.functionEqι M.unop E ≫ NatTrans.app a E.obj.carrier)
        (L.function.map_id (op M.unop.obj.carrier))).trans (Category.comp_id _))
    exact (congrArg _ h).trans (CategoryTheory.Functor.map_id _ _)
  map_comp {M N P} f g := by
    have h : functionEqMap (g.unop ≫ f.unop) E = functionEqMap f.unop E ≫ functionEqMap g.unop E :=
      functionEq_hom_ext (by
        rw [functionEqMap_ι, Category.assoc, functionEqMap_ι, ← Category.assoc, functionEqMap_ι,
          Category.assoc]
        exact congrArg (fun a => R.functionEqι M.unop E ≫ NatTrans.app a E.obj.carrier)
          (L.function.map_comp f.unop.hom.hom.op g.unop.hom.hom.op))
    exact (congrArg _ h).trans (Functor.map_comp _ _ _)

end Function

end ComplementaryLemmas
