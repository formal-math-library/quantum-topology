import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.DG.TupleFibration
import Canon.Lemmas.InfinityCat.KanCoordinates

/-!
# Maps out of tuples of modules without generators

A map out of a tuple of modules without generators is a map of algebras, a map of positions and, for
each position of the end with none over it, a cycle of degree zero.  These cycles form a simplicial
abelian group, so over every commutative ring such maps fibre over the maps of algebras and
positions; for other tuples this takes rational numbers
(`DerivedGeometry.fibration_moduleTuplesToAlgebras_map`).

## Main definitions and results

* `DerivedGeometry.SemifreeTuple.cyclePart`: the cycles of degree zero at all levels.
* `DerivedGeometry.emptyValue`: the cycles of a simplex of maps, with
  `DerivedGeometry.tupleSimplex_ext_of_isEmpty`, `DerivedGeometry.exists_tupleSimplex_of_isEmpty`.
* `DerivedGeometry.fibration_pairFunctor_map_of_isEmpty`: the Kan fibration.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SimplicialObject SSet HomotopicalAlgebra
  SSet.modelCategoryQuillen DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The value of a multilinear map on no generators is a cycle of degree zero. -/
theorem toFun_genTuple_empty_mem {A B : CommDGAlgCat.{u} k} {φ : A.obj ⟶ B.obj} {p : ℕ}
    {M : Fin p → SemifreeModule A.obj} {S : Finset (Fin p)} {N : DGModule B.obj}
    (g : MultilinearMap φ (fun a => (M a).toDGModule) S N) (i : Gens M ∅) :
    g.toFun (genTuple i) ∈ N.deg 0 ∧ N.d (g.toFun (genTuple i)) = 0 := by
  have hi : ∀ a, genTuple i a = ⟨0, 0, zero_mem _⟩ := fun a =>
    genTuple_of_notMem i (Finset.notMem_empty a)
  constructor
  · have h := g.mem' (genTuple i)
    rwa [Finset.sum_eq_zero fun a _ => congrArg DGModule.Homog.degree (hi a)] at h
  · refine (g.d_apply' _).trans (Finset.sum_eq_zero fun a ha => ?_)
    have h : (genTuple i a).boundary = ⟨-1, 0, zero_mem _⟩ :=
      (congrArg DGModule.Homog.boundary (hi a)).trans (DGModule.Homog.ext rfl (map_zero _))
    rw [h, g.isGradedMultilinear.slot_zero ha, smul_zero]

namespace SemifreeTuple

/-- The cycles of degree zero of the module at one position at all levels, as a simplicial abelian
group. -/
def cyclePart (Y : SemifreeTuple k) (j : Fin Y.index.card) :
    SimplicialObject AddCommGrpCat.{u} where
  obj d := AddCommGrpCat.of ↥(((Y.level d).obj j).deg 0 ⊓ ((Y.level d).obj j).d.ker)
  map g := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun x => ⟨Y.restrict g j x.1, Y.restrict_mem g j x.2.1, (Y.restrict_d g j x.1).symm.trans
      ((congrArg (Y.restrict g j) x.2.2).trans (map_zero _))⟩)
    fun x y => Subtype.ext (map_add (Y.restrict g j) x.1 y.1))
  map_id d := by
    ext x
    change (Y.obj j).baseChangeMap _ _ ((tensorForms Y.alg.1).map (𝟙 d)).hom x.1 = x.1
    rw [(tensorForms Y.alg.1).map_id]
    exact SemifreeModule.baseChangeMap_id _ _
  map_comp f g := by
    ext x
    change (Y.obj j).baseChangeMap _ _ ((tensorForms Y.alg.1).map (f ≫ g)).hom x.1 = _
    rw [(tensorForms Y.alg.1).map_comp]
    exact SemifreeModule.baseChangeMap_comp _ _ _ _ _

/-- The tuple of no generators. -/
abbrev noGens (X : SemifreeTuple k) (d : SimplexCategoryᵒᵖ) : Gens (X.levelModule d) ∅ :=
  fun a => (Finset.notMem_empty _ a.2).elim

/-- A tuple of generators of modules without generators is that of none. -/
theorem genTuple_eq_noGens {X : SemifreeTuple k} (hX : ∀ a, IsEmpty (X.obj a).basis)
    {d : SimplexCategoryᵒᵖ} {S : Finset (Fin X.index.card)} (i : Gens (X.levelModule d) S) :
    genTuple i = genTuple (X.noGens d) :=
  funext fun a => (genTuple_of_notMem i fun h => (hX a).false (i ⟨a, h⟩)).trans
    (genTuple_of_notMem (X.noGens d) (Finset.notMem_empty a)).symm

end SemifreeTuple

open SemifreeTuple

variable {X Y : SemifreeTuple k}

/-- The value of a simplex of maps of tuples on no generators, at a position of the end. -/
def emptyValue (j : Fin Y.index.card) :
    sHom X.forms Y.forms ⟶ Y.cyclePart j ⋙ forget AddCommGrpCat where
  app d := ↾fun F => ⟨((F.app d (𝟙 d)).maps j).toFun (genTuple (X.noGens d)),
    toFun_genTuple_empty_mem (M := X.levelModule d) ((F.app d (𝟙 d)).maps j) (X.noGens d)⟩
  naturality d _ θ := ConcreteCategory.hom_ext _ _ fun F =>
    Subtype.ext (restrict_value_genTuple F θ j (X.noGens d)).symm

/-- Two simplices of maps out of a tuple of modules without generators are equal if they have the
same algebra part, the same positions, and the same values at the positions with none over them. -/
theorem tupleSimplex_ext_of_isEmpty (hX : ∀ a, IsEmpty (X.obj a).basis) {d : SimplexCategoryᵒᵖ}
    {F G : (sHom X.forms Y.forms).obj d}
    (hA : (algebraPart X Y).app d F = (algebraPart X Y).app d G)
    (hI : (F.app d (𝟙 d)).indexHom = (G.app d (𝟙 d)).indexHom)
    (h : ∀ j, fibre (F.app d (𝟙 d)).indexHom j = ∅ →
      (emptyValue j).app d F = (emptyValue j).app d G) : F = G := by
  refine tupleSimplex_ext hA (X.hom_ext_gen (congrArg (fun H => H.app d (𝟙 d)) hA) hI fun j i => ?_)
  have hS : fibre (F.app d (𝟙 d)).indexHom j = ∅ :=
    Finset.eq_empty_of_forall_notMem fun a ha => (hX a).false (i ⟨a, ha⟩)
  have hi := genTuple_eq_noGens hX i
  exact (congrArg ((F.app d (𝟙 d)).maps j).toFun hi).trans ((congrArg Subtype.val (h j hS)).trans
    (congrArg ((G.app d (𝟙 d)).maps j).toFun hi).symm)

/-- Out of a tuple of modules without generators there is a simplex of maps with a given algebra
part, given positions and given cycles at the positions with none over them. -/
theorem exists_tupleSimplex_of_isEmpty (hX : ∀ a, IsEmpty (X.obj a).basis) {d : SimplexCategoryᵒᵖ}
    (ψ : (sHom (tensorForms X.alg.1) (tensorForms Y.alg.1)).obj d) (α : X.index ⟶ Y.index)
    (c : ∀ j, (Y.cyclePart j).obj d) :
    ∃ F : (sHom X.forms Y.forms).obj d, (algebraPart X Y).app d F = ψ ∧
      (F.app d (𝟙 d)).indexHom = α ∧ ∀ j, fibre α j = ∅ → (emptyValue j).app d F = c j := by
  choose g hg using fun j => exists_multilinearMap (M := X.levelModule d) (ψ.app d (𝟙 d)).hom
    (fibre α j) ((Y.level d).obj j) (fun _ => (c j).1)
    (fun i => by
      rw [Finset.sum_eq_zero fun (a : fibre α j) _ => ((hX a.1).false (i a)).elim]
      exact (c j).2.1)
    fun f _ _ i => (show _ = (0 : ((Y.level d).obj j).carrier) from (c j).2.2).trans
      (Finset.sum_eq_zero fun a ha => ((hX a).false (i ⟨a, ha⟩)).elim).symm
  obtain ⟨F, hF, hFG⟩ := exists_tupleSimplex ψ (⟨ψ.app d (𝟙 d), α, g⟩ : X.level d ⟶ Y.level d) rfl
  refine ⟨F, hF, congrArg ModuleTuple.Hom.indexHom hFG, fun j hj => Subtype.ext ?_⟩
  let i : Gens (X.levelModule d) (fibre α j) := fun a => (Finset.notMem_empty a.1 (hj ▸ a.2)).elim
  exact (congrArg (fun K : X.level d ⟶ Y.level d => (K.maps j).toFun (genTuple (X.noGens d)))
    hFG).trans ((congrArg (g j).toFun (genTuple_eq_noGens hX i).symm).trans (hg j i))

/-- Over every commutative ring, taking the algebra part and the positions is a Kan fibration on the
simplices of maps out of a tuple of modules without generators. -/
theorem fibration_pairFunctor_map_of_isEmpty (P Q : (moduleTuples k).Obj)
    (hP : ∀ a, IsEmpty (SemifreeTuple.obj P a).basis) :
    Fibration ((CoherentNerve.pairFunctor.{u, u + 1} (moduleTuplesToAlgebras k)
      (moduleTuplesToFinPtd k) (isConstantOnEdges_moduleTuplesToFinPtd k)).map P Q) := by
  have := fun j => kanComplex_simplicialAddCommGrp (SemifreeTuple.cyclePart Q j)
  refine fibration_of_existsUnique _ (fun j => (tupleMaps P Q).ι ≫ emptyValue j)
    (fun d y => {j | fibre y.2.down j = ∅}) (fun _ _ _ _ => subset_rfl) fun d y a => ?_
  obtain ⟨F, hA, hI, hc⟩ := exists_tupleSimplex_of_isEmpty (X := P) (Y := Q) hP y.1.1 y.2.down a
  have hF : F ∈ (tupleMaps P Q).obj d := by
    change (algebraPart P Q).app d F ∈ (mapsUnderForms _ _).obj d
    rw [hA]
    exact y.1.2
  have hv : ∀ G : (sHom P Q).obj d, ((CoherentNerve.pairFunctor.{u, u + 1}
      (moduleTuplesToAlgebras k) (moduleTuplesToFinPtd k)
      (isConstantOnEdges_moduleTuplesToFinPtd k)).map P Q).app d G = y ↔
        (algebraPart P Q).app d G.1 = y.1.1 ∧ (G.1.app d (𝟙 d)).indexHom = y.2.down := fun G => by
    rw [← vertexValue_moduleTuplesToFinPtd G]
    exact ⟨fun h => ⟨congrArg (fun z => z.1.1) h, congrArg (fun z => z.2.down) h⟩,
      fun h => Prod.ext (Subtype.ext h.1) (ULift.ext _ _ h.2)⟩
  refine ⟨⟨F, hF⟩, ⟨(hv _).2 ⟨hA, hI⟩, hc⟩, fun G ⟨hG, hGc⟩ => Subtype.ext ?_⟩
  obtain ⟨hGA, hGI⟩ := (hv G).1 hG
  refine tupleSimplex_ext_of_isEmpty hP (hGA.trans hA.symm) (hGI.trans hI.symm) fun j hj => ?_
  have hj' : fibre y.2.down j = ∅ := hGI ▸ hj
  exact (hGc j hj').trans (hc j hj').symm

end DerivedGeometry
