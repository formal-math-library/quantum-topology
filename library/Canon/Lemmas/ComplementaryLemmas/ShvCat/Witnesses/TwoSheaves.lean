import Canon.AlgebraicGeometry.Prestack.ShvCat
import Canon.Lemmas.FurtherTheory.InfinityCat.AlgebraFunctorLift
import Canon.Lemmas.FurtherTheory.QCModule.Sides
import Canon.Lemmas.Supplements.AlgebrasUnder.Presentable
import Canon.Models.FurtherTheory.SimplicialModules.SheavesStable

/-!
# Two module categories over the modules over a ring

The modules over a ring `k` act on themselves, and on the modules over the zero ring.  For a nonzero
ring these two module categories are not equivalent, as all modules over the zero ring are zero.  So
the sheaves of categories on the point are not all equivalent.

## Main results

* `ComplementaryLemmas.ShvCat.exists_isEquivalence_value`: the category underlying the algebra of modules
  over a simplicial algebra is that of the modules.
* `ComplementaryLemmas.ShvCat.exists_isEquivalence_restriction`: the modules over the target of a map of
  simplicial algebras are a module category over those over the source.
* `ComplementaryLemmas.ShvCat.exists_not_vertexIso_fibre`: two module categories that are not equivalent.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack SimplicialDifferential Limits

noncomputable section

namespace ComplementaryLemmas.ShvCat

/-- Over the zero ring every complex of modules is zero. -/
theorem isZero_moduleComplex {A : SimplicialObject CommRingCat.{u}}
    (hA : ∀ n, Subsingleton (A.obj n)) (X : ModuleComplex A) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  ext i n x
  have := hA n
  have h : (1 : (A ⋙ forget₂ CommRingCat RingCat).obj n) = 0 :=
    Subsingleton.elim (α := A.obj n) _ _
  change x = 0
  rw [← one_smul ((A ⋙ forget₂ CommRingCat RingCat).obj n) x, h, zero_smul]

open FurtherTheory.ModuleObjects in
/-- All objects of an infinity-category are equivalent if and only if those of an equivalent one
are. -/
theorem forall_vertexIso_iff {X Y : SSet.{u}} {F : X ⟶ Y} (hF : InfinityCat.IsEquivalence F) :
    (∀ x y, X.VertexIso x y) ↔ ∀ x y, Y.VertexIso x y := by
  refine ⟨fun h x y => ?_, fun h x y => vertexIso_of_isEquivalence hF (h _ _)⟩
  obtain ⟨_, _, G, -, hG⟩ := hF
  exact ⟨(vertexIso_app hG x).some.symm ≪≫
    (nonempty_hoIso_map F (h (G.app _ x) (G.app _ y))).some ≪≫ (vertexIso_app hG y).some⟩

/-- Equivalent objects of the infinity-category of infinity-categories have an equivalence between
them. -/
theorem exists_isEquivalence_of_vertexIso {x y : CatInfty.{u} _⦋0⦌}
    (h : CatInfty.{u}.VertexIso x y) :
    ∃ F : (CatInfty.obj x).obj ⟶ (CatInfty.obj y).obj, InfinityCat.IsEquivalence F := by
  have : Quasicategory CatInfty.{u} := Straightening.quasicategory_catInfty
  obtain ⟨i⟩ := h
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq i.hom
  exact ⟨_, CatTransfer.isEquivalence_functor ((isInvertibleEdge_iff_edge e).2
    ((isInvertibleEdge_iff_isIso_homMk e).2 (he ▸ i.isIso_hom)))⟩

variable {k : Type u} [CommRing k]

/-- The infinity-category of modules over a simplicial algebra. -/
abbrev modulesOver (B : SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1} :=
  (InfinityCat.fibre (simplicialModuleFamilyProj k) (SimplicialModuleTuple.fibreVertex B) :
    SSet.{u + 1})

/-- Over the zero ring any two modules are equivalent. -/
theorem vertexIso_of_subsingleton {B : SimplicialObject (CommAlgCat.{u} k)}
    (hB : ∀ n, Subsingleton (B.obj n)) (x y : (modulesOver B) _⦋0⦌) :
    (modulesOver B).VertexIso x y := by
  obtain ⟨D, e, j, hj⟩ := FurtherTheory.SimplicialModules.exists_iso_localisation B
  have := D.property
  have key : ∀ a b : D.obj _⦋0⦌, SSet.VertexIso _ a b := fun a b => by
    obtain ⟨a', ⟨ha⟩⟩ := exists_vertexIso_of_isLocalizationAt hj a
    obtain ⟨b', ⟨hb⟩⟩ := exists_vertexIso_of_isLocalizationAt hj b
    obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective a'
    obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective b'
    obtain ⟨i⟩ := nonempty_hoIso_map j (nonempty_hoIso_of_edge _ (isInvertibleEdge_edgeMk_of_isIso
      ((isZero_moduleComplex hB X).iso (isZero_moduleComplex hB Y)).hom))
    exact ⟨ha.symm ≪≫ i ≪≫ hb⟩
  exact (forall_vertexIso_iff (isEquivalence_of_isIso (e ≪≫ fibreIsoOfIsPullback
    (isPullback_familyAt (simplicialModuleFamilyProj k) (NFin.pt.{u + 1} 1))
      (nerveEquiv.symm B)).hom)).1 key x y

variable (Q : ModuleFunctor k)

/-- The modules over a simplicial algebra, as a commutative algebra among presentable
infinity-categories. -/
abbrev moduleAlgebra (B : SimplicialObject (CommAlgCat.{u} k)) :
    (commutativeAlgebras PrLTensor.proj.{u, u + 1} : SSet.{u + 2}) _⦋0⦌ :=
  Q.functor.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm B))

/-- The family of the categories of the algebras of modules has, at `B` and the set with one point,
the category underlying the algebra of modules over `B`. -/
theorem app_algebraFamilyDiagram (B : SimplicialObject (CommAlgCat.{u} k)) :
    (algebraFamilyDiagram Q.functor).app (op ⦋0⦌)
        (ULift.up (SimplicialModuleTuple.fibreVertex B)) =
      PrLTensor.forgetAlgebra.app _ (moduleAlgebra Q B) := by
  let A := moduleAlgebra Q B
  have h : (evalVertex PrLTensor.{u, u + 1} (NFin.pt.{u + 2} 1)).app (op ⦋0⦌) A.1 =
      (algebraSection PrLTensor.proj.{u, u + 1} A).app _ (NFin.pt 1) :=
    (congrArg _ (Equiv.apply_symm_apply _ A.1).symm).trans (evalVertex_homVertexEquiv _ _)
  have h' : (A, NFin.ofULift.app (op ⦋0⦌) (ULift.up (NFin.pt.{u + 1} 1))) =
      ((SSet.const A : NFin.{u + 2} ⟶ _).app (op ⦋0⦌) (NFin.pt 1), NFin.pt.{u + 2} 1) :=
    Prod.ext (SSet.const_app_vertex _ _).symm (ComposableArrows.ext₀ rfl)
  exact congrArg ((PrLTensor.inclusion ≫ CatInftyTimes.product).app _)
    ((congrArg ((algebraEval PrLTensor.proj.{u, u + 1}).app (op ⦋0⦌)) h').trans h.symm)

/-- **The category underlying the algebra of modules over `B` is that of the modules over `B`.** -/
theorem exists_isEquivalence_value (B : SimplicialObject (CommAlgCat.{u} k)) :
    ∃ F : PrLTensor.moduleCategory (moduleAlgebra Q B)
        (regularModule PrLTensor.proj.{u, u + 1} (moduleAlgebra Q B)) ⟶ modulesOver B,
      InfinityCat.IsEquivalence F := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_tensorObj
    (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) NFin.{u + 1}
  obtain ⟨e, he⟩ := Q.classifies
  obtain ⟨b, hb, -⟩ := Supplements.AlgebrasUnder.exists_values he
  rw [← PrLTensor.obj_forgetAlgebra, ← app_algebraFamilyDiagram]
  exact ⟨_, hb _⟩

/-- A map of simplicial algebras gives a map between the algebras of their modules. -/
def moduleAlgebraMap {B B' : SimplicialObject (CommAlgCat.{u} k)} (φ : B ⟶ B') :
    Edge (moduleAlgebra Q B) (moduleAlgebra Q B') :=
  Edge.map (X := SSet.uliftFunctor.{u + 2, u + 1}.obj
      (nerve (SimplicialObject (CommAlgCat.{u} k))))
    ⟨ULift.up (nerve.edgeMk φ).edge, congrArg ULift.up (nerve.edgeMk φ).src_eq,
      congrArg ULift.up (nerve.edgeMk φ).tgt_eq⟩ Q.functor

/-- **The modules over a simplicial algebra to which `B` maps are a module category over the modules
over `B`.** -/
theorem exists_isEquivalence_restriction [IsSymmetricMonoidal PrLTensor.proj.{u, u + 1}]
    {B B' : SimplicialObject (CommAlgCat.{u} k)} (φ : B ⟶ B') :
    ∃ (m : (underlying (commutativeModulesOver.proj PrLTensor.proj.{u, u + 1}
        (moduleAlgebra Q B)) : SSet.{u + 2}) _⦋0⦌)
      (F : PrLTensor.moduleCategory (moduleAlgebra Q B) m ⟶ modulesOver B'),
      InfinityCat.IsEquivalence F := by
  obtain ⟨R, hR⟩ := commutativeModules.exists_isModuleRestriction (moduleAlgebraMap Q φ)
  obtain ⟨-, G, hG, -⟩ :=
    FurtherTheory.exists_moduleFunctor_restriction (moduleAlgebraMap Q φ) hR
  obtain ⟨F, hF⟩ := exists_isEquivalence_value Q B'
  exact ⟨_, G ≫ F, hG.comp hF⟩

/-- **Over the modules over a nonzero ring `k` there are two module categories that are not
equivalent:** the modules over `k` and those over the zero ring. -/
theorem exists_not_vertexIso_fibre [IsSymmetricMonoidal PrLTensor.proj.{u, u + 1}]
    [Nontrivial k] :
    ∃ L M : (fibre (commutativeModules.proj PrLTensor.proj.{u, u + 1})
        (moduleAlgebra Q (point.groundRing k), NFin.pt.{u + 2} 1) : SSet.{u + 2}) _⦋0⦌,
      ¬ SSet.VertexIso _ L M := by
  let A := moduleAlgebra Q (point.groundRing k)
  let v (m : (underlying (commutativeModulesOver.proj PrLTensor.proj.{u, u + 1} A) :
      SSet.{u + 2}) _⦋0⦌) : (fibre (commutativeModules.proj PrLTensor.proj.{u, u + 1})
        (A, NFin.pt.{u + 2} 1) : SSet.{u + 2}) _⦋0⦌ :=
    ⟨m.1.1, (vertex_mem_fibre_iff _ _ _).2 (Prod.ext ((vertex_mem_fibre_iff _ _ _).1 m.1.2)
      ((vertex_mem_fibre_iff _ _ _).1 m.2))⟩
  obtain ⟨m, F, hF⟩ := exists_isEquivalence_restriction Q ((point.isInitialGroundRing k).to
    ((SimplicialObject.const (CommAlgCat.{u} k)).obj (CommAlgCat.of k PUnit)))
  obtain ⟨G, hG⟩ := exists_isEquivalence_value Q (point.groundRing k)
  obtain ⟨E, hE⟩ := point.exists_isEquivalence_QC k
  refine ⟨v (regularModule _ A), v m, fun h => ?_⟩
  obtain ⟨H, hH⟩ := exists_isEquivalence_of_vertexIso (nonempty_hoIso_map
    ((fibre (commutativeModules.proj PrLTensor.proj.{u, u + 1}) (A, NFin.pt.{u + 2} 1)).ι ≫
      commutativeModules.forget _ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) h)
  exact FurtherTheory.QCModule.not_vertexIso_freeSheaf ((forall_vertexIso_iff hE).2
    ((forall_vertexIso_iff hG).1 ((forall_vertexIso_iff hH).2 ((forall_vertexIso_iff hF).2
      (vertexIso_of_subsingleton fun _ => inferInstanceAs (Subsingleton PUnit))))) _ _)

end ComplementaryLemmas.ShvCat

end
