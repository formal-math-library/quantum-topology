import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationOperatorNerve
import Canon.Lemmas.DerivedGeometry.VectRigid.StrictOperators
import Canon.Lemmas.InfinityCat.CoherentVertices

/-!
# Strict multilinear maps give all maps in the homotopy category of modules

Every object of the modules over a semifree algebra is a strict tuple of semifree modules and
every edge is that of a strict multilinear chain map, so the functor from strict tuples to the
homotopy category is surjective on objects and full.

## Main results

* `DerivedGeometry.exists_strictToHomotopy_obj`: surjectivity on objects.
* `DerivedGeometry.exists_strictToHomotopy_map`: fullness.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The vertex of a strict tuple, through the coherent nerve of the tuples over `R`. -/
theorem constantForms_vertex (X : SemifreeOperators R.1) :
    (constantForms R).app (op ⦋0⦌) (nerveEquiv.symm X) =
      (toMod R).app (op ⦋0⦌) (CoherentNerve.vertexOf ((operatorFunctor R).obj X)) := by
  rw [← nerveMap_operatorFunctor_toMod]
  exact congrArg ((toMod R).app (op ⦋0⦌)) (CoherentNerve.eq_vertexOf_obj _)

/-- Every object of the modules over `R` is a strict tuple. -/
theorem exists_strictToHomotopy_obj
    (v : ((truncation 2).obj (Mod (algebraVertex R) : SSet.{u + 1})).HomotopyCategory) :
    ∃ X, (strictToHomotopy R).obj X = v := by
  obtain ⟨a, rfl⟩ := Truncated.HomotopyCategory.mk_surjective v
  obtain ⟨T, rfl⟩ := ((isIso_iff_bijective ((toMod R).app (op ⦋0⦌))).1 inferInstance).2 a
  obtain ⟨m, rfl⟩ := CoherentNerve.exists_eq_vertexOf T
  exact ⟨m, congrArg Truncated.HomotopyCategory.mk (constantForms_vertex R m)⟩

variable {R}

/-- Every map between strict tuples is the class of a strict multilinear map. -/
theorem exists_strictToHomotopy_map (h : IsSymmetricMonoidal (modProj (algebraVertex R)))
    {X Y : SemifreeOperators R.1}
    (g : (strictToHomotopy R).obj X ⟶ (strictToHomotopy R).obj Y) :
    ∃ F : X ⟶ Y, (strictToHomotopy R).map F = g := by
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨Mod (algebraVertex R), modProj (algebraVertex R), h⟩
  have : Quasicategory (Mod (algebraVertex R) : SSet.{u + 1}) :=
    Operators.quasicategory_total C
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq g
  have hbij := fun d => (isIso_iff_bijective ((toMod R).app d)).1 inferInstance
  obtain ⟨S, hS⟩ := (hbij (op ⦋1⦌)).2 e.edge
  have hv : ∀ (j : Fin 2) (Z : SemifreeOperators R.1),
      (Mod (algebraVertex R) : SSet.{u + 1}).δ j e.edge =
        (constantForms R).app (op ⦋0⦌) (nerveEquiv.symm Z) →
      (SimplicialNerve (operatorSpaces R).Obj).δ j S =
        CoherentNerve.vertexOf ((operatorFunctor R).obj Z) := fun j Z hj => by
    refine (hbij (op ⦋0⦌)).1 ((SSet.δ_naturality_apply (toMod R) (n := 0) j S).trans ?_)
    rw [hS, hj, constantForms_vertex]
  obtain ⟨x₀, x₁, f, hf, h₀, h₁⟩ : ∃ (x₀ x₁ : (operatorSpaces R).Obj) (f : x₀ ⟶ x₁),
      S = (CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∧
        (SimplicialNerve (operatorSpaces R).Obj).δ 1 S = CoherentNerve.vertexOf x₀ ∧
        (SimplicialNerve (operatorSpaces R).Obj).δ 0 S = CoherentNerve.vertexOf x₁ :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ S, CoherentNerve.eq_vertexOf_obj _,
      CoherentNerve.eq_vertexOf_obj _⟩
  obtain rfl : x₀ = (operatorFunctor R).obj X :=
    congrArg (fun v : (SimplicialNerve (operatorSpaces R).Obj) _⦋0⦌ => v.obj ⟨⟨0⟩⟩)
      (h₀.symm.trans (hv 1 X e.src_eq))
  obtain rfl : x₁ = (operatorFunctor R).obj Y :=
    congrArg (fun v : (SimplicialNerve (operatorSpaces R).Obj) _⦋0⦌ => v.obj ⟨⟨0⟩⟩)
      (h₁.symm.trans (hv 0 Y e.tgt_eq))
  obtain ⟨F, rfl⟩ := (operatorFunctor_bijective x₀ x₁).2 f
  refine ⟨F, congrArg (fun E : Edge _ _ => Truncated.HomotopyCategory.homMk E.toTruncated)
    (Edge.ext ?_)⟩
  refine Eq.trans ?_ ((congrArg ((toMod R).app (op ⦋1⦌)) hf.symm).trans hS)
  show (constantForms R).app (op ⦋1⦌) (ComposableArrows.mk₁ F) = _
  rw [← nerveMap_operatorFunctor_toMod]
  exact congrArg (fun z => (toMod R).app (op ⦋1⦌) ((CoherentNerve.ofNerve _).app (op ⦋1⦌) z))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

end DerivedGeometry
