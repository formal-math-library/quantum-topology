import Canon.HigherCat.Morita.Witnesses.Delooping
import Canon.HigherCat.PointedMorita.Witnesses.EndomorphismCells
import Canon.Lemmas.HigherCat.DiscreteNerveComplete
import Canon.Lemmas.HigherCat.LoopPointings
import Canon.Lemmas.HigherCat.MoritaRows

/-!
# Pointed objects with several pointings: the natural numbers as loops at one object

The natural numbers with addition are a symmetric monoidal category with one object, the unit,
whose endomorphisms are the natural numbers.  So the one object has a pointing for every natural
number, and a map of pointed objects from `a` to `b` is a number `d` with `d + a = b`: the
pointed objects are the natural numbers with their order and addition, and forgetting the
pointings collapses all of them to the one object.

## Main results

* `HigherCat.isPointedObjects_loops`: the pointed objects of the loops.
* `HigherCat.isPointedMoritaGamma_loops`: with no multiplication the numbers with their order
  are the pointed Morita category of the loops.
* `HigherCat.subsingleton_obj_loops`, `HigherCat.nonempty_objEquiv_loopPointings`: the loops
  have one object, their pointed Morita category one for every natural number.
-/

open CategoryTheory SSet Simplicial Opposite

namespace HigherCat

open InfinityCat NUpleSimplicialSpace

/-- On nerves the comparison is an isomorphism. -/
instance isIso_nerveMap_loopPointingsFunctor : IsIso (nerveMap loopPointingsFunctor) :=
  isIso_nerveMap_of_bijective _
    ⟨fun X Y h => by
      obtain ⟨c, x⟩ := X
      obtain ⟨c', y⟩ := Y
      obtain rfl : c = c' := congrArg (fun z : EndFam.Pointed ℕ => z.1.card) h
      obtain rfl : x = y := eq_of_heq (Sigma.mk.inj h).2
      rfl, fun z => ⟨⟨z.1.card, z.2⟩, rfl⟩⟩
    fun X Y => ⟨fun f g h =>
        LabFam.hom_ext (congrArg (fun e : (_ : EndFam.Pointed ℕ) ⟶ _ => e.1.map) h)
          (Subsingleton.elim _ _),
      fun g => ⟨⟨g.1.map, fun b => by
        have h : g.1.lab b + SumFam.push g.1.map X.mem b = Y.mem b := congrFun g.2 b
        exact (Nat.le_add_left _ _).trans h.le, 0, fun _ _ => rfl⟩,
        EndFam.pointed_hom_ext rfl⟩⟩

/-- The natural numbers with their order and addition are the pointed objects of the loops. -/
theorem isPointedObjects_loops :
    IsPointedObjects (EndFam.proj ℕ) (LabFam.proj (Differences ⦋0⦌)) forgetLoopPointings := by
  let p : nerve (EndFam.Pointed ℕ) ⟶ nerve (EndFam ℕ) :=
    nerveMap (CategoryOfElements.π (EndFam.pointings ℕ))
  obtain ⟨-, -, hp, hco, -⟩ :=
    EndFam.isPointedObjects_pointedProj (A := ℕ) fun a b h => Nat.eq_zero_of_add_eq_zero_right h
  have sq : IsPullback (nerveMap loopPointingsFunctor) forgetLoopPointings p (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩
  refine ⟨LabFam.isSymmetricMonoidal_proj, ⟨rfl, fun x hx => ?_⟩, ?_, fun x => ?_,
    LabFam.exists_isStronglyInitial_unit⟩
  · obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective x
    change IsCoCartesianEdge (EndFam.proj ℕ) (p.app _ ((nerveMap loopPointingsFunctor).app _ _))
    rw [nerveMap_app_mk₁, nerveMap_app_mk₁]
    refine EndFam.isCoCartesianEdge_mk₁ _ (funext fun b => ?_)
    exact Nat.sub_eq_zero_of_le
      ((LabFam.of_isCoCartesianEdge Differences.eq_zero_of_add_eq_zero f hx).1 b).ge
  · exact IsCoCartesianFibration.of_isPullback sq hp
  · exact IsCoCartesianEdge.of_isPullback sq (hco _)

/-- The rows constant at the loops present them. -/
theorem isRowPresentation_loops :
    IsRowPresentation (m := 0) (constRows 0 (EndFam.proj ℕ)) loops :=
  have hA : ∀ a b : ℕ, a + b = 0 → a = 0 := fun _ _ h => Nat.eq_zero_of_add_eq_zero_right h
  isRowPresentation_of_isAlgRows (fun _ => EndFam.isSymmetricMonoidal_proj)
    ((isAlgRows_constRows_zero_iff _ 0 _).2 ⟨gammaChainMap _, fun k K =>
      gammaChainMap_mono_range_of_iso_nerve _ k
        (fun a b f hf => EndFam.fibre_iso_eq_eqToHom hA a b f hf)
        (EndFam.powerIso k hA).symm K⟩)

/-- With no multiplication the numbers with their order are a Morita `Γ`-object of their own
rows. -/
theorem isMoritaRows_loopPointings :
    IsMoritaRows (m := 0) (constRows 0 (LabFam.proj (Differences ⦋0⦌))) 0 loopPointings :=
  have hA : ∀ a b : Differences ⦋0⦌, a + b = 0 → a = 0 := Differences.eq_zero_of_add_eq_zero
  ⟨fun _ _ ⟨_, sq⟩ => hasGoodRelativeTensorProducts_of_isCompatible_nerveMap sq
      LabFam.isSymmetricMonoidal_proj LabFam.isCompatibleWithColimitsOfShape_proj,
    loopPointings, Functor.whiskerLeft loopPointings (underlyingSegalCounit (0 + 1)),
    (isAlgRows_constRows_zero_iff _ 0 _).2 ⟨gammaChainMap _, fun k K =>
      gammaChainMap_mono_range_of_iso_nerve _ k
        (fun a b f hf => LabFam.fibre_iso_eq_eqToHom hA a b f hf)
        (LabFam.powerIso k hA).symm K⟩,
    fun k => isCompletion_underlyingSegalCounit_of_isCompleteNFoldSegal
      (((discreteSpace.isCompleteNFoldSegal_nerve_iff _).2
        fun a b f hf => LabFam.fibre_iso_eq_eqToHom hA a b f hf).of_iso
          (discreteSpace.mapIso (LabFam.powerIso k hA).symm))⟩

/-- With no multiplication the numbers with their order are a pointed Morita category of the
loops. -/
theorem isPointedMoritaGamma_loops :
    IsPointedMoritaGamma (m := 0) loops 0 loopPointings :=
  ⟨_, _, constRows 0 (EndFam.proj ℕ), constRows 0 (LabFam.proj (Differences ⦋0⦌)),
    (Functor.const _).map forgetLoopPointings, isRowPresentation_loops,
    fun _ => isPointedObjects_loops, isMoritaRows_loopPointings⟩

/-- The loops have one object. -/
theorem subsingleton_obj_loops (k : SegalGamma) : Subsingleton (loops.obj k).Obj :=
  have : Subsingleton (ComposableArrows (EndFam.Fibre ℕ (LabFam.powerCard k)) 0) :=
    ⟨fun _ _ => ComposableArrows.ext₀ (Subsingleton.elim _ _)⟩
  have : Subsingleton
      (((discreteSpace.obj (nerve (EndFam.Fibre ℕ (LabFam.powerCard k)))).obj
        (op (zeroIndex 1))) _⦋0⦌) :=
    inferInstanceAs (Subsingleton (ComposableArrows (EndFam.Fibre ℕ (LabFam.powerCard k)) 0))
  (((discreteSpace.mapIso (EndFam.powerIso k (A := ℕ)
      fun _ _ h => Nat.eq_zero_of_add_eq_zero_right h)).app
    (op (zeroIndex _))).app (op ⦋0⦌)).toEquiv.subsingleton

/-- The objects at `⟨k⟩` of their pointed Morita category are the families of `k` pointings,
that is of `k` natural numbers. -/
theorem nonempty_objEquiv_loopPointings (k : ℕ) :
    Nonempty ((loopPointings.obj k).Obj ≃ (Fin k → ℕ)) := by
  have hk : LabFam.powerCard (k : SegalGamma) = k := Nat.mul_one k
  exact ⟨(((discreteSpace.mapIso (LabFam.powerIso (k : SegalGamma)
      (Differences.eq_zero_of_add_eq_zero (k := ⦋0⦌)))).app (op (zeroIndex _))).app
        (op ⦋0⦌)).toEquiv.trans
    ({  toFun := fun x i => (x.obj 0).mem (Fin.cast hk.symm i)
        invFun := fun v => ComposableArrows.mk₀ ⟨fun i => v (Fin.cast hk i)⟩
        left_inv := fun x => ComposableArrows.ext₀ rfl
        right_inv := fun _ => rfl } :
      ComposableArrows (LabFam.Fibre (Differences ⦋0⦌) (LabFam.powerCard (k : SegalGamma))) 0 ≃
        (Fin k → ℕ))⟩

end HigherCat
