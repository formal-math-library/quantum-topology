import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.TowerForms
import Canon.Lemmas.DerivedGeometry.EtaleLift.ConnectedModules
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ChainFiller
import Canon.Lemmas.HigherCat.LoopClasses
import Canon.Lemmas.SSet.UliftUniverse

/-!
# Loops of the points of a split extension

Let `E ⟶ B` be a split extension of commutative dg algebras over a `ℚ`-algebra.  A cycle of degree
one in the kernel gives a loop at every point of the pair of `B` and the kernel.  If it does not
bound, the loop is not trivial.  The ground algebra has no loops.

## Main results

* `ComplementaryLemmas.DeformationTheory.not_subsingleton_loops_splitPair`
* `ComplementaryLemmas.DeformationTheory.subsingleton_loops_splitPair`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

variable {k : Type u} [CommRing k] {B E : CommDGAlgCat.{u} k} (i : B ⟶ E) (q : E ⟶ B)

/-- The loop at zero that a cycle of degree one in the kernel gives. -/
def kernelLoop (c : CommDGAlgCat.homogeneousCycles E (1 : ℕ)) (hc : q.hom.toAlgHom c.1 = 0) :
    SplitKernel i q (op ⦋1⦌) :=
  ⟨(sphereCycle 0 c).1 _ (boundaryFace 1 0), sphereCycle_mem_ker q hc _⟩

/-- Its value is the form of the cycle. -/
theorem cycleVal_kernelLoop (c : CommDGAlgCat.homogeneousCycles E (1 : ℕ))
    (hc : q.hom.toAlgHom c.1 = 0) :
    cycleVal E (SplitKernel.val i q _ (kernelLoop i q c hc)) =
      formTerm E 1 c.1 (PolynomialForm.relativeClass k 1) := by
  refine (val_sphereCycle_face 0 c 0).trans ?_
  rw [if_pos rfl]
  exact (congrArg (· + _) (map_zero _)).trans (zero_add _)

/-- Its ends are zero. -/
theorem map_kernelLoop (c : CommDGAlgCat.homogeneousCycles E (1 : ℕ))
    (hc : q.hom.toAlgHom c.1 = 0) (j : Fin 2) :
    SplitKernel.map i q (SimplexCategory.δ j).op (kernelLoop i q c hc) = 0 := by
  refine SplitKernel.val_injective (cycle_ext E ?_)
  rw [SplitKernel.val_map]
  refine (cycleVal_map E (SimplexCategory.δ j).op _).trans ?_
  rw [cycleVal_kernelLoop, formsAlgMap_δ_formTerm, PolynomialForm.pullback_relativeClass,
    formTerm_zero, map_zero]
  rfl

variable {i q} in
/-- **If a cycle of degree one in the kernel does not bound**, the points of the pair have loops
everywhere. -/
theorem not_subsingleton_loops_splitPair [Algebra ℚ k]
    {c : CommDGAlgCat.homogeneousCycles E (1 : ℕ)} (hc : q.hom.toAlgHom c.1 = 0)
    (h : ∀ b, E.obj.d b ≠ c.1) {P : PolynomialModuleCat k} (l : Fin P.rank)
    (y : (SSet.uliftFunctor.{u + 1, u}.obj ((splitPairPoints i q).obj (op P)).obj) _⦋0⦌) :
    ¬ Subsingleton (HigherCat.hoVertex y ⟶ HigherCat.hoVertex y) := by
  intro hy
  let Z (d : SimplexCategoryᵒᵖ) : Type u :=
    (P.algebra.Ring →ₐ[k] (cycleAlgebra B).obj d) × (Fin P.rank → SplitKernel i q d)
  let X : SSet.{u} := (splitPairDiagram i q).flip.obj (op P)
  let Y : SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}.obj X
  have : KanComplex Y := (Ulift.kanComplex_iff _).2 ((splitPairPoints i q).obj (op P)).property
  let y' (n : ℕ) : Z (op ⦋n⦌) := X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op y.down
  have hy' : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌), X.map θ.op (y' n) = y' m := fun θ => by
    refine (Functor.map_comp_apply _ _ _ _).symm.trans ?_
    exact congrArg (fun f : _ ⟶ ⦋0⦌ => X.map f.op y.down) (Subsingleton.elim _ _)
  have hy₀ : y' 0 = y.down := by
    refine Eq.trans (congrArg (fun f : _ ⟶ ⦋0⦌ => X.map f.op y.down) (Subsingleton.elim _ (𝟙 _))) ?_
    exact Functor.map_id_apply _ _ _
  let e₁ : Z (op ⦋1⦌) := ((y' 1).1, fun l => (y' 1).2 l + kernelLoop i q c hc)
  have he : ∀ j : Fin 2, X.δ j e₁ = y.down := fun j => by
    refine Eq.trans ?_ ((hy' (SimplexCategory.δ j)).trans hy₀)
    refine Prod.ext rfl (funext fun l => (map_add (SplitKernel.map i q _) _ _).trans ?_)
    rw [map_kernelLoop, add_zero]
    rfl
  let e : Edge (X := Y) y y := Edge.mk ⟨e₁⟩ (ULift.ext _ _ (he 1)) (ULift.ext _ _ (he 0))
  have hid : (Edge.id (X := Y) y).edge = ⟨y' 1⟩ :=
    ULift.ext _ _ (congrArg (fun f : _ ⟶ ⦋0⦌ => X.map f.op y.down) (Subsingleton.elim _ _))
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (Edge.id (X := Y) y) e (Edge.id y)).2
    (hy.elim _ _)
  let t : Z (op ⦋2⦌) := s.simplex.down
  have ht : ∀ j : Fin 3, X.δ j t = if j = 0 then e₁ else y' 1 := fun j => by
    fin_cases j
    exacts [congrArg ULift.down s.d₀, congrArg ULift.down (s.d₁.trans hid),
      congrArg ULift.down (s.d₂.trans hid)]
  have hG : ∀ j : Fin 3, SplitKernel.map i q (SimplexCategory.δ j).op (t.2 l - (y' 2).2 l) =
      if j = 0 then kernelLoop i q c hc else 0 := fun j => by
    have h₁ := congrArg (fun z : Z (op ⦋1⦌) => z.2 l) (ht j)
    have h₂ := congrArg (fun z : Z (op ⦋1⦌) => z.2 l) (hy' (SimplexCategory.δ j))
    refine (map_sub _ _ _).trans ((congrArg₂ (· - ·) h₁ h₂).trans ?_)
    split_ifs
    exacts [add_sub_cancel_left _ _, sub_self _]
  obtain ⟨b, hb⟩ := exists_primitive_of_filler (c := c.1) c.2.2
      (d_cycleVal E (SplitKernel.val i q _ (t.2 l - (y' 2).2 l))) fun j => by
    refine (congrArg (fun x => cycleVal E (SplitKernel.val i q _ x)) (hG j)).trans ?_
    split_ifs
    exacts [cycleVal_kernelLoop i q c hc, rfl]
  exact h b hb

/-- The cycles of forms with scalar coefficients are constant. -/
theorem injective_cycleAlgebra_groundAlgebra [Algebra ℚ k] {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e) :
    Function.Injective ((cycleAlgebra (groundAlgebra k)).map θ).hom := by
  have h : ((cycleAlgebra (groundAlgebra k)).map θ).hom ∘ algebraMap k _ = algebraMap k _ :=
    funext ((cycleAlgebra (groundAlgebra k)).map θ).hom.commutes
  have h₁ := bijective_algebraMap_zeroCycles_groundAlgebra (k := k) d
  have h₂ := bijective_algebraMap_zeroCycles_groundAlgebra (k := k) e
  intro x x' hx
  obtain ⟨a, rfl⟩ := h₁.2 x
  obtain ⟨a', rfl⟩ := h₁.2 x'
  exact congrArg _ (h₂.1 ((congrFun h a).symm.trans (hx.trans (congrFun h a'))))

/-- The points of the ground algebra have no loops. -/
theorem subsingleton_loops_splitPair [Algebra ℚ k] (i : groundAlgebra k ⟶ E)
    (q : E ⟶ groundAlgebra k) {P : PolynomialModuleCat k} (hP : P.rank = 0)
    (y : (SSet.uliftFunctor.{u + 1, u}.obj ((splitPairPoints i q).obj (op P)).obj) _⦋0⦌) :
    Subsingleton (HigherCat.hoVertex y ⟶ HigherCat.hoVertex y) := by
  let Z (d : SimplexCategoryᵒᵖ) : Type u :=
    (P.algebra.Ring →ₐ[k] (cycleAlgebra (groundAlgebra k)).obj d) ×
      (Fin P.rank → SplitKernel i q d)
  let X : SSet.{u} := (splitPairDiagram i q).flip.obj (op P)
  let Y : SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}.obj X
  have : KanComplex Y := (Ulift.kanComplex_iff _).2 ((splitPairPoints i q).obj (op P)).property
  have key : ∀ a a' : Z (op ⦋1⦌), X.δ 0 a = X.δ 0 a' → a = a' := fun a a' h => by
    have h' : ∀ x, ((cycleAlgebra (groundAlgebra k)).map (SimplexCategory.δ (0 : Fin 2)).op).hom
        (a.1 x) = ((cycleAlgebra (groundAlgebra k)).map (SimplexCategory.δ (0 : Fin 2)).op).hom
          (a'.1 x) := fun x => congrArg (fun z : Z (op ⦋0⦌) => z.1 x) h
    exact Prod.ext (AlgHom.ext fun x => injective_cycleAlgebra_groundAlgebra _ (h' x))
      (funext fun l => (Fin.cast hP l).elim0)
  refine ⟨fun α β => ?_⟩
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq (E := Y) α
  obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq (E := Y) β
  exact congrArg HigherCat.edgeHom (Edge.ext (ULift.ext _ _ (key _ _
    (congrArg ULift.down (e.tgt_eq.trans e'.tgt_eq.symm)))))

end ComplementaryLemmas.DeformationTheory

end
