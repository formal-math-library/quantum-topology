import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Action
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.ArcDensity

/-!
# Reduced closures of arc-stable sets are arc-stable

If a set of rational points of `Gr` is stable under the arcs over the ground field, its reduced
closure is stable under the arcs over every algebra.

## Main results

* `AlgebraicGeometry.loopSMul_const_mem_pointsClosure`: constant loops that stabilise the set.
* `AlgebraicGeometry.loopSMul_toLoopGroup_mem_pointsClosure`: all arcs.
-/

noncomputable section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- Base change of the translate of a base change by an arc. -/
theorem map_loopSMul_toLoopGroup {R T T' : CommAlgCat.{u} k} (φ : T ⟶ T') (ψ : R ⟶ T)
    (a : ArcGroup k H T) (y : (loopQuotient k H).obj R) :
    (loopQuotient k H).map φ
        (loopSMul (ArcGroup.toLoopGroup k H T a) ((loopQuotient k H).map ψ y)) =
      loopSMul (ArcGroup.toLoopGroup k H T' ((arcGroupFunctor k H).map φ a))
        ((loopQuotient k H).map (ψ ≫ φ) y) := by
  rw [loopSMul_baseChange, Functor.map_comp_apply]
  exact congrArg (fun c : LoopGroup k H T' => loopSMul c _)
    (loopGroupFunctor_map_toLoopGroup k H φ a)

/-- A loop over the ground ring that carries a set of rational points into itself carries its
reduced closure into itself over every algebra. -/
theorem loopSMul_const_mem_pointsClosure {s : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
    {g : LoopGroup k H (CommAlgCat.of k k)} (hg : ∀ y ∈ s, loopSMul g y ∈ s)
    {R : CommAlgCat.{u} k} {y : (loopQuotient k H).obj R}
    (hy : y ∈ (pointsClosure (loopQuotient k H) s).obj R) :
    loopSMul (loopBaseChange (CommAlgCat.ofHom (Algebra.ofId k R)) g) y ∈
      (pointsClosure (loopQuotient k H) s).obj R := by
  let Z := pointsClosure (loopQuotient k H) s
  let c : ∀ S : CommAlgCat.{u} k, LoopGroup k H S := fun S =>
    loopBaseChange (CommAlgCat.ofHom (Algebra.ofId k S)) g
  have hc : ∀ {S S' : CommAlgCat.{u} k} (φ : S ⟶ S'), loopBaseChange φ (c S) = c S' := by
    intro S S' φ
    show loopBaseChange φ (loopBaseChange (CommAlgCat.ofHom (Algebra.ofId k S)) g) =
      loopBaseChange (CommAlgCat.ofHom (Algebra.ofId k S')) g
    rw [show (CommAlgCat.ofHom (Algebra.ofId k S') : CommAlgCat.of k k ⟶ S') =
      CommAlgCat.ofHom (Algebra.ofId k S) ≫ φ from CommAlgCat.hom_ext (Subsingleton.elim _ _)]
    exact (congrArg (fun f => f.hom g) ((loopGroupPresheaf k H).map_comp _ φ)).symm
  let V : Subfunctor (loopQuotient k H) :=
    { obj := fun S => {z | loopSMul (c S) z ∈ Z.obj S}
      map := fun {S S'} φ z hz => by
        show loopSMul (c S') ((loopQuotient k H).map φ z) ∈ Z.obj S'
        rw [← hc φ, ← loopSMul_baseChange]
        exact Z.map φ hz }
  refine pointsClosure_le (Z := V) (fun S z => ?_) (fun z hz => ?_) R hy
  · obtain ⟨I, hI⟩ := isClosedSubfunctor_pointsClosure s S (loopSMul (c S) z)
    refine ⟨I, fun S' φ => ?_⟩
    show loopSMul (c S') ((loopQuotient k H).map φ z) ∈ Z.obj S' ↔ _
    rw [← hc φ, ← loopSMul_baseChange]
    exact hI S' φ
  · have hid : c (CommAlgCat.of k k) = g := by
      show loopBaseChange _ g = g
      rw [show (CommAlgCat.ofHom (Algebra.ofId k k) : CommAlgCat.of k k ⟶ CommAlgCat.of k k) =
        𝟙 _ from CommAlgCat.hom_ext (Subsingleton.elim _ _)]
      exact congrArg (fun f => f.hom g) ((loopGroupPresheaf k H).map_id _)
    show loopSMul (c _) z ∈ Z.obj _
    rw [hid]
    exact subset_pointsClosure s (hg z hz)

/-- The reduced closure of a set of rational points that is stable under `G(k⟦t⟧)` is stable
under `G(R⟦t⟧)` for every algebra `R`. -/
theorem loopSMul_toLoopGroup_mem_pointsClosure {k H : Type u} [Field k] [IsAlgClosed k]
    [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
    {s : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
    (hs : ∀ a : ArcGroup k H k, ∀ y ∈ s,
      loopSMul (R := CommAlgCat.of k k) (ArcGroup.toLoopGroup k H k a) y ∈ s)
    (R : CommAlgCat.{u} k) (a : ArcGroup k H R) (y : (loopQuotient k H).obj R)
    (hy : y ∈ (pointsClosure (loopQuotient k H) s).obj R) :
    loopSMul (ArcGroup.toLoopGroup k H R a) y ∈ (pointsClosure (loopQuotient k H) s).obj R := by
  let Z := pointsClosure (loopQuotient k H) s
  let W : Subfunctor (FunctorToTypes.prod (coyoneda.obj (op R))
      (arcGroupFunctor k H ⋙ forget GrpCat)) :=
    { obj := fun T => {p | loopSMul (ArcGroup.toLoopGroup k H T p.2)
        ((loopQuotient k H).map p.1 y) ∈ Z.obj T}
      map := fun {T T'} φ p hp => by
        show loopSMul (ArcGroup.toLoopGroup k H T' ((arcGroupFunctor k H).map φ p.2))
          ((loopQuotient k H).map (p.1 ≫ φ) y) ∈ Z.obj T'
        exact (congrArg (· ∈ Z.obj T') (map_loopSMul_toLoopGroup φ _ _ y)).mp (Z.map φ hp) }
  have hW : IsClosedSubfunctor W := fun T p => by
    obtain ⟨I, hI⟩ := isClosedSubfunctor_pointsClosure s T
      (loopSMul (ArcGroup.toLoopGroup k H T p.2) ((loopQuotient k H).map p.1 y))
    refine ⟨I, fun T' φ => ?_⟩
    show loopSMul (ArcGroup.toLoopGroup k H T' ((arcGroupFunctor k H).map φ p.2))
      ((loopQuotient k H).map (p.1 ≫ φ) y) ∈ Z.obj T' ↔ _
    exact (Iff.of_eq (congrArg (· ∈ Z.obj T')
      (map_loopSMul_toLoopGroup φ _ _ y)).symm).trans (hI T' φ)
  have hall := eq_top_of_forall_constantArc_mem hW fun g => by
    show loopSMul (ArcGroup.toLoopGroup k H R
      ((arcGroupFunctor k H).map (CommAlgCat.ofHom (Algebra.ofId k R)) g))
      ((loopQuotient k H).map (𝟙 R) y) ∈ Z.obj R
    rw [← loopGroupFunctor_map_toLoopGroup, Functor.map_id_apply]
    exact loopSMul_const_mem_pointsClosure (hs g) hy
  have : (𝟙 R, a) ∈ W.obj R := hall ▸ trivial
  show loopSMul (ArcGroup.toLoopGroup k H R a) y ∈ Z.obj R
  simpa using (show loopSMul (ArcGroup.toLoopGroup k H R a)
    ((loopQuotient k H).map (𝟙 R) y) ∈ Z.obj R from this)

end AlgebraicGeometry
