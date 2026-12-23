import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteClauses
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.Discrete
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology
import Canon.Lemmas.DerivedGeometry.LeftFibrationInitial
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.SSet.NerveZeroVertex

/-!
# The ground ring among classical points

An animated algebra from a dg algebra with homology in degree zero only is discrete, and the
discrete animated algebras are the commutative algebras, of which the ground ring is the initial
one.  So a prestack with a point over the ground ring that is initial among its points, such as a
fibre at a point over the ground ring, has an affine classical truncation.

## Main results

* `DerivedGeometry.isStronglyInitial_discrete_ground`: the ground ring among discrete algebras.
* `DerivedGeometry.exists_lift_classical`: lifts of classical dg simplices to a prestack with an
  initial point over the ground ring.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The homotopy groups of the animated algebra of a dg algebra vanish where its homology
does. -/
theorem subsingleton_homotopyGroup_toAnimated [Algebra ℚ k] {m : SimplexCategoryᵒᵖ}
    (σ : (DGAlgebra k).obj m) (i : Fin (m.unop.len + 1)) (n : ℕ)
    (h : (DGModule.self (simplexAlgebra σ i).1.obj).HomologyVanishes n) :
    Subsingleton (animatedAlgebras.homotopyGroup n ((toAnimated k).app m σ) i) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  obtain ⟨z, rfl⟩ := surjective_homotopyClass σ i n c
  exact (homotopyClass_eq_zero_iff σ i n z).2 (h ⟨z.2.1, z.2.2⟩)

/-- A dg algebra with homology in degree zero only gives a discrete animated algebra. -/
theorem toAnimated_mem_discreteAnimatedObjects [Algebra ℚ k] {R : (DGAlgebra k) _⦋0⦌}
    (h : ∀ i : ℤ, i ≠ 0 → (DGModule.self (algebraOf R).1.obj).HomologyVanishes i) :
    (toAnimated k).app _ R ∈ discreteAnimatedObjects k := by
  refine (mem_discreteAnimatedObjects_iff k _).2
    ⟨(InfinityCat.vertex_mem_fullSubcomplex_iff _).1 ((toAnimated k).app _ R).2,
      (animatedAlgebras.isTruncated_zero_iff _).1 fun n hn => ?_⟩
  exact subsingleton_homotopyGroup_toAnimated R 0 n (h n (by omega))

variable (k) in
/-- The ground ring is initial among the discrete animated algebras. -/
theorem isStronglyInitial_discrete_ground :
    ∃ o : (InfinityCat.fullSubcomplex (animatedAlgebras k) (discreteAnimatedObjects k) :
        SSet.{u + 1}) _⦋0⦌,
      o.1 = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k)) ∧ IsStronglyInitial o := by
  let P := discreteAnimatedObjects k
  refine ⟨⟨_, (vertex_mem_fullSubcomplex_iff _).2
    (ofAlgebraFunctor_mem_discreteAnimatedObjects k _)⟩, rfl, fun n σ hσ => ?_⟩
  obtain ⟨J, hJ, hJe⟩ := exists_isEquivalence_toDiscrete k
  let c : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌ := ComposableArrows.mk₀ (CommAlgCat.of k k)
  have hc : IsStronglyInitial c := isStronglyInitial_of_isHomInitial
    ((isHomInitial_nerve_iff_isInitial _).2
      ⟨Limits.IsInitial.ofUniqueHom (fun A => CommAlgCat.ofHom (Algebra.ofId k A))
        fun A f => CommAlgCat.hom_ext (Subsingleton.elim _ _)⟩)
  let F := InfinityCat.fullSubcomplex (presheafQCat k).obj (discreteVertices k)
  let σ' : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ F :=
    Subcomplex.lift (σ ≫ Subcomplex.ι _ ≫ animatedAlgebras.ι k) (range_le_fullSubcomplex _ fun v =>
      (mem_discreteAnimatedObjects_iff k _).1
        ((vertex_mem_fullSubcomplex_iff _).1 (σ.app _ v).2))
  obtain ⟨τ, hτ⟩ := InfinityCat.IsEquivalence.isStronglyInitial_app hJe hc n σ' (Subtype.ext (by
    change (animatedAlgebras.ι k).app _ (σ.app _ (boundaryVertex n 0)).1 = _
    rw [hσ]
    exact (congrArg (fun φ => φ.app _ c) hJ).symm))
  let i : (F : SSet.{u + 1}) ⟶ animatedAlgebras k :=
    Subcomplex.homOfLE fun m x hx v => (hx v).1
  refine ⟨Subcomplex.lift (τ ≫ i) (range_le_fullSubcomplex _ fun v =>
    (mem_discreteAnimatedObjects_iff k _).2
      ((vertex_mem_fullSubcomplex_iff _).1 (τ.app _ v).2)), ?_⟩
  have : Mono (animatedAlgebras.ι k) := inferInstanceAs (Mono (Subcomplex.ι _))
  rw [← cancel_mono (InfinityCat.fullSubcomplex (animatedAlgebras k) P).ι,
    ← cancel_mono (animatedAlgebras.ι k)]
  exact congrArg (· ≫ F.ι) hτ

/-- Over discrete algebras a left fibration with an initial vertex over the ground ring is a
trivial fibration, so it lifts simplices of classical dg algebras. -/
theorem exists_lift_classical [Algebra ℚ k] {X : SSet.{u + 1}} {p : X ⟶ animatedAlgebras k}
    (hp : leftFibrations p) {x : X _⦋0⦌} (hx : IsStronglyInitial x)
    (hpx : p.app _ x = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k)))
    {A B : SSet.{u + 1}} (j : A ⟶ B) [Mono j] (s : A ⟶ X) (τ : B ⟶ DGAlgebra k)
    (hs : s ≫ p = j ≫ τ ≫ toAnimated k)
    (hτ : ∀ v, ∀ i : ℤ, i ≠ 0 →
      (DGModule.self (algebraOf (τ.app (op ⦋0⦌) v)).1.obj).HomologyVanishes i) :
    ∃ l : B ⟶ X, j ≫ l = s ∧ l ≫ p = τ ≫ toAnimated k := by
  obtain ⟨o, ho, hoi⟩ := isStronglyInitial_discrete_ground k
  let P := InfinityCat.fullSubcomplex (animatedAlgebras k) (discreteAnimatedObjects k)
  let β : B ⟶ P := Subcomplex.lift (τ ≫ toAnimated k) (range_le_fullSubcomplex _ fun v =>
    toAnimated_mem_discreteAnimatedObjects (hτ v))
  let q : Limits.pullback p P.ι ⟶ (P : SSet.{u + 1}) := Limits.pullback.snd p P.ι
  have hq : leftFibrations q := MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp)
    (IsPullback.of_hasPullback _ _) hp
  let v : (Limits.pullback p P.ι) _⦋0⦌ := SSet.yonedaEquiv (Limits.pullback.lift (SSet.const x)
    (SSet.const o) (by rw [SSet.const_comp, SSet.const_comp, hpx, ← ho]; rfl))
  have hqv : q.app _ v = o := by
    rw [← SSet.yonedaEquiv_comp, Limits.pullback.lift_snd, SSet.yonedaEquiv_const]
  have hfv : (Limits.pullback.fst p P.ι).app _ v = x := by
    rw [← SSet.yonedaEquiv_comp, Limits.pullback.lift_fst, SSet.yonedaEquiv_const]
  have hvi : IsStronglyInitial v := fun n σ hσ => by
    obtain ⟨t, ht⟩ := hx n (σ ≫ Limits.pullback.fst p P.ι)
      ((congrArg ((Limits.pullback.fst p P.ι).app _) hσ).trans hfv)
    have e : ∂Δ[n + 1].ι ≫ t ≫ p = σ ≫ q ≫ P.ι := by
      rw [← Category.assoc, ht, Category.assoc, Limits.pullback.condition]
    refine ⟨Limits.pullback.lift t (Subcomplex.lift (t ≫ p) (range_le_fullSubcomplex _ fun w => ?_))
      (Subcomplex.lift_ι _ _).symm, ?_⟩
    · have hw : w ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u + 1}).Subcomplex).obj (op ⦋0⦌) := by
        rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
        trivial
      exact Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌))
        ⟨w, hw⟩) ((vertex_mem_fullSubcomplex_iff _).1 ((σ ≫ q).app _ ⟨w, hw⟩).2)
    · refine Limits.pullback.hom_ext (by rw [Category.assoc, Limits.pullback.lift_fst, ht]) ?_
      rw [Category.assoc, Limits.pullback.lift_snd, ← cancel_mono P.ι, Category.assoc,
        Subcomplex.lift_ι, e, Category.assoc]
  have ht := trivialFibrations_of_isStronglyInitial hq hvi (hqv.symm ▸ hoi)
  have := ht j (MorphismProperty.monomorphisms.infer_property j)
  have sq : CommSq (Limits.pullback.lift s (j ≫ β) (by rw [Category.assoc, hs]; rfl)) j q β :=
    ⟨Limits.pullback.lift_snd _ _ _⟩
  refine ⟨sq.lift ≫ Limits.pullback.fst p P.ι, by rw [← Category.assoc, sq.fac_left,
    Limits.pullback.lift_fst], ?_⟩
  rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, sq.fac_right]
  exact Subcomplex.lift_ι _ _

end DerivedGeometry

end
