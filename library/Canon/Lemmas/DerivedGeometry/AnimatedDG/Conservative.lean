import Canon.Lemmas.DerivedGeometry.AnimatedDG.ConservativeEquivalence
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscreteValues
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.InfinityCat.Conservative

/-!
# The restricted Yoneda functor on dg algebras is conservative

Let `k` be a `ℚ`-algebra.  An edge of dg algebras whose animated edge is invertible gives
bijections of homotopy groups, hence of homology, and is therefore invertible.

* `DerivedGeometry.isInvertibleEdge_of_bijective_homotopyGroupMap`: an edge of dg algebras that is
  bijective on homotopy groups is invertible.
* `DerivedGeometry.isInvertibleEdge_of_toAnimated`, `DerivedGeometry.isConservative_toAnimated`:
  `toAnimated k` is conservative.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory DirectSum SSet InfinityCat CommDGAlgCat

noncomputable section

namespace DerivedGeometry

/-- The map of an invertible edge of the nerve of a category is an isomorphism. -/
theorem isIso_map'_of_isInvertibleEdge {E : Type (u + 1)} [Category.{u} E]
    {x y : ComposableArrows E 0} (e : (nerve E).Edge x y) (he : InfinityCat.IsInvertibleEdge e) :
    IsIso ((show ComposableArrows E 1 from e.edge).map' 0 1) := by
  have h := (InfinityCat.isInvertibleEdge_iff_isIso_homEquiv e).1 he
  exact (isIso_comp_right_iff _ _).1 ((isIso_comp_left_iff _ _).1 h)

variable {k : Type u} [CommRing k]

/-- A map that is bijective on the homology of every degree is bijective on homology. -/
theorem isHomologyBijective_of_bijective_homologyModuleMap {A B : CommDGAlgCat.{u} k} (f : A ⟶ B)
    (h : ∀ n : ℤ, Function.Bijective (homologyModuleMap f n)) : IsHomologyBijective f := by
  classical
  have surj : ∀ (n : ℤ) (y : B.obj.carrier), y ∈ B.obj.deg n → B.obj.d y = 0 →
      ∃ a b, A.obj.d a = 0 ∧ f.hom.toAlgHom a + B.obj.d b = y := fun n y hy hdy => by
    obtain ⟨c, hc⟩ := (h n).2 (toHomologyModule B n ⟨y, hy, hdy⟩)
    obtain ⟨z, rfl⟩ := toHomologyModule_surjective (A := A) n c
    rw [homologyModuleMap_toHomologyModule] at hc
    obtain ⟨b, -, e⟩ := (toHomologyModule_eq_zero_iff _).1
      ((map_sub (toHomologyModule B n) ⟨y, hy, hdy⟩
        ⟨f.hom.toAlgHom z.1, map_mem_cycles f z.2⟩).trans (sub_eq_zero.2 hc.symm))
    exact ⟨z.1, b, z.2.2, (congrArg (f.hom.toAlgHom z.1 + ·) e).trans (add_sub_cancel _ _)⟩
  have inj : ∀ (n : ℤ) (a : A.obj.carrier), a ∈ A.obj.deg n → A.obj.d a = 0 →
      (∃ b, B.obj.d b = f.hom.toAlgHom a) → ∃ c, A.obj.d c = a := fun n a ha hda hb => by
    obtain ⟨b, hb⟩ := hb
    let z : homogeneousCycles A n := ⟨a, ha, hda⟩
    have hB : f.hom.toAlgHom a ∈ homogeneousBoundaries B n := by
      refine ⟨(decompose B.obj.deg b (n + 1)).1, (decompose B.obj.deg b (n + 1)).2, ?_⟩
      rw [d_decompose, hb, add_sub_cancel_right, decompose_of_mem_same _ (f.hom.map_mem ha)]
    have hz : toHomologyModule A n z = 0 := by
      apply (h n).1
      rw [homologyModuleMap_toHomologyModule, map_zero]
      exact (toHomologyModule_eq_zero_iff _).2 hB
    obtain ⟨c, -, e⟩ := (toHomologyModule_eq_zero_iff z).1 hz
    exact ⟨c, e⟩
  refine ⟨fun y hy => ?_, fun a ha ⟨b, hb⟩ => ?_⟩
  · choose a b hda e using fun i => surj i (decompose B.obj.deg y i : B.obj.carrier)
      (decompose B.obj.deg y i).2 (by rw [d_decompose, hy, decompose_zero]; rfl)
    refine ⟨∑ i ∈ (decompose B.obj.deg y).support, a i,
      ∑ i ∈ (decompose B.obj.deg y).support, b i, ?_, ?_⟩
    · rw [map_sum]
      exact Finset.sum_eq_zero fun i _ => hda i
    · rw [map_sum, map_sum, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun i _ => e i).trans (sum_support_decompose B.obj.deg y)
  · choose c e using fun i => inj i (decompose A.obj.deg a i : A.obj.carrier)
      (decompose A.obj.deg a i).2 (by rw [d_decompose, ha, decompose_zero]; rfl)
      ⟨(decompose B.obj.deg b (i + 1) : B.obj.carrier), by
        rw [d_decompose, hb, map_decompose, add_sub_cancel_right]⟩
    refine ⟨∑ i ∈ (decompose A.obj.deg a).support, c i, ?_⟩
    rw [map_sum]
    exact (Finset.sum_congr rfl fun i _ => e i).trans (sum_support_decompose A.obj.deg a)

variable [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- Classes of constant maps retract onto the components, so a map of algebras that is bijective on
the classes of maps from a sphere is bijective on components and on the homotopy group. -/
theorem bijective_homotopyGroupMap_of_bijective_sphereClasses (n : ℕ) {m : SimplexCategoryᵒᵖ}
    (τ : (animatedAlgebras k).obj m) {i j : Fin (m.unop.len + 1)} (h : i ≤ j)
    (hS : Function.Bijective ((animatedAlgebras.sphereClasses n τ).map (homOfLE h)).hom) :
    Function.Bijective (animatedAlgebras.homotopyGroupMap n τ h) := by
  have he : ∀ l (a : (animatedAlgebras.piZeroChain τ).obj l),
      ((animatedAlgebras.sphereEvaluation n τ).app l).hom
        (((animatedAlgebras.sphereConstants n τ).app l).hom a) = a := fun l a =>
    DiscreteValues.evaluateClass_constantClass (animatedAlgebras.basePoint.{u} n) a
  have hP : Function.Injective ((animatedAlgebras.piZeroChain τ).map (homOfLE h)).hom :=
    fun a b hab => by
      have hn := fun a => congrArg (fun g => g.hom a)
        ((animatedAlgebras.sphereConstants n τ).naturality (homOfLE h))
      simp only [CommAlgCat.hom_comp, AlgHom.comp_apply] at hn
      rw [← he i a, ← he i b, hS.1 (((hn a).symm.trans (congrArg _ hab)).trans (hn b))]
  refine ⟨fun p q hpq => Subtype.ext (hS.1 (congrArg Subtype.val hpq)), fun q => ?_⟩
  obtain ⟨p, hp⟩ := hS.2 q.1
  refine ⟨⟨p, RingHom.mem_ker.2 (hP ?_)⟩, Subtype.ext hp⟩
  have hn := congrArg (fun g => g.hom p) ((animatedAlgebras.sphereEvaluation n τ).naturality
    (homOfLE h))
  simp only [CommAlgCat.hom_comp, AlgHom.comp_apply] at hn
  rw [map_zero]
  exact hn.symm.trans ((congrArg _ hp).trans (RingHom.mem_ker.1 q.2))

omit [Algebra ℚ k] in
/-- Along an invertible edge of animated algebras the maps of homotopy groups are bijective. -/
theorem bijective_homotopyGroupMap_of_isInvertibleEdge (n : ℕ)
    {v w : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌} (ε : SSet.Edge v w)
    (he : InfinityCat.IsInvertibleEdge ε) {τ : (animatedAlgebras k).obj (op ⦋1⦌)}
    (hτ : ε.edge = τ) (h : (0 : Fin 2) ≤ 1) :
    Function.Bijective (animatedAlgebras.homotopyGroupMap n τ h) := by
  subst hτ
  have hS : IsIso ((animatedAlgebras.sphereClasses n
      (ε.edge : (animatedAlgebras k).obj (op ⦋1⦌))).map (homOfLE h)) :=
    isIso_map'_of_isInvertibleEdge (ε.map (invariantAlgebra
      (isProductInvariant_homotopyClassesFunctor (animatedAlgebras.sphere.{u} n))))
      (he.map _)
  exact bijective_homotopyGroupMap_of_bijective_sphereClasses n _ h
    (CategoryTheory.ConcreteCategory.bijective_of_isIso
      ((animatedAlgebras.sphereClasses n
        (ε.edge : (animatedAlgebras k).obj (op ⦋1⦌))).map (homOfLE h)))

/-- Bijective maps of homotopy groups along a simplex give bijective maps of homology. -/
theorem bijective_homologyModuleMap_of_homotopyGroupMap {m : SimplexCategoryᵒᵖ}
    (σ : (DGAlgebra k).obj m) (n : ℕ) {i j : Fin (m.unop.len + 1)} (h : i ≤ j)
    (hmap : Function.Bijective
      (animatedAlgebras.homotopyGroupMap n ((toAnimated k).app m σ) h)) :
    Function.Bijective (homologyModuleMap (simplexMap σ h) (n : ℤ)) := by
  refine ⟨fun z z' hz => ?_, fun w => ?_⟩
  · have h₁ := homotopyGroupEquiv_map σ n h z
    have h₂ := homotopyGroupEquiv_map σ n h z'
    rw [hz] at h₁
    exact (homotopyGroupEquiv σ i n).injective (hmap.1 (h₁.symm.trans h₂))
  · obtain ⟨q, hq⟩ := hmap.2 (homotopyGroupEquiv σ j n w)
    obtain ⟨z, rfl⟩ := (homotopyGroupEquiv σ i n).surjective q
    exact ⟨z, (homotopyGroupEquiv σ j n).injective ((homotopyGroupEquiv_map σ n h z).trans hq)⟩

/-- A map of dg algebras whose animated map is bijective on homotopy groups is bijective on
homology. -/
theorem isHomologyBijective_of_bijective_homotopyGroupMap {m : SimplexCategoryᵒᵖ} (σ : (DGAlgebra k).obj m)
    {i j : Fin (m.unop.len + 1)} (h : i ≤ j)
    (he : ∀ N : ℕ, Function.Bijective
      (animatedAlgebras.homotopyGroupMap N ((toAnimated k).app m σ) h)) :
    IsHomologyBijective (simplexMap σ h) := by
  refine isHomologyBijective_of_bijective_homologyModuleMap _ fun n => ?_
  obtain hn | ⟨N, rfl⟩ : n < 0 ∨ ∃ N : ℕ, n = N := by
    obtain hn | hn := lt_or_ge n 0
    · exact .inl hn
    · exact .inr ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
  · have hzero : ∀ (A : SemifreeObj k) (z : A.1.homologyModule n), z = 0 := fun A z => by
      obtain ⟨c, rfl⟩ := toHomologyModule_surjective _ z
      obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree A.2
      rw [show c = 0 from Subtype.ext (G.eq_zero_of_neg hn c.2.1), map_zero]
    exact ⟨fun p q _ => (hzero _ p).trans (hzero _ q).symm,
      fun q => ⟨0, (hzero _ _).trans (hzero _ q).symm⟩⟩
  · exact bijective_homologyModuleMap_of_homotopyGroupMap σ N h (he N)

/-- An edge whose animated edge is invertible is bijective on homology. -/
theorem isHomologyBijective_simplexMap {x y : (DGAlgebra k) _⦋0⦌} (e : SSet.Edge x y)
    (he : InfinityCat.IsInvertibleEdge (e.map (toAnimated k))) :
    IsHomologyBijective (simplexMap (e.edge : (DGAlgebra k).obj (op ⦋1⦌))
      (Fin.zero_le (1 : Fin 2))) := by
  refine isHomologyBijective_of_bijective_homotopyGroupMap
    (e.edge : (DGAlgebra k).obj (op ⦋1⦌)) (Fin.zero_le (1 : Fin 2)) fun N => ?_
  exact bijective_homotopyGroupMap_of_isInvertibleEdge N (e.map (toAnimated k)) he
    (τ := (toAnimated k).app (op ⦋1⦌) e.edge) (SSet.Edge.map_edge e (toAnimated k)) _

/-- An edge of dg algebras whose animated edge is bijective on homotopy groups is invertible. -/
theorem isInvertibleEdge_of_bijective_homotopyGroupMap {x y : (DGAlgebra k) _⦋0⦌}
    (e : SSet.Edge x y) {σ : (DGAlgebra k).obj (op ⦋1⦌)} (hσ : e.edge = σ)
    (he : ∀ N : ℕ, Function.Bijective (animatedAlgebras.homotopyGroupMap N
      ((toAnimated k).app (op ⦋1⦌) σ) (Fin.zero_le (1 : Fin 2)))) :
    InfinityCat.IsInvertibleEdge e := by
  have h := (isHomologyBijective_of_bijective_homotopyGroupMap σ (Fin.zero_le (1 : Fin 2)) he).isInvertibleEdge
  refine isInvertibleEdge_of_edge_eq ?_ h
  have e₁ : homOfMap (simplexMap σ (Fin.zero_le (1 : Fin 2))) =
      simplexHom σ (Fin.zero_le (1 : Fin 2)) :=
    Subtype.ext (simplexHom_eq σ _).symm
  rw [e₁]
  exact (CoherentNerve.eq_ofOrderFunctor_mk₁ (simplexFunctor σ)).symm.trans hσ.symm

/-- **Conservativity.** An edge of dg algebras that `toAnimated k` takes to an invertible edge is
invertible. -/
theorem isInvertibleEdge_of_toAnimated {x y : (DGAlgebra k) _⦋0⦌} (e : SSet.Edge x y)
    (he : InfinityCat.IsInvertibleEdge (e.map (toAnimated k))) :
    InfinityCat.IsInvertibleEdge e :=
  isInvertibleEdge_of_bijective_homotopyGroupMap e rfl fun N =>
    bijective_homotopyGroupMap_of_isInvertibleEdge N (e.map (toAnimated k)) he
      (SSet.Edge.map_edge e (toAnimated k)) _

/-- The restricted Yoneda functor on dg algebras is conservative. -/
theorem isConservative_toAnimated : InfinityCat.IsConservative (toAnimated k) :=
  fun _ _ e he => isInvertibleEdge_of_toAnimated e he

end DerivedGeometry

end
