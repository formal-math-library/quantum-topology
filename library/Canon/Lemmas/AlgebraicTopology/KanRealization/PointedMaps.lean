/-
Based maps into the realisation of a Kan complex.
-/
import Canon.AlgebraicTopology.BasedRealization
import Canon.Lemmas.AlgebraicTopology.KanRealization.MapsOut

/-!
# Based homotopy classes of maps into a realised Kan complex

* `SSet.nonempty_quot_equiv_pointedHomotopyClasses`: for a Kan complex `X`, based homotopy classes
  of based maps from a realisation to the realisation of `X` are based simplicial maps up to based
  simplicial homotopy.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set

namespace SSet

variable {B X : SSet.{u}}

/-- The point of a vertex is the value of its characteristic map. -/
theorem realizationPoint_eq_simplexMap (b : B _⦋0⦌) :
    realizationPoint b = simplexMap b default :=
  congrArg (SSet.toTop.map (yonedaEquiv.symm b))
    ((SimplexCategory.toTopHomeo.{u} ⦋0⦌).injective (Subsingleton.elim _ _))

/-- A simplicial map carries the point of a vertex to the point of its image. -/
theorem toTop_map_realizationPoint (φ : B ⟶ X) (b : B _⦋0⦌) :
    SSet.toTop.map φ (realizationPoint b) = realizationPoint (φ.app _ b) := by
  rw [realizationPoint_eq_simplexMap, realizationPoint_eq_simplexMap, toTop_map_simplexMap]

/-- The realisation of the subcomplex of a vertex is its point. -/
theorem range_toTop_map_ofSimplex (b : B _⦋0⦌) :
    range (SSet.toTop.map (Subcomplex.ofSimplex b).ι) = {realizationPoint b} := by
  let c : ((Subcomplex.ofSimplex b : B.Subcomplex) : SSet) _⦋0⦌ :=
    ⟨b, Subcomplex.mem_ofSimplex_obj b⟩
  have hconst : ∀ p, SSet.toTop.map (Subcomplex.ofSimplex b).ι p = realizationPoint b :=
    fun p => by
    rw [Subcomplex.ofSimplex_ι, toTop_map_const, realizationPoint_eq_simplexMap]
  refine Subset.antisymm (range_subset_iff.2 hconst) (singleton_subset_iff.2 ?_)
  exact ⟨simplexMap c default, hconst _⟩

private theorem congruence_homotopic : Congruence PointedTopCat.homotopic.{u} := by
  have hpt : ∀ {U V : PointedTopCat.{u}} (f : U ⟶ V), f.right.hom U.pt = V.pt := fun f => by
    simp only [PointedTopCat.pt, ← Under.w f]
    rfl
  exact
    { equivalence := ⟨fun f => ContinuousMap.HomotopicWith.refl _
          (mapsTo_singleton.2 (hpt f)), fun h => ContinuousMap.HomotopicWith.symm h,
        fun h h' => ContinuousMap.HomotopicWith.trans h h'⟩
      comp_left := fun f _ _ ⟨F⟩ => ⟨⟨F.toHomotopy.compContinuousMap f.right.hom,
        fun t x hx => by
          rw [mem_singleton_iff.1 hx]
          exact (F.prop t) (hpt f)⟩⟩
      comp_right := fun g ⟨F⟩ => ⟨⟨(ContinuousMap.Homotopy.refl g.right.hom).comp F.toHomotopy,
        fun t x hx => by
          rw [mem_singleton_iff.1 hx]
          exact (congrArg g.right ((F.prop t) rfl)).trans (hpt g)⟩⟩ }

variable [KanComplex X]

/-- Based homotopy classes of based maps to the realisation of a Kan complex are based simplicial
maps up to based simplicial homotopy: the bijection sends a simplicial map to the class of its
realisation. -/
theorem exists_quot_equiv_pointedHomotopyClasses (b : B _⦋0⦌) (v : X _⦋0⦌) :
    ∃ e : Quot (fun φ ψ : {φ : B ⟶ X // φ.app _ b = v} => ∃ K : B ⊗ Δ[1] ⟶ X,
        ι₀ ≫ K = φ.1 ∧ ι₁ ≫ K = ψ.1 ∧
          (Subcomplex.ofSimplex b).ι ▷ Δ[1] ≫ K = fst _ _ ≫ (Subcomplex.ofSimplex b).ι ≫ φ.1) ≃
      AlgebraicTopology.PointedHomotopyClasses (pointedRealization b) (pointedRealization v),
      ∀ φ (f : pointedRealization b ⟶ pointedRealization v), f.right = SSet.toTop.map φ.1 →
        e (Quot.mk _ φ) = (Quotient.functor _).map f := by
  have := congruence_homotopic.{u}
  set A := Subcomplex.ofSimplex b
  let Φ : {φ : B ⟶ X // φ.app _ b = v} → (pointedRealization b ⟶ pointedRealization v) := fun φ =>
    Under.homMk (SSet.toTop.map φ.1) (by
      ext
      exact (toTop_map_realizationPoint φ.1 b).trans (congrArg realizationPoint φ.2))
  have hrel : ∀ φ ψ, PointedTopCat.homotopic (Φ φ) (Φ ψ) ↔
      (SSet.toTop.map φ.1).hom.HomotopicRel (SSet.toTop.map ψ.1).hom
        (range (SSet.toTop.map A.ι)) := fun φ ψ => by
    have hφ : SSet.toTop.map φ.1 (realizationPoint b) = realizationPoint v :=
      (toTop_map_realizationPoint φ.1 b).trans (congrArg realizationPoint φ.2)
    rw [range_toTop_map_ofSimplex]
    constructor <;> rintro ⟨F⟩
    · exact ⟨{ F.toHomotopy with
        prop' := fun t x hx => by
          rw [mem_singleton_iff.1 hx]
          exact ((F.prop t) rfl).trans hφ.symm }⟩
    · exact ⟨⟨F.toHomotopy, fun t x hx => by
        rw [mem_singleton_iff.1 hx]
        exact (F.eq_fst t (mem_singleton _)).trans hφ⟩⟩
  refine ⟨Equiv.ofBijective (Quot.lift (fun φ => (Quotient.functor _).map (Φ φ))
    fun φ ψ h => (Quotient.functor_map_eq_iff _ _ _).2
      ((hrel φ ψ).2 ((homotopicRel_toTop_map_iff A φ.1 ψ.1).2 h))) ⟨?_, fun z => ?_⟩,
    fun φ f hf => congrArg (Quotient.functor _).map (Under.UnderMorphism.ext hf.symm)⟩
  · rintro ⟨φ⟩ ⟨ψ⟩ h
    exact Quot.sound ((homotopicRel_toTop_map_iff A φ.1 ψ.1).1
      ((hrel φ ψ).1 ((Quotient.functor_map_eq_iff _ _ _).1 h)))
  · obtain ⟨f, rfl⟩ := (Quotient.functor _).map_surjective z
    have hfb : f.right (realizationPoint b) = realizationPoint v := by
      have := ConcreteCategory.congr_hom (Under.w f) PUnit.unit
      exact this
    obtain ⟨h, hh, ⟨H⟩⟩ := exists_hom_homotopicRel A (const v) f.right.hom fun a => by
      rw [toTop_map_const, ← realizationPoint_eq_simplexMap]
      have ha : SSet.toTop.map A.ι a = realizationPoint b := by
        rw [← mem_singleton_iff, ← range_toTop_map_ofSimplex]
        exact mem_range_self a
      rw [ha]
      exact hfb
    have hb : h.app _ b = v := by
      refine (ConcreteCategory.congr_hom (congr_app hh (op ⦋0⦌))
        ⟨b, Subcomplex.mem_ofSimplex_obj b⟩).trans ?_
      change X.map _ v = v
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
      simp
    refine ⟨Quot.mk _ ⟨h, hb⟩, (Quotient.functor_map_eq_iff _ _ _).2 ?_⟩
    refine ⟨⟨H.toHomotopy.symm, fun t x hx => ?_⟩⟩
    rw [mem_singleton_iff.1 hx]
    refine (H.eq_fst _ ?_).trans hfb
    rw [range_toTop_map_ofSimplex]
    exact mem_singleton _

/-- Based homotopy classes of based maps to the realisation of a Kan complex are based simplicial
maps up to based simplicial homotopy. -/
theorem nonempty_quot_equiv_pointedHomotopyClasses (b : B _⦋0⦌) (v : X _⦋0⦌) :
    Nonempty (Quot (fun φ ψ : {φ : B ⟶ X // φ.app _ b = v} => ∃ K : B ⊗ Δ[1] ⟶ X,
        ι₀ ≫ K = φ.1 ∧ ι₁ ≫ K = ψ.1 ∧
          (Subcomplex.ofSimplex b).ι ▷ Δ[1] ≫ K = fst _ _ ≫ (Subcomplex.ofSimplex b).ι ≫ φ.1) ≃
      AlgebraicTopology.PointedHomotopyClasses (pointedRealization b) (pointedRealization v)) :=
  (exists_quot_equiv_pointedHomotopyClasses b v).nonempty

end SSet
