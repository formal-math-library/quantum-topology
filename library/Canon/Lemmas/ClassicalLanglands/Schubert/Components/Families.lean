import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Translation
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Action

/-!
# Irreducible families of translations of the affine Grassmannian

A family of loops that is natural in the algebra moves the points of the affine Grassmannian
continuously. So an irreducible component of a set of points is stable under every irreducible
family through the unit that preserves the set, for instance under a family over the affine line.

## Main results

* `IsIrreducible.image2`: images under separately continuous maps.
* `AlgebraicGeometry.isIrreducible_univ_line`: the affine line is irreducible.
* `AlgebraicGeometry.continuous_loopSMul_family`: translates by a family depend continuously on it.
* `AlgebraicGeometry.loopSMul_mem_of_maximal`: the stability of irreducible components.
-/

noncomputable section

universe u

open CategoryTheory

/-- The image of irreducible sets under a separately continuous map is irreducible. -/
theorem IsIrreducible.image2 {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {f : A → B → C} {s : Set A} {t : Set B} (hs : IsIrreducible s)
    (ht : IsIrreducible t) (hl : ∀ b ∈ t, Continuous fun a => f a b)
    (hr : ∀ a ∈ s, Continuous (f a)) : IsIrreducible (Set.image2 f s t) := by
  refine ⟨hs.1.image2 ht.1, fun U V hU hV => ?_⟩
  rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, hxU⟩ ⟨_, ⟨a', ha', b', hb', rfl⟩, hyV⟩
  obtain ⟨c, hc, hcU, hcV⟩ := ht.2 _ _ (hU.preimage (hr a ha)) (hV.preimage (hr a' ha'))
    ⟨b, hb, hxU⟩ ⟨b', hb', hyV⟩
  obtain ⟨d, hd, hdU, hdV⟩ := hs.2 _ _ (hU.preimage (hl c hc)) (hV.preimage (hl c hc))
    ⟨a, ha, hcU⟩ ⟨a', ha', hcV⟩
  exact ⟨_, ⟨d, hd, c, hc, rfl⟩, hdU, hdV⟩

namespace AlgebraicGeometry

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k]

variable (k) in
/-- The affine line as a functor on algebras. -/
def lineFunctor : CommAlgCat.{u} k ⥤ Type u := forget (CommAlgCat.{u} k)

/-- Closed sets of points of the affine line are finite or everything. -/
theorem finite_or_eq_univ_of_isClosed_line {C : Set ((lineFunctor k).obj (CommAlgCat.of k k))}
    (hC : IsClosed C) : C.Finite ∨ C = Set.univ := by
  obtain ⟨Z, hZ, rfl⟩ := isClosed_zariskiTopologyPoints_iff.1 hC
  let T₀ : CommAlgCat.{u} k := CommAlgCat.of k (Polynomial k)
  let x₀ : (lineFunctor k).obj T₀ := (Polynomial.X : Polynomial k)
  obtain ⟨I, hI⟩ := hZ T₀ x₀
  have hx : ∀ s : k, (lineFunctor k).map
      (CommAlgCat.ofHom (Polynomial.aeval s) : T₀ ⟶ CommAlgCat.of k k) x₀ = s :=
    fun s => Polynomial.aeval_X s
  by_cases h : ∀ a ∈ I, a = 0
  · refine Or.inr (Set.eq_univ_of_forall fun s => ?_)
    rw [← hx s]
    exact (hI _ _).2 fun a ha => by rw [h a ha, map_zero]
  · push Not at h
    obtain ⟨a, ha, ha0⟩ := h
    refine Or.inl ((Polynomial.finite_setOfPred_isRoot (p := a) ha0).subset fun s hs => ?_)
    rw [← hx s] at hs
    exact (Polynomial.coe_aeval_eq_eval (R := k) s ▸ (hI _ _).1 hs a ha :)

/-- The `k`-points of the affine line are irreducible. -/
theorem isIrreducible_univ_line [Infinite k] :
    IsIrreducible (Set.univ : Set ((lineFunctor k).obj (CommAlgCat.of k k))) := by
  refine ⟨⟨(0 : k), trivial⟩, isPreirreducible_iff_isClosed_union_isClosed.2
    fun z₁ z₂ h₁ h₂ h => ?_⟩
  rcases finite_or_eq_univ_of_isClosed_line h₁ with h₁ | h₁
  · rcases finite_or_eq_univ_of_isClosed_line h₂ with h₂ | h₂
    · exact absurd ((h₁.union h₂).subset h) (Set.infinite_univ (α := k)).not_finite
    · exact Or.inr h₂.ge
  · exact Or.inl h₁.ge

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A loop acts continuously on the affine Grassmannian. -/
theorem continuous_loopSMul (g : LoopGroup k H k) :
    Continuous fun z : (loopQuotient k H).obj (CommAlgCat.of k k) => loopSMul g z := by
  have h := continuous_zariskiTopologyPoints (k := k) (F := loopQuotient k H)
    (G := loopQuotient k H) (fun R z => loopSMul (constantLoop k H R g) z)
    (fun {R S} φ z => by
      rw [loopSMul_baseChange]
      exact congrArg (loopSMul · _) (map_constantLoop k H φ g).symm)
  rwa [constantLoop_self] at h

/-- The translates of a point of the affine Grassmannian by a family of loops, natural in the
algebra, depend continuously on the parameter. -/
theorem continuous_loopSMul_family {F : CommAlgCat.{u} k ⥤ Type u}
    (η : ∀ R : CommAlgCat.{u} k, F.obj R → LoopGroup k H R)
    (hη : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) a, loopBaseChange φ (η R a) = η S (F.map φ a))
    (z : (loopQuotient k H).obj (CommAlgCat.of k k)) :
    Continuous fun a : F.obj (CommAlgCat.of k k) => loopSMul (η (CommAlgCat.of k k) a) z := by
  have h := continuous_zariskiTopologyPoints (k := k) (F := F)
    (G := loopQuotient k H)
    (fun R a => loopSMul (η R a) ((loopQuotient k H).map (constantHom k R) z))
    (fun {R S} φ a => by
      rw [loopSMul_baseChange, hη, ← Functor.map_comp_apply,
        show constantHom k R ≫ φ = constantHom k S from CommAlgCat.hom_ext (Subsingleton.elim _ _)])
  rwa [show constantHom k (CommAlgCat.of k k) = 𝟙 (CommAlgCat.of k k) from
    CommAlgCat.hom_ext (Subsingleton.elim _ _), Functor.map_id_apply] at h

/-- The class of a translate. -/
theorem loopSMul_point_ground (g h : LoopGroup k H k) :
    loopSMul (R := CommAlgCat.of k k) g (loopQuotientPoint k H (CommAlgCat.of k k) h) =
      loopQuotientPoint k H (CommAlgCat.of k k) (g * h) := by
  rw [loopSMul_point]

/-- An irreducible component of a set of points of the affine Grassmannian is stable under an
irreducible family of loops that preserves the set. -/
theorem loopSMul_mem_of_maximal {E Z : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
    (hZ : Maximal (fun s => IsIrreducible s ∧ s ⊆ E) Z) {A : Type*} [TopologicalSpace A]
    (hA : IsIrreducible (Set.univ : Set A)) {η : A → LoopGroup k H k}
    (hη : ∀ z : (loopQuotient k H).obj (CommAlgCat.of k k), Continuous fun a => loopSMul (η a) z)
    (hE : ∀ a, ∀ z ∈ E, loopSMul (η a) z ∈ E) {a₀ : A} (h1 : η a₀ = 1) (a : A)
    {z : (loopQuotient k H).obj (CommAlgCat.of k k)} (hz : z ∈ Z) : loopSMul (η a) z ∈ Z := by
  refine hZ.2 (y := Set.image2 (fun a z => loopSMul (η a) z) Set.univ Z) ⟨?_, ?_⟩ ?_
    ⟨a, trivial, z, hz, rfl⟩
  · exact hA.image2 hZ.1.1 (fun z _ => hη z) fun a _ => continuous_loopSMul (η a)
  · rintro _ ⟨a, -, z, hz, rfl⟩
    exact hE a z (hZ.1.2 hz)
  · exact fun z hz => ⟨a₀, trivial, z, hz, by simp only [h1, loopSMul_one]⟩

end AlgebraicGeometry
