import Canon.Bordism.Higher.ClosedOneMorphism
import Canon.HigherCat.InvertibleTheory.Sanity
import Canon.HigherCat.MonoidalFun.Sanity
import Canon.Lemmas.Bordism.Higher.CircleInterval
import Canon.Lemmas.Bordism.Higher.ClosedFibreBetween
import Canon.Lemmas.Bordism.Higher.ColouredCircle
import Canon.Lemmas.Bordism.Higher.EmbeddedCopies
import Canon.Lemmas.Bordism.Higher.NonemptyEndomorphism
import Canon.Lemmas.Bordism.Higher.TwoCircles
import Canon.Lemmas.Bordism.Higher.TwoColourTheory
import Canon.Lemmas.Bordism.Torus.LieFraming
import Canon.Lemmas.HigherCat.EvaluationInvertible

/-!
# Tests of closed manifolds as 1-morphisms and of invertible values at the tori

* The framed circle times an interval is the circle, the torus of dimension one, as a 1-morphism
  of framed surfaces; it is no empty manifold, and a 1-morphism determines its closed manifold up
  to diffeomorphism.  The 1-morphism with no points is the empty manifold and not the circle.
* That source and target are empty follows from the closedness of the fibre.
* Every invertible theory has invertible values at the tori, as has every theory with values in
  a commutative monoid with only identity morphisms.  The identity theory of framed surfaces has
  not: the circle is not an invertible 1-morphism.
* The tori are essential: the theory that records where two colours of a coloured surface occur
  has invertible values at all tori, which have one colour each, and a value that is not
  invertible at two circles of different colours.
* Equivalent theories with a complete target have invertible values at the tori together.
* Over every point of `X`, in every dimension, the torus with the framing of a Lie group carried
  to that point is a 1-morphism, and a theory with invertible values at the tori is invertible
  there.
* All structures on the torus count: the theory that records where the colour `true` occurs has
  an invertible value at the circle coloured `false`, none at the circle coloured `true`, and so
  has not invertible values at the tori.
-/

namespace HigherBord

namespace ClosedOneMorphismSanity

open CategoryTheory Opposite Simplicial Bundle HigherCat
open scoped Manifold ContDiff

variable {k : ℕ} {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-! ### Closed manifolds as 1-morphisms -/

/-- The framed circle times an interval is the circle as a 1-morphism of framed surfaces. -/
theorem isClosedOneMorphism_circleInterval :
    PBordStrGamma.IsClosedOneMorphism (k := 1) circleInterval
      Unoriented.BordismB.circleManifold :=
  ⟨⟨circleMid, isEmbeddedClosedManifold_circleInterval⟩, between_circleInterval⟩

/-- The circle is the torus of dimension one, so the torus is a 1-morphism of framed surfaces. -/
theorem exists_isClosedOneMorphism_torus :
    ∃ (p : ((((PBordStrGamma (EuclideanSpace ℝ (Fin (1 + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (1 + 1)))) (1 + 1) (1 + 1)).obj
          (1 : ℕ)).obj (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))))) _⦋0⦌)
      (M : Unoriented.BordismB.ClosedManifold 1),
      Nonempty (M.carrier ≃ₘ⟮𝓡 1, ModelWithCorners.pi fun _ : Fin 1 => 𝓡 1⟯ (Fin 1 → Circle)) ∧
        PBordStrGamma.IsClosedOneMorphism p M :=
  ⟨circleInterval, Unoriented.BordismB.circleManifold, ⟨circleTorus⟩,
    isClosedOneMorphism_circleInterval⟩

/-- A closed fibre by itself makes source and target empty. -/
theorem isClosedOneMorphism_iff
    (p : ((((PBordStrGamma F E (1 + k) (1 + 1)).obj (1 : ℕ)).obj
      (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))))) _⦋0⦌)
    (M : Unoriented.BordismB.ClosedManifold k) :
    PBordStrGamma.IsClosedOneMorphism p M ↔
      ∃ j, PBordGamma.IsEmbeddedClosedManifold
        ((((PBordStrGamma.forget (F := F) (E := E) (1 + k) (1 + 1)).app (1 : ℕ)).app _).app
          (op ⦋0⦌) p) M j :=
  ⟨fun h => h.1, fun ⟨j, hj⟩ => ⟨⟨j, hj⟩, fun y hy =>
    between_of_isEmbeddedClosedManifold p hj y hy⟩⟩

/-- A 1-morphism that is a closed manifold has empty source: nothing lies over its first
interval. -/
theorem edgeSource_eq_empty
    {p : ((((PBordStrGamma F E (1 + k) (1 + 1)).obj (1 : ℕ)).obj
      (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))))) _⦋0⦌}
    {M : Unoriented.BordismB.ClosedManifold k} (h : PBordStrGamma.IsClosedOneMorphism p M) :
    (edgeSource (NUpleSimplicialSpace.cellLine 1
      ((PBordStrGamma F E (1 + k) (1 + 1)).obj (1 : ℕ))) p).1.2 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  have h1 := (h.2 z.1.1 ⟨z, hz.1, rfl⟩).1
  have h2 : z.1.1.2.1 0 < (p.1.1 0).b 0 z.1.1.2.2 := (hz.2 0).2
  rw [Subsingleton.elim z.1.1.2.2 (ExtSimplex.vertex 0)] at h2
  exact absurd h2 (not_lt.2 h1.le)

/-- A 1-morphism determines the closed manifold that it is up to diffeomorphism. -/
theorem nonempty_diffeomorph
    {p : ((((PBordStrGamma F E (1 + k) (1 + 1)).obj (1 : ℕ)).obj
      (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))))) _⦋0⦌}
    {M M' : Unoriented.BordismB.ClosedManifold k} (h : PBordStrGamma.IsClosedOneMorphism p M)
    (h' : PBordStrGamma.IsClosedOneMorphism p M') :
    Nonempty (M.carrier ≃ₘ^∞⟮𝓡 k, 𝓡 k⟯ M'.carrier) := by
  obtain ⟨⟨j, hj⟩, -⟩ := h
  obtain ⟨⟨j', hj'⟩, -⟩ := h'
  obtain ⟨e, -⟩ := hj.exists_diffeomorph hj'
  exact ⟨e⟩

/-- The circle times an interval is no empty manifold. -/
theorem not_isClosedOneMorphism_circleInterval_of_isEmpty
    (M : Unoriented.BordismB.ClosedManifold 1) [IsEmpty M.carrier] :
    ¬ PBordStrGamma.IsClosedOneMorphism (k := 1) circleInterval M := fun h => by
  obtain ⟨e⟩ := nonempty_diffeomorph isClosedOneMorphism_circleInterval h
  exact IsEmpty.false (e (1 : Circle))

/-- The 1-morphism with the intervals of the circle times an interval and no points. -/
noncomputable def emptyMorphism :
    ((((PBordStrGamma (EuclideanSpace ℝ (Fin (1 + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (1 + 1)))) (1 + 1) (1 + 1)).obj
          (1 : ℕ)).obj (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))))) _⦋0⦌ :=
  StableStrTuple.gamma (fun _ : Fin (1 + 1) => (0 : Fin (1 + 1))) circleInterval

/-- The 1-morphism with no points has no points. -/
theorem emptyMorphism_eq_empty : emptyMorphism.1.2 0 = ∅ :=
  Set.eq_empty_of_forall_notMem fun z hz => by
    obtain ⟨β, hβ, -⟩ := Set.mem_iUnion₂.1 hz
    exact absurd hβ.symm (Fin.succ_ne_zero 0)

/-- The 1-morphism with no points is not the circle. -/
theorem not_isClosedOneMorphism_emptyMorphism :
    ¬ PBordStrGamma.IsClosedOneMorphism (k := 1) emptyMorphism
      Unoriented.BordismB.circleManifold := by
  rintro ⟨⟨j, r, j', -, -, -, -, hr⟩, -⟩
  have h := Set.mem_range_self (f := j) (1 : Circle)
  rw [hr] at h
  obtain ⟨z, hz, -⟩ := h.1
  rw [emptyMorphism_eq_empty] at hz
  exact hz

/-! ### Invertible values at the tori -/

/-- An invertible theory has invertible values at the tori. -/
theorem hasInvertibleTorusValues_of_isInvertibleTheory
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
    {Z : (symmMonoidalFun (PBordStrGamma F E (1 + k) (1 + 1)) C).Obj}
    (h : symmMonoidalFun.IsInvertibleTheory Z) : PBordStrGamma.HasInvertibleTorusValues Z :=
  fun p _ _ _ => h.2 1 Nat.one_pos (by omega) p

/-- With values in a commutative monoid, which has only identity morphisms, every theory has
invertible values at the tori. -/
theorem hasInvertibleTorusValues_gammaConst (M : Type) [AddCommMonoid M]
    (Z : (symmMonoidalFun (PBordStrGamma F E (1 + k) (1 + 1))
      ((gammaConst (1 + 1)).obj (AddCommMonCat.of M))).Obj) :
    PBordStrGamma.HasInvertibleTorusValues Z :=
  fun _ _ _ _ => InvertibleTheorySanity.isInvertible_cellLine_gammaConst M 1 _

/-- Equivalent theories with a complete target have invertible values at the tori together. -/
theorem hasInvertibleTorusValues_of_isEquivalentObj
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
    (hC : IsCompleteNFoldSegal (C.obj (1 : ℕ)))
    {W Z : (symmMonoidalFun (PBordStrGamma F E (1 + k) (1 + 1)) C).Obj}
    (h : IsEquivalentObj
      (symmMonoidalFun (PBordStrGamma F E (1 + k) (1 + 1)) C) W Z)
    (hW : PBordStrGamma.HasInvertibleTorusValues W) :
    PBordStrGamma.HasInvertibleTorusValues Z := by
  intro p M hM hp
  have transfer : ∀ (L : SimplexCategory ⥤ (Fin (1 + 1) → SimplexCategory))
      (_ : L = NUpleSimplicialSpace.oneLine)
      (q : (((PBordStrGamma F E (1 + k) (1 + 1)).obj (1 : ℕ)).obj (op (L.obj ⦋1⦌))) _⦋0⦌),
      IsInvertible (L.op ⋙ C.obj (1 : ℕ)) ((symmMonoidalFun.evalAt C _ q).app (op ⦋0⦌) W) →
        IsInvertible (L.op ⋙ C.obj (1 : ℕ)) ((symmMonoidalFun.evalAt C _ q).app (op ⦋0⦌) Z) := by
    rintro L rfl q hq
    exact symmMonoidalFun.isInvertible_evalAt_of_isEquivalentObj hC h q hq
  refine transfer (Prod.sectL SimplexCategory (⦋0⦌ : SimplexCategory) ⋙
    cellIndexFunctor 1 (1 + 1)) ?_ p (hW p M hM hp)
  refine Functor.pi_ext _ _ fun i => ?_
  fin_cases i <;> rfl

/-- The identity theory of framed surfaces has not invertible values at the tori: the circle
is not an invertible 1-morphism. -/
theorem not_hasInvertibleTorusValues_id :
    ¬ PBordStrGamma.HasInvertibleTorusValues (k := 1)
      (symmMonoidalFun.ofNatTrans (𝟙 (PBordStrGamma (EuclideanSpace ℝ (Fin (1 + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (1 + 1)))) (1 + 1) (1 + 1)))) := by
  intro h
  have h' := h circleInterval Unoriented.BordismB.circleManifold ⟨circleTorus⟩
    isClosedOneMorphism_circleInterval
  rw [MonoidalFunSanity.evalAt_ofNatTrans_id] at h'
  refine not_isInvertible_cellLine_of_nonempty circleInterval ?_
    (edgeSource_eq_empty isClosedOneMorphism_circleInterval) h'
  obtain ⟨z, hz, -⟩ : circleMid 1 ∈ GraphInf.support (EuclideanSpace ℝ (Fin (1 + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (1 + 1)))) (circleInterval.1.2 0) := by
    obtain ⟨r, j', -, -, -, -, hr⟩ := isEmbeddedClosedManifold_circleInterval
    exact (hr.subset ⟨(1 : Circle), rfl⟩).1
  exact ⟨z, hz⟩

/-- Hence the identity theory of framed surfaces is not invertible. -/
theorem not_isInvertibleTheory_id :
    ¬ symmMonoidalFun.IsInvertibleTheory
      (symmMonoidalFun.ofNatTrans (𝟙 (PBordStrGamma (EuclideanSpace ℝ (Fin (1 + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (1 + 1)))) (1 + 1) (1 + 1)))) :=
  fun h => not_hasInvertibleTorusValues_id (hasInvertibleTorusValues_of_isInvertibleTheory (k := 1) h)

/-- Over every point `x` of `X` and in every dimension the torus has a structure that lies over
`x`, the framing of a Lie group carried there, and with it is a 1-morphism. -/
theorem exists_isClosedOneMorphism_torus_over {k : ℕ} (hF : Module.finrank ℝ F = 1 + k) (x : X) :
    ∃ (p : ((((PBordStrGamma F E (1 + k) (1 + 1)).obj (1 : ℕ)).obj
      (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))))) _⦋0⦌)
      (M : Unoriented.BordismB.ClosedManifold k),
      Nonempty (M.carrier ≃ₘ⟮𝓡 k, ModelWithCorners.pi fun _ : Fin k => 𝓡 1⟯ (Fin k → Circle)) ∧
        PBordStrGamma.IsClosedOneMorphism p M ∧ (p.1.2 0).Nonempty ∧
          ∀ z ∈ p.1.2 0, z.2.proj = x :=
  Torus.exists_isClosedOneMorphism_lieTorus hF x

/-- With invertible values at the tori a theory has an invertible value at some torus over each
point of `X`, so no component of `X` escapes. -/
theorem exists_isInvertible_torus_over {k : ℕ} (hF : Module.finrank ℝ F = 1 + k) (x : X)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
    {Z : (symmMonoidalFun (PBordStrGamma F E (1 + k) (1 + 1)) C).Obj}
    (hZ : PBordStrGamma.HasInvertibleTorusValues Z) :
    ∃ (p : ((((PBordStrGamma F E (1 + k) (1 + 1)).obj (1 : ℕ)).obj
      (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))))) _⦋0⦌),
      (p.1.2 0).Nonempty ∧ (∀ z ∈ p.1.2 0, z.2.proj = x) ∧
        IsInvertible ((C.obj (1 : ℕ)).cellLine 1)
          ((symmMonoidalFun.evalAt C _ p).app (op ⦋0⦌) Z) :=
  let ⟨p, M, hM, hp, hne, hx⟩ := exists_isClosedOneMorphism_torus_over hF x
  ⟨p, hne, hx, hZ p M hM hp⟩

/-- The torus is connected. -/
theorem preconnectedSpace_of_torus {M : Unoriented.BordismB.ClosedManifold k}
    (h : Nonempty (M.carrier ≃ₘ⟮𝓡 k, ModelWithCorners.pi fun _ : Fin k => 𝓡 1⟯ (Fin k → Circle))) :
    PreconnectedSpace M.carrier := by
  obtain ⟨e⟩ := h
  exact e.symm.toHomeomorph.surjective.denseRange.preconnectedSpace
    e.symm.toHomeomorph.continuous

/-- The theory of two colours has invertible values at the tori. -/
theorem hasInvertibleTorusValues_twoColourTrans (k : ℕ) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {E : Bool → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
    [VectorBundle ℝ F E] :
    PBordStrGamma.HasInvertibleTorusValues (k := k)
      (symmMonoidalFun.ofNatTrans (colourTrans F E (1 + k) Set.univ)) := by
  intro p M hM hp
  haveI := preconnectedSpace_of_torus hM
  rw [MonoidalFunSanity.evalAt_ofNatTrans]
  exact isInvertible_colours_of_connected p M hp

/-- Invertible values at the tori do not make the values at all closed manifolds invertible:
there are a theory with invertible values at the tori and two circles at which its value is not
invertible. -/
theorem exists_hasInvertibleTorusValues_not_at_all_closed :
    ∃ Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin (1 + 1)))
        (Bundle.Trivial Bool (EuclideanSpace ℝ (Fin (1 + 1)))) (1 + 1) (1 + 1))
        twoColourTarget).Obj,
      PBordStrGamma.HasInvertibleTorusValues (k := 1) Z ∧
        ∃ (p : ((((PBordStrGamma (EuclideanSpace ℝ (Fin (1 + 1)))
            (Bundle.Trivial Bool (EuclideanSpace ℝ (Fin (1 + 1)))) (1 + 1) (1 + 1)).obj
              (1 : ℕ)).obj (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))))) _⦋0⦌)
          (M : Unoriented.BordismB.ClosedManifold 1),
          PBordStrGamma.IsClosedOneMorphism p M ∧
            ¬ IsInvertible ((twoColourTarget.obj (1 : ℕ)).cellLine 1)
              ((symmMonoidalFun.evalAt twoColourTarget _ p).app (op ⦋0⦌) Z) := by
  refine ⟨_, hasInvertibleTorusValues_twoColourTrans 1, twoCircles, _,
    isClosedOneMorphism_twoCircles, ?_⟩
  rw [MonoidalFunSanity.evalAt_ofNatTrans]
  exact not_isInvertible_colours (Set.mem_univ true) twoCircles
    (fun y hy => (isClosedOneMorphism_twoCircles.2 y hy).1) fun c _ => exists_proj_twoCircles c

/-- A circle of one colour is the circle as a 1-morphism. -/
theorem isClosedOneMorphism_colouredCircle (c : Bool) :
    PBordStrGamma.IsClosedOneMorphism (k := 1) (colouredCircle c)
      Unoriented.BordismB.circleManifold := by
  obtain ⟨j, hj⟩ := exists_isEmbeddedClosedManifold_colouredCircle c
    (M := Unoriented.BordismB.circleManifold) (Diffeomorph.refl (𝓡 1) Circle ∞)
  exact ⟨⟨j, hj⟩, fun y hy => between_of_isEmbeddedClosedManifold (colouredCircle c) hj y hy⟩

/-- One structure on the torus with an invertible value is not enough: the theory of the colour
`true` has an invertible value at the circle coloured `false`. -/
theorem isInvertible_colourTrans_circle_false :
    IsInvertible ((twoColourTarget.obj (1 : ℕ)).cellLine 1)
      ((symmMonoidalFun.evalAt twoColourTarget _ (colouredCircle false)).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (colourTrans (EuclideanSpace ℝ (Fin (1 + 1)))
          (Bundle.Trivial Bool (EuclideanSpace ℝ (Fin (1 + 1)))) (1 + 1) {true}))) := by
  rw [MonoidalFunSanity.evalAt_ofNatTrans]
  exact isInvertible_colours (colouredCircle false) (Set.mem_singleton true)
    fun z hz => by simp [proj_colouredCircle false z hz]

/-- The theory of the colour `true` has not invertible values at the tori, one of two structures
on the circle having a value that is not invertible. -/
theorem not_hasInvertibleTorusValues_colourTrans :
    ¬ PBordStrGamma.HasInvertibleTorusValues (k := 1)
      (symmMonoidalFun.ofNatTrans (colourTrans (EuclideanSpace ℝ (Fin (1 + 1)))
        (Bundle.Trivial Bool (EuclideanSpace ℝ (Fin (1 + 1)))) (1 + 1) {true})) := by
  intro h
  have h' := h (colouredCircle true) Unoriented.BordismB.circleManifold ⟨circleTorus⟩
    (isClosedOneMorphism_colouredCircle true)
  rw [MonoidalFunSanity.evalAt_ofNatTrans] at h'
  refine not_isInvertible_colours (Set.mem_singleton true) (colouredCircle true)
    (fun y hy => ((isClosedOneMorphism_colouredCircle true).2 y hy).1) (fun c hc => ?_) h'
  obtain ⟨z, hz⟩ := exists_mem_colouredCircle true
  exact ⟨z, hz, (proj_colouredCircle true z hz).trans hc.symm⟩

/-- An invertible value at one structured torus is weaker than invertible values at the tori:
some theory has an invertible value at the circle with some structure and has not invertible
values at the tori. -/
theorem exists_invertible_at_one_torus_not_hasInvertibleTorusValues :
    ∃ Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin (1 + 1)))
        (Bundle.Trivial Bool (EuclideanSpace ℝ (Fin (1 + 1)))) (1 + 1) (1 + 1))
        twoColourTarget).Obj,
      (∃ (p : ((((PBordStrGamma (EuclideanSpace ℝ (Fin (1 + 1)))
            (Bundle.Trivial Bool (EuclideanSpace ℝ (Fin (1 + 1)))) (1 + 1) (1 + 1)).obj
              (1 : ℕ)).obj (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))))) _⦋0⦌)
          (M : Unoriented.BordismB.ClosedManifold 1),
          Nonempty (M.carrier ≃ₘ⟮𝓡 1, ModelWithCorners.pi fun _ : Fin 1 => 𝓡 1⟯
              (Fin 1 → Circle)) ∧
            PBordStrGamma.IsClosedOneMorphism p M ∧
              IsInvertible ((twoColourTarget.obj (1 : ℕ)).cellLine 1)
                ((symmMonoidalFun.evalAt twoColourTarget _ p).app (op ⦋0⦌) Z)) ∧
        ¬ PBordStrGamma.HasInvertibleTorusValues (k := 1) Z :=
  ⟨_, ⟨colouredCircle false, Unoriented.BordismB.circleManifold, ⟨circleTorus⟩,
    isClosedOneMorphism_colouredCircle false, isInvertible_colourTrans_circle_false⟩,
    not_hasInvertibleTorusValues_colourTrans⟩

end ClosedOneMorphismSanity

end HigherBord
