import Canon.DerivedGeometry.ClassicalStack
import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.DerivedGeometry.IndProper.ProductRestrictedPoints

/-!
# Countably many copies of an affine prestack

The prestack of countably many copies of an affine prestack, agreeing only over algebras with
trivial `π₀`, has a cover by affine opens: the copies.  When the algebra has a field as `π₀` the
copies have different points with values in that field, so finitely many affine opens do not
cover.

## Main results

* `DerivedGeometry.AffineOpenCopies.exists_affineOpen_edge`: the copies cover.
* `DerivedGeometry.AffineOpenCopies.not_hasFiniteAffineOpenCover_copiesPrestack`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet

noncomputable section

namespace DerivedGeometry.AffineOpenCopies

variable {k : Type u} [CommRing k]

/-- A natural number over every nontrivial algebra, and nothing to choose over a trivial one. -/
def indices (k : Type u) [CommRing k] : CommAlgCat.{u} k ⥤ Type u where
  obj R := PLift (Nontrivial R) → ULift.{u} ℕ
  map f := ↾fun s h => s ⟨@RingHom.domain_nontrivial _ _ _ _ f.hom.toRingHom h.down⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The index `n` over every algebra. -/
def constIndex (n : ℕ) : CommAlgCat.{u} k ⥤ (indices k).Elements where
  obj R := ⟨R, fun _ => ⟨n⟩⟩
  map f := CategoryOfElements.homMk _ _ f rfl

variable (A : (animatedAlgebras k) _⦋0⦌)

/-- The points of the copies: a point of the affine prestack with an index over its `π₀`. -/
abbrev copiesPoints :=
  fibreProduct (ClassicalPrestack.ofFunctor (indices k)).pointsProjection
    ((Prestack.Spec A).proj ≫ animatedAlgebras.piZero k)

/-- Countably many copies of the affine prestack of `A`, agreeing over trivial algebras. -/
def copiesPrestack : Prestack k :=
  ⟨Over.mk ((copiesPoints A).ι ≫ snd _ _ ≫ (Prestack.Spec A).proj), by
    have h : SSet.leftFibrations ((copiesPoints A).ι ≫ snd _ _) :=
      MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
        (isPullback_fibreProduct _ _)
        (ClassicalPrestack.ofFunctor (indices k)).leftFibrations_pointsProjection
    exact MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp ((copiesPoints A).ι ≫ snd _ _)
      (Prestack.Spec A).proj h (Prestack.Spec A).property⟩

/-- A point with its algebra and index. -/
abbrev element (x : (copiesPrestack A).points _⦋0⦌) : (indices k).Elements :=
  nerveEquiv x.1.1

/-- The algebra of the element of a point is its `π₀`. -/
theorem element_fst (x : (copiesPrestack A).points _⦋0⦌) :
    (element A x).1 = pointRing (animatedAlgebras.piZero k) (copiesPrestack A).proj x :=
  congrArg nerveEquiv x.2

/-- The points of the copy `n`. -/
def copySet (n : ℕ) : Set ((copiesPrestack A).points _⦋0⦌) :=
  {x | ∀ h, ((element A x).2 h).down = n}

/-- An edge keeps the index. -/
theorem index_eq_of_edge {x y : (copiesPrestack A).points _⦋0⦌} (e : Edge x y)
    (h : PLift (Nontrivial (element A y).1)) :
    ∃ h', (element A y).2 h = (element A x).2 h' := by
  let f : element A x ⟶ element A y :=
    nerve.homEquiv (e.map ((copiesPoints A).ι ≫ fst _ _))
  exact ⟨⟨@RingHom.domain_nontrivial _ _ _ _ f.val.hom.toRingHom h.down⟩,
    (congrFun f.property h).symm⟩

/-- Each copy is a Zariski open: everything over a point of it, nothing nonzero over the others. -/
theorem isZariskiOpen_copySet (n : ℕ) :
    IsZariskiOpen (animatedAlgebras.piZero k) (copiesPrestack A).proj (copySet A n) := by
  intro x
  by_cases hx : x ∈ copySet A n
  · refine ⟨⊤, fun y e => ⟨fun _ _ _ => trivial, fun _ h => ?_⟩⟩
    obtain ⟨h', heq⟩ := index_eq_of_edge A e h
    exact (congrArg ULift.down heq).trans (hx h')
  · refine ⟨⊥, fun y e => ⟨fun hy => ?_, fun hW h => ?_⟩⟩
    · rintro _ ⟨q, rfl⟩
      refine absurd (fun h' => ?_) hx
      have hy' : Nontrivial (element A y).1 :=
        (element_fst A y).symm ▸ q.nontrivial
      obtain ⟨h'', heq⟩ := index_eq_of_edge A e ⟨hy'⟩
      rw [Subsingleton.elim h' h'']
      exact (congrArg ULift.down heq).symm.trans (hy ⟨hy'⟩)
    · have : Nontrivial (pointRing (animatedAlgebras.piZero k) (copiesPrestack A).proj y) :=
        element_fst A y ▸ h.down
      obtain ⟨q⟩ := (inferInstance : Nonempty (PrimeSpectrum
        (pointRing (animatedAlgebras.piZero k) (copiesPrestack A).proj y)))
      exact (hW ⟨q, rfl⟩).elim

/-- The inclusion of the affine prestack as the copy `n`. -/
def copyMap (n : ℕ) : (Prestack.Spec A).points ⟶ (copiesPrestack A).points :=
  SSet.Subcomplex.lift
    (lift ((Prestack.Spec A).proj ≫ animatedAlgebras.piZero k ≫ nerveMap (constIndex n)) (𝟙 _))
    (by rintro d _ ⟨x, rfl⟩; rfl)

/-- Its image lies in the copy. -/
theorem copyMap_mem (n : ℕ) {d : SimplexCategoryᵒᵖ} (a : (Prestack.Spec A).points.obj d) :
    (copyMap A n).app d a ∈
      (InfinityCat.fullSubcomplex (copiesPrestack A).points (copySet A n)).obj d := fun v => by
  rw [← NatTrans.naturality_apply]
  exact fun _ => rfl

/-- A simplex of the copy is the image of its projection. -/
theorem copyMap_snd (n : ℕ) {d : SimplexCategoryᵒᵖ} {x : (copiesPrestack A).points.obj d}
    (hx : x ∈ (InfinityCat.fullSubcomplex (copiesPrestack A).points (copySet A n)).obj d) :
    (copyMap A n).app d x.1.2 = x := by
  refine Subtype.ext (Prod.ext (InfinityCat.elementsChain_ext _ _ x.2.symm ?_) rfl)
  have h₀ : ((copiesPrestack A).points.map (SimplexCategory.const ⦋0⦌ d.unop 0).op x) ∈
      copySet A n := hx _
  refine Functor.Elements.ext _ _
    (congrArg (fun c : ComposableArrows (CommAlgCat.{u} k) _ => c.obj 0) x.2.symm) ?_
  exact funext fun h => ULift.ext _ _ (h₀ h).symm

/-- The point of the copy `n` at the algebra itself. -/
abbrev copyPoint (n : ℕ) : (copiesPrestack A).points _⦋0⦌ :=
  (copyMap A n).app _ (Prestack.Spec.identityPoint A)

/-- Each copy is affine. -/
theorem isStronglyInitial_copyPoint (n : ℕ) :
    InfinityCat.IsStronglyInitial
      (X := (InfinityCat.fullSubcomplex (copiesPrestack A).points (copySet A n) : SSet.{u + 1}))
      ⟨copyPoint A n, copyMap_mem A n _⟩ := by
  intro m σ hσ
  let q := (InfinityCat.fullSubcomplex (copiesPrestack A).points (copySet A n)).ι ≫
    (copiesPoints A).ι ≫ snd _ _
  obtain ⟨τ, hτ⟩ := AffineOpenPoints.isStronglyInitial_identityPoint A m (σ ≫ q)
    (congrArg (fun z => z.1.1.2) hσ)
  refine ⟨Subcomplex.lift (τ ≫ copyMap A n) ?_, ?_⟩
  · rintro d _ ⟨a, rfl⟩
    exact copyMap_mem A n _
  · have hq : q ≫ copyMap A n =
        (InfinityCat.fullSubcomplex (copiesPrestack A).points (copySet A n)).ι :=
      NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun a => copyMap_snd A n a.2)
    refine (cancel_mono (InfinityCat.fullSubcomplex (copiesPrestack A).points (copySet A n)).ι).1 ?_
    exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ copyMap A n) hτ).trans ((Category.assoc _ _ _).trans (congrArg (σ ≫ ·) hq))))

/-- The copies cover. -/
theorem exists_affineOpen_edge (x : (copiesPrestack A).points _⦋0⦌)
    (hx : IsField (pointRing (animatedAlgebras.piZero k) (copiesPrestack A).proj x)) :
    ∃ y, Prestack.IsAffineOpenPoint (copiesPrestack A) y ∧ Nonempty (Edge y x) := by
  have := hx.nontrivial
  have hx' : Nontrivial (element A x).1 := (element_fst A x).symm ▸ this
  obtain ⟨n, hn⟩ : ∃ n, x ∈ copySet A n := ⟨_, fun h => rfl (a := ((element A x).2 ⟨hx'⟩).down)⟩
  refine ⟨copyPoint A n, ⟨copySet A n, isZariskiOpen_copySet A n, copyMap_mem A n _,
    isStronglyInitial_copyPoint A n⟩, ?_⟩
  obtain ⟨e⟩ := (isStronglyInitial_copyPoint A n).nonempty_edge
    ⟨x, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hn⟩
  exact ⟨e.map (InfinityCat.fullSubcomplex (copiesPrestack A).points (copySet A n)).ι⟩

/-- When `π₀ A` is a field, finitely many affine opens do not cover: each meets one copy. -/
theorem not_hasFiniteAffineOpenCover_copiesPrestack
    (hA : IsField (pointRing (animatedAlgebras.piZero k) (Prestack.Spec A).proj
      (Prestack.Spec.identityPoint A))) :
    ¬ HasFiniteAffineOpenCover (animatedAlgebras.piZero k) (copiesPrestack A).proj := by
  rintro ⟨N, P, hP, hcov⟩
  choose i hi using fun m => hcov (copyPoint A m) hA
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, i a = i b ∧ a ≠ b := by
    simpa [Function.Injective] using not_injective_infinite_finite i
  obtain ⟨y, hy⟩ := (hP (i a)).2
  have hedge : ∀ m, copyPoint A m ∈ P (i a) → Nonempty (Edge y.1 (copyPoint A m)) := fun m hm =>
    (hy.nonempty_edge ⟨_, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hm⟩).map
      fun e => e.map (InfinityCat.fullSubcomplex (copiesPrestack A).points (P (i a))).ι
  obtain ⟨ea⟩ := hedge a (hi a)
  obtain ⟨eb⟩ := hedge b (hab ▸ hi b)
  have h : ∀ m, PLift (Nontrivial (element A (copyPoint A m)).1) := fun m =>
    ⟨(element_fst A (copyPoint A m)).symm ▸ hA.nontrivial⟩
  obtain ⟨ha, hea⟩ := index_eq_of_edge A ea (h a)
  obtain ⟨hb, heb⟩ := index_eq_of_edge A eb (h b)
  exact hne (congrArg ULift.down
    (hea.trans ((congrArg (element A y.1).2 (Subsingleton.elim ha hb)).trans heb.symm)))

end DerivedGeometry.AffineOpenCopies

end
