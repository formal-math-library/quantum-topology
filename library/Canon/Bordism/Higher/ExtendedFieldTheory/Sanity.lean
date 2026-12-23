import Canon.Bordism.Higher.ExtendedFieldTheory
import Canon.Bordism.Higher.CobordismCategory.Sanity
import Canon.Bordism.Higher.ForgetFraming.Sanity
import Canon.Bordism.Higher.StructuredFieldTheory.Sanity
import Canon.HigherCat.Gamma.Sanity
import Canon.Lemmas.Bordism.Higher.PointCountTheory
import Canon.Lemmas.Bordism.Higher.StrLabel
import Mathlib.Data.ENat.Basic
import Canon.Lemmas.HigherCat.GammaMonoidComplete

/-!
# Tests for extended field theories

* A commutative monoid, with only identity morphisms, is a symmetric monoidal n-category. Two
  points, with no sum, are none, and nor is a symmetric monoidal 1-fold Segal space that is not
  complete.
* Every term of `Cob_n(n)` has the trivial theory in every commutative monoid. A theory restricts
  to a theory on the oriented bordisms with the same values, so it is `0` at the empty manifold
  and additive under disjoint union; none takes the value `1` everywhere.
* In dimension zero the theory that counts points has the value `1` at both signed points and `0`
  at the empty manifold.
* Orientations are seen: in dimension zero a theory with values in `ℕ∞` has the value `⊤` at the
  positive point and `0` at the negative one.
* Composed with the forgetful functor a theory is a framed theory, whose value at the framed
  point is the value at the positively oriented point.
-/

namespace HigherBord

namespace ExtendedFieldTheorySanity

universe u

open CategoryTheory Opposite Simplicial Bundle HigherCat NUpleSimplicialSpace

/-! ### Symmetric monoidal n-categories -/

/-- A commutative monoid is a symmetric monoidal n-category with only identity morphisms. -/
theorem isSymmMonoidalNCategory_gammaConst (n : ℕ) (M : Type u) [AddCommMonoid M] :
    IsSymmMonoidalNCategory ((gammaConst n).obj (AddCommMonCat.of M)) :=
  ⟨(isSymmetricMonoidalComplete_gammaConst n M).1,
    fun m => isNCategory_const_discrete n (Fin (show ℕ from m) → M)⟩

/-- Two points in every value are no symmetric monoidal n-category: they have no unit. -/
theorem not_isSymmMonoidalNCategory_const_bool (n : ℕ) :
    ¬ IsSymmMonoidalNCategory
      ((Functor.const SegalGamma).obj (NUpleSimplicialSpace.const n (discrete.obj Bool))) :=
  fun h => Bool.false_ne_true (((isSymmetricMonoidal_comp_const_iff n
    ((Functor.const SegalGamma).obj Bool)).1 h.1 0).1
      (funext fun β : Fin 0 => β.elim0))

/-- A preordered commutative monoid with two different elements that are related in both
directions gives a symmetric monoidal 1-fold Segal space that is no symmetric monoidal category:
it is not complete. -/
theorem not_isSymmMonoidalNCategory_orderedGamma {M : Type} [CommMonoid M] [Preorder M]
    [MulLeftMono M] {x y : M} (hxy : x ≤ y) (hyx : y ≤ x) (hne : x ≠ y) :
    ¬ IsSymmMonoidalNCategory (orderedGamma M) := fun h =>
  not_isCompleteNFoldSegal_orderedGamma_obj_one _ hxy hyx hne (h.2 (1 : ℕ)).isInftyNCategory

/-- The integers with any two of them related give no symmetric monoidal category. -/
theorem not_isSymmMonoidalNCategory_chaoticInt :
    ¬ IsSymmMonoidalNCategory (orderedGamma ChaoticInt) :=
  not_isSymmMonoidalNCategory_orderedGamma (x := Multiplicative.ofAdd (0 : ℤ))
    (y := Multiplicative.ofAdd (1 : ℤ)) trivial trivial
    (fun h => absurd (Multiplicative.ofAdd.injective h) (by decide))

/-! ### Theories -/

/-- The lift of a `Γ`-object to its own universe, as a map. -/
def toLift {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) : A ⟶ gammaULift.{0} A where
  app _ := { app := fun _ => { app := fun _ => ↾ULift.up } }

/-- The map back from the lift. -/
def fromLift {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) : gammaULift.{0} A ⟶ A where
  app _ := { app := fun _ => { app := fun _ => ↾ULift.down } }

/-- The map of `Γ`-objects to a commutative monoid with all components zero. -/
def zeroTo {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (M : Type u) [AddCommMonoid M] :
    A ⟶ (gammaConst n).obj (AddCommMonCat.of M) where
  app m :=
    { app := fun K =>
        { app := fun q => ↾fun _ => (fun _ => 0 : Fin m → M)
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  naturality m m' f := by
    ext K q x
    funext j
    change (0 : M) = gammaPush f.hom.toFun (fun _ => (0 : M)) j
    simp [gammaPush]

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] {hE : IsOrientationBundle n E}
  {T : Cob hE n}

section Restriction

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {hC : IsSymmMonoidalNCategory C}

/-- A theory restricts to the oriented bordisms. -/
noncomputable def restrict (Z : ExtendedFieldTheory T hC) : StructuredFieldTheory n E C :=
  objMap (symmMonoidalFun.precomp (T.incl ≫ toLift T.obj) C) Z

/-- The restriction has the values of the theory. -/
theorem value_restrict (Z : ExtendedFieldTheory T hC) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (p : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)).obj K) _⦋0⦌) :
    (restrict Z).value K p = Z.value K p :=
  congrArg (fun g => g.app (op ⦋0⦌) Z) (MonoidalFunSanity.precomp_evalAt (T.incl ≫ toLift T.obj) K p)

/-- A theory composed with the forgetful functor is a framed theory, whose value at a framed
bordism is the value at that bordism with the orientation of its framing; at the framed point it
is the value at the positively oriented point. -/
theorem exists_framed {Q : Type} [TopologicalSpace Q]
    [MulAction (Matrix.rotationGroup n) Q] {pr : Q → X}
    {φ : Q → (orthonormalFrameBundle n E).TotalSpace}
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) (q : Q)
    (Z : ExtendedFieldTheory T hC) :
    ∃ W : SymmMonoidalFunctor (PBordFrGamma n n) C,
      (∀ K p, (symmMonoidalFun.evalAt C K p).app (op ⦋0⦌) W =
        Z.value K ((((PBordFrGamma.forgetFraming hφ q n).app (1 : ℕ)).app K).app (op ⦋0⦌) p)) ∧
      (symmMonoidalFun.evalAt C (op (zeroIndex n)) (PBordFrGamma.point n)).app (op ⦋0⦌) W =
        Z.value (op (zeroIndex n))
          (PBordStrGamma.point (OrthonormalFrameB.proj (φ q)) (OrthonormalFrameB.basis (φ q))) := by
  refine ⟨objMap (symmMonoidalFun.precomp (PBordFrGamma.forgetFraming hφ q n ≫ T.incl ≫ toLift T.obj) C) Z,
    fun K p => congrArg (fun g => g.app (op ⦋0⦌) Z)
      (MonoidalFunSanity.precomp_evalAt (PBordFrGamma.forgetFraming hφ q n ≫ T.incl ≫ toLift T.obj) K p), ?_⟩
  refine (congrArg (fun g => g.app (op ⦋0⦌) Z) (MonoidalFunSanity.precomp_evalAt
    (PBordFrGamma.forgetFraming hφ q n ≫ T.incl ≫ toLift T.obj) (op (zeroIndex n)) (PBordFrGamma.point n))).trans ?_
  exact congrArg (Z.value _) (ForgetFramingSanity.forgetFraming_forget_and_point hφ q).2

end Restriction

/-- The trivial theory: every commutative monoid receives a theory on every term, with all
values zero. -/
theorem exists_value_zero (T : Cob hE n) (M : Type u) [AddCommMonoid M] :
    ∃ Z : ExtendedFieldTheory T (isSymmMonoidalNCategory_gammaConst n M),
      ∀ K p, gammaConst.toElement (Z.value K p) = 0 :=
  ⟨symmMonoidalFun.ofNatTrans (zeroTo (gammaULift.{u} T.obj) M), fun K _ =>
    congrArg gammaConst.toElement
      (MonoidalFunSanity.evalAt_ofNatTrans (zeroTo (gammaULift.{u} T.obj) M) K _)⟩

variable {M : Type} [AddCommMonoid M]

/-- The value at the empty manifold is the unit. -/
theorem value_empty (Z : ExtendedFieldTheory T (isSymmMonoidalNCategory_gammaConst n M)) :
    gammaConst.toElement (Z.value (op (zeroIndex n))
      (PBordStrGamma.emptyObj (EuclideanSpace ℝ (Fin n)) E n n)) = 0 := by
  rw [← value_restrict]
  exact StructuredFieldTheorySanity.value_empty (restrict Z)

/-- A theory turns the disjoint union into the sum. -/
theorem value_union (Z : ExtendedFieldTheory T (isSymmMonoidalNCategory_gammaConst n M))
    (K : (Fin n → SimplexCategory)ᵒᵖ)
    (p : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (2 : ℕ)).obj K) _⦋0⦌) :
    gammaConst.toElement (Z.value K
        ((((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).map SegalGamma.fold).app K).app
          (op ⦋0⦌) p)) =
      gammaConst.toElement (Z.value K
        ((((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).map
          (SegalGamma.segalMorphism 2 0)).app K).app (op ⦋0⦌) p)) +
      gammaConst.toElement (Z.value K
        ((((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).map
          (SegalGamma.segalMorphism 2 1)).app K).app (op ⦋0⦌) p)) := by
  rw [← value_restrict, ← value_restrict, ← value_restrict]
  exact StructuredFieldTheorySanity.value_union (restrict Z) K p

/-- No theory takes the value `1` at every bordism. -/
theorem not_exists_value_one :
    ¬ ∃ Z : ExtendedFieldTheory T (isSymmMonoidalNCategory_gammaConst n ℕ),
      ∀ K p, gammaConst.toElement (Z.value K p) = 1 :=
  fun ⟨Z, h⟩ => absurd ((h _ _).symm.trans (value_empty Z)) one_ne_zero

/-! ### Dimension zero: counting points -/

section Points

variable {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 0)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 0)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 0)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 0)) E]

/-- The map that counts points, on the path components of the spaces of signed points. -/
noncomputable def countOnTerm (hE : IsOrientationBundle 0 E) (c : M) :
    (CobSanity.zeroTerm hE).obj ⟶ (gammaConst 0).obj (AddCommMonCat.of M) where
  app m :=
    { app := fun _ => discrete.map (↾discreteHomEquiv
        (((PBordStrGamma.countTrans (EuclideanSpace ℝ (Fin 0)) E c).app m).app
          (op (zeroIndex 0))))
      naturality := fun _ _ _ => rfl }
  naturality m m' f := by
    ext K L a
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective (a : SSet.π₀ _)
    exact congrArg (fun g => g.app (op ⦋0⦌) x) (congrArg (fun g => g.app (op (zeroIndex 0)))
      ((PBordStrGamma.countTrans (EuclideanSpace ℝ (Fin 0)) E c).naturality f))

/-- The theory that counts points: in dimension zero a term has, for every element `c` of a
commutative monoid, a theory with the value `c` at every signed point. -/
theorem exists_value_point (hE : IsOrientationBundle 0 E) (c : M) :
    ∃ Z : ExtendedFieldTheory (CobSanity.zeroTerm hE) (isSymmMonoidalNCategory_gammaConst 0 M),
      ∀ (x : X) (b : OrthonormalBasis (Fin 0) ℝ (E x)),
        gammaConst.toElement (Z.value (op (zeroIndex 0)) (PBordStrGamma.point x b)) = c := by
  refine ⟨symmMonoidalFun.ofNatTrans (fromLift _ ≫ countOnTerm hE c), fun x b => ?_⟩
  refine (congrArg gammaConst.toElement
    (MonoidalFunSanity.evalAt_ofNatTrans (fromLift _ ≫ countOnTerm hE c) _ _)).trans ?_
  have he : (Quiver.Hom.op (fun i => i.elim0 : zeroIndex 0 ⟶ zeroIndex 0)) =
      𝟙 (op (zeroIndex 0)) := Quiver.Hom.unop_inj (funext fun i => i.elim0)
  dsimp [CobSanity.zeroTerm, CobSanity.toComponents, countOnTerm]
  rw [he, CategoryTheory.Functor.map_id]
  refine Eq.trans (congrArg (fun z => gammaConst.toElement (discreteHomEquiv
    (((PBordStrGamma.countTrans (EuclideanSpace ℝ (Fin 0)) E c).app (1 : ℕ)).app
      (op (zeroIndex 0))) z))
    (congrFun (discreteHomEquiv.right_inv id) (SSet.π₀.mk (PBordStrGamma.point x b)))) ?_
  show (GraphInf.vertexPoints ((PBordStrGamma.point x b).1.2 0)).ncard • c = c
  have h : GraphInf.vertexPoints ((PBordStrGamma.point x b).1.2 0) =
      {((0 : ℕ → ℝ), fun i => i.elim0, ExtSimplex.vertex 0)} := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      obtain ⟨h1, -⟩ := (PBordStrGamma.mem_point_graph x b z).1 hz
      exact Prod.ext h1 (Prod.ext (Subsingleton.elim _ _) hy)
    · rintro rfl
      exact ⟨⟨((((0 : ℕ → ℝ), fun i => i.elim0, ExtSimplex.vertex 0), (0, 0)), ⟨x, 0⟩),
        (PBordStrGamma.mem_point_graph x b _).2 ⟨rfl, fun i => i.elim0, rfl, by simp⟩, rfl⟩, rfl⟩
  rw [h, Set.ncard_singleton, one_smul]

/-- Signed points: some term of `Cob_0(0)` has a theory in the natural numbers with the value
`1` at the positive and at the negative point and `0` at the empty manifold. -/
theorem exists_value_signed_points :
    ∃ (hB : IsOrientationBundle 0 (Bundle.Trivial Bool (EuclideanSpace ℝ (Fin 0))))
      (T : Cob hB 0) (Z : ExtendedFieldTheory T (isSymmMonoidalNCategory_gammaConst 0 ℕ)),
      (∀ s : Bool, gammaConst.toElement (Z.value (op (zeroIndex 0))
        (PBordStrGamma.point s (EuclideanSpace.basisFun (Fin 0) ℝ))) = 1) ∧
      gammaConst.toElement (Z.value (op (zeroIndex 0))
        (PBordStrGamma.emptyObj (EuclideanSpace ℝ (Fin 0))
          (Bundle.Trivial Bool (EuclideanSpace ℝ (Fin 0))) 0 0)) = 0 := by
  obtain ⟨Z, hZ⟩ := exists_value_point CobSanity.isOrientationBundle_zero (1 : ℕ)
  exact ⟨_, _, Z, fun s => hZ s _, value_empty Z⟩

open Classical in
/-- The theory that sees labels, on the bordisms: for an open and closed set `U` of the base an
entry goes to `⊤` when it has a point with label in `U`, and to `0` otherwise. -/
noncomputable def labelTrans {U : Set X} (hU : IsClopen U) :
    PBordStrGamma (EuclideanSpace ℝ (Fin 0)) E 0 0 ⟶ (gammaConst 0).obj (AddCommMonCat.of ℕ∞) :=
  { app := fun m =>
      { app := fun K =>
          { app := fun L => ↾fun p : StableStrTuple (EuclideanSpace ℝ (Fin 0)) E 0 0 m
                (fun i => (K.unop i).len) L.unop.len =>
              fun β => if ∃ z ∈ p.1.2 β, z.2.proj ∈ U then (⊤ : ℕ∞) else 0
            naturality := fun L L' f => by
              ext p
              funext β
              exact if_congr (PBordStrGamma.exists_proj_mem_map_iff hU β f p) rfl rfl }
        naturality := fun K K' g => by
          ext L p
          funext β
          exact if_congr ⟨fun ⟨z, hz, h⟩ => ⟨z, hz.1, h⟩,
            fun ⟨z, hz, h⟩ => ⟨z, ⟨hz, fun i => i.elim0⟩, h⟩⟩ rfl rfl }
    naturality := fun m m' f => by
      ext K L (p : StableStrTuple (EuclideanSpace ℝ (Fin 0)) E 0 0 m
        (fun i => (K.unop i).len) L.unop.len)
      funext j
      change (if ∃ z ∈ (p.gamma f.hom.toFun).1.2 j, z.2.proj ∈ U then (⊤ : ℕ∞) else 0) =
        gammaPush f.hom.toFun (fun β => if ∃ z ∈ p.1.2 β, z.2.proj ∈ U then (⊤ : ℕ∞) else 0) j
      have hmem : ∀ z, z ∈ (p.gamma f.hom.toFun).1.2 j ↔
          ∃ β : Fin m, f.hom.toFun β.succ = j.succ ∧ z ∈ p.1.2 β := fun z => by
        simp [StableStrTuple.gamma]
      by_cases h : ∃ z ∈ (p.gamma f.hom.toFun).1.2 j, z.2.proj ∈ U
      · obtain ⟨z, hz, hzU⟩ := h
        obtain ⟨β, hβ, hzβ⟩ := (hmem z).1 hz
        rw [if_pos ⟨z, hz, hzU⟩]
        refine (top_le_iff.1 (le_trans ?_ (Finset.single_le_sum
          (fun _ _ => zero_le) (Finset.mem_univ β)))).symm
        exact ((if_pos hβ).trans (if_pos ⟨z, hzβ, hzU⟩)).ge
      · rw [if_neg h]
        refine (Finset.sum_eq_zero fun β _ => ?_).symm
        by_cases h1 : f.hom.toFun β.succ = j.succ
        · refine (if_pos h1).trans ?_
          exact if_neg fun ⟨z, hz, hzU⟩ => h ⟨z, (hmem z).2 ⟨β, h1, hz⟩, hzU⟩
        · exact if_neg h1 }

/-- The map that sees labels, on the path components of the spaces of signed points. -/
noncomputable def labelOnTerm (hE : IsOrientationBundle 0 E) {U : Set X} (hU : IsClopen U) :
    (CobSanity.zeroTerm hE).obj ⟶ (gammaConst 0).obj (AddCommMonCat.of ℕ∞) where
  app m :=
    { app := fun _ => discrete.map (↾discreteHomEquiv
        (((labelTrans (E := E) hU).app m).app (op (zeroIndex 0))))
      naturality := fun _ _ _ => rfl }
  naturality m m' f := by
    ext K L a
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective (a : SSet.π₀ _)
    exact congrArg (fun g => g.app (op ⦋0⦌) x) (congrArg (fun g => g.app (op (zeroIndex 0)))
      ((labelTrans (E := E) hU).naturality f))

open Classical in
/-- The theory that sees labels: for an open and closed set `U` of the base a term has a theory
with the value `⊤` at the points with label in `U` and `0` at the others. -/
theorem exists_value_label (hE : IsOrientationBundle 0 E) {U : Set X} (hU : IsClopen U) :
    ∃ Z : ExtendedFieldTheory (CobSanity.zeroTerm hE) (isSymmMonoidalNCategory_gammaConst 0 ℕ∞),
      ∀ (x : X) (b : OrthonormalBasis (Fin 0) ℝ (E x)),
        gammaConst.toElement (Z.value (op (zeroIndex 0)) (PBordStrGamma.point x b)) =
          if x ∈ U then ⊤ else 0 := by
  refine ⟨symmMonoidalFun.ofNatTrans (fromLift _ ≫ labelOnTerm hE hU), fun x b => ?_⟩
  refine (congrArg gammaConst.toElement
    (MonoidalFunSanity.evalAt_ofNatTrans (fromLift _ ≫ labelOnTerm hE hU) _ _)).trans ?_
  have he : (Quiver.Hom.op (fun i => i.elim0 : zeroIndex 0 ⟶ zeroIndex 0)) =
      𝟙 (op (zeroIndex 0)) := Quiver.Hom.unop_inj (funext fun i => i.elim0)
  dsimp [CobSanity.zeroTerm, CobSanity.toComponents, labelOnTerm]
  rw [he, CategoryTheory.Functor.map_id]
  refine Eq.trans (congrArg (fun z => gammaConst.toElement (discreteHomEquiv
    (((labelTrans (E := E) hU).app (1 : ℕ)).app (op (zeroIndex 0))) z))
    (congrFun (discreteHomEquiv.right_inv id) (SSet.π₀.mk (PBordStrGamma.point x b)))) ?_
  show (if ∃ z ∈ (PBordStrGamma.point x b).1.2 0, z.2.proj ∈ U then (⊤ : ℕ∞) else 0) = _
  refine if_congr ⟨fun ⟨z, hz, hzs⟩ => ?_, fun h => ?_⟩ rfl rfl
  · obtain ⟨-, -, -, h⟩ := (PBordStrGamma.mem_point_graph x b z).1 hz
    rw [h] at hzs
    exact hzs
  · exact ⟨((((0 : ℕ → ℝ), fun i => i.elim0, ExtSimplex.vertex 0), (0, 0)), ⟨x, 0⟩),
      (PBordStrGamma.mem_point_graph x b _).2 ⟨rfl, fun i => i.elim0, rfl, by simp⟩, h⟩

/-- Orientations are seen: some term of `Cob_0(0)` has a theory with the value `⊤` at the
positive point and `0` at the negative one. -/
theorem exists_value_sign :
    ∃ (hB : IsOrientationBundle 0 (Bundle.Trivial Bool (EuclideanSpace ℝ (Fin 0))))
      (T : Cob hB 0) (Z : ExtendedFieldTheory T (isSymmMonoidalNCategory_gammaConst 0 ℕ∞)),
      gammaConst.toElement (Z.value (op (zeroIndex 0))
        (PBordStrGamma.point true (EuclideanSpace.basisFun (Fin 0) ℝ))) = ⊤ ∧
      gammaConst.toElement (Z.value (op (zeroIndex 0))
        (PBordStrGamma.point false (EuclideanSpace.basisFun (Fin 0) ℝ))) = 0 := by
  obtain ⟨Z, hZ⟩ := exists_value_label CobSanity.isOrientationBundle_zero
    (isClopen_discrete ({true} : Set Bool))
  exact ⟨_, _, Z, (hZ true _).trans (if_pos rfl), (hZ false _).trans (if_neg Bool.false_ne_true)⟩

end Points

end ExtendedFieldTheorySanity

end HigherBord
