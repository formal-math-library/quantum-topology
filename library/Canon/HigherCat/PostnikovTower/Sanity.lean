import Canon.HigherCat.FunctorCategory
import Canon.HigherCat.InftyCategory.Sanity
import Canon.HigherCat.PostnikovTower
import Canon.HigherCat.PostnikovTower.Witnesses.Products
import Canon.HigherCat.WeakEquivalence.Sanity
import Canon.HigherCat.ZeroTruncated.Sanity
import Canon.Lemmas.HigherCat.AlgUpleNerve
import Canon.Lemmas.HigherCat.BoundaryFilling
import Canon.Lemmas.HigherCat.BoundaryFillingInvariance
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.CoherentNatZero
import Canon.Lemmas.HigherCat.ConstDiscreteHom
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.Lemmas.HigherCat.LoopsGroupNerve
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.HigherCat.NerveNotDiscrete
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.PathHom
import Canon.Lemmas.HigherCat.SuspensionComplete

/-!
# Tests for truncations and Postnikov towers

* A set is j-truncated for every `j`, the nerve of a non-trivial group is a Kan complex that is
  1-truncated and not 0-truncated, and a j-truncated space is (j+1)-truncated. The same holds for
  the `(n + j, n)`-categories: a set, as a constant diagram, is one; being one is invariant under
  isomorphism and grows with `j`.
* The suspension of the nerve of a non-trivial group, whose endomorphisms are trivial, has
  cells above dimension `1`, and the nerve of two isomorphic objects, with discrete spaces of
  arrows, is no `(1, 1)`-category, not being complete.
* The identity is a truncation exactly for the `(n + j, n)`-categories, and such a category is
  its own Postnikov tower. The map from two points to one point is no truncation.
* In a Postnikov tower the stages are truncations of each other.
* Weakly equivalent Kan complexes are truncated together. The constant diagram on the nerve of a
  group is a `(1, 1)`-category whose space of objects is not 0-truncated. For a space the
  0-truncation is the set of path components, so the point is the 0-truncation of the nerve of a
  group, and the Postnikov tower of the nerve of a non-trivial group is the point followed by the
  nerve itself.
* The suspension of a space is a `(1 + j, 1)`-category exactly when the space is j-truncated.
* Every functor to an `(n + j, n)`-category factors through the truncation, in a way that is unique
  up to isomorphism, so two truncations are equivalent.
* The spaces of functors in the definition form the functor category, and composition with a
  truncation `C ⟶ D` is an equivalence from `Fun(D, E)` to `Fun(C, E)` for every
  `(n + j, n)`-category `E`.
-/

namespace HigherCat

namespace PostnikovTowerSanity

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory NUpleSimplicialSpace InftyNCat
open FurtherTheorems.TangleHypothesis

variable {n : ℕ}

/-! ### Truncated spaces -/

/-- A set is truncated in every degree. -/
theorem isTruncatedSpace_discrete (j : ℕ) (S : Type u) :
    IsTruncatedSpace j (discrete.obj S) :=
  ⟨inferInstance, fun _ hk f => exists_boundary_ι_comp_eq_discrete (by omega) f⟩

/-- The nerve of a non-trivial group is a Kan complex that is not 0-truncated: its fundamental
group is not trivial. -/
theorem kanComplex_and_not_isTruncatedSpace_nerve_singleObj (G : Type u) [Group G]
    [Nontrivial G] :
    SSet.KanComplex (nerve (SingleObj G)) ∧ ¬ IsTruncatedSpace 0 (nerve (SingleObj G)) :=
  ⟨kanComplex_nerve_of_groupoid _, fun h => by
    obtain ⟨f, hf⟩ := exists_boundary_two_nerve_not_extend G
    obtain ⟨g, hg⟩ := h.2 2 le_rfl f
    exact hf g hg⟩

/-- The nerve of a group is 1-truncated. -/
theorem isTruncatedSpace_one_nerve_singleObj (G : Type u) [Group G] :
    IsTruncatedSpace 1 (nerve (SingleObj G)) :=
  ⟨kanComplex_nerve_of_groupoid _, fun _ hk f => exists_boundary_ι_comp_eq_nerve hk f⟩

/-- The interval, in which every sufficiently large boundary can be filled, is not a truncated
space: it is not a Kan complex. -/
theorem not_isTruncatedSpace_stdSimplex_one (j : ℕ) :
    ¬ IsTruncatedSpace j (Δ[1] : SSet.{u}) :=
  fun h => not_kanComplex_stdSimplex_one h.1

/-- A j-truncated space is (j+1)-truncated. -/
theorem isTruncatedSpace_succ {j : ℕ} {K : SSet.{u}} (h : IsTruncatedSpace j K) :
    IsTruncatedSpace (j + 1) K :=
  ⟨h.1, fun k hk f => h.2 k (by omega) f⟩

/-- Truncatedness is invariant under isomorphism. -/
theorem isTruncatedSpace_of_iso {j : ℕ} {K L : SSet.{u}} (e : K ≅ L) [SSet.KanComplex L]
    (h : IsTruncatedSpace j K) : IsTruncatedSpace j L :=
  ⟨inferInstance, fun k hk f => by
    obtain ⟨g, hg⟩ := h.2 k hk (f ≫ e.inv)
    exact ⟨g ≫ e.hom, by rw [← Category.assoc, hg]; simp⟩⟩

/-! ### (n+j,n)-categories -/

/-- With no direction, the `(j, 0)`-categories are the j-truncated spaces. -/
theorem isTruncatedInftyNCategory_zero_iff (j : ℕ) (K : SSet.{u}) :
    IsTruncatedInftyNCategory j (NUpleSimplicialSpace.const 0 K) ↔ IsTruncatedSpace j K :=
  ⟨fun h => h.2, fun h => ⟨(isInftyNCategory_const_iff 0 K).2 h.1, h⟩⟩

/-- An `(n + j, n)`-category is an `(n + j + 1, n)`-category. -/
theorem hasTruncatedCells_succ {j : ℕ} {X : NUpleSimplicialSpace.{u} n}
    (h : HasTruncatedCells j X) : HasTruncatedCells (j + 1) X := by
  induction n with
  | zero => exact isTruncatedSpace_succ h
  | succ n ih => exact fun x y => ih (h x y)

/-- An `(n + j, n)`-category is an `(n + j + 1, n)`-category. -/
theorem isTruncatedInftyNCategory_succ {j : ℕ} {X : NUpleSimplicialSpace.{u} n}
    (h : IsTruncatedInftyNCategory j X) : IsTruncatedInftyNCategory (j + 1) X :=
  ⟨h.1, hasTruncatedCells_succ h.2⟩

/-- The cells of isomorphic diagrams are truncated together. -/
theorem hasTruncatedCells_of_iso {j : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (e : X ≅ Y)
    (h : HasTruncatedCells j X) : HasTruncatedCells j Y := by
  induction n with
  | zero =>
    refine ⟨?_, fun k hk f => ?_⟩
    · exact @kanComplex_of_isIso _ _ _ (e.symm.app (op (zeroIndex 0))).isIso_hom h.1
    · obtain ⟨g, hg⟩ := h.2 k hk (f ≫ e.inv.app (op (zeroIndex 0)))
      refine ⟨g ≫ e.hom.app (op (zeroIndex 0)), ?_⟩
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hg).trans
        ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (e.inv_hom_id_app _)).trans
          (Category.comp_id f))))
  | succ n ih =>
    intro x y
    have hx : objMap e.hom (objMap e.inv x) = x :=
      congrArg (fun t : Y ⟶ Y => objMap t x) e.inv_hom_id
    have hy : objMap e.hom (objMap e.inv y) = y :=
      congrArg (fun t : Y ⟶ Y => objMap t y) e.inv_hom_id
    have := isIso_homSpaceMap e.hom (objMap e.inv x) (objMap e.inv y)
    have key := ih (asIso (homSpaceMap e.hom (objMap e.inv x) (objMap e.inv y))) (h _ _)
    rwa [hx, hy] at key

/-- A set, as a constant diagram, is an `(n + j, n)`-category. -/
theorem isTruncatedInftyNCategory_const_discrete (j n : ℕ) (S : Type u) :
    IsTruncatedInftyNCategory j (NUpleSimplicialSpace.const n (discrete.obj S)) := by
  refine ⟨(isInftyNCategory_const_iff n _).2 inferInstance, ?_⟩
  induction n generalizing S with
  | zero => exact isTruncatedSpace_discrete j S
  | succ n ih =>
    exact fun x y => hasTruncatedCells_of_iso (homSpaceConstDiscreteIso n S x y).symm (ih _)

/-- In the suspension of the nerve of a non-trivial group the endomorphisms are trivial and the
arrows from `0` to `1` form the nerve: it has cells above dimension `1`. -/
theorem not_hasTruncatedCells_suspension_nerve_singleObj (G : Type u) [Group G] [Nontrivial G] :
    ¬ HasTruncatedCells 0 (suspension.obj (const 0 (nerve (SingleObj G)))) := by
  intro h
  have := isIso_suspensionToHom (const 0 (nerve (SingleObj G)))
  have h01 : HasTruncatedCells 0 ((suspension.obj (const 0 (nerve (SingleObj G)))).homSpace
      (suspensionPt _ 0) (suspensionPt _ 1)) :=
    h _ _
  have key := hasTruncatedCells_of_iso (n := 0)
    (asIso (suspensionToHom (const 0 (nerve (SingleObj G))))).symm h01
  exact (kanComplex_and_not_isTruncatedSpace_nerve_singleObj G).2 key

/-- The simplicial spaces with discrete levels have truncated cells: their spaces of arrows are
discrete. -/
theorem hasTruncatedCells_discreteSpace (N : SSet.{u}) :
    HasTruncatedCells 0 (discreteSpace.obj N) := by
  intro x y
  have e := discreteFibreIso (discreteSpace.hasConstantPaths₂ _ _)
    (discreteSpace.endsMap N) (discreteSpace.endsPoint N x y)
  refine ⟨@kanComplex_of_isIso _ _ _ e.isIso_hom inferInstance, fun k hk f => ?_⟩
  obtain ⟨g, hg⟩ := exists_boundary_ι_comp_eq_discrete (by omega) (f ≫ e.hom)
  refine ⟨g ≫ e.inv, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.inv) hg).trans
    ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) e.hom_inv_id).trans
      (Category.comp_id f))))⟩

/-- Completeness is needed: the nerve of the category with two isomorphic objects has discrete
spaces of arrows and is no `(1, 1)`-category. -/
theorem hasTruncatedCells_and_not_isTruncatedInftyNCategory_nerve_codiscrete_bool :
    HasTruncatedCells 0 (ofSimplicial.obj (nerve (Codiscrete Bool) ⋙ discrete)) ∧
      ¬ IsTruncatedInftyNCategory 0 (ofSimplicial.obj (nerve (Codiscrete Bool) ⋙ discrete)) := by
  refine ⟨hasTruncatedCells_discreteSpace _, fun h =>
    not_isInftyNCategory_nerve_codiscrete_bool h.1⟩

/-! ### Truncations -/

/-- A tower whose stages are the two points, with the identities as functors out of them, cannot
have a constant functor between consecutive stages. -/
theorem map_zero_ne_const_bool (n : ℕ)
    (T : PostnikovTower (NUpleSimplicialSpace.const n (discrete.obj Bool))) :
    ¬ ∃ (e₀ : T.stage 0 = NUpleSimplicialSpace.const n (discrete.obj Bool))
        (e₁ : T.stage (0 + 1) = NUpleSimplicialSpace.const n (discrete.obj Bool)),
      T.toStage 0 ≫ eqToHom e₀ = 𝟙 _ ∧ T.toStage (0 + 1) ≫ eqToHom e₁ = 𝟙 _ ∧
        eqToHom e₁.symm ≫ T.map 0 ≫ eqToHom e₀ =
          (Functor.const _).map (discrete.map (↾fun _ : Bool => true)) := by
  rintro ⟨e₀, e₁, h₀, h₁, h⟩
  have e : (Functor.const (Fin n → SimplexCategory)ᵒᵖ).map
      (discrete.map (↾fun _ : Bool => true)) =
        𝟙 (NUpleSimplicialSpace.const n (discrete.obj Bool)) := by
    rw [← h, ← Category.id_comp (eqToHom e₁.symm ≫ _), ← h₁]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc, T.comp_map, h₀]
    exact h₁.symm
  exact Bool.false_ne_true (congrArg (fun t : NUpleSimplicialSpace.const n (discrete.obj Bool) ⟶
    NUpleSimplicialSpace.const n (discrete.obj Bool) =>
      (t.app (op (zeroIndex n))).app (op ⦋0⦌) false) e).symm

/-- The identity is a truncation exactly for the `(n + j, n)`-categories. -/
theorem isTruncationMap_id_iff (j : ℕ) (X : NUpleSimplicialSpace.{u} n) :
    IsTruncationMap j (𝟙 X) ↔ IsTruncatedInftyNCategory j X :=
  ⟨fun h => h.2.1, fun h => ⟨h.1, h, fun E _ k => by
    unfold functorCells.restrictAlong
    rw [MonoidalCategory.id_whiskerRight]
    exact (congrArg IsWeakEquivalence (coherentNat.precomp_id _ _)).mpr
      (isWeakEquivalence_id _)⟩⟩

/-- The nerve of a non-trivial group is not its own 0-truncation. -/
theorem not_isTruncationMap_id_nerve_singleObj (G : Type u) [Group G] [Nontrivial G] :
    ¬ IsTruncationMap 0 (𝟙 (NUpleSimplicialSpace.const 0 (nerve (SingleObj G)))) :=
  fun h => (kanComplex_and_not_isTruncatedSpace_nerve_singleObj G).2
    ((isTruncatedInftyNCategory_zero_iff 0 _).1 ((isTruncationMap_id_iff 0 _).1 h))

/-- The map from two points to one point is no truncation, in any degree: it identifies objects
that are not equivalent. -/
theorem not_isTruncationMap_bool_to_unit (j n : ℕ) :
    ¬ IsTruncationMap j ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).map
      (discrete.map (↾fun _ : Bool => PUnit.unit.{1}))) := by
  intro h
  set f : NUpleSimplicialSpace.const n (discrete.obj Bool) ⟶
      NUpleSimplicialSpace.const n (discrete.obj PUnit.{1}) :=
    (Functor.const (Fin n → SimplexCategory)ᵒᵖ).map
      (discrete.map (↾fun _ : Bool => PUnit.unit.{1}))
  set E := NUpleSimplicialSpace.const n (discrete.obj Bool)
  obtain ⟨c, hc⟩ := (bijective_mapπ₀_of_isWeakEquivalence
    (h.2.2 E (isTruncatedInftyNCategory_const_discrete j n Bool) (op (zeroIndex n)))).2
      (SSet.π₀.mk (coherentNat.ofNatTrans
        (F := E ⊗ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n))) (G := E)
        (CartesianMonoidalCategory.fst _ _)))
  obtain ⟨Z, rfl⟩ := SSet.π₀.mk_surjective c
  let ev := fun b : Bool => coherentHom.evalAt (𝟭 (Fin n → SimplexCategory)ᵒᵖ)
    (F := E) (G := E) (op (zeroIndex n)) b
  have key : ∀ b : Bool, b = π₀DiscreteEquiv Bool (SSet.π₀.mk
      ((coherentHom.evalAt (𝟭 (Fin n → SimplexCategory)ᵒᵖ)
        (F := NUpleSimplicialSpace.const n (discrete.obj PUnit.{1})) (G := E)
          (op (zeroIndex n)) PUnit.unit).app (op ⦋0⦌) Z)) := by
    intro b
    have e := congrArg (fun q => π₀DiscreteEquiv Bool (SSet.mapπ₀ (ev b) q)) hc
    refine Eq.trans ?_ (e.symm.trans ?_)
    · exact (congrArg (fun q => π₀DiscreteEquiv Bool (SSet.π₀.mk q))
        (coherentNat.evalAt_ofNatTrans
          (F := E ⊗ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n))) (G := E)
          (CartesianMonoidalCategory.fst _ _) (op (zeroIndex n))
          (b, ULift.up (Quot.mk _ (toZero (zeroIndex n)))))).symm
    · exact congrArg (fun t => π₀DiscreteEquiv Bool (SSet.π₀.mk (t.app (op ⦋0⦌) Z)))
        (coherentNat.precomp_evalAt (G := E)
          (f ▷ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n))) (op (zeroIndex n))
          (b, ULift.up (Quot.mk _ (toZero (zeroIndex n)))))
  exact Bool.false_ne_true ((key false).trans (key true).symm)

/-- An `(n, n)`-category is its own Postnikov tower. -/
theorem exists_postnikovTower_const {X : NUpleSimplicialSpace.{u} n}
    (h : IsTruncatedInftyNCategory 0 X) : ∃ T : PostnikovTower X, ∀ j, T.stage j = X :=
  ⟨{ stage := fun _ => X
     toStage := fun _ => 𝟙 X
     isTruncation := fun j => (isTruncationMap_id_iff j X).2 <| by
      induction j with
      | zero => exact h
      | succ j ih => exact isTruncatedInftyNCategory_succ ih
     map := fun _ => 𝟙 X
     comp_map := fun _ => Category.id_comp _ }, fun _ => rfl⟩

/-- In a Postnikov tower each stage is the truncation of the next one. -/
theorem isTruncationMap_map {C : NUpleSimplicialSpace.{u} n} (T : PostnikovTower C) (j : ℕ) :
    IsTruncationMap j (T.map j) := by
  refine ⟨(T.isTruncation (j + 1)).2.1.1, (T.isTruncation j).2.1, fun E hE k => ?_⟩
  refine IsWeakEquivalence.of_comp_right
    ((T.isTruncation (j + 1)).2.2 E (isTruncatedInftyNCategory_succ hE) k) ?_
  have e : functorCells.restrictAlong (T.map j) E k ≫
      functorCells.restrictAlong (T.toStage (j + 1)) E k =
        functorCells.restrictAlong (T.toStage j) E k := by
    rw [← T.comp_map j]
    unfold functorCells.restrictAlong
    rw [MonoidalCategory.comp_whiskerRight]
    exact (coherentNat.precomp_comp _ _ _).symm
  exact e ▸ (T.isTruncation j).2.2 E hE k

/-- In no Postnikov tower of two points is the bottom stage one point. -/
theorem toStage_ne_bool_to_unit (n : ℕ)
    (T : PostnikovTower (NUpleSimplicialSpace.const n (discrete.obj Bool))) :
    ¬ ∃ e : T.stage 0 = NUpleSimplicialSpace.const n (discrete.obj PUnit.{1}),
      T.toStage 0 ≫ eqToHom e = (Functor.const _).map
        (discrete.map (↾fun _ : Bool => PUnit.unit.{1})) := by
  rintro ⟨e, he⟩
  have key : ∀ {D D' : NUpleSimplicialSpace.{0} n}
      (f : NUpleSimplicialSpace.const n (discrete.obj Bool) ⟶ D) (e : D = D'),
      IsTruncationMap 0 f → IsTruncationMap 0 (f ≫ eqToHom e) := by
    rintro _ _ f rfl h
    simpa using h
  exact not_isTruncationMap_bool_to_unit 0 n (he ▸ key _ e (T.isTruncation 0))

/-! ### Invariance, groupoids and the towers of spaces -/

/-- Weakly equivalent Kan complexes are truncated together. -/
theorem isTruncatedSpace_iff_of_isWeakEquivalence {j : ℕ} {K L : SSet.{u}} [SSet.KanComplex K]
    [SSet.KanComplex L] {f : K ⟶ L} (hf : IsWeakEquivalence f) :
    IsTruncatedSpace j K ↔ IsTruncatedSpace j L :=
  ⟨fun h => ⟨inferInstance, fun k hk =>
      (hf.exists_comp_eq_iff (∂Δ[k]).ι).1 (h.2 k hk)⟩,
    fun h => ⟨inferInstance, fun k hk =>
      (hf.exists_comp_eq_iff (∂Δ[k]).ι).2 (h.2 k hk)⟩⟩

/-- The constant diagram on the nerve of a group is a `(1, 1)`-category: between two of its
objects there is, up to homotopy, a set of arrows. Its space of objects is not 0-truncated when
the group is non-trivial. -/
theorem isTruncatedInftyNCategory_const_one_nerve_singleObj (G : Type u) [Group G]
    [Nontrivial G] :
    IsTruncatedInftyNCategory 0 (NUpleSimplicialSpace.const 1 (nerve (SingleObj G))) ∧
      ¬ IsTruncatedSpace 0 (NUpleSimplicialSpace.const 1 (nerve (SingleObj G))).core := by
  have hK : SSet.KanComplex (nerve (SingleObj G)) := kanComplex_nerve_of_groupoid _
  refine ⟨⟨(isInftyNCategory_const_iff 1 _).2 hK, fun x y => ?_⟩,
    (kanComplex_and_not_isTruncatedSpace_nerve_singleObj G).2⟩
  refine hasTruncatedCells_of_iso (homSpaceConstIso 0 (nerve (SingleObj G)) x y).symm ?_
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (nerve (SingleObj G) ⊗ nerve (SingleObj G)) := kanComplex_tensor _ _
  have h₁ : SSet.KanComplex (hoPullback (SSet.const x : Δ[0] ⟶ nerve (SingleObj G))
      (SSet.const y : Δ[0] ⟶ nerve (SingleObj G))) := kanComplex_hoPullback _ _
  have h₂ : SSet.KanComplex (hoPullback (CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _))
      (CartesianMonoidalCategory.lift (SSet.const x : Δ[0] ⟶ nerve (SingleObj G))
        (SSet.const y : Δ[0] ⟶ nerve (SingleObj G)))) := kanComplex_hoPullback _ _
  exact (isTruncatedSpace_iff_of_isWeakEquivalence
    (isWeakEquivalence_pathToDiagonalFibre _ _)).1
      ⟨h₁, fun _ hk f => GroupNerve.exists_boundary_ι_comp_eq_loops _ _ hk f⟩

/-- For a space the 0-truncation is the set of path components: a map from a Kan complex to a
set that is bijective on path components is a 0-truncation. -/
theorem isTruncationMap_zero_of_bijective {K : SSet.{u}} [hK : SSet.KanComplex K] {S : Type u}
    (p : K ⟶ discrete.obj S) (hp : Function.Bijective (discreteHomEquiv p)) :
    IsTruncationMap 0 ((Functor.const (Fin 0 → SimplexCategory)ᵒᵖ).map p) := by
  refine ⟨(isInftyNCategory_const_iff 0 K).2 hK,
    isTruncatedInftyNCategory_const_discrete 0 0 S, fun E hE k => ?_⟩
  choose c hc using fun t : S => SSet.π₀.mk_surjective (X := K) (Function.surjInv hp.2 t)
  let r : discrete.obj S ⟶ K := discreteVertexMap c
  have hr : ∀ t, p.app (op ⦋0⦌) (r.app _ t) = t := fun t =>
    (congrArg (p.app (op ⦋0⦌)) (discreteVertexMap_app_zero c t)).trans
      ((discreteHomEquiv_mk p (c t)).symm.trans
        ((congrArg (discreteHomEquiv p) (hc t)).trans (Function.surjInv_eq hp.2 t)))
  have hrp : r ≫ p = 𝟙 _ := discrete_hom_ext hr
  have hpr : ∀ x : K _⦋0⦌, SSet.π₀.mk ((p ≫ r).app _ x) = SSet.π₀.mk x := fun x =>
    hp.1 (hr (p.app _ x))
  set φ := (Functor.const (Fin 0 → SimplexCategory)ᵒᵖ).map p
  let W := 𝟭 (Fin 0 → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{u} 0).obj k.unop
  let ψ : NUpleSimplicialSpace.const 0 (discrete.obj S) ⟶ NUpleSimplicialSpace.const 0 K :=
    (Functor.const _).map r
  have : SSet.KanComplex (E.obj (op (zeroIndex 0))) := hE.2.1
  refine isWeakEquivalence_of_homotopyInverse _ (coherentNat.precomp (ψ ▷ W) E) ?_ ?_
  · have e : φ ▷ W ≫ ψ ▷ W = (φ ≫ ψ) ▷ W := (comp_whiskerRight φ ψ W).symm
    have e' : ψ ▷ W ≫ φ ▷ W = 𝟙 _ := by
      rw [← comp_whiskerRight, show ψ ≫ φ = 𝟙 _ by
        simp only [ψ, φ, ← Functor.map_comp, hrp]
        exact CategoryTheory.Functor.map_id _ _, id_whiskerRight]
    refine congrArg HomotopyClass.mk ?_
    unfold functorCells.restrictAlong
    exact (coherentNat.precomp_comp _ _ _).symm.trans
      ((congrArg (fun t => coherentNat.precomp t E) e').trans (coherentNat.precomp_id _ _))
  · unfold functorCells.restrictAlong
    refine (congrArg HomotopyClass.mk (coherentNat.precomp_comp _ _ _).symm).trans ?_
    refine coherentNat.homotopyClass_precomp_eq_id hE.2.2 _ ?_
    rintro ⟨x, w⟩
    have val : ∀ z : K _⦋0⦌,
        SSet.π₀.mk (X := K ⊗ W.obj (op (zeroIndex 0))) (z, w) =
          SSet.mapπ₀ (CartesianMonoidalCategory.lift (𝟙 K) (SSet.const w))
            (SSet.π₀.mk z) := fun z =>
      congrArg (fun v => SSet.π₀.mk (X := K ⊗ W.obj (op (zeroIndex 0))) (z, v))
        (const_app_vertex w z).symm
    exact (val _).trans ((congrArg _ (hpr x)).trans (val x).symm)

/-- The point is the 0-truncation of the nerve of a group, and the map to it is no weak
equivalence when the group is non-trivial. -/
theorem isTruncationMap_zero_nerve_singleObj_to_point (G : Type u) [Group G] [Nontrivial G] :
    IsTruncationMap 0 ((Functor.const (Fin 0 → SimplexCategory)ᵒᵖ).map
        (discreteHomEquiv.symm (fun _ : SSet.π₀ (nerve (SingleObj G)) => PUnit.unit.{u + 1}))) ∧
      ¬ IsWeakEquivalence
        (discreteHomEquiv.symm (fun _ : SSet.π₀ (nerve (SingleObj G)) => PUnit.unit.{u + 1})) := by
  have : SSet.KanComplex (nerve (SingleObj G)) := kanComplex_nerve_of_groupoid _
  have := GroupNerve.subsingleton_π₀ G
  refine ⟨isTruncationMap_zero_of_bijective _ ?_,
    not_isWeakEquivalence_nerve_singleObj_to_discrete G _⟩
  rw [Equiv.apply_symm_apply]
  exact ⟨fun a b _ => Subsingleton.elim a b,
    fun _ => ⟨SSet.π₀.mk (ComposableArrows.mk₀ (SingleObj.star G)), rfl⟩⟩

/-- The Postnikov tower of the nerve of a non-trivial group: the point, followed by the nerve. -/
theorem exists_postnikovTower_nerve_singleObj (G : Type u) [Group G] [Nontrivial G] :
    ∃ T : PostnikovTower (NUpleSimplicialSpace.const 0 (nerve (SingleObj G))),
      T.stage 0 = NUpleSimplicialSpace.const 0 (discrete.obj PUnit.{u + 1}) ∧
        ∀ j, T.stage (j + 1) = NUpleSimplicialSpace.const 0 (nerve (SingleObj G)) := by
  let p : NUpleSimplicialSpace.const 0 (nerve (SingleObj G)) ⟶
      NUpleSimplicialSpace.const 0 (discrete.obj PUnit.{u + 1}) :=
    (Functor.const _).map
      (discreteHomEquiv.symm (fun _ : SSet.π₀ (nerve (SingleObj G)) => PUnit.unit.{u + 1}))
  have hj : ∀ j, IsTruncatedSpace (j + 1) (nerve (SingleObj G)) := by
    intro j
    induction j with
    | zero => exact isTruncatedSpace_one_nerve_singleObj G
    | succ j ih => exact isTruncatedSpace_succ ih
  exact ⟨{
    stage := fun j => match j with
      | 0 => NUpleSimplicialSpace.const 0 (discrete.obj PUnit.{u + 1})
      | _ + 1 => NUpleSimplicialSpace.const 0 (nerve (SingleObj G))
    toStage := fun j => match j with
      | 0 => p
      | _ + 1 => 𝟙 _
    isTruncation := fun j => match j with
      | 0 => (isTruncationMap_zero_nerve_singleObj_to_point G).1
      | j + 1 => (isTruncationMap_id_iff (j + 1) _).2
          ((isTruncatedInftyNCategory_zero_iff (j + 1) _).2 (hj j))
    map := fun j => match j with
      | 0 => p
      | _ + 1 => 𝟙 _
    comp_map := fun j => match j with
      | 0 => Category.id_comp _
      | _ + 1 => Category.id_comp _ }, rfl, fun _ => rfl⟩

/-- In no Postnikov tower of the nerve of a non-trivial group is the functor to the bottom stage
a weak equivalence: the stages lose the higher homotopy. -/
theorem not_isWeakEquivalence_toStage_zero_nerve_singleObj (G : Type u) [Group G] [Nontrivial G]
    (T : PostnikovTower (NUpleSimplicialSpace.const 0 (nerve (SingleObj G)))) :
    ¬ IsWeakEquivalence ((T.toStage 0).app (op (zeroIndex 0))) := by
  intro h
  have : SSet.KanComplex ((NUpleSimplicialSpace.const 0 (nerve (SingleObj G))).obj
      (op (zeroIndex 0))) := kanComplex_nerve_of_groupoid _
  have hT : IsTruncatedSpace 0 ((T.stage 0).obj (op (zeroIndex 0))) := (T.isTruncation 0).2.1.2
  have := hT.1
  exact (kanComplex_and_not_isTruncatedSpace_nerve_singleObj G).2
    ((isTruncatedSpace_iff_of_isWeakEquivalence h).2 hT)

/-! ### Suspensions -/

/-- An n-uple simplicial space without points has truncated cells. -/
theorem hasTruncatedCells_of_isEmpty {j : ℕ} {X : NUpleSimplicialSpace.{u} n} (h : IsEmpty X.Obj) :
    HasTruncatedCells j X := by
  cases n with
  | zero =>
    have : IsEmpty (X.core _⦋0⦌) := h
    refine ⟨kanComplex_of_isEmpty _, fun k hk f => ?_⟩
    exact (h.false (f.app (op ⦋0⦌) ⟨SSet.stdSimplex.obj₀Equiv.symm 0,
      SSet.boundary_obj_eq_univ 0 k (by omega) ▸ Set.mem_univ _⟩)).elim
  | succ n => exact fun x => (h.false x).elim

/-- The cells of the suspension of `Z` are truncated exactly when those of `Z` are: the arrows from
`0` to `1` form `Z`, those from an object to itself form a point, and there are none from `1` to
`0`. -/
theorem hasTruncatedCells_suspension_iff {j : ℕ} (Z : NUpleSimplicialSpace.{u} n) :
    HasTruncatedCells j (suspension.obj Z) ↔ HasTruncatedCells j Z := by
  have := isIso_suspensionToHom Z
  refine ⟨fun h => hasTruncatedCells_of_iso (asIso (suspensionToHom Z)).symm (h _ _),
    fun h x y => ?_⟩
  obtain ⟨i, rfl⟩ := exists_eq_suspensionPt Z x
  obtain ⟨i', rfl⟩ := exists_eq_suspensionPt Z y
  have h₀ : ∀ i, HasTruncatedCells j ((suspension.obj Z).homSpace (suspensionPt Z i)
      (suspensionPt Z i)) := fun i => by
    have := isIso_idHomMap_suspension Z i
    refine hasTruncatedCells_of_iso (asIso (idHomMap (suspension.obj Z) (suspensionPt Z i)))
      (hasTruncatedCells_of_iso ?_ (isTruncatedInftyNCategory_const_discrete j n PUnit.{u + 1}).2)
    exact (Functor.const _).mapIso ((Limits.IsTerminal.ofUniqueHom (fun _ => SSet.const PUnit.unit)
      fun _ _ => discrete_hom_ext fun _ => rfl).uniqueUpToIso SSet.stdSimplex.isTerminalObj₀)
  fin_cases i <;> fin_cases i'
  · exact h₀ 0
  · exact hasTruncatedCells_of_iso (asIso (suspensionToHom Z)) h
  · exact hasTruncatedCells_of_isEmpty (isEmpty_homSpace_suspension_one_zero Z _)
  · exact h₀ 1

/-- Suspension raises the dimension and keeps `j`: the suspension of a space is a
`(1 + j, 1)`-category exactly when the space is j-truncated. -/
theorem isTruncatedInftyNCategory_suspension_iff (j : ℕ) (K : SSet.{u}) :
    IsTruncatedInftyNCategory j (suspension.obj (const 0 K)) ↔ IsTruncatedSpace j K := by
  refine ⟨fun h => (hasTruncatedCells_suspension_iff (const 0 K)).1 h.2, fun h => ?_⟩
  have : SSet.KanComplex ((const 0 K).obj (op (zeroIndex 0))) := h.1
  exact ⟨isCompleteNFoldSegal_suspension _, (hasTruncatedCells_suspension_iff (const 0 K)).2 h⟩

/-! ### The universal property -/

/-- The spaces of functors out of a truncation are those out of the source. -/
theorem isWeakEquivalence_precomp_of_isTruncationMap {j : ℕ} {C D E : NUpleSimplicialSpace.{0} n}
    {f : C ⟶ D} (h : IsTruncationMap j f) (hE : IsTruncatedInftyNCategory j E) :
    IsWeakEquivalence (coherentNat.precomp f E) := by
  have key := isWeakEquivalence_precomp_whiskerRight_of_cells f (fun k => hE.1.2.1 k.unop)
    (h.2.2 E hE) (P := 𝟙_ _) (isCompleteNFoldSegal_const_of_kanComplex n (𝟙_ SSet.{0}))
  have e : coherentNat.precomp f E ≫ coherentNat.precomp (ρ_ C).hom E =
      coherentNat.precomp (ρ_ D).hom E ≫ coherentNat.precomp (f ▷ 𝟙_ _) E := by
    rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp, rightUnitor_naturality]
  have h₁ (F : NUpleSimplicialSpace.{0} n) : IsWeakEquivalence (coherentNat.precomp (ρ_ F).hom E) :=
    isWeakEquivalence_of_isIso _
  exact (h₁ C).of_comp_right (e ▸ (h₁ D).comp key)

/-- Every functor from `C` to an `(n + j, n)`-category factors through a truncation of `C`, in a way
that is unique up to isomorphism. -/
theorem existsUnique_comp_of_isTruncationMap {j : ℕ} {C D E : InftyNCat.{0} n} {f : C ⟶ D}
    (h : IsTruncationMap j f.hom) (hE : IsTruncatedInftyNCategory j E.obj)
    (g : (levelwiseWeakEquivalences.{0} n).Q.obj C ⟶ (levelwiseWeakEquivalences.{0} n).Q.obj E) :
    ∃! g' : (levelwiseWeakEquivalences.{0} n).Q.obj D ⟶ (levelwiseWeakEquivalences.{0} n).Q.obj E,
      (levelwiseWeakEquivalences.{0} n).Q.map f ≫ g' = g := by
  have hb := (isWeakEquivalence_precomp_of_isTruncationMap h hE).bijective_mapπ₀.comp
    (classEquiv D E).bijective
  obtain ⟨g', hg'⟩ := hb.2 (classEquiv C E g)
  refine ⟨g', (classEquiv C E).injective ((classEquiv_map_comp f g').trans hg'), fun g'' hg'' => ?_⟩
  exact hb.1 ((classEquiv_map_comp f g'').symm.trans ((congrArg _ hg'').trans hg'.symm))

/-- The truncation is determined up to equivalence: between two truncations of `C` there is a unique
isomorphism, in the homotopy category, that is compatible with the functors out of `C`. -/
theorem existsUnique_iso_of_isTruncationMap {j : ℕ} {C D D' : InftyNCat.{0} n} {f : C ⟶ D}
    {f' : C ⟶ D'} (h : IsTruncationMap j f.hom) (h' : IsTruncationMap j f'.hom) :
    ∃! e : (levelwiseWeakEquivalences.{0} n).Q.obj D ≅ (levelwiseWeakEquivalences.{0} n).Q.obj D',
      (levelwiseWeakEquivalences.{0} n).Q.map f ≫ e.hom =
        (levelwiseWeakEquivalences.{0} n).Q.map f' := by
  obtain ⟨a, ha, ha'⟩ := existsUnique_comp_of_isTruncationMap h h'.2.1
    ((levelwiseWeakEquivalences.{0} n).Q.map f')
  obtain ⟨b, hb, -⟩ := existsUnique_comp_of_isTruncationMap h' h.2.1
    ((levelwiseWeakEquivalences.{0} n).Q.map f)
  refine ⟨⟨a, b, ?_, ?_⟩, ha, fun e he => Iso.ext (ha' e.hom he)⟩
  · exact (existsUnique_comp_of_isTruncationMap h h.2.1 _).unique
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b) ha).trans hb)) (Category.comp_id _)
  · exact (existsUnique_comp_of_isTruncationMap h' h'.2.1 _).unique
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a) hb).trans ha)) (Category.comp_id _)

/-- The model of `Fun(C, E)` is the functor category: it is an `(∞, n)`-category and, with an
evaluation, has the universal property. -/
theorem exists_functorCategory_eq_functorCells (C E : InftyNCat.{0} n) :
    ∃ F : FunctorCategory C E, F.obj.obj = functorCells C.obj E.obj :=
  ⟨levelwiseFunctorCategory C E, rfl⟩

/-- **Functor categories.** Composition with a truncation `C ⟶ D` is an equivalence from `Fun(D, E)`
to `Fun(C, E)`, for every `(n + j, n)`-category `E`. -/
theorem existsUnique_functorCategory_iso_of_isTruncationMap {j : ℕ} {C D E : InftyNCat.{0} n}
    {f : C ⟶ D} (h : IsTruncationMap j f.hom) (hE : IsTruncatedInftyNCategory j E.obj)
    (F : FunctorCategory D E) (F' : FunctorCategory C E) :
    ∃! e : (levelwiseWeakEquivalences.{0} n).Q.obj F.obj ≅
        (levelwiseWeakEquivalences.{0} n).Q.obj F'.obj,
      C.hoProdRight.map e.hom ≫ F'.ev =
        (levelwiseWeakEquivalences.{0} n).Q.map ((prodRightMap f).app F.obj) ≫ F.ev := by
  obtain ⟨t, ht⟩ := (F'.bijective F.obj).2
    ((levelwiseWeakEquivalences.{0} n).Q.map ((prodRightMap f).app F.obj) ≫ F.ev)
  have hb (X : InftyNCat.{0} n) : Function.Bijective
      fun G : (levelwiseWeakEquivalences.{0} n).Q.obj X ⟶
        (levelwiseWeakEquivalences.{0} n).Q.obj F.obj => G ≫ t := by
    have hX : Function.Bijective (SSet.mapπ₀ (coherentNat.precomp (X.obj ◁ f.hom) E.obj)) :=
      ((isWeakEquivalence_precomp_whiskerLeft_iff_whiskerRight f.hom X.obj E.obj).2
        (isWeakEquivalence_precomp_whiskerRight_of_cells f.hom (fun k => hE.1.2.1 k.unop)
          (h.2.2 _ hE) X.property)).bijective_mapπ₀
    refine (Function.Bijective.of_comp_iff' (F'.bijective X) _).1 ?_
    refine (Function.Bijective.of_comp_iff' (classEquiv (C.prodRight.obj X) E).bijective _).1 ?_
    refine (congrArg Function.Bijective (funext fun G => ?_)).mpr
      ((hX.comp (classEquiv (D.prodRight.obj X) E).bijective).comp (F.bijective X))
    have e : C.hoProdRight.map (G ≫ t) ≫ F'.ev =
        (levelwiseWeakEquivalences.{0} n).Q.map ((prodRightMap f).app X) ≫
          D.hoProdRight.map G ≫ F.ev := by
      refine (congrArg (· ≫ F'.ev) (C.hoProdRight.map_comp G t)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) ht).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ F.ev) (hoProdRight_map_comp f G)).trans (Category.assoc _ _ _)))))
    exact (congrArg _ e).trans (classEquiv_map_comp _ _)
  obtain ⟨s, hs⟩ := (hb F'.obj).2 (𝟙 _)
  exact ⟨⟨t, s, (hb F.obj).1 (by simp [hs]), hs⟩, ht, fun e he =>
    Iso.ext ((F'.bijective F.obj).1 (he.trans ht.symm))⟩

end PostnikovTowerSanity

end HigherCat
