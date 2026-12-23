import Canon.Lemmas.DerivedGeometry.MappingPrestack.TriplesExtension

/-!
# Triples as a functor of their ends, and triples of a product

The triples of a point, an arrow out of its image and a point over the end of the arrow are
functorial in the latter; and the triples of a product with a simplicial set in the point are the
product of the triples with it.

## Main definitions

* `SSet.ArrowRetraction.endMap`: functoriality in the ends.
* `SSet.ArrowRetraction.splitTriples`, `SSet.ArrowRetraction.mergeTriples`: the triples of a
  product.
* `SSet.ArrowRetraction.exists_glue`: maps on the two ranges of two monomorphisms glue.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
open Limits

noncomputable section

namespace SSet.ArrowRetraction

variable {B T T' Z Z' : SSet.{u}}

/-- Triples are functorial in the ends. -/
def endMap (q : T ⟶ B) (j : Z' ⟶ Z) {z' : Z' ⟶ B} {z : Z ⟶ B} (hj : j ≫ z = z') :
    arrowTriples q z' ⟶ arrowTriples q z :=
  triplesLift q z (triplePoint q z') (tripleArrow q z') (tripleEnd q z' ≫ j)
    (triplePoint_comp q z') ((tripleArrow_comp q z').trans
      ((congrArg (tripleEnd q z' ≫ ·) hj).symm.trans (Category.assoc _ _ _).symm))

section

variable (q : T ⟶ B) (j : Z' ⟶ Z) {z' : Z' ⟶ B} {z : Z ⟶ B} (hj : j ≫ z = z')

/-- The point of an image triple. -/
theorem endMap_point : endMap q j hj ≫ triplePoint q z = triplePoint q z' :=
  triplesLift_point _ _ _ _ _ _ _

/-- The arrow of an image triple. -/
theorem endMap_arrow : endMap q j hj ≫ tripleArrow q z = tripleArrow q z' :=
  triplesLift_arrow _ _ _ _ _ _ _

/-- The end of an image triple. -/
theorem endMap_end : endMap q j hj ≫ tripleEnd q z = tripleEnd q z' ≫ j :=
  triplesLift_end _ _ _ _ _ _ _

/-- The functoriality in the ends is over the base. -/
theorem endMap_hom : endMap q j hj ≫ arrowTriples.hom q z = arrowTriples.hom q z' :=
  ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ z) (endMap_end q j hj))).trans
    ((Category.assoc _ _ _).trans (congrArg (tripleEnd q z' ≫ ·) hj))

/-- A monomorphism on the ends gives one on the triples. -/
theorem mono_endMap [Mono j] : Mono (endMap q j hj) := by
  refine ⟨fun a b h ↦ triples_ext ?_ ?_ ((cancel_mono j).1 ?_)⟩
  · simpa only [Category.assoc, endMap_point] using h =≫ triplePoint q z
  · simpa only [Category.assoc, endMap_arrow] using h =≫ tripleArrow q z
  · simpa only [Category.assoc, endMap_end] using h =≫ tripleEnd q z

/-- The two functorialities commute. -/
theorem arrowTriplesMap_endMap (k : T' ⟶ T) {q' : T' ⟶ B} (hk : k ≫ q = q') :
    arrowTriplesMap k hk z' ≫ endMap q j hj = endMap q' j hj ≫ arrowTriplesMap k hk z := by
  refine triples_ext ?_ ?_ ?_
  · refine (Category.assoc _ _ _).trans ?_
    rw [endMap_point, arrowTriplesMap_point]
    refine Eq.trans ?_ ((congrArg (endMap q' j hj ≫ ·) (arrowTriplesMap_point k hk z).symm).trans
      (Category.assoc _ _ _).symm)
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ k) (endMap_point q' j hj))).symm
  · refine (Category.assoc _ _ _).trans ?_
    rw [endMap_arrow, arrowTriplesMap_arrow, Category.assoc, arrowTriplesMap_arrow, endMap_arrow]
  · refine (Category.assoc _ _ _).trans ?_
    rw [endMap_end, Category.assoc (endMap q' j hj), arrowTriplesMap_end, endMap_end]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) (arrowTriplesMap_end k hk z'))

end

section Product

variable (q : T ⟶ B) (z : Z ⟶ B) (K : SSet.{u})

/-- A triple of a product gives a triple and the second component of its point. -/
def splitTriples : arrowTriples (fst T K ≫ q) z ⟶ arrowTriples q z ⊗ K :=
  lift (arrowTriplesMap (fst T K) rfl z) (triplePoint (fst T K ≫ q) z ≫ snd T K)

/-- A triple and a simplex of `K` give a triple of the product. -/
def mergeTriples : arrowTriples q z ⊗ K ⟶ arrowTriples (fst T K ≫ q) z :=
  triplesLift _ z (triplePoint q z ▷ K) (fst _ _ ≫ tripleArrow q z) (fst _ _ ≫ tripleEnd q z)
    ((whiskerRight_fst_assoc _ _ q).trans ((congrArg (fst _ _ ≫ ·) (triplePoint_comp q z)).trans
      (Category.assoc _ _ _).symm))
    ((Category.assoc _ _ _).trans ((congrArg (fst _ _ ≫ ·) (tripleArrow_comp q z)).trans
      (Category.assoc _ _ _).symm))

/-- The triple of a split triple. -/
theorem splitTriples_fst :
    splitTriples q z K ≫ fst _ _ = arrowTriplesMap (fst T K) (q := q) rfl z :=
  lift_fst _ _

/-- The second component of a split triple. -/
theorem splitTriples_snd :
    splitTriples q z K ≫ snd _ _ = triplePoint (fst T K ≫ q) z ≫ snd T K :=
  lift_snd _ _

/-- The point of a merged triple. -/
theorem mergeTriples_point :
    mergeTriples q z K ≫ triplePoint (fst T K ≫ q) z = triplePoint q z ▷ K :=
  triplesLift_point _ _ _ _ _ _ _

/-- The arrow of a merged triple. -/
theorem mergeTriples_arrow :
    mergeTriples q z K ≫ tripleArrow (fst T K ≫ q) z = fst _ _ ≫ tripleArrow q z :=
  triplesLift_arrow _ _ _ _ _ _ _

/-- The end of a merged triple. -/
theorem mergeTriples_end :
    mergeTriples q z K ≫ tripleEnd (fst T K ≫ q) z = fst _ _ ≫ tripleEnd q z :=
  triplesLift_end _ _ _ _ _ _ _

/-- Splitting after merging is the identity. -/
theorem mergeTriples_splitTriples : mergeTriples q z K ≫ splitTriples q z K = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, splitTriples_fst, Category.id_comp]
    refine triples_ext ?_ ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (mergeTriples q z K ≫ ·)
        (arrowTriplesMap_point (fst T K) rfl z)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ fst T K) (mergeTriples_point q z K)).trans ?_)))
      exact whiskerRight_fst _ _
    · exact (Category.assoc _ _ _).trans ((congrArg (mergeTriples q z K ≫ ·)
        (arrowTriplesMap_arrow (fst T K) rfl z)).trans (mergeTriples_arrow q z K))
    · exact (Category.assoc _ _ _).trans ((congrArg (mergeTriples q z K ≫ ·)
        (arrowTriplesMap_end (fst T K) rfl z)).trans (mergeTriples_end q z K))
  · rw [Category.assoc, splitTriples_snd, Category.id_comp]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ snd T K) (mergeTriples_point q z K)).trans (whiskerRight_snd _ _))

/-- Merging after splitting is the identity. -/
theorem splitTriples_mergeTriples : splitTriples q z K ≫ mergeTriples q z K = 𝟙 _ := by
  refine triples_ext ?_ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (splitTriples q z K ≫ ·)
      (mergeTriples_point q z K)).trans ?_)
    rw [Category.id_comp]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, splitTriples_fst,
        arrowTriplesMap_point]
    · rw [Category.assoc, whiskerRight_snd, splitTriples_snd]
  · refine (Category.assoc _ _ _).trans ((congrArg (splitTriples q z K ≫ ·)
      (mergeTriples_arrow q z K)).trans ?_)
    rw [Category.id_comp, ← Category.assoc, splitTriples_fst, arrowTriplesMap_arrow]
  · refine (Category.assoc _ _ _).trans ((congrArg (splitTriples q z K ≫ ·)
      (mergeTriples_end q z K)).trans ?_)
    rw [Category.id_comp, ← Category.assoc, splitTriples_fst, arrowTriplesMap_end]

/-- Merging lies over the base. -/
theorem mergeTriples_hom :
    mergeTriples q z K ≫ arrowTriples.hom (fst T K ≫ q) z = fst _ _ ≫ arrowTriples.hom q z :=
  ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ z) (triplesLift_end _ _ _ _ _ _ _))).trans
    (Category.assoc _ _ _)

/-- Splitting lies over the base. -/
theorem splitTriples_hom :
    splitTriples q z K ≫ fst _ _ ≫ arrowTriples.hom q z = arrowTriples.hom (fst T K ≫ q) z := by
  rw [← mergeTriples_hom, ← Category.assoc, splitTriples_mergeTriples, Category.id_comp]

variable {K}

/-- Splitting is natural in the second factor. -/
theorem arrowTriplesMap_whiskerLeft_splitTriples {K' : SSet.{u}} (a : K' ⟶ K) :
    arrowTriplesMap (T ◁ a) (q := fst T K ≫ q) (q' := fst T K' ≫ q)
        (whiskerLeft_fst_assoc _ _ _) z ≫ splitTriples q z K =
      splitTriples q z K' ≫ (arrowTriples q z ◁ a) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, splitTriples_fst, Category.assoc, whiskerLeft_fst, splitTriples_fst,
      arrowTriplesMap_comp]
    congr 1
  · rw [Category.assoc, splitTriples_snd, Category.assoc (splitTriples q z K'), whiskerLeft_snd,
      ← Category.assoc (splitTriples q z K'), splitTriples_snd]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ snd T K)
      (arrowTriplesMap_point (T ◁ a) _ z))).trans ((Category.assoc _ _ _).trans
        ((congrArg (triplePoint (fst T K' ≫ q) z ≫ ·) (whiskerLeft_snd _ _)).trans
          (Category.assoc _ _ _).symm))

/-- Splitting is natural in the ends. -/
theorem endMap_splitTriples (j : Z' ⟶ Z) {z' : Z' ⟶ B} (hj : j ≫ z = z') :
    endMap (fst T K ≫ q) j hj ≫ splitTriples q z K =
      splitTriples q z' K ≫ (endMap q j hj ▷ K) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, splitTriples_fst, Category.assoc, whiskerRight_fst, ← Category.assoc
      (splitTriples q z' K), splitTriples_fst, arrowTriplesMap_endMap]
  · rw [Category.assoc, splitTriples_snd, Category.assoc (splitTriples q z' K), whiskerRight_snd,
      splitTriples_snd]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ snd T K) (endMap_point (fst T K ≫ q) j hj))

end Product

/-- **Gluing.** Two maps on the sources of two monomorphisms that agree wherever these agree
glue to a map on a subcomplex in the union of their ranges. -/
theorem exists_glue {X W A A' : SSet.{u}} (f : A ⟶ X) (g : A' ⟶ X) [Mono f] [Mono g]
    (M : X.Subcomplex) (hM : M ≤ Subcomplex.range f ⊔ Subcomplex.range g) (u : A ⟶ W) (v : A' ⟶ W)
    (h : ∀ d (a : A.obj d) (b : A'.obj d), f.app d a = g.app d b → u.app d a = v.app d b) :
    ∃ t : (M : SSet.{u}) ⟶ W,
      (∀ d (x : (M : SSet.{u}).obj d) (a : A.obj d), f.app d a = x.1 → t.app d x = u.app d a) ∧
      ∀ d (x : (M : SSet.{u}).obj d) (b : A'.obj d), g.app d b = x.1 → t.app d x = v.app d b := by
  classical
  have inj : ∀ {Y : SSet.{u}} (k : Y ⟶ X) [Mono k] (d : SimplexCategoryᵒᵖ),
      Function.Injective (k.app d) := fun k _ d ↦
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app k).1 inferInstance d)
  have key : ∀ d (x : (M : SSet.{u}).obj d), ∃ w : W.obj d,
      (∀ a, f.app d a = x.1 → w = u.app d a) ∧ ∀ b, g.app d b = x.1 → w = v.app d b := by
    rintro d ⟨x, hx⟩
    obtain ⟨a, ha⟩ | ⟨b, hb⟩ := hM d hx
    · exact ⟨u.app d a, fun a' ha' ↦ congrArg (u.app d) (inj f d (ha.trans ha'.symm)),
        fun b hb ↦ h d a b (ha.trans hb.symm)⟩
    · exact ⟨v.app d b, fun a ha ↦ (h d a b (ha.trans hb.symm)).symm,
        fun b' hb' ↦ congrArg (v.app d) (inj g d (hb.trans hb'.symm))⟩
  choose w hw₁ hw₂ using key
  refine ⟨{ app := fun d ↦ ↾w d, naturality := fun d d' φ ↦ ?_ }, fun d x a ↦ hw₁ d x a,
    fun d x b ↦ hw₂ d x b⟩
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  change w d' ((M : SSet.{u}).map φ x) = W.map φ (w d x)
  obtain ⟨a, ha⟩ | ⟨b, hb⟩ := hM d x.2
  · rw [hw₁ d x a ha, hw₁ d' _ (A.map φ a)
      ((NatTrans.naturality_apply f φ a).trans (congrArg (X.map φ) ha))]
    exact NatTrans.naturality_apply u φ a
  · rw [hw₂ d x b hb, hw₂ d' _ (A'.map φ b)
      ((NatTrans.naturality_apply g φ b).trans (congrArg (X.map φ) hb))]
    exact NatTrans.naturality_apply v φ b

section Union

variable (q : T ⟶ B) (C : T.Subcomplex) (j : Z' ⟶ Z) {z' : Z' ⟶ B} {z : Z ⟶ B}

/-- A simplex through which a simplex factors shows that it lies in the range. -/
theorem mem_range_of_fac {X Y : SSet.{u}} (f : Y ⟶ X) {d : SimplexCategoryᵒᵖ} {x : X.obj d}
    (L : SSet.stdSimplex.obj d.unop ⟶ Y) (h : L ≫ f = SSet.yonedaEquiv.symm x) :
    x ∈ (Subcomplex.range f).obj d :=
  ⟨SSet.yonedaEquiv L, (SSet.yonedaEquiv_comp L f).symm.trans
    ((congrArg SSet.yonedaEquiv h).trans (Equiv.apply_symm_apply _ x))⟩

/-- A triple with point in `C` is a triple of `C`. -/
theorem mem_range_arrowTriplesMap {d : SimplexCategoryᵒᵖ} {y : (arrowTriples q z).obj d}
    (hy : (triplePoint q z).app d y ∈ C.obj d) :
    y ∈ (Subcomplex.range (arrowTriplesMap C.ι (q := q) rfl z)).obj d := by
  let P := SSet.yonedaEquiv.symm y
  let L : SSet.stdSimplex.obj d.unop ⟶ (C : SSet.{u}) := SSet.yonedaEquiv.symm ⟨_, hy⟩
  have hL : L ≫ C.ι = P ≫ triplePoint q z :=
    (SSet.yonedaEquiv_symm_comp _ _).trans
      (SSet.yonedaEquiv_symm_comp y (triplePoint q z)).symm
  have h₁ : L ≫ C.ι ≫ q = (P ≫ tripleArrow q z) ≫ source B :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) hL)).trans ((Category.assoc _ _ _).trans
      ((congrArg (P ≫ ·) (triplePoint_comp q z)).trans (Category.assoc _ _ _).symm))
  have h₂ : (P ≫ tripleArrow q z) ≫ target B = (P ≫ tripleEnd q z) ≫ z := by
    rw [Category.assoc, tripleArrow_comp, Category.assoc]
  refine mem_range_of_fac _ (triplesLift (C.ι ≫ q) z L (P ≫ tripleArrow q z) (P ≫ tripleEnd q z)
    h₁ h₂) (triples_ext ?_ ?_ ?_)
  · rw [Category.assoc, arrowTriplesMap_point, ← Category.assoc, triplesLift_point, hL]
  · rw [Category.assoc, arrowTriplesMap_arrow, triplesLift_arrow]
  · rw [Category.assoc, arrowTriplesMap_end, triplesLift_end]

/-- A triple with end in the range of `j` is a triple with ends in the source of `j`. -/
theorem mem_range_endMap (hj : j ≫ z = z') {d : SimplexCategoryᵒᵖ} {y : (arrowTriples q z).obj d}
    (hy : (tripleEnd q z).app d y ∈ (Subcomplex.range j).obj d) :
    y ∈ (Subcomplex.range (endMap q j hj)).obj d := by
  obtain ⟨w, hw⟩ := hy
  let P := SSet.yonedaEquiv.symm y
  let L : SSet.stdSimplex.obj d.unop ⟶ Z' := SSet.yonedaEquiv.symm w
  have hL : L ≫ j = P ≫ tripleEnd q z :=
    (SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm hw).trans
      (SSet.yonedaEquiv_symm_comp _ _).symm)
  have h₁ : (P ≫ triplePoint q z) ≫ q = (P ≫ tripleArrow q z) ≫ source B :=
    (Category.assoc _ _ _).trans ((congrArg (P ≫ ·) (triplePoint_comp q z)).trans
      (Category.assoc _ _ _).symm)
  have h₂ : (P ≫ tripleArrow q z) ≫ target B = L ≫ z' := by
    rw [Category.assoc, tripleArrow_comp, ← Category.assoc P, ← hL, Category.assoc, hj]
  refine mem_range_of_fac _ (triplesLift q z' (P ≫ triplePoint q z) (P ≫ tripleArrow q z) L h₁ h₂)
    (triples_ext ?_ ?_ ?_)
  · rw [Category.assoc, endMap_point, triplesLift_point]
  · rw [Category.assoc, endMap_arrow, triplesLift_arrow]
  · rw [Category.assoc, endMap_end, ← Category.assoc, triplesLift_end, hL]

variable {W : SSet.{u}} (hj : j ≫ z = z') (u : arrowTriples (C.ι ≫ q) z ⟶ W)
  (v : arrowTriples q z' ⟶ W)

/-- Compatible maps agree wherever a triple of `C` has its end in the source of `j`. -/
theorem app_eq_of_compatible
    (huv : endMap (C.ι ≫ q) j hj ≫ u = arrowTriplesMap C.ι (q := q) rfl z' ≫ v)
    {d : SimplexCategoryᵒᵖ} {a : (arrowTriples (C.ι ≫ q) z).obj d}
    {b : (arrowTriples q z').obj d}
    (h : (arrowTriplesMap C.ι (q := q) rfl z).app d a = (endMap q j hj).app d b) :
    u.app d a = v.app d b := by
  let A := SSet.yonedaEquiv.symm a
  let P := SSet.yonedaEquiv.symm b
  have e : A ≫ arrowTriplesMap C.ι (q := q) rfl z = P ≫ endMap q j hj :=
    (SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg SSet.yonedaEquiv.symm h).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
  have ep : (A ≫ triplePoint (C.ι ≫ q) z) ≫ C.ι = P ≫ triplePoint q z' := by
    have := congrArg (· ≫ triplePoint q z) e
    rwa [Category.assoc, arrowTriplesMap_point, Category.assoc P, endMap_point,
      ← Category.assoc A] at this
  have ea : A ≫ tripleArrow (C.ι ≫ q) z = P ≫ tripleArrow q z' := by
    have := congrArg (· ≫ tripleArrow q z) e
    rwa [Category.assoc, arrowTriplesMap_arrow, Category.assoc P, endMap_arrow] at this
  have ee : A ≫ tripleEnd (C.ι ≫ q) z = (P ≫ tripleEnd q z') ≫ j := by
    have := congrArg (· ≫ tripleEnd q z) e
    rwa [Category.assoc, arrowTriplesMap_end, Category.assoc P, endMap_end,
      ← Category.assoc P] at this
  have h₁ : (A ≫ triplePoint (C.ι ≫ q) z) ≫ C.ι ≫ q =
      (A ≫ tripleArrow (C.ι ≫ q) z) ≫ source B :=
    (Category.assoc _ _ _).trans ((congrArg (A ≫ ·) (triplePoint_comp _ z)).trans
      (Category.assoc _ _ _).symm)
  have h₂ : (A ≫ tripleArrow (C.ι ≫ q) z) ≫ target B = (P ≫ tripleEnd q z') ≫ z' := by
    rw [ea, Category.assoc, tripleArrow_comp, Category.assoc]
  let Y := triplesLift (C.ι ≫ q) z' (A ≫ triplePoint (C.ι ≫ q) z) (A ≫ tripleArrow (C.ι ≫ q) z)
    (P ≫ tripleEnd q z') h₁ h₂
  have hA : Y ≫ endMap (C.ι ≫ q) j hj = A := by
    refine triples_ext ?_ ?_ ?_
    · rw [Category.assoc, endMap_point, triplesLift_point]
    · rw [Category.assoc, endMap_arrow, triplesLift_arrow]
    · rw [Category.assoc, endMap_end, ← Category.assoc, triplesLift_end, ee]
  have hP : Y ≫ arrowTriplesMap C.ι (q := q) rfl z' = P := by
    refine triples_ext ?_ ?_ ?_
    · rw [Category.assoc, arrowTriplesMap_point, ← Category.assoc, triplesLift_point, ep]
    · rw [Category.assoc, arrowTriplesMap_arrow, triplesLift_arrow, ea]
    · rw [Category.assoc, arrowTriplesMap_end, triplesLift_end]
  have h' : A ≫ u = P ≫ v := by
    rw [← hA, ← hP, Category.assoc, Category.assoc, huv]
  have h'' := congrArg SSet.yonedaEquiv h'
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply] at h''
  exact h''

/-- **Compatible maps glue.** Maps over the base on the triples of `C` and on the triples with
ends in the source of a monomorphism `j` that are compatible glue on their union. -/
theorem exists_desc_triplesUnion [Mono j] {p : W ⟶ B} (hu : u ≫ p = arrowTriples.hom _ z)
    (hv : v ≫ p = arrowTriples.hom _ z')
    (huv : endMap (C.ι ≫ q) j hj ≫ u = arrowTriplesMap C.ι (q := q) rfl z' ≫ v) :
    ∃ t : (triplesUnion q z C (Subcomplex.range j) : SSet.{u}) ⟶ W,
      t ≫ p = (triplesUnion q z C (Subcomplex.range j)).ι ≫ arrowTriples.hom q z ∧
      ∀ w : arrowTriples q z ⟶ W, (triplesUnion q z C (Subcomplex.range j)).ι ≫ w = t →
        arrowTriplesMap C.ι (q := q) rfl z ≫ w = u ∧ endMap q j hj ≫ w = v := by
  let F := arrowTriplesMap C.ι (q := q) rfl z
  let G := endMap q j hj
  let M := triplesUnion q z C (Subcomplex.range j)
  have : Mono F := mono_arrowTriplesMap _ _ _
  have : Mono G := mono_endMap _ _ _
  have hM : M ≤ Subcomplex.range F ⊔ Subcomplex.range G := by
    rintro d y (hy | hy)
    · exact Or.inl (mem_range_arrowTriplesMap q C hy)
    · exact Or.inr (mem_range_endMap q j hj hy)
  obtain ⟨t, ht₁, ht₂⟩ := exists_glue F G M hM u v
    fun d a b h ↦ app_eq_of_compatible q C j hj u v huv h
  have hpt : F ≫ triplePoint q z = triplePoint _ z ≫ C.ι := arrowTriplesMap_point _ _ _
  have hend : G ≫ tripleEnd q z = tripleEnd q z' ≫ j := endMap_end _ _ _
  have memF : ∀ d a, F.app d a ∈ M.obj d := fun d a ↦ Or.inl
    ((congrArg (· ∈ C.obj d) (ConcreteCategory.congr_hom (NatTrans.congr_app hpt d) a)).mpr
      ((triplePoint (C.ι ≫ q) z).app d a).2)
  have memG : ∀ d a, G.app d a ∈ M.obj d := fun d a ↦ Or.inr
    ((congrArg (· ∈ (Subcomplex.range j).obj d)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hend d) a)).mpr ⟨_, rfl⟩)
  refine ⟨t, NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_),
    fun w hw ↦ ⟨?_, ?_⟩⟩
  · change p.app d (t.app d x) = (arrowTriples.hom q z).app d x.1
    obtain ⟨a, ha⟩ | ⟨b, hb⟩ := hM d x.2
    · rw [ht₁ d x a ha, ← ha, ← NatTrans.comp_app_apply F, arrowTriplesMap_hom]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hu d) a
    · rw [ht₂ d x b hb, ← hb, ← NatTrans.comp_app_apply G, endMap_hom]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hv d) b
  · exact NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun a ↦
      (ConcreteCategory.congr_hom (NatTrans.congr_app hw d) ⟨_, memF d a⟩).trans
        (ht₁ d ⟨_, memF d a⟩ a rfl))
  · exact NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun b ↦
      (ConcreteCategory.congr_hom (NatTrans.congr_app hw d) ⟨_, memG d b⟩).trans
        (ht₂ d ⟨_, memG d b⟩ b rfl))

end Union

end SSet.ArrowRetraction
