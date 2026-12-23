import Canon.HigherCat.FreeWithDuals
import Canon.HigherCat.PointedEvaluation
import Canon.Lemmas.Bordism.Higher.TautologicalBundle
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.Lemmas.FurtherTheorems.NormalTangles.Delooping
import Canon.Lemmas.FurtherTheorems.NormalTangles.FramePlane
import Canon.Lemmas.FurtherNotions.FreeTangles.CellUlift
import Canon.FurtherTheorems.NormalTangles.Proofs.LabelCount

/-!
# Tangles with trivialised normal bundles are not free on one object

A tangle whose normal bundle is trivialised is a tangle with labels in the space of frames. In
dimension zero such a tangle is a finite set of points of `ℝ^k` with frames of `ℝ^k`, so each point
has one of two signs. The number of points with a given sign is an invariant with values in the
delooping of the natural numbers, which has adjoints. So monoidal functors to categories with
adjoints are not determined by their value at one object, and the tangles are not free on it. This
is why the framings of `HigherTangle.Tang` are nullhomotopies of the Gauss map.

## Main definitions

* `FurtherTheorems.NormalTangles.normallyFramed k n`: the tangles with trivialised normal bundles.

## Main results

* `FurtherTheorems.NormalTangles.span_label_eq`: their labels are frames of the normal spaces.
* `FurtherTheorems.NormalTangles.not_isFreeKMonoidalWithDualsOn_labelled`: points with labels of two
  kinds are not free on one object.
* `FurtherTheorems.NormalTangles.not_isFreeKMonoidalWithDualsOn_normallyFramed_zero`: nor are points
  with frames of their normal spaces.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle HigherCat TangleGeneral.Labels
  FurtherNotions.FreeTangles

attribute [local instance] RealGrassmannian.topology

universe u

noncomputable section

namespace FurtherTheorems.NormalTangles

section Strict

variable {N : ℕ} {A₀ A B₀ B X : NUpleSimplicialSpace.{u} N} {j : A₀ ⟶ A} {i : B₀ ⟶ B} {x : X.Obj}

/-- A strict map that is constant on the base is a pointed map. -/
def ofStrict (F : A ⟶ X) (h : j ≫ F = A₀.constAt x) : Δ[0] ⟶ pointedMapSpace j X x :=
  hoPullback.lift (a := SSet.const (coherentNat.ofNatTrans F)) (b := 𝟙 _)
    (by rw [SSet.const_comp, coherentNat.precomp_ofNatTrans, h, Category.id_comp])

/-- The values of a strict pointed map. -/
theorem ofStrict_evalAt (F : A ⟶ X) (h : j ≫ F = A₀.constAt x)
    (K : (Fin N → SimplexCategory)ᵒᵖ) (a : A.obj K _⦋0⦌) :
    ofStrict F h ≫ pointedMapSpace.evalAt j X x K a = SSet.const ((F.app K).app (op ⦋0⦌) a) := by
  rw [ofStrict, pointedMapSpace.evalAt, pointedMapSpace.forget, hoPullback.lift_fst_assoc,
    SSet.const_comp, coherentNat.evalAt_ofNatTrans]

/-- The restriction of a strict pointed map. -/
theorem ofStrict_map (F : A ⟶ X) (h : j ≫ F = A₀.constAt x) (f₀ : B₀ ⟶ A₀) (f : B ⟶ A)
    (w : i ≫ f = f₀ ≫ j) : ofStrict F h ≫ pointedMapSpace.map f₀ f w X x =
      ofStrict (f ≫ F) (by rw [← Category.assoc, w, Category.assoc, h,
        NUpleSimplicialSpace.comp_constAt]) := by
  rw [ofStrict, pointedMapSpace.map, hoPullback.lift_map, ofStrict]
  exact hoPullback.lift_congr _ (by rw [SSet.const_comp, coherentNat.precomp_ofNatTrans])
    (Category.comp_id _)

end Strict

/-- Two strict maps from a free higher category to one with discrete levels are equal if they have
the same value at the generator. -/
theorem app_eq_of_isFree {n k : ℕ} {A₀ A : NUpleSimplicialSpace.{0} (k + n)} {j : A₀ ⟶ A}
    {a : A.obj (op (cellIndex (k + n) k)) _⦋0⦌} (h : IsFreeKMonoidalWithDualsOn.{u} j a)
    {S : (Fin (k + n) → SimplexCategory)ᵒᵖ ⥤ Type u} (hS : IsCompleteNFoldSegal (S ⋙ discrete))
    (hd : HasAdjoints (S ⋙ discrete)) {x : NUpleSimplicialSpace.Obj (S ⋙ discrete)}
    {F G : A ⋙ SSet.uliftFunctor.{u, 0} ⟶ S ⋙ discrete}
    (hF : Functor.whiskerRight j SSet.uliftFunctor.{u, 0} ≫ F = NUpleSimplicialSpace.constAt _ x)
    (hG : Functor.whiskerRight j SSet.uliftFunctor.{u, 0} ≫ G = NUpleSimplicialSpace.constAt _ x)
    (e : (F.app _).app (op ⦋0⦌) (ULift.up a) = (G.app _).app (op ⦋0⦌) (ULift.up a))
    (K : (Fin (k + n) → SimplexCategory)ᵒᵖ) (b : (A ⋙ SSet.uliftFunctor.{u, 0}).obj K _⦋0⦌) :
    (F.app K).app (op ⦋0⦌) b = (G.app K).app (op ⦋0⦌) b := by
  have hFG : representable.desc (C := A ⋙ SSet.uliftFunctor.{u, 0}) (ULift.up a) ≫ F =
      representable.desc (C := A ⋙ SSet.uliftFunctor.{u, 0}) (ULift.up a) ≫ G :=
    (desc_comp F _).trans ((congrArg representable.desc e).trans (desc_comp G _).symm)
  have hvw : SSet.π₀.mk (SSet.yonedaEquiv (ofStrict F hF)) =
      SSet.π₀.mk (SSet.yonedaEquiv (ofStrict G hG)) := by
    obtain ⟨-, -, b₀, hb, H⟩ := h
    refine (H _ hS hd x).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    refine congrArg SSet.π₀.mk ?_
    refine (SSet.yonedaEquiv_comp _ _).symm.trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _))
    rw [ofStrict_map, ofStrict_map]
    congr 2
  have h1 := congrArg (SSet.mapπ₀ (pointedMapSpace.evalAt _ _ x K b)) hvw
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp,
    ofStrict_evalAt, ofStrict_evalAt, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h1
  exact (π₀DiscreteEquiv _).symm.injective h1

section Points

variable {k : ℕ} {P : Type} [TopologicalSpace P]
  {π : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))))}

/-- Empty tangles have no points. -/
theorem emptyLabelled_countMap {U : Set P} (hU : IsClopen U) {A : Type u} [AddCommMonoid A]
    (m : A) : Functor.whiskerRight (emptyLabelled π) SSet.uliftFunctor.{u, 0} ≫ countMap π hU m =
      NUpleSimplicialSpace.constAt _ (barSet.zero A (zeroIndex (k + 0))) := by
  ext K L I
  refine Subtype.ext (funext fun p => funext fun q => ?_)
  have h : count (LabelledSimplex.empty π I.down) U p q = 0 :=
    (congrArg Set.ncard (Set.eq_empty_iff_forall_notMem.2 fun x _ => x.2.elim)).trans
      (Set.ncard_empty _)
  exact (congrArg (· • m) h).trans (zero_nsmul m)

/-- The lowest interval in each direction of the `k`-cell. -/
abbrev lowest (k : ℕ) : GridVertex (cellIndex (k + 0) k) := GridVertex.low _

/-- The highest interval in each direction of the `k`-cell. -/
abbrev highest (k : ℕ) : GridVertex (cellIndex (k + 0) k) := GridVertex.high _

/-- A point without label in a set is not counted. -/
theorem count_labelledPoint_of_notMem {U : Set P} {z : P} (hz : π z = basePoint 0 k 0) (h : z ∉ U) :
    count (labelledPoint π z hz) U (lowest k) (highest k) = 0 :=
  (congrArg Set.ncard (Set.eq_empty_iff_forall_notMem.2 fun _ hx => h hx.1.1)).trans
    (Set.ncard_empty _)

/-- A point with label in a set is one point. -/
theorem count_labelledPoint_of_mem {U : Set P} {z : P} (hz : π z = basePoint 0 k 0) (h : z ∈ U) :
    count (labelledPoint π z hz) U (lowest k) (highest k) = 1 := by
  have hbox : ∀ i,
      (standardIntervals (cellIndex (k + 0) k i).len 0).a 0 (ExtSimplex.vertex 0) < 0 ∧
        0 < (standardIntervals (cellIndex (k + 0) k i).len 0).b (Fin.last _)
          (ExtSimplex.vertex 0) := by
    intro i
    rw [show cellIndex (k + 0) k i = ⦋1⦌ from if_pos i.2]
    constructor <;> norm_num [standardIntervals]
  refine Set.ncard_eq_one.2 ⟨⟨(0, 0, ExtSimplex.vertex 0), rfl, fun _ => rfl, hbox⟩,
    Set.ext fun x => ⟨fun hx => ?_, ?_⟩⟩
  · exact Subtype.ext (Prod.ext x.2.1 (Prod.ext (funext fun i => x.2.2.1 i) hx.2))
  · rintro rfl
    exact ⟨⟨h, hbox⟩, rfl⟩

/-- If the tangles are free on an object, two numbers of points with labels in given sets, counted
with weights, agree at every tangle as soon as they agree at this object. -/
theorem count_eq_of_isFree {a : (Labelled π).obj (op (cellIndex (k + 0) k)) _⦋0⦌}
    (h : IsFreeKMonoidalWithDualsOn.{u} (n := 0) (k := k) (emptyLabelled π) a) {V W : Set P}
    (hV : IsClopen V) (hW : IsClopen W) {m m' : ℕ}
    (e : count a V (lowest k) (highest k) * m = count a W (lowest k) (highest k) * m')
    (b : (Labelled π).obj (op (cellIndex (k + 0) k)) _⦋0⦌) :
    count b V (lowest k) (highest k) * m = count b W (lowest k) (highest k) * m' := by
  have hlen : ∀ j, (cellIndex (k + 0) k j).len = 1 := fun j => congrArg SimplexCategory.len
    (if_pos j.2)
  have he : ∀ b : (Labelled π).obj (op (cellIndex (k + 0) k)) _⦋0⦌,
      (((countMap π hV (ULift.up.{u} m)).app (op (cellIndex (k + 0) k))).app (op ⦋0⦌)
          (ULift.up b) =
        ((countMap π hW (ULift.up.{u} m')).app (op (cellIndex (k + 0) k))).app (op ⦋0⦌)
          (ULift.up b)) ↔
      count b V (lowest k) (highest k) * m = count b W (lowest k) (highest k) * m' := fun b =>
    ⟨fun h => congrArg (fun f => ULift.down (f.1 (lowest k) (highest k))) h,
      fun h => barSet.ext_of_len_eq_one hlen (ULift.down_injective h)⟩
  exact (he b).1 (app_eq_of_isFree h
    (isCompleteNFoldSegal_bar _ _ fun _ _ h => ULift.ext _ _
      (Nat.add_eq_zero_iff.1 (congrArg ULift.down h)).1) (hasAdjoints_bar _ _)
    (emptyLabelled_countMap hV _) (emptyLabelled_countMap hW _) ((he a).2 e) _ (ULift.up b))

/-- **Points with labels of two kinds are not free on one object.** If the space of labels has two
parts, the tangles of dimension zero with labels do not form the free higher category with duals
on any of their objects. -/
theorem not_isFreeKMonoidalWithDualsOn_labelled {U : Set P} (hU : IsClopen U) (h₁ : U.Nonempty)
    (h₂ : Uᶜ.Nonempty) (a : (Labelled π).obj (op (cellIndex (k + 0) k)) _⦋0⦌) :
    ¬ IsFreeKMonoidalWithDualsOn.{u} (n := 0) (k := k) (emptyLabelled π) a := by
  intro h
  obtain ⟨z₁, hz₁⟩ := h₁
  obtain ⟨z₂, hz₂⟩ := h₂
  have hπ : ∀ z, π z = basePoint 0 k 0 := fun z =>
    (RealGrassmannian.subsingleton_of_finrank_eq (by simp)).elim _ _
  have e₂ := count_eq_of_isFree h hU hU.compl (mul_comm _ _) (labelledPoint π z₂ (hπ z₂))
  rw [count_labelledPoint_of_notMem _ hz₂, count_labelledPoint_of_mem _ hz₂, zero_mul,
    one_mul] at e₂
  have e₁ := count_eq_of_isFree h hU hU (m := 1) (m' := 0) (by rw [← e₂, zero_mul, zero_mul])
    (labelledPoint π z₁ (hπ z₁))
  rw [count_labelledPoint_of_mem _ hz₁] at e₁
  exact one_ne_zero e₁

end Points

/-- The tangles of dimension `n` in `ℝ^(k+n)` with trivialised normal bundles: tangles with a frame
of the normal space at each point that depends continuously on the point. -/
abbrev normallyFramed (k n : ℕ) : NUpleSimplicialSpace.{0} (k + n) :=
  Labelled (framePlane (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) (0 + k))

/-- The label of a point is a frame of the normal space: its vectors span the orthogonal complement
of the tangent space. -/
theorem span_label_eq {k n l : ℕ} {K : Fin (k + n) → ℕ}
    (σ : LabelledSimplex (framePlane (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) (0 + k)) K l)
    (q : points σ.M) : Submodule.span ℝ (Set.range (σ.label q).1) =
      (StableFraming.self _).gaussPlane (fibre σ.M q.1.2) q.1.1 :=
  (Submodule.range_starProjection _).symm.trans (σ.toSubmodule_label q)

/-- **Points with frames are not free on one object.** For `k ≥ 1` the tangles of dimension zero in
`ℝ^k` with trivialised normal bundles do not form the free `k`-monoidal higher category with duals
on any of their objects, because a point has two framings up to homotopy. -/
theorem not_isFreeKMonoidalWithDualsOn_normallyFramed_zero {k : ℕ} (hk : 0 < k)
    (a : (normallyFramed k 0).obj (op (cellIndex (k + 0) k)) _⦋0⦌) :
    ¬ IsFreeKMonoidalWithDualsOn.{u} (n := 0) (k := k) (emptyLabelled _) a := by
  obtain ⟨U, hU, h₁, h₂⟩ := exists_isClopen_frames
    (E := EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))) (c := 0 + k) (by simp) (by omega)
  exact not_isFreeKMonoidalWithDualsOn_labelled hU h₁ h₂ a

end FurtherTheorems.NormalTangles
