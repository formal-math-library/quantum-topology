import Canon.AlgebraicGeometry.RanSpace.FactorizationCategory.MarkedFamily
import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.Labels
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.CommutativeModules.ModuleAtPoint
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare

/-!
# Tensor powers of a commutative algebra over finite sets

Let `A` be a commutative algebra in a symmetric monoidal infinity-category.  The tensor powers
`A^{⊗ S}` over the finite subsets `S` of a set form a factorization algebra: the power over a union
of disjoint sets is the tensor product of the powers over them.  With all coherence they are a
functor on the finite families of finite subsets.  A module `N` over `A` and a finite subset `z`
give the factorization module `S ↦ N ⊗ A^{⊗ (S ∖ z)}` on the finite subsets `S` that contain `z`: a
functor on the families in which such a set is marked, or none.

## Main definitions

* `ComplementaryLemmas.PointFamily.points`: the points of the members of a family.
* `ComplementaryLemmas.PointFamily.places`: the points outside `z`, and the marked member.
* `ComplementaryLemmas.IsPushforward`: transport of a family of objects.

## Main results

* `ComplementaryLemmas.PointFamily.exists_powers`: the tensor powers of an algebra.
* `ComplementaryLemmas.PointFamily.exists_module`: their products with a module.
-/

universe u

open CategoryTheory InfinityCat Simplicial SSet MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace ComplementaryLemmas

section Pushforward

variable {K : Type u} [Category.{0} K] {F G : K ⥤ FinPtd.{u}} {E : SSet.{u}} {q : E ⟶ NFin.{u}}

/-- The family `s` over `G` is the transport of the family `a` over `F` along a transformation. -/
def IsPushforward (q : E ⟶ NFin.{u}) (α : F ⟶ G) (a s : nerve K ⟶ E) : Prop :=
  ∃ H : nerve K ⊗ Δ[1] ⟶ E, H ≫ q = nerveHomotopy α ∧ ι₀ ≫ H = a ∧ ι₁ ≫ H = s ∧
    ∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H))

variable {α : F ⟶ G} {a s : nerve K ⟶ E}

/-- The transport lies over the second functor. -/
theorem IsPushforward.comp_eq (h : IsPushforward q α a s) : s ≫ q = nerveMap G := by
  obtain ⟨H, hH, -, rfl, -⟩ := h
  exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hH).trans (ι₁_nerveHomotopy α))

/-- The transport keeps coCartesian edges. -/
theorem IsPushforward.isCoCartesianEdge (hq : IsCoCartesianFibration q)
    (h : IsPushforward q α a s) {e : (nerve K) _⦋1⦌} (he : IsCoCartesianEdge q (a.app _ e)) :
    IsCoCartesianEdge q (s.app _ e) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨H, -, rfl, rfl, hc⟩ := h
  exact isCoCartesianEdge_app_end hq.1 H e he hc

/-- Transport along a transformation. -/
theorem exists_isPushforward (hq : IsCoCartesianFibration q) (α : F ⟶ G) {a : nerve K ⟶ E}
    (ha : a ≫ q = nerveMap F) : ∃ s, IsPushforward q α a s := by
  obtain ⟨H, hH, hH₀, hc⟩ := hq.exists_coCartesian_homotopy a (nerveHomotopy α)
    ((ι₀_nerveHomotopy α).trans ha.symm)
  exact ⟨_, H, hH, hH₀, rfl, hc⟩

/-- Transport along a transformation, with a given restriction to a subcategory. -/
theorem IsPushforward.exists_extension (hq : IsCoCartesianFibration q) {J : Type u} [Category.{0} J]
    (j : J ⥤ K) [Mono (nerveMap j)] (α : F ⟶ G) {a : nerve K ⟶ E} (ha : a ≫ q = nerveMap F)
    {s : nerve J ⟶ E} (hs : IsPushforward q (Functor.whiskerLeft j α) (nerveMap j ≫ a) s) :
    ∃ t, IsPushforward q α a t ∧ nerveMap j ≫ t = s := by
  obtain ⟨H, hH, hH₀, rfl, hc⟩ := hs
  obtain ⟨T, hT, hTj, hT₀, hTc⟩ := hq.exists_coCartesian_homotopy_of_mono (nerveMap j) a
    (nerveHomotopy α) H ((ι₀_nerveHomotopy α).trans ha.symm)
    (hH.trans (nerveMap_whiskerRight_nerveHomotopy j α).symm) hH₀ hc
  exact ⟨_, ⟨T, hT, hT₀, rfl, hTc⟩, by rw [← hTj, ι₁_comp_assoc]⟩

end Pushforward

namespace PointFamily

variable {P : Type u}

variable (P) in
/-- The points of the members of a family, as labels. -/
def points : Labels (index P) (Option P) where
  Has S i r := r.elim False (· ∈ S.set i)
  finite S i := by
    refine Set.Finite.to_subtype (Set.Finite.subset ((S.set i).finite_toSet.image some) ?_)
    rintro (_ | p) h
    exacts [h.elim, ⟨p, h, rfl⟩]
  has_map f _ _ r h hr := by
    cases r with
    | none => exact hr
    | some p => exact f.subset h hr

/-- A morphism that joins disjoint sets is a bijection of the points that are not forgotten. -/
theorem isInert_points {S T : PointFamily P} {f : S ⟶ T} (hf : Hom.IsUnion f) :
    FinPtd.IsInert ((points P).toFinPtd.map f) := by
  refine (points P).isInert_map fun j r hj => ?_
  cases r with
  | none => exact hj.elim
  | some p =>
    obtain ⟨i, hi, hp⟩ := hf j p hj
    refine ⟨i, hp, hi, fun i' hp' hi' => ?_⟩
    by_contra hne
    exact Finset.disjoint_left.1 (f.disjoint hi' hi hne) hp' hp

variable {E : SSet.{u}} {q : E ⟶ NFin.{u}}
  {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

variable (P A) in
/-- **The tensor powers of a commutative algebra**: a map `s` that takes a family of finite sets to
the family of the tensor powers of `A` over them, the tensor product of the values of `A` at the
points, and unions of disjoint sets to tensor products. -/
theorem exists_powers (hq : IsCoCartesianFibration q) :
    ∃ s, IsPushforward q (points P).toIndex
        (nerveMap (points P).toFinPtd ≫ algebraSection q A) s ∧
      ∀ e, IsUnionEdge e → IsCoCartesianEdge q (s.app _ e) := by
  have hA := isOperadMap_algebraSection q A
  obtain ⟨s, hs⟩ := exists_isPushforward hq (points P).toIndex
    (a := nerveMap (points P).toFinPtd ≫ algebraSection q A)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hA.1).trans (Category.comp_id _)))
  exact ⟨s, hs, fun e h => hs.isCoCartesianEdge hq
    (hA.2 ((nerveMap (points P).toFinPtd).app _ e) ⟨isInert_points h, isCoCartesianEdge_id _⟩).2⟩

variable (z : Finset P)

instance : Mono (nerveMap (MarkedFamily.unmarked z)) :=
  (SplitMono.mk _ (MarkedFamily.ofFamilies_toFamilies z)).mono

/-- The points outside `z`, and the marked member, as labels on the families in which a member that
contains `z` is marked, or none. -/
def places : Labels (Under.forget (single z) ⋙ index P) (Option P) where
  Has X i r := r.elim (X.hom.map (0 : Fin 1) = some i)
    fun p => p ∈ X.right.set i ∧ (X.hom.map (0 : Fin 1) = some i → p ∉ z)
  finite X i := by
    refine Set.Finite.to_subtype (Set.Finite.subset
      (((X.right.set i).finite_toSet.image some).insert none) ?_)
    rintro (_ | p) h
    exacts [Or.inl rfl, Or.inr ⟨p, h.1, rfl⟩]
  has_map {X Y} f i j r h hr := by
    have hf : Y.hom.map (0 : Fin 1) = (X.hom.map (0 : Fin 1)).bind f.right.map :=
      congrArg (fun g : single z ⟶ Y.right => g.map (0 : Fin 1)) (Under.w f).symm
    cases r with
    | none =>
      change X.hom.map (0 : Fin 1) = some i at hr
      change Y.hom.map (0 : Fin 1) = some j
      rw [hf, hr]
      exact h
    | some p =>
      refine ⟨f.right.subset h hr.1, fun hj hp => ?_⟩
      obtain ⟨i', hi', hj'⟩ := Option.bind_eq_some_iff.1 (hf.symm.trans hj)
      by_cases hne : i = i'
      · exact hr.2 (hne ▸ hi') hp
      · exact Finset.disjoint_left.1 (f.right.disjoint h hj' hne) hr.1 (X.hom.subset hi' hp)

/-- On the families without a marked member the labels are the points. -/
theorem places_comp_unmarked : ((places z).comp (MarkedFamily.unmarked z) : Labels (index P) (Option P)) =
    points P := by
  refine Labels.ext (funext fun S => funext fun i => funext fun r => ?_)
  cases r with
  | none => exact propext ⟨fun h => (nomatch h), fun h => h.elim⟩
  | some p => exact propext ⟨fun h => h.1, fun h => ⟨h, fun h => (nomatch h)⟩⟩

/-- A morphism that joins disjoint sets is a bijection of the labelled elements that are not
forgotten. -/
theorem isInert_places {X Y : Under (single z)} {f : X ⟶ Y} (hf : Hom.IsUnion f.right) :
    FinPtd.IsInert ((places z).toFinPtd.map f) := by
  have hm : Y.hom.map (0 : Fin 1) = (X.hom.map (0 : Fin 1)).bind f.right.map :=
    congrArg (fun g : single z ⟶ Y.right => g.map (0 : Fin 1)) (Under.w f).symm
  refine (places z).isInert_map fun j r hj => ?_
  cases r with
  | none =>
    obtain ⟨i, hi, hij⟩ := Option.bind_eq_some_iff.1 (hm.symm.trans hj)
    exact ⟨i, hi, hij, fun i' hi' _ => Option.some.inj (hi'.symm.trans hi)⟩
  | some p =>
    obtain ⟨i, hi, hp⟩ := hf j p hj.1
    refine ⟨i, ⟨hp, fun h => hj.2 (hm.trans (Option.bind_eq_some_iff.2 ⟨i, h, hi⟩))⟩, hi,
      fun i' hp' hi' => ?_⟩
    by_contra hne
    exact Finset.disjoint_left.1 (f.right.disjoint hi' hi hne) hp'.1 hp

/-- The marked member. -/
def mark (X : Under (single z)) : Option ((places z).Elem X) :=
  (X.hom.map (0 : Fin 1)).pmap (fun i h => ⟨i, none, h⟩) fun _ h => h

theorem mark_bind {X Y : Under (single z)} (f : X ⟶ Y) :
    (mark z X).bind ((places z).push f) = mark z Y := by
  have hm : Y.hom.map (0 : Fin 1) = (X.hom.map (0 : Fin 1)).bind f.right.map :=
    congrArg (fun g : single z ⟶ Y.right => g.map (0 : Fin 1)) (Under.w f).symm
  refine Option.ext fun y => Option.bind_eq_some_iff.trans ?_
  constructor
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨i, h, hi, rfl⟩ := Option.pmap_eq_some_iff.1 hx
    obtain ⟨hj, e⟩ := (places z).push_eq_some.1 hxy
    obtain ⟨j, r, hr⟩ := y
    obtain rfl := e
    exact Option.pmap_eq_some_iff.2 ⟨j, hr, hr, rfl⟩
  · intro hy
    obtain ⟨j, h, hj, rfl⟩ := Option.pmap_eq_some_iff.1 hy
    obtain ⟨i, hi, hij⟩ := Option.bind_eq_some_iff.1 (hm.symm.trans hj)
    exact ⟨⟨i, none, hi⟩, Option.pmap_eq_some_iff.2 ⟨i, hi, hi, rfl⟩,
      (places z).push_eq_some.2 ⟨hij, rfl⟩⟩

/-- The labelled elements, with the marked member marked. -/
def marked : Under (single z) ⥤ MarkedPointed.{u} :=
  (places z).toMarked (mark z) (mark_bind z)

variable {z} (N : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌)

/-- Without a marked member the values of a module are those of the algebra. -/
theorem unmarked_values : nerveMap (MarkedFamily.unmarked z) ≫ nerveMap (marked z) ≫ MarkedPointed.values N =
    nerveMap ((places z).comp (MarkedFamily.unmarked z)).toFinPtd ≫ algebraSection q A :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    MarkedPointed.values_null N _ fun _ _ => rfl

/-- **The products of the tensor powers with a module**: for a module `N` over `A` a map `M` that
takes a family with a marked member, which contains `z`, to the family of the tensor powers of `A`
over its members, with the factors at the points of `z` in the marked member replaced by one factor
`N`.  On the families without a marked member it is the given map of the tensor powers. -/
theorem exists_module (hq : IsCoCartesianFibration q) {s : nerve (PointFamily P) ⟶ E}
    (hs : IsPushforward q (points P).toIndex
      (nerveMap (points P).toFinPtd ≫ algebraSection q A) s) :
    ∃ M, IsPushforward q (places z).toIndex (nerveMap (marked z) ≫ MarkedPointed.values N) M ∧
      nerveMap (MarkedFamily.unmarked z) ≫ M = s ∧
      ∀ e, IsUnionEdge ((nerveMap (Under.forget (single z))).app _ e) →
        IsCoCartesianEdge q (M.app _ e) := by
  have key : ∀ B : Labels (index P) (Option P), B = points P →
      IsPushforward q B.toIndex (nerveMap B.toFinPtd ≫ algebraSection q A) s := by
    rintro _ rfl
    exact hs
  have h := (congrArg (IsPushforward q ((places z).comp (MarkedFamily.unmarked z)).toIndex · s)
    (unmarked_values (z := z) N)).mpr (key _ (places_comp_unmarked z))
  obtain ⟨M, hM, hMs⟩ := IsPushforward.exists_extension hq (MarkedFamily.unmarked z) (places z).toIndex
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (MarkedPointed.values_comp N))) h
  exact ⟨M, hM, hMs, fun e he => hM.isCoCartesianEdge hq
    (MarkedPointed.isInertPreserving_values N _ (isInert_places z he))⟩

end PointFamily

end ComplementaryLemmas

end
