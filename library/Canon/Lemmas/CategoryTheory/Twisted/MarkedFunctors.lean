/-
Quasi-isomorphic marked categories from two functors on one category.
-/
import Canon.Lemmas.CategoryTheory.Twisted.MarkedFamilies
import Canon.Lemmas.CategoryTheory.Twisted.Objects

/-!
# Marked categories of twisted complexes under two functors

Let `F : E ⥤ C` and `G : E ⥤ D` be monoidal functors that are quasi-isomorphisms on morphisms. The
images of the unions of copies of a twisted complex over `E` with objects of `E` under the two
functors give quasi-isomorphic marked categories, if the classes of morphisms agree over `E`.

## Main definitions

* `CategoryTheory.TwistedComplexes.unions`: the unions of copies of a twisted complex with objects.

## Main results

* `CategoryTheory.TwistedComplexes.joined_map`
-/

universe u

noncomputable section

namespace CategoryTheory

theorem DGSymmetricMonoidalCategory.ClosedIso.power_base {R : Type*} [CommRing R] {C : Type*}
    [Category* C] [Preadditive C] [Linear R C] [ChainDGCategory R C]
    [DGSymmetricMonoidalCategory R C] {c c' : C} (h : ClosedIso c c') (X : C) :
    ∀ n, ClosedIso (DGSymmetricMonoidalCategory.power c n X)
      (DGSymmetricMonoidalCategory.power c' n X)
  | 0 => refl X
  | n + 1 => h.tensor (h.power_base X n)

namespace TwistedComplexes

open ChainDGCategory ChainFactorization DGSymmetricMonoidalCategory FurtherNotions.OpenCategory
  ObjectFamily MarkedCategory

variable {K : Type u} [Field K] {S : Type u} {o : S} {I : Type u} {op : S → S → S}
  {E : Type u} [Category.{u} E] [Preadditive E] [Linear K E] [ChainDGCategory K E]
  [DGSymmetricMonoidalCategory K E] {C : Type u} [Category.{u} C] [Preadditive C] [Linear K C]
  [ChainDGCategory K C] [DGSymmetricMonoidalCategory K C] {D : Type u} [Category.{u} D]
  [Preadditive D] [Linear K D] [ChainDGCategory K D] [DGSymmetricMonoidalCategory K D]

/-- The unions of copies of a twisted complex `X` with the objects `q s`, as a family. -/
def unions (X : TwistedComplexes.{u} K E) (n : S → ℕ) (q : S → E)
    (hn : ∀ s t, n (op s t) = n s + n t)
    (hq : ∀ s t, ClosedIso (tensorObj (q s) (q t)) (q (op s t))) :
    ObjectFamily K (TwistedComplexes.{u} K E) op :=
  powers X n (fun s => (inclusion K E).obj (q s)) hn fun s t =>
    ClosedIso.trans ⟨asIso ((inclusion K E).μ (q s) (q t)), (inclusion K E).μ_mem _ _⟩
      ((inclusion K E).closedIso_map (hq s t))

section

variable {X : TwistedComplexes.{u} K E} {n : S → ℕ} {q : S → E}
  {hn : ∀ s t, n (op s t) = n s + n t} {hq : ∀ s t, ClosedIso (tensorObj (q s) (q t)) (q (op s t))}

theorem closedIso_unions {s : S} (h : n s = 0) :
    ClosedIso ((inclusion K E).obj (q s)) ((unions X n q hn hq).obj s) := by
  show ClosedIso _ (power X (n s) ((inclusion K E).obj (q s)))
  rw [h]
  exact .refl _

theorem isSelfUnit_unions (h₀ : n o = 0) (h : IsSelfUnit (R := K) (q o)) :
    IsSelfUnit (R := K) ((unions X n q hn hq).obj o) :=
  (h.map (inclusion K E) (inclusion_bijective _ _).2).of_closedIso (closedIso_unions h₀)

theorem exists_hasRank_unions (hX : ∃ r, Twisted.HasRank X r) (s : S) :
    ∃ r, Twisted.HasRank ((unions X n q hn hq).obj s) r :=
  exists_hasRank_power (R := K) hX ⟨fun _ => 0, hasRank_inclusion (q s) _⟩ (n s)

theorem closedIso_map_unions (F : DGSymmetricMonoidalFunctor K E C) [∀ X Y, IsIso (F.μ X Y)]
    {U : TwistedComplexes.{u} K C} (hU : ClosedIso ((map F).obj X) U) (s : S) :
    ClosedIso ((map F).obj ((unions X n q hn hq).obj s))
      (power U (n s) ((inclusion K C).obj (F.obj (q s)))) :=
  ((map F).closedIso_power X _ (n s)).symm.trans ((hU.power_base _ (n s)).trans
    (ClosedIso.power _ ⟨inclusionIso F (q s), inclusionIso_mem F (q s)⟩ (n s)))

end

/-- **Images under two functors.** The images of the unions of copies of `X` with the objects `q s`
under `F` and `G` give quasi-isomorphic marked categories. -/
theorem joined_map (F : DGSymmetricMonoidalFunctor K E C) [∀ X Y, IsIso (F.μ X Y)]
    (G : DGSymmetricMonoidalFunctor K E D) [∀ X Y, IsIso (G.μ X Y)]
    (hF : ∀ X Y, IsHomologyIso (d X Y) (d (F.obj X) (F.obj Y))
      (LeftModule.restrictScalarsMonoidalMap F X Y))
    (hG : ∀ X Y, IsHomologyIso (d X Y) (d (G.obj X) (G.obj Y))
      (LeftModule.restrictScalarsMonoidalMap G X Y)) {V : I → MorphismProperty C}
    (hV : ∀ i, IsHomological K (V i)) {V' : I → MorphismProperty D}
    (hV' : ∀ i, IsHomological K (V' i)) (n : S → ℕ) (q : S → E)
    (hn : ∀ s t, n (op s t) = n s + n t)
    (hq : ∀ s t, ClosedIso (tensorObj (q s) (q t)) (q (op s t))) {X : TwistedComplexes.{u} K E}
    (hX : ∃ r, Twisted.HasRank X r) {T : I → Set S} (h₀ : n o = 0)
    (hu : IsSelfUnit (R := K) (q o)) (hT : ∀ i, ∀ s ∈ T i, n s = 0)
    (hVV' : ∀ i, ∀ s ∈ T i, ∀ t ∈ T i, ∀ e : q s ⟶ q t, d _ _ e = 0 →
      (V i (F.map e) ↔ V' i (G.map e))) {x : ObjectFamily K (TwistedComplexes.{u} K C) op}
    {hx' : IsSelfUnit (R := K) (x.obj o)} {U : TwistedComplexes.{u} K C}
    (hU : ClosedIso ((map F).obj X) U)
    (hx : ∀ s, ClosedIso (power U (n s) ((inclusion K C).obj (F.obj (q s)))) (x.obj s))
    {y : ObjectFamily K (TwistedComplexes.{u} K D) op} {hy' : IsSelfUnit (R := K) (y.obj o)}
    (hy : ∀ s, ClosedIso (power ((map G).obj X) (n s) ((inclusion K D).obj (G.obj (q s))))
      (y.obj s)) :
    Joined (ofFamily x hx' T fun i => isHomological_classOf (hV i))
      (ofFamily y hy' T fun i => isHomological_classOf (hV' i)) := by
  let z := unions X n q hn hq
  have hz : IsSelfUnit (R := K) (z.obj o) := isSelfUnit_unions h₀ hu
  have hW i := (isHomological_classOf.{u} (hV i)).inverseImage (map F).toFunctor
  refine .trans _ (ofFamily z hz T hW) _ (.symm _ _ (Joined.of_functor (map F)
    (fun s => (closedIso_map_unions F hU s).trans (hx s)) (fun s t => ?_)
      fun _ _ _ _ _ _ _ => Iff.rfl)) (Joined.of_functor (map G)
        (fun s => (closedIso_map_unions G (.refl _) s).trans (hy s)) (fun s t => ?_)
          fun i s hs t ht f hf => ?_)
  · obtain ⟨r, hr⟩ := exists_hasRank_unions hX s
    obtain ⟨r', hr'⟩ := exists_hasRank_unions hX t
    exact isHomologyIso_map F hr hr' fun i j => hF _ _
  · obtain ⟨r, hr⟩ := exists_hasRank_unions hX s
    obtain ⟨r', hr'⟩ := exists_hasRank_unions hX t
    exact isHomologyIso_map G hr hr' fun i j => hG _ _
  · exact classOf_map_iff_of_closedIso (hV i) (hV' i) (hVV' i s hs t ht)
      (closedIso_unions (hT i s hs)) (closedIso_unions (hT i t ht)) hf

end TwistedComplexes

end CategoryTheory
