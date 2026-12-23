/-
Locally constant algebras on the inert morphisms of families of intervals.
-/
import Canon.Lemmas.FactorizationHomology.AssocRL.InertOperators
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.IntervalUnions
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.SymmetricMonoidalCoCartesianCriterion

/-!
# Locally constant algebras and inert morphisms

A morphism of families of disc-like open subsets of `J` under which every member of the target
contains exactly one member of the source, by an isotopy equivalence, goes to a coCartesian edge
under every locally constant algebra on `J`.  The inert morphisms of families of basic intervals are
of this kind.

## Main results

* `ComparisonTheorems.IntervalAlgebra.isCoCartesianEdge_map_of_isIsotopyEquivalence`
* `ComparisonTheorems.IntervalAlgebra.isCoCartesianEdge_discs`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Set InfinityCat
open FactorizationHomology FactorizationHomology.IntervalOp

noncomputable section

namespace ComparisonTheorems.IntervalAlgebra

variable {J : Set ℝ}

/-- The projection of a family to one of its members. -/
def toMember (X : Fam.{u} J) (i : Fin X.card) : X ⟶ Fam.single (X.down.2 i).2 :=
  Fam.homMk (Y := Fam.single (X.down.2 i).2) (FinPtd.rho.{0} X.card i)
    ⟨fun j j' l hj hj' hne => by
      simp only [FinPtd.rho, Option.ite_none_right_eq_some] at hj hj'
      exact absurd (hj.1.trans hj'.1.symm) hne,
    fun j l hj => by
      simp only [FinPtd.rho, Option.ite_none_right_eq_some] at hj
      exact hj.1 ▸ subset_rfl⟩

/-- The projection to a member is coCartesian. -/
theorem isCoCartesianEdge_toMember (X : Fam.{u} J) (i : Fin X.card) :
    IsCoCartesianEdge (IntervalOp.proj.{u} J) (ComposableArrows.mk₁ (toMember X i)) := by
  refine Fam.isCoCartesianEdge_of_mem_eq _ fun j => ?_
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
  refine subset_antisymm (Fam.subset_pushMem X _ (if_pos rfl)) (iUnion₂_subset fun i' hi' => ?_)
  obtain rfl : i' = i := by_contra fun h => Option.some_ne_none _ (hi'.symm.trans (if_neg h))
  exact subset_rfl

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {T : (IntervalOp.{u} J).1 ⟶ V}

/-- Composable morphisms of families go to composable edges. -/
theorem nonempty_compStruct_map {X Y Z : Fam.{u} J} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Nonempty (Edge.CompStruct ((nerve.edgeMk f).map T) ((nerve.edgeMk g).map T)
      ((nerve.edgeMk (f ≫ g)).map T)) :=
  let ⟨σ⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
  ⟨σ.map T⟩

/-- An algebra on `J` keeps the maps of indices. -/
theorem map_edgeMk_comp (hT : T ≫ q = (IntervalOp J).2) {X Y : Fam.{u} J} (f : X ⟶ Y) :
    q.app _ ((nerve.edgeMk f).map T).edge = (nerve.edgeMk ((Fam.index J).map f)).edge :=
  (congrArg (fun φ : (IntervalOp.{u} J).1 ⟶ NFin.{u + 1} =>
    φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f :)) hT).trans
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- **A locally constant algebra sends a morphism of families to a coCartesian edge** if every
member of the target contains exactly one member of the source, by an isotopy equivalence. -/
theorem isCoCartesianEdge_map_of_isIsotopyEquivalence (hq : IsSymmetricMonoidal q)
    (hT : IsSymMonFunctor (IntervalOp J).2 q T) (hT' : IsLocallyConstant J T) {X Y : Fam.{u} J}
    (f : X ⟶ Y) (hf : ∀ j, ∃ i, (∀ i', f.down.1 i' = some j ↔ i' = i) ∧
      IsIsotopyEquivalence J (X.mem i) (Y.mem j)) :
    IsCoCartesianEdge q ((nerve.edgeMk f).map T).edge := by
  have hin := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  refine hq.isCoCartesianEdge_of_rho _ (n := Y.card) ?_ fun j => ?_
  · exact (congrArg (fun φ : (IntervalOp.{u} J).1 ⟶ NFin.{u + 1} =>
      φ.app (op ⦋0⦌) (nerveEquiv.symm Y :)) hT.1).trans (ComposableArrows.ext₀ rfl)
  · obtain ⟨i, hi, h⟩ := hf j
    let c : Fam.single.{u} (X.down.2 i).2 ⟶ Fam.single (Y.down.2 j).2 :=
      Fam.homMk some (Fam.isAdmissible_some_single _ _ h.subset)
    have e : f ≫ toMember Y j = toMember X i ≫ c := Fam.hom_ext (funext fun i' => by
      change (f.down.1 i').bind (FinPtd.rho.{0} Y.card j) = (FinPtd.rho.{0} X.card i i').bind some
      refine Eq.trans ?_ (Option.bind_fun_some _).symm
      by_cases h : i' = i
      · exact (congrArg (Option.bind · _) ((hi i').2 h)).trans ((if_pos rfl).trans (if_pos h).symm)
      · refine Eq.trans ?_ (if_neg h).symm
        cases hj : f.down.1 i' with
        | none => rfl
        | some j' => exact if_neg fun h' : j' = j => h ((hi i').1 (h' ▸ hj)))
    refine ⟨_, (nerve.edgeMk (toMember Y j)).map T, _, hT.2 _ (isCoCartesianEdge_toMember Y j),
      map_edgeMk_comp hT.1 _, nonempty_compStruct_map _ _, ?_⟩
    rw [e]
    obtain ⟨t⟩ := nonempty_compStruct_map (T := T) (toMember X i) c
    refine t.d₁ ▸ IsCoCartesianEdge.long_of_triangle hin t.simplex
      (t.d₂.symm ▸ hT.2 _ (isCoCartesianEdge_toMember X i))
      (t.d₀.symm ▸ isCoCartesianEdge_of_isInvertibleEdge hin _ ?_)
    exact (isInvertibleEdge_iff_edge _).1 (hT' _ _ h)

/-- A basic interval is coloured `L` when it contains the least element. -/
theorem colour_eq_L_iff {I : Set ℝ} :
    IntervalFam.colour J I = .L ↔ ∃ x ∈ I, IsLeast J x := by
  rw [IntervalFam.colour]
  split_ifs with h h' <;> simp [h]

/-- A basic interval is coloured `R` when it contains the greatest element. -/
theorem colour_eq_R_iff {I : Set ℝ} (hI : IsBasic J I) :
    IntervalFam.colour J I = .R ↔ ∃ x ∈ I, IsGreatest J x := by
  have key : (∃ x ∈ I, IsLeast J x) → ¬ ∃ x ∈ I, IsGreatest J x := by
    rintro ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
    obtain ⟨hIJ, -, hc, -, hn⟩ := hI
    have : I = Icc x y := subset_antisymm (fun z hz => ⟨hx'.2 (hIJ hz), hy'.2 (hIJ hz)⟩)
      (hc.out hx hy)
    exact hn (this ▸ isCompact_Icc)
  rw [IntervalFam.colour]
  split_ifs with h h'
  · simp [key h]
  · simp [h']
  · simp [h']

/-- The inclusion of a basic interval in one of the same colour is an isotopy equivalence. -/
theorem isIsotopyEquivalence_of_colour {I I' : Set ℝ} (hI : IsBasic J I) (hI' : IsBasic J I')
    (h : I ⊆ I') (hc : IntervalFam.colour J I = IntervalFam.colour J I') :
    IsIsotopyEquivalence J I I' := by
  refine ⟨1, fun _ => I, fun _ => I', fun _ => ⟨hI, hI', h, fun x hx hx' => ?_⟩,
    fun i j hij => absurd (Subsingleton.elim i j) hij, (iUnion_const I).symm,
      (iUnion_const I').symm⟩
  rcases hx' with hx' | hx'
  · obtain ⟨y, hy, hy'⟩ := colour_eq_L_iff.1 (hc.trans (colour_eq_L_iff.2 ⟨x, hx, hx'⟩))
    exact hx'.unique hy' ▸ hy
  · obtain ⟨y, hy, hy'⟩ := (colour_eq_R_iff hI).1 (hc.trans ((colour_eq_R_iff hI').2 ⟨x, hx, hx'⟩))
    exact hx'.unique hy' ▸ hy

/-- The edge of a morphism of families of basic intervals. -/
theorem discs_mk₁ {X Y : IntervalFam.{u} J} (f : X ⟶ Y) :
    (IntervalFam.discs J).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      (nerve.edgeMk ((IntervalFam.toFam J).map f)).edge :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **A locally constant algebra on `J` sends inert morphisms of families of basic intervals to
coCartesian edges.** -/
theorem isCoCartesianEdge_discs (hq : IsSymmetricMonoidal q)
    (hT : IsSymMonFunctor (IntervalOp J).2 q T) (hT' : IsLocallyConstant J T)
    {X Y : IntervalFam.{u} J} {f : X ⟶ Y} (hf : AssocRL.Operators.IsInert f.1) :
    IsCoCartesianEdge q ((IntervalFam.discs J ≫ T).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  refine (congrArg (fun e => IsCoCartesianEdge q (T.app _ e)) (discs_mk₁ f)).mpr
    (isCoCartesianEdge_map_of_isIsotopyEquivalence hq hT hT' _ fun j => ?_)
  obtain ⟨i, hi, hi'⟩ := hf.1 j
  exact ⟨i, fun i' => ⟨hi' i', fun h => h ▸ hi⟩, isIsotopyEquivalence_of_colour (X.down.2 i).2
    (Y.down.2 j).2 (f.2.1 i j hi) (hf.2 i j hi)⟩

end ComparisonTheorems.IntervalAlgebra

end
