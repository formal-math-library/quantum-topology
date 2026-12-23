import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.OrderedBase
import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.PointPowers
import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.UnitAlgebras
import Canon.Lemmas.InfinityCat.EquivalenceOverFibration
import Canon.Lemmas.InfinityCat.OrderedMonoidSteps
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Algebra.Order.PUnit

/-!
# A factorization algebra that is not the unit

In an ordered commutative monoid an element `a` with `1 ≤ a` and `a * a ≤ a` is a commutative
algebra, and there is no morphism from it to the unit unless `a ≤ 1`.  The monoid with the elements
`0 < 1 < ∞` is a presentable infinity-category with a symmetric tensor product, in which `∞` is such
an algebra.  Over this base the unit factorization category has factorization algebras that are not
the unit, and sections that are no factorization algebras.

## Main results

* `ComplementaryLemmas.OrderedBase.exists_algebra`: the algebra.
* `ComplementaryLemmas.LaxFactorizationCategory.exists_section_ne_unit`
* `ComplementaryLemmas.LaxFactorizationCategory.exists_algebra_ne_unit`
-/

universe w u

open CategoryTheory SSet Simplicial CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace ComplementaryLemmas

namespace OrderedBase

/-! ### Finite chains -/

section Chain

variable {G : Type} [LinearOrder G] [OrderBot G] [Finite G]

variable (G) in
/-- The nerve of a finite chain is presentable. -/
theorem isPresentable_nerve : InfinityCat.IsPresentable.{w} (nerve G) := by
  have : Small.{w} G := Countable.toSmall _
  refine isPresentable_nerve_of_forall_exists_le (fun S => ?_) fun x S b hne hb hx => ?_
  · rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⊥, isLUB_empty⟩
    · obtain ⟨b, hb, hmax⟩ := Set.exists_max_image S id (Set.toFinite S) hne
      exact ⟨b, hmax, fun c hc => hc hb⟩
  · obtain ⟨y, hy, hmax⟩ := Set.exists_max_image S id (Set.toFinite S) hne
    exact ⟨y, hy, hx.trans (hb.2 hmax)⟩

/-- The product of a finite chain preserves least upper bounds if it preserves the least element. -/
theorem isLUB_mul [CommMonoid G] [MulLeftMono G] (h : ∀ g : G, g * ⊥ = ⊥) (g : G) (S : Set G)
    (b : G) (hb : IsLUB S b) : IsLUB ((g * ·) '' S) (g * b) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · obtain rfl := hb.unique isLUB_empty
    rw [Set.image_empty, h]
    exact isLUB_empty
  · obtain ⟨y, hy, hmax⟩ := Set.exists_max_image S id (Set.toFinite S) hne
    obtain rfl : b = y := hb.unique ⟨hmax, fun c hc => hc hy⟩
    have hg : Monotone (g * ·) := fun _ _ h => mul_le_mul_right h g
    exact (hg.map_isGreatest ⟨hy, hmax⟩).isLUB

end Chain

/-! ### Algebras in an ordered monoid -/

/-- A transformation over the base from the identity of ordered elements makes them larger. -/
theorem le_of_areNaturallyEquivalentOver {B : Type u} [Category.{0} B] {F : B ⥤ PartOrd.{u}}
    {T : nerve (OrderedElements F) ⟶ nerve (OrderedElements F)}
    (h : AreNaturallyEquivalentOver (nerveMap (OrderedElements.π F)) (𝟙 _) T) {b : B}
    {a a' : F.obj b} (hT : T.app (op ⦋0⦌) (nerveEquiv.symm (⟨b, a⟩ : OrderedElements F)) =
      nerveEquiv.symm (⟨b, a'⟩ : OrderedElements F)) : a ≤ a' := by
  obtain ⟨-, H, h₀, h₁, -, hH⟩ := h
  obtain ⟨e, he, -⟩ := hH (nerveEquiv.symm (⟨b, a⟩ : OrderedElements F))
  refine OrderedElements.val_le_of_edge F (Subcomplex.ι _) ?_ (Edge.mk' e) ?_ ?_
  · exact (fibre_ι_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  · exact (congrArg ((nerve (OrderedElements F)).δ 1) he).trans
      ((δ_one_component H _).trans (congrArg (fun φ : nerve _ ⟶ nerve _ => φ.app (op ⦋0⦌) _) h₀))
  · exact (congrArg ((nerve (OrderedElements F)).δ 0) he).trans ((δ_zero_component H _).trans
      ((congrArg (fun φ : nerve _ ⟶ nerve _ => φ.app (op ⦋0⦌) _) h₁).trans hT))

variable {G : Type} [CommMonoid G] [PartialOrder G] [MulLeftMono G] {a : G}

section Copies

variable (h₁ : 1 ≤ a) (h₂ : a * a ≤ a)

/-- The families of copies of `a`. -/
def copiesFunctor : FinPtd.{0} ⥤ OrderedElements (OrderedMonoidModule.monoidFunctor G) :=
  OrderedElements.lift _ (𝟭 _) (fun _ _ => a) fun {m n} f (j : Fin n.card) =>
    (Finset.prod_const (s := Finset.univ.filter
      fun i => (show Fin m.card → Option (Fin n.card) from f) i = some j) a).trans_le
        (OrderedMonoidModule.pow_le_of_mul_le h₁ h₂ _)

/-- The algebra of `a`. -/
def copies : NFin.{0} ⟶ nerve (OrderedElements (OrderedMonoidModule.monoidFunctor G)) :=
  nerveMap (copiesFunctor h₁ h₂)

theorem isOperadMap_copies :
    IsOperadMap (𝟙 NFin.{0}) (OrderedMonoidModule.proj G) (copies h₁ h₂) := by
  refine ⟨rfl, fun e he => ⟨he.1, ?_⟩⟩
  obtain ⟨b, c, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  let f' : Fin b.card → Option (Fin c.card) := f
  refine (congrArg (IsCoCartesianEdge _) (nerveMap_app_mk₁ (copiesFunctor h₁ h₂) f)).mpr
    ((OrderedElements.isCoCartesianEdge_iff _ _).2 (funext fun (j : Fin c.card) => ?_))
  obtain ⟨i, hi, hu⟩ := (show FinPtd.IsInert f from he.1) j
  exact Finset.prod_eq_single_of_mem (s := Finset.univ.filter fun i => f' i = some j)
    (f := fun _ => a) i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
    fun i' hi' hne => absurd (hu i' (Finset.mem_filter.1 hi').2) hne

end Copies

/-- **An algebra without a morphism to the unit**, in the infinity-category of an ordered monoid. -/
theorem exists_algebra_of_le (hX : InfinityCat.IsPresentable.{w} (nerve G))
    (hmul : ∀ (g : G) (S : Set G) (b : G), IsLUB S b → IsLUB ((g * ·) '' S) (g * b))
    (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) (ha : ¬ a ≤ 1) :
    ∃ (V : PresentableBase.{w, 0}) (A : (InfinityCat.operadAlgebras (𝟙 NFin.{0})
      (catElements.proj (PrLTensor.algebraDiagram V)) : SSet.{0}) _⦋0⦌),
    ∀ x u : (underlying (catElements.proj (PrLTensor.algebraDiagram V)) : SSet.{0}) _⦋0⦌,
      x.1 = (algebraSection _ A).app _ (NFin.pt 1) →
      (∃ g, IsCoCartesianEdge (catElements.proj (PrLTensor.algebraDiagram V)) g ∧
        (catElements.proj (PrLTensor.algebraDiagram V)).app _ g = (NFin.fold 0).edge ∧
          (catElements (PrLTensor.algebraDiagram V)).δ 0 g = u.1) → IsEmpty (Edge x u) := by
  have : Quasicategory NFin.{0} := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨c, hW, hc⟩ := exists_isClassifyingEquivalence hX hmul
  have hq := isCoCartesianFibration_catElementsProj (PrLTensor.algebraDiagram (base hX hmul))
  refine ⟨base hX hmul, ?_⟩
  generalize catElements.proj (PrLTensor.algebraDiagram (base hX hmul)) = q at *
  obtain ⟨d, hd, -, hdc⟩ := hc.exists_inverse hq
  have := hq.1
  have := hW.1
  have := quasicategory_of_innerFibration q
  have := quasicategory_of_innerFibration (OrderedMonoidModule.proj G)
  have hce := hc.isEquivalence
  have hde := hd.isEquivalence
  obtain ⟨hcq, -⟩ := hc
  obtain ⟨hdq, -⟩ := hd
  have hA : IsOperadMap (𝟙 NFin.{0}) q (copies h₁ h₂ ≫ d) := by
    have : InnerFibration (d ≫ q) := by rwa [hdq]
    have hi (e) (he) := (isOperadMap_copies h₁ h₂).2 e he
    refine ⟨by rw [Category.assoc, hdq]; exact (isOperadMap_copies h₁ h₂).1, fun e he => ⟨?_,
      (FoundationalLemmas.isCoCartesianEdge_app_iff hde _).2 (by rw [hdq]; exact (hi e he).2)⟩⟩
    exact (congrArg (fun φ => NFin.IsInertEdge (φ.app _ ((copies h₁ h₂).app _ e))) hdq).mpr
      (hi e he).1
  refine ⟨algebraOfOperadMap hA, fun x u hx ⟨g, hg, hgq, hgu⟩ => ⟨fun e => ha ?_⟩⟩
  rw [algebraSection_algebraOfOperadMap] at hx
  let F := OrderedMonoidModule.monoidFunctor G
  let T : (underlying q : SSet.{0}) ⟶ nerve (OrderedElements F) := (underlying q).ι ≫ c
  have hT : T ≫ nerveMap (OrderedElements.π F) = SSet.const (nerveEquiv.symm (FinPtd.of 1)) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hcq).trans (fibre_ι_comp q _))
  let T' : (underlying q : SSet.{0}) ⟶ (fibre (nerveMap (OrderedElements.π F))
    (nerveEquiv.symm (FinPtd.of 1)) : SSet.{0}) := Subcomplex.lift T (range_le_fibre _ _ _ hT)
  have hv (x : (underlying q : SSet.{0}) _⦋0⦌) := OrderedElements.eq_mk_fibreVal F (T'.app _ x)
  have hxu := OrderedElements.val_le_of_edge F T hT e (hv x) (hv u)
  have hax : (fun _ => a : F.obj (FinPtd.of 1)) ≤ OrderedElements.fibreVal F (T'.app _ x) := by
    refine le_of_areNaturallyEquivalentOver hdc (Eq.trans ?_ (hv x))
    refine Eq.trans ?_ (congrArg (c.app (op ⦋0⦌)) hx).symm
    exact congrArg (fun x => c.app (op ⦋0⦌) (d.app (op ⦋0⦌) x)) (ComposableArrows.ext₀ rfl)
  have : InnerFibration (c ≫ OrderedMonoidModule.proj G) := by rwa [hcq]
  have hg' := (FoundationalLemmas.isCoCartesianEdge_app_iff hce g).2 (by rwa [hcq])
  obtain ⟨⟨b, v⟩, y, f, hf⟩ := ComposableArrows.mk₁_surjective (c.app (op ⦋1⦌) g)
  rw [hf] at hg'
  have hb : b = FinPtd.of 0 := by
    have h := (congrArg (fun φ => φ.app (op ⦋1⦌) g) hcq).trans hgq
    exact congrArg (fun x : ComposableArrows FinPtd.{0} 1 => x.obj 0)
      ((congrArg ((OrderedMonoidModule.proj G).app (op ⦋1⦌)) hf).symm.trans h)
  have hy : y = ⟨FinPtd.of 1, OrderedElements.fibreVal F (T'.app _ u)⟩ :=
    congrArg (fun x : ComposableArrows (OrderedElements F) 0 => x.obj 0)
      ((congrArg ((nerve (OrderedElements F)).δ 0) hf).symm.trans
        ((δ_naturality_apply c 0 g).symm.trans ((congrArg (c.app (op ⦋0⦌)) hgu).trans (hv u))))
  subst hb hy
  have hu := congrFun ((OrderedElements.isCoCartesianEdge_iff F f).1 hg') (0 : Fin 1)
  let f' : Fin 0 → Option (Fin 1) := f.1
  exact (hax.trans hxu (0 : Fin 1)).trans_eq (hu.symm.trans
    (Finset.prod_eq_one (s := Finset.univ.filter fun i => f' i = some (0 : Fin 1))
      (f := (v : Fin 0 → G)) fun i _ => i.elim0))

/-- **An algebra without a morphism to the unit**: the greatest element of the chain `0 < 1 < ∞`. -/
theorem exists_algebra : ∃ (V : PresentableBase.{w, 0}) (A : (InfinityCat.operadAlgebras
      (𝟙 NFin.{0}) (catElements.proj (PrLTensor.algebraDiagram V)) : SSet.{0}) _⦋0⦌),
    ∀ x u : (underlying (catElements.proj (PrLTensor.algebraDiagram V)) : SSet.{0}) _⦋0⦌,
      x.1 = (algebraSection _ A).app _ (NFin.pt 1) →
      (∃ g, IsCoCartesianEdge (catElements.proj (PrLTensor.algebraDiagram V)) g ∧
        (catElements.proj (PrLTensor.algebraDiagram V)).app _ g = (NFin.fold 0).edge ∧
          (catElements (PrLTensor.algebraDiagram V)).δ 0 g = u.1) → IsEmpty (Edge x u) := by
  let M := Multiplicative (WithTop PUnit.{1})
  have : Finite (WithZero M) := inferInstanceAs (Finite (Option (Option PUnit.{1})))
  let t : M := Multiplicative.ofAdd ⊤
  refine exists_algebra_of_le (G := WithZero M) (a := t) (isPresentable_nerve _)
    (isLUB_mul fun g => ?_) ?_ ?_ ?_
  · exact mul_zero g
  · exact WithZero.coe_le_coe.2 (show (0 : WithTop PUnit.{1}) ≤ ⊤ from le_top)
  · exact le_rfl
  · exact fun h => absurd (WithZero.coe_le_coe.1 h)
      (show ¬ (⊤ : WithTop PUnit.{1}) ≤ 0 from by simp)

end OrderedBase

namespace LaxFactorizationCategory

section Values

variable (P : Type u) (V : PresentableBase.{w, u})

/-- The objects of the unit factorization category at a finite set are those of `V`. -/
def vectObj (S : Finset P) : ((vect P V).obj S).obj ⟶
    (underlying (catElements.proj (PrLTensor.algebraDiagram V)) : SSet.{u}) :=
  Subcomplex.lift ((fibre (vect P V).proj (PointFamily.single S).pt).ι ≫ vectToBase P V)
    (range_le_fibre _ _ _ <| by
      rw [Category.assoc, (isPullback_vectToBase P V).w, ← Category.assoc, fibre_ι_comp, const_comp]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl))

variable {P V}

/-- A coCartesian edge from the family without members to a finite set gives one in `V`. -/
theorem exists_isCoCartesianEdge_vectObj {S : Finset P} {x : ((vect P V).obj S).obj _⦋0⦌}
    {g : (vect P V).total _⦋1⦌} (hg : IsCoCartesianEdge (vect P V).proj g)
    (hgp : (vect P V).proj.app _ g = (PointFamily.edge (PointFamily.create S)).edge)
    (hx : (vect P V).total.δ 0 g = x.1) :
    ∃ g, IsCoCartesianEdge (catElements.proj (PrLTensor.algebraDiagram V)) g ∧
      (catElements.proj (PrLTensor.algebraDiagram V)).app _ g = (NFin.fold 0).edge ∧
        (catElements (PrLTensor.algebraDiagram V)).δ 0 g = ((vectObj P V S).app _ x).1 := by
  have sq := isPullback_vectToBase P V
  refine ⟨(vectToBase P V).app _ g, (Straightening.isCoCartesianEdge_app_iff_of_isPullback
    (isCoCartesianFibration_catElementsProj _) sq g).2 hg, ?_, ?_⟩
  · refine (congrArg (fun φ => φ.app (op ⦋1⦌) g) sq.w).trans
      ((congrArg ((PointFamily.toNFin P).app (op ⦋1⦌)) hgp).trans ?_)
    exact ComposableArrows.ext₁ rfl rfl (funext fun (i : Fin 0) => i.elim0)
  · exact (δ_naturality_apply (vectToBase P V) 0 g).symm.trans
      (congrArg ((vectToBase P V).app (op ⦋0⦌)) hx)

end Values

variable (P : Type)

/-- **A section with values that are not units**: at no finite set, not even at the empty one, is
there a morphism from its value to a unit object.  It preserves the projections to the members. -/
theorem exists_section_ne_unit : ∃ (V : PresentableBase.{w, 0})
    (s : nerve (PointFamily P) ⟶ (vect P V).total), s ≫ (vect P V).proj = 𝟙 _ ∧
      (∀ e, NFin.IsInertEdge ((PointFamily.toNFin P).app _ e) →
        IsCoCartesianEdge (vect P V).proj (s.app _ e)) ∧
      ∀ (S : Finset P) (x y : ((vect P V).obj S).obj _⦋0⦌), (vect P V).IsUnitObject x →
        y.1 = s.app _ (PointFamily.single S).pt → IsEmpty (Edge y x) := by
  obtain ⟨V, A, h⟩ := OrderedBase.exists_algebra
  have sq := isPullback_vectToBase P V
  have w : (PointFamily.toNFin P ≫ algebraSection _ A) ≫
      catElements.proj (PrLTensor.algebraDiagram V) = 𝟙 _ ≫ PointFamily.toNFin P := by
    rw [Category.assoc, (isOperadMap_algebraSection _ A).1]
    rfl
  refine ⟨V, sq.lift _ _ w, sq.lift_snd _ _ _, fun e he => ?_,
    fun S x y ⟨F, z, hF, hx⟩ hy => ⟨fun e => ?_⟩⟩
  · exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback
      (isCoCartesianFibration_catElementsProj _) sq _).1 ((congrArg (IsCoCartesianEdge _)
        (congrArg (fun φ => φ.app (op ⦋1⦌) e) (sq.lift_fst _ _ w))).mpr
          ((isOperadMap_algebraSection _ A).2 _ ⟨he, isCoCartesianEdge_id _⟩).2)
  obtain ⟨g, -, hg, hgp, hgc⟩ := hF.exists_isCoCartesianEdge z
  refine (h _ _ ?_ (exists_isCoCartesianEdge_vectObj hgc hgp
    (hg.trans (congrArg Subtype.val hx)))).false (e.map (vectObj P V S))
  refine (congrArg ((vectToBase P V).app (op ⦋0⦌)) hy).trans ?_
  refine (congrArg (fun φ => φ.app (op ⦋0⦌) (PointFamily.single S).pt) (sq.lift_fst _ _ w)).trans ?_
  exact congrArg ((algebraSection _ A).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- **A factorization algebra that is not the unit**: at a point there is no morphism from its value
to a unit object, and the morphism from the unit to its value is no equivalence. -/
theorem exists_algebra_ne_unit : ∃ (V : PresentableBase.{w, 0})
    (s : nerve (PointFamily P) ⟶ (vect P V).total), s ≫ (vect P V).proj = 𝟙 _ ∧
      (∀ e, PointFamily.IsUnionEdge e → IsCoCartesianEdge (vect P V).proj (s.app _ e)) ∧
      ∀ p : P, (¬ IsCoCartesianEdge (vect P V).proj
          (s.app _ (PointFamily.edge (PointFamily.create {p})).edge)) ∧
        ∀ x y : ((vect P V).obj {p}).obj _⦋0⦌, (vect P V).IsUnitObject x →
          y.1 = s.app _ (PointFamily.single {p}).pt → IsEmpty (Edge y x) := by
  obtain ⟨V, A, h⟩ := OrderedBase.exists_algebra
  obtain ⟨s, hs, hsu, hsA⟩ := exists_algebra P A
  have : Quasicategory NFin.{0} := inferInstanceAs (Quasicategory (nerve _))
  have hq := isCoCartesianFibration_catElementsProj (PrLTensor.algebraDiagram V)
  have := hq.1
  have hsx {n} (x : (nerve (PointFamily P)) _⦋n⦌) : (vect P V).proj.app _ (s.app _ x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hs _) x
  let a : (underlying (catElements.proj (PrLTensor.algebraDiagram V)) : SSet.{0}) _⦋0⦌ :=
    ⟨(algebraSection _ A).app _ (NFin.pt 1), (vertex_mem_fibre_iff _ _ _).2
      (congrArg (fun φ => φ.app (op ⦋0⦌) (NFin.pt 1)) (isOperadMap_algebraSection _ A).1)⟩
  have key (p : P) (x y : ((vect P V).obj {p}).obj _⦋0⦌) (g : (vect P V).total _⦋1⦌)
      (hg : IsCoCartesianEdge (vect P V).proj g)
      (hgp : (vect P V).proj.app _ g = (PointFamily.edge (PointFamily.create {p})).edge)
      (hx : (vect P V).total.δ 0 g = x.1) (hy : y.1 = s.app _ (PointFamily.single {p}).pt) :
      IsEmpty (Edge y x) := ⟨fun e => by
    obtain ⟨e', -⟩ := PointFamily.exists_edge_singleton hq hsA p (a := a)
      (x := (vectObj P V {p}).app _ y) rfl (congrArg ((vectToBase P V).app (op ⦋0⦌)) hy)
    obtain ⟨e'', -⟩ := exists_compStruct e' (e.map (vectObj P V {p}))
    exact (h a _ rfl (exists_isCoCartesianEdge_vectObj hg hgp hx)).false e''⟩
  refine ⟨V, s, hs, hsu, fun p => ⟨fun hc => ?_, fun x y ⟨F, z, hF, hx⟩ hy => ?_⟩⟩
  · let y : ((vect P V).obj {p}).obj _⦋0⦌ := ⟨s.app _ (PointFamily.single {p}).pt,
      (vertex_mem_fibre_iff _ _ _).2 (hsx _)⟩
    refine (key p y y _ hc (hsx _) ?_ rfl).false (Edge.id y)
    exact (δ_naturality_apply s 0 _).symm.trans (congrArg (s.app (op ⦋0⦌))
      (PointFamily.edge (PointFamily.create {p})).tgt_eq)
  · obtain ⟨g, -, hg, hgp, hgc⟩ := hF.exists_isCoCartesianEdge z
    exact key p x y g hgc hgp (hg.trans (congrArg Subtype.val hx)) hy

end LaxFactorizationCategory

end ComplementaryLemmas

end
