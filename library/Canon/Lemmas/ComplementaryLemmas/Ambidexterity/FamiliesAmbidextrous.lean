import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.Composite
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.FamilyMembers
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.RetractionCounit
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.RetractionCriterion
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.UnitCounitStages
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# Ambidextrous maps of finite sets

Consider the functor from finite families of objects of a category `V` to finite sets. If `V` is
preadditive, every map of finite sets is `0`-ambidextrous for it, and the integral along this map is
the sum over its fibres. So the integral of the identity is the number of elements of the fibres. If
`V` has objects `v` and `w` without a morphism `v ⟶ w`, the map of the empty set to a point is not
ambidextrous.

## Main results

* `ComplementaryLemmas.FiniteFamily.nonempty_hom_of_isAmbidextrous`
* `ComplementaryLemmas.FiniteFamily.isNAmbidextrous_zero`
* `ComplementaryLemmas.FiniteFamily.integral_mu_whiskerRight_member`
* `ComplementaryLemmas.FiniteFamily.integral_mu_id_whiskerRight_member`
-/

universe u

open CategoryTheory SSet Simplicial Limits Bicategory InfinityCat

namespace ComplementaryLemmas

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat nervePreadditive

/-- The edges of the nerve of a category are `0`-truncated: their diagonals are monomorphisms. -/
theorem nonempty_invStruct_diag_diag_nerve {B : Type u} [SmallCategory B]
    (hS : ∀ ⦃x'' x y'' y : (nerve B) _⦋0⦌⦄ ⦃f'' : Edge x'' y''⦄ ⦃g : Edge y'' y⦄
      ⦃g'' : Edge x'' x⦄ ⦃f : Edge x y⦄ ⦃h : Edge x'' y⦄ (τ₁ : Edge.CompStruct f'' g h)
      (τ₂ : Edge.CompStruct g'' f h), IsPullbackSquare τ₁ τ₂ →
        IsPullback (nerve.homEquiv g'') (nerve.homEquiv f'') (nerve.homEquiv f)
          (nerve.homEquiv g))
    {x y : (nerve B) _⦋0⦌} {f : Edge x y} (K : KernelPair f) (L : KernelPair K.diag) :
    Nonempty L.diag.InvStruct := by
  refine (HigherCat.nonempty_invStruct_iff_isIso_homEquiv _).2 ?_
  have h₁ := (nerve.homEquiv_comp K.diag₁).trans (nerve.homEquiv_id _)
  have l₁ := (nerve.homEquiv_comp L.diag₁).trans (nerve.homEquiv_id _)
  have l₂ := (nerve.homEquiv_comp L.diag₂).trans (nerve.homEquiv_id _)
  have hK : Mono (nerve.homEquiv K.diag) := by
    have : IsSplitMono (nerve.homEquiv K.diag) := ⟨⟨⟨nerve.homEquiv K.π₁, h₁⟩⟩⟩
    infer_instance
  have hL := hS _ _ L.isPullback
  have e : nerve.homEquiv L.π₁ = nerve.homEquiv L.π₂ := hK.right_cancellation _ _ hL.w.symm
  refine ⟨nerve.homEquiv L.π₁, l₁, hL.hom_ext ?_ ?_⟩
  · rw [Category.assoc, l₂, Category.comp_id, Category.id_comp, e]
  · rw [Category.assoc, l₁, Category.comp_id, Category.id_comp]

namespace FiniteFamily

variable {V : Type u} [SmallCategory V] [InnerFibration (nerveMap (baseFunctor V))]
  {x y : FintypeCat.Skeleton.{u}} {f : x ⟶ y}

/-- **A condition for ambidexterity**: if the map of the empty set to a set with an element is
ambidextrous, then `V` has a morphism between any two objects. -/
theorem nonempty_hom_of_isAmbidextrous {D : BaseChange (nerveMap (baseFunctor V))}
    (h : D.IsAmbidextrous (nerve.edgeMk f)) (hx : x.len = 0) (t : ULift.{u} (Fin y.len)) (v w : V) :
    Nonempty (v ⟶ w) := by
  have he (s : ULift.{u} (Fin x.len)) : False := by
    have := s.down.2
    omega
  obtain ⟨c, hc⟩ := (bijective_comp_member (x := y) Δ[0]).2
    fun _ => SSet.const (nerveEquiv.symm v)
  obtain ⟨d, hd⟩ := (bijective_comp_member (x := y) Δ[0]).2
    fun _ => SSet.const (nerveEquiv.symm w)
  let P : QCat.{u} := ⟨Δ[0], quasicategory_stdSimplex 0⟩
  let c' : P ⟶ fiberQCat (nerveMap (baseFunctor V)) (nerveEquiv.symm y) :=
    ObjectProperty.homMk c
  let d' : P ⟶ fiberQCat (nerveMap (baseFunctor V)) (nerveEquiv.symm y) :=
    ObjectProperty.homMk d
  have hu : c' ≫ (D.adj (nerve.edgeMk f)).pull = d' ≫ (D.adj (nerve.edgeMk f)).pull :=
    ObjectProperty.hom_ext _ ((bijective_comp_member _).1 (funext fun s => (he s).elim))
  let I : c' ⟶ d' := (D.adj (nerve.edgeMk f)).integral (D.mu _ h) (eqToHom hu)
  let m := ((nerveCells V P).map (I ▷ member t)).app
    (Truncated.HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 0))
  have hv : ((nerveCells V P).obj (c' ≫ member t)).obj
      (Truncated.HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 0)) = v := by
    have := congrArg (fun g => nerveEquiv (g.app _ (stdSimplex.obj₀Equiv.symm 0))) (congrFun hc t)
    exact this
  have hw : ((nerveCells V P).obj (d' ≫ member t)).obj
      (Truncated.HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 0)) = w := by
    have := congrArg (fun g => nerveEquiv (g.app _ (stdSimplex.obj₀Equiv.symm 0))) (congrFun hd t)
    exact this
  exact ⟨eqToHom hv.symm ≫ m ≫ eqToHom hw⟩

/-- The members of a restriction along `f` are isomorphic to the members at the images. -/
theorem nonempty_pull_member_iso_forall
    (A : FiberAdjunction (nerveMap (baseFunctor V)) (nerve.edgeMk f)) :
    Nonempty (∀ t (s : {s // f s = t}), A.pull ≫ member s.1 ≅ member (V := V) t) := by
  refine ⟨fun t s => Nonempty.some ?_⟩
  obtain ⟨s, rfl⟩ := s
  exact nonempty_pull_member_iso A s

variable [Preadditive V]

/-- 2-morphisms between different members vanish. -/
theorem eq_zero_of_ne {i j : ULift.{u} (Fin x.len)} (h : i ≠ j)
    (z : member (V := V) i ⟶ member j) : z = 0 := by
  classical
  obtain ⟨w, hw⟩ := (bijective_whiskerRight_of_bijective_comp (p := member (V := V) (x := x))
    bijective_comp_member (𝟙 _) (𝟙 _)).2 fun k => if k = i then 𝟙 _ else 0
  exact eq_zero_of_whiskerRight (u := w) ((congrFun hw i).trans (if_pos rfl))
    ((congrFun hw j).trans (if_neg h.symm)) z

/-- Retractions of the unit along a map of finite sets are counits, of an adjunction whose unit is a
sum over the fibres. -/
theorem exists_adjunction_counit_eq
    (A : FiberAdjunction (nerveMap (baseFunctor V)) (nerve.edgeMk f))
    {ν : A.push ≫ A.pull ⟶ 𝟙 _} (hν : A.adj.unit ≫ ν = 𝟙 _)
    (k : ∀ t (s : {s // f s = t}), A.pull ≫ member s.1 ≅ member (V := V) t) :
    ∃ A' : Bicategory.Adjunction A.pull A.push, A'.counit = ν ∧ ∀ t, A'.unit ▷ member t =
      (λ_ _).hom ≫ pointUnit A.adj (k t) ≫ (α_ A.pull A.push (member t)).inv := by
  refine ComplementaryLemmas.exists_adjunction_counit_eq (B := QCat.{u}) A.adj
    (c := fun _ : ULift.{u} (Fin y.len) => nerveQCat V)
    k hν (fun t s s' h z => eq_zero_of_ne (fun h' => h (Subtype.ext h')) z)
    (fun _ _ _ => whiskerLeft_add _) (fun _ _ _ => whiskerLeft_add _)
    (fun e e' α β h => (bijective_whiskerRight_of_bijective_comp bijective_comp_member _ _).1
      (funext fun s => h (f s) ⟨s, rfl⟩))
    (fun β => ?_)
  obtain ⟨α, hα⟩ := (bijective_whiskerRight_of_bijective_comp bijective_comp_member _ _).2 β
  exact ⟨α, congrFun hα⟩

/-- Retractions of the unit along a map of finite sets are counits. -/
theorem isCounitOfRetraction (D : BaseChangeData (nerveMap (baseFunctor V)))
    {x y : (nerve FintypeCat.Skeleton.{u}) _⦋0⦌} (f : Edge x y) : IsCounitOfRetraction D f := by
  intro ν hν
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective f
  obtain ⟨k⟩ := nonempty_pull_member_iso_forall (D.adj (nerve.edgeMk f))
  obtain ⟨A, hA, -⟩ := exists_adjunction_counit_eq _ hν k
  exact ⟨A, hA⟩

variable {D : BaseChange (nerveMap (baseFunctor V))}
  (hS : ∀ ⦃x'' x y'' y : (nerve FintypeCat.Skeleton.{u}) _⦋0⦌⦄ ⦃f'' : Edge x'' y''⦄
    ⦃g : Edge y'' y⦄ ⦃g'' : Edge x'' x⦄ ⦃f : Edge x y⦄ ⦃h : Edge x'' y⦄
    (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h), IsPullbackSquare τ₁ τ₂ →
      IsPullback (nerve.homEquiv g'') (nerve.homEquiv f'') (nerve.homEquiv f)
        (nerve.homEquiv g))
include hS

/-- **Maps of finite sets are `0`-ambidextrous** for finite families of objects of a preadditive
category. -/
theorem isNAmbidextrous_zero {x y : (nerve FintypeCat.Skeleton.{u}) _⦋0⦌} (f : Edge x y) :
    D.IsNAmbidextrous 0 f :=
  ComplementaryLemmas.isNAmbidextrous_zero (nonempty_invStruct_diag_diag_nerve hS _ _)
    (fun _ _ _ _ _ _ _ => isCounitOfRetraction _ _) fun _ _ _ _ _ _ _ => isCounitOfRetraction _ _

variable (h : D.IsAmbidextrous (nerve.edgeMk f))
  (k : ∀ t (s : {s // f s = t}), (D.adj (nerve.edgeMk f)).pull ≫ member s.1 ≅ member (V := V) t)
  {T : QCat.{u}}

/-- **Integrals are sums over fibres**: the member at `t` of the integral of `u` along a map `f` of
finite sets is the sum of the members of `u` at the elements over `t`. -/
theorem integral_mu_whiskerRight_member
    {c d : QCatHom T (fiberQCat (nerveMap (baseFunctor V)) (nerveEquiv.symm y))}
    (u : c ≫ (D.adj (nerve.edgeMk f)).pull ⟶ d ≫ (D.adj (nerve.edgeMk f)).pull)
    (t : ULift.{u} (Fin y.len)) :
    (D.adj (nerve.edgeMk f)).integral (D.mu _ h) u ▷ member t =
      ∑ s, c ◁ (k t s).inv ≫ (α_ _ _ _).inv ≫ u ▷ member s.1 ≫ (α_ _ _ _).hom ≫
        d ◁ (k t s).hom := by
  obtain ⟨A, hA, hν⟩ := exists_adjunction_retraction D.toBaseChangeData _ (nerve.edgeMk f)
    (nonempty_invStruct_diag_diag_nerve hS _ _) (m := D.mu _ h) (Option.some_get _).symm
  obtain ⟨A', hA', hu⟩ := exists_adjunction_counit_eq _ hν k
  rw [← hA, ← unit_eq_of_counit_eq hA']
  exact integral_whiskerRight_eq_sum _ (k t) (fun _ _ => whiskerLeft_add c) A' (hu t) u

/-- **The integral of the identity along a map of finite sets** is, at every point, the number of
elements over this point. -/
theorem integral_mu_id_whiskerRight_member
    (c : QCatHom T (fiberQCat (nerveMap (baseFunctor V)) (nerveEquiv.symm y)))
    (t : ULift.{u} (Fin y.len)) :
    (D.adj (nerve.edgeMk f)).integral (D.mu _ h) (𝟙 (c ≫ (D.adj (nerve.edgeMk f)).pull)) ▷
      member t = Fintype.card {s // f s = t} • 𝟙 (c ≫ member t) := by
  obtain ⟨k⟩ := nonempty_pull_member_iso_forall (D.adj (nerve.edgeMk f))
  rw [integral_mu_whiskerRight_member hS h k, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp

end FiniteFamily

end ComplementaryLemmas
