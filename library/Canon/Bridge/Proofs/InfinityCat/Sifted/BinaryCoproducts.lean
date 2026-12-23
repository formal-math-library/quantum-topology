import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Bridge.Proofs.InfinityCat.Sifted.SliceCriterion
import Canon.Lemmas.InfinityCat.DiscreteDiagram

/-!
# Quasicategories with binary coproducts are sifted

The cocones under two objects are the cocones under the diagram on two points with these values.
A coproduct is an initial such cocone, so they form a contractible simplicial set, and the
slice criterion applies.  In particular a category of elements with finite coproducts is sifted.

## Main results

* `SSet.isWeakEquivalence_toPt_both_of_isInitialVertex`
* `InfinityCat.isSifted_of_hasColimitsOfShape_pair`: a nonempty quasicategory with colimits of
  the diagrams on two points is sifted.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat.DiscreteDiagram (sset)

namespace SSet

variable {S : SSet.{u}} (a b : (Δ[0] : SSet.{u}) ⟶ S)

/-- The diagram on two points with values `a` and `b`. -/
noncomputable def pairMap : sset (ULift.{u} Bool) ⟶ S :=
  InfinityCat.DiscreteDiagram.hom fun t => bif t.down then yonedaEquiv a else yonedaEquiv b

/-- At every level the diagram on two points consists of the degenerate values. -/
theorem pairMap_app (m : SimplexCategoryᵒᵖ) (t : ULift.{u} Bool) (z : (Δ[0] : SSet.{u}).obj m) :
    (pairMap a b).app m t = (bif t.down then a else b).app m z := by
  let z₀ : (Δ[0] : SSet.{u}).obj (op ⦋0⦌) := stdSimplex.objEquiv.symm (𝟙 _)
  have key : ∀ v : (Δ[0] : SSet.{u}) ⟶ S,
      S.map (m.unop.const ⦋0⦌ 0).op (yonedaEquiv v) = v.app m z := fun v => by
    refine (NatTrans.naturality_apply v (m.unop.const ⦋0⦌ 0).op z₀).symm.trans ?_
    exact congrArg (v.app m) (eq_of_stdSimplex_zero _ _)
  obtain ⟨_ | _⟩ := t
  · exact key b
  · exact key a

/-- A pair of cylinders is a cylinder on the two points. -/
noncomputable def coconePairCylinder {L : SSet.{u}} (f g : ((Δ[0] : SSet.{u}) ⊗ L) ⊗ Δ[1] ⟶ S) :
    (sset (ULift.{u} Bool) ⊗ L) ⊗ Δ[1] ⟶ S where
  app n := ↾fun z => (bif z.1.1.down then f else g).app n
    ((stdSimplex.objEquiv.symm (n.unop.const ⦋0⦌ 0), z.1.2), z.2)
  naturality n n' θ := ConcreteCategory.hom_ext _ _ fun z => by
    refine Eq.trans ?_ (NatTrans.naturality_apply (bif z.1.1.down then f else g) θ
      (((stdSimplex.objEquiv.symm (n.unop.const ⦋0⦌ 0), z.1.2), z.2) :
        (((Δ[0] : SSet.{u}) ⊗ L) ⊗ Δ[1]).obj n))
    exact congrArg ((bif z.1.1.down then f else g).app n')
      (Prod.ext (Prod.ext (eq_of_stdSimplex_zero _ _) rfl) rfl)

namespace baseChange

/-- A simplex of the cocones under two vertices, as a cocone simplex on the two points. -/
noncomputable def pairSimplex {m : SimplexCategoryᵒᵖ}
    (z : (both a b (𝟙 S) : SSet.{u}).obj m) : CoconeSimplex (pairMap a b) m where
  apex := z.1.2.apex
  hom := coconePairCylinder z.1.2.hom z.1.1.1.2.hom
  hom_zero := by
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨⟨t⟩, x⟩ => ?_
    cases t
    · exact (app_apply_eq_of_eq z.1.1.1.2.hom_zero n
        (stdSimplex.objEquiv.symm (n.unop.const ⦋0⦌ 0), x)).trans
          (pairMap_app a b n ⟨false⟩ _).symm
    · exact (app_apply_eq_of_eq z.1.2.hom_zero n
        (stdSimplex.objEquiv.symm (n.unop.const ⦋0⦌ 0), x)).trans
          (pairMap_app a b n ⟨true⟩ _).symm
  hom_one := by
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨⟨t⟩, x⟩ => ?_
    cases t
    · refine (app_apply_eq_of_eq z.1.1.1.2.hom_one n
        (stdSimplex.objEquiv.symm (n.unop.const ⦋0⦌ 0), x)).trans ?_
      exact congrArg (fun s => (yonedaEquiv.symm s).app n x) (z.1.1.2.symm.trans z.2)
    · exact app_apply_eq_of_eq z.1.2.hom_one n
        (stdSimplex.objEquiv.symm (n.unop.const ⦋0⦌ 0), x)

/-- The cocones under two vertices map to those under the diagram on two points. -/
noncomputable def toPairCocones :
    (both a b (𝟙 S) : SSet.{u}) ⟶ coconeSpace_o (pairMap a b) where
  app _ := ↾fun z => pairSimplex a b z
  naturality m m' θ := ConcreteCategory.hom_ext _ _ fun z => by
    refine CoconeSimplex.ext rfl ?_
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨t⟩, x⟩, e⟩ => ?_
    cases t <;> rfl

/-- The cocones under two vertices are those under the diagram on two points. -/
theorem isIso_toPairCocones : IsIso (toPairCocones a b) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  refine (isIso_iff_bijective _).2 ⟨fun z z' h => ?_, fun s => ?_⟩
  · have h' : pairSimplex a b z = pairSimplex a b z' := h
    have ha : z.1.2.apex = z'.1.2.apex :=
      congrArg (fun c : CoconeSimplex (pairMap a b) m => c.apex) h'
    have hh : coconePairCylinder z.1.2.hom z.1.1.1.2.hom = coconePairCylinder z'.1.2.hom z'.1.1.1.2.hom :=
      congrArg CoconeSimplex.hom h'
    have hb : z.1.1.1.1 = z'.1.1.1.1 := z.2.trans (ha.trans z'.2.symm)
    have h₁ : ∀ (f f' g g' : ((Δ[0] : SSet.{u}) ⊗ stdSimplex.obj m.unop) ⊗ Δ[1] ⟶ S),
        coconePairCylinder f g = coconePairCylinder f' g' → f = f' ∧ g = g' := fun f f' g g' e => by
      constructor <;> refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨⟨p, x⟩, d⟩ => ?_
      · rw [eq_of_stdSimplex_zero p (stdSimplex.objEquiv.symm (n.unop.const ⦋0⦌ 0))]
        exact app_apply_eq_of_eq e n ((⟨true⟩, x), d)
      · rw [eq_of_stdSimplex_zero p (stdSimplex.objEquiv.symm (n.unop.const ⦋0⦌ 0))]
        exact app_apply_eq_of_eq e n ((⟨false⟩, x), d)
    obtain ⟨e₁, e₂⟩ := h₁ _ _ _ _ hh
    have e₂' : z.1.1.1.2 = z'.1.1.1.2 := CoconeSimplex.ext
      ((z.1.1.2.symm.trans hb).trans z'.1.1.2) e₂
    exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hb e₂')) (CoconeSimplex.ext ha e₁))
  · have hs : ∀ (t : ULift.{u} Bool) (v : (Δ[0] : SSet.{u}) ⟶ S),
        (bif t.down then a else b) = v →
        ∃ c : CoconeSimplex v m, c.apex = s.apex ∧ ∀ n (p : (Δ[0] : SSet.{u}).obj n) x e,
          c.hom.app n ((p, x), e) = s.hom.app n ((t, x), e) := by
      intro t v hv
      refine ⟨⟨s.apex, (SSet.const (X := (Δ[0] : SSet.{u})) (Y := sset (ULift.{u} Bool)) t ▷ _) ▷ _ ≫
        s.hom, ?_, ?_⟩, rfl, fun n p x e => rfl⟩
      · refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨p, x⟩ => ?_
        refine (app_apply_eq_of_eq s.hom_zero n (t, x)).trans ?_
        exact (pairMap_app a b n t p).trans (by rw [hv]; rfl)
      · refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨p, x⟩ => ?_
        exact app_apply_eq_of_eq s.hom_one n (t, x)
    obtain ⟨ca, ha, ha'⟩ := hs ⟨true⟩ a rfl
    obtain ⟨cb, hb, hb'⟩ := hs ⟨false⟩ b rfl
    refine ⟨⟨(⟨(s.apex, cb), hb.symm⟩, ca), ha.symm⟩, CoconeSimplex.ext ha ?_⟩
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨t⟩, x⟩, e⟩ => ?_
    cases t
    · exact hb' n _ x e
    · exact ha' n _ x e

end baseChange

/-- A coproduct of two vertices makes the cocones under them contractible. -/
theorem isWeakEquivalence_toPt_both_of_isInitialVertex
    {c : (coconeSpace_o (pairMap a b)) _⦋0⦌} (hc : IsInitialVertex_o c) :
    Canon.IsWeakEquivalence (toPt_o (baseChange.both a b (𝟙 S) : SSet.{u})) := by
  have := baseChange.isIso_toPairCocones a b
  rw [stdSimplex.isTerminalObj₀.hom_ext (toPt_o _) (baseChange.toPairCocones a b ≫ toPt_o _)]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp (isWeakEquivalence_toPt_of_isInitialVertex hc)

end SSet

namespace InfinityCat

/-- A nonempty quasicategory in which every diagram on two points has a colimit is sifted. -/
theorem isSifted_of_hasColimitsOfShape_pair {C : SSet.{u}} [SSet.Quasicategory C]
    (hne : Nonempty (C _⦋0⦌)) (h : HasColimitsOfShape (sset (ULift.{u} Bool)) C) :
    IsSifted C := by
  refine isSifted_of_isWeakEquivalence_both hne fun a b => ?_
  obtain ⟨k, x, hk, hx, hi⟩ := h (SSet.pairMap a b)
  have key : ∀ p, p = ι₀ ≫ k → ∃ c : (SSet.coconeSpace_o p) _⦋0⦌, IsInitialVertex_o c := by
    rintro p rfl
    exact ⟨_, (isStronglyInitial_iff_isInitialVertex (altSlice.isoCoconeSpace _) _).1 hi⟩
  obtain ⟨c, hc⟩ := key _ hk.symm
  exact SSet.isWeakEquivalence_toPt_both_of_isInitialVertex a b hc

end InfinityCat
