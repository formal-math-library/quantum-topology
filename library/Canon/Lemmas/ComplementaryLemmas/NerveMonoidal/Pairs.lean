/-
Colimits of two objects in the nerve of a category.
-/
import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.InfinityCat.PrLLimits.DualityCones
import Canon.Lemmas.InfinityCat.Stable.SquareDuality
import Canon.Lemmas.SSet.ColimitCoconeNerveCat

/-!
# Colimits of pairs of objects in nerves

A colimit of two objects of the nerve of a category is a coproduct of them in the category, with
the same structure maps.

## Main results

* `ComplementaryLemmas.NerveMonoidal.exists_diagramColimit_pair`: coproducts are colimits in the nerve.
* `ComplementaryLemmas.NerveMonoidal.nonempty_isColimit_of_diagramColimit`: the converse.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
  InfinityCat

namespace ComplementaryLemmas.NerveMonoidal

attribute [local instance] uliftCategory

/-- Two points as a discrete category. -/
abbrev TwoPoints : Type u := ULift.{u} (Discrete WalkingPair)

instance (a b : TwoPoints.{u}) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (a.down ⟶ b.down))

/-- The nerve of two points is the discrete simplicial set on two points. -/
def twoPointsIso : DiscreteDiagram.sset (ULift.{u} WalkingPair) ≅ nerve TwoPoints.{u} :=
  NatIso.ofComponents (fun d => Equiv.toIso
    { toFun := fun s => ((Functor.const (Fin (d.unop.len + 1))).obj (ULift.up ⟨s.down⟩) :
        ComposableArrows TwoPoints d.unop.len)
      invFun := fun x => ULift.up ((x : ComposableArrows TwoPoints d.unop.len).obj 0).down.as
      left_inv := fun _ => rfl
      right_inv := fun x => by
        let y : ComposableArrows TwoPoints d.unop.len := x
        change (Functor.const (Fin (d.unop.len + 1))).obj (ULift.up ⟨(y.obj 0).down.as⟩) = y
        have e : ∀ i, (ULift.up ⟨(y.obj 0).down.as⟩ : TwoPoints) = y.obj i := fun i =>
          ULift.ext _ _ (Discrete.ext (Discrete.eq_of_hom (y.map (homOfLE (Fin.zero_le i)))))
        exact Functor.hext e fun i j f =>
          Subsingleton.helim (congrArg₂ (· ⟶ ·) (e i) (e j)) _ _ })
    fun _ => by
      ext s
      rfl

variable {D : Type u} [Category.{0} D]

/-- The pair of objects `x`, `y` as a diagram in the nerve. -/
def pairDiagram (x y : D) : DiscreteDiagram.sset (ULift.{u} WalkingPair) ⟶ nerve D :=
  DiscreteDiagram.hom fun k => pairFunction (ComposableArrows.mk₀ x) (ComposableArrows.mk₀ y) k.down

/-- The pair of objects `x`, `y` as a functor. -/
def pairFunctor (x y : D) : TwoPoints.{u} ⥤ D :=
  ULift.downFunctor ⋙ pair x y

theorem twoPointsIso_pairFunctor (x y : D) :
    twoPointsIso.hom ≫ nerveMap (pairFunctor x y) = pairDiagram x y :=
  DiscreteDiagram.hom_ext fun k => by
    rw [pairDiagram, DiscreteDiagram.hom_app_zero]
    obtain ⟨_ | _⟩ := k <;> exact ComposableArrows.ext₀ rfl

/-- The cocone of a pair of morphisms. -/
def pairCocone {x y : D} (c : BinaryCofan x y) : Cocone (pairFunctor x y) :=
  c.whisker ULift.downFunctor

/-- The cocone of a coproduct is a colimit. -/
theorem nonempty_isColimit_pairCocone_iff {x y : D} (c : BinaryCofan x y) :
    Nonempty (IsColimit (pairCocone c)) ↔ Nonempty (IsColimit c) :=
  ⟨fun ⟨h⟩ => ⟨(IsColimit.whiskerEquivalenceEquiv ULift.equivalence.symm).symm h⟩,
    fun ⟨h⟩ => ⟨h.whiskerEquivalence ULift.equivalence.symm⟩⟩

/-- The leg of a cocone on a pair whose cylinder is that of a cofan. -/
private theorem leg_edge {x y : D} (c : BinaryCofan x y) (d : DiagramColimit (pairDiagram x y))
    (hd : coconeCylinder d.1 = twoPointsIso.hom ▷ Δ[1] ≫ nerveCocone (pairCocone c))
    (k : WalkingPair) : (d.leg (ULift.up k)).edge = ComposableArrows.mk₁ (c.ι.app ⟨k⟩) := by
  refine (coconeLeg_edge_eq_coconeCylinder d.1 _).trans ?_
  rw [hd]
  exact (component_eq_app_σ (nerveCocone (pairCocone c))
    (nerveEquiv.symm (ULift.up ⟨k⟩))).symm.trans (component_nerveHomotopy (pairCocone c).ι _)

/-- A coproduct in a category is a colimit in its nerve, with the same structure maps. -/
theorem exists_diagramColimit_pair {x y : D} {c : BinaryCofan x y} (hc : IsColimit c) :
    ∃ d : DiagramColimit (pairDiagram x y), d.apex = ComposableArrows.mk₀ c.pt ∧
      (d.leg (ULift.up WalkingPair.left)).edge = ComposableArrows.mk₁ c.inl ∧
      (d.leg (ULift.up WalkingPair.right)).edge = ComposableArrows.mk₁ c.inr := by
  have h₁ : ι₁ ≫ nerveCocone (pairCocone c) = SSet.const (nerveEquiv.symm c.pt) :=
    ι₁_nerveCocone (pairCocone c)
  have e₀ : ι₀ ≫ twoPointsIso.hom ▷ Δ[1] ≫ nerveCocone (pairCocone c) = pairDiagram x y := by
    rw [ι₀_comp_assoc, ι₀_nerveCocone, twoPointsIso_pairFunctor]
  have e₁ : ι₁ ≫ twoPointsIso.hom ▷ Δ[1] ≫ nerveCocone (pairCocone c) =
      SSet.const (nerveEquiv.symm c.pt) := by
    rw [ι₁_comp_assoc, h₁]
    rfl
  obtain ⟨d, hd, hx⟩ := exists_coconeCylinder_eq _ _ e₀ e₁
  have hd' : SSet.IsColimitCocone d := by
    rw [isColimitCocone_nerve_iff_infinityCat, hd, hx]
    exact (isColimitCocone_whiskerRight_iff twoPointsIso _ _ h₁).2
      ((isColimitCocone_nerveCocone_iff (pairCocone c)).2
        ((nonempty_isColimit_pairCocone_iff c).2 ⟨hc⟩))
  exact ⟨⟨d, hd'⟩, hx, leg_edge c ⟨d, hd'⟩ hd .left, leg_edge c ⟨d, hd'⟩ hd .right⟩

/-- A colimit of two objects in the nerve of a category is a coproduct in the category. -/
theorem nonempty_isColimit_of_diagramColimit {x y a : D} (d : DiagramColimit (pairDiagram x y))
    (ha : d.apex = ComposableArrows.mk₀ a) {i : x ⟶ a} {j : y ⟶ a}
    (hi : (d.leg (ULift.up WalkingPair.left)).edge = ComposableArrows.mk₁ i)
    (hj : (d.leg (ULift.up WalkingPair.right)).edge = ComposableArrows.mk₁ j) :
    Nonempty (IsColimit (BinaryCofan.mk i j)) := by
  have h₁ : ι₁ ≫ coconeCylinder d.1 = SSet.const d.apex := ι₁_coconeCylinder d.1
  have e₀ : ι₀ ≫ twoPointsIso.inv ▷ Δ[1] ≫ coconeCylinder d.1 = nerveMap (pairFunctor x y) := by
    rw [ι₀_comp_assoc, ι₀_coconeCylinder, ← twoPointsIso_pairFunctor, Iso.inv_hom_id_assoc]
  have e₁ : ι₁ ≫ twoPointsIso.inv ▷ Δ[1] ≫ coconeCylinder d.1 = SSet.const d.apex := by
    rw [ι₁_comp_assoc, h₁]
    rfl
  obtain ⟨s, hs, hx⟩ := exists_nerveCocone_eq _ _ e₀ e₁
  have hc : Nonempty (IsColimit s) := by
    rw [← isColimitCocone_nerveCocone_iff, hs, hx]
    exact (isColimitCocone_whiskerRight_iff twoPointsIso.symm _ _ h₁).2
      ((isColimitCocone_nerve_iff_infinityCat d.1).1 d.2)
  have hl (k : WalkingPair) :
      (d.leg (ULift.up k)).edge = ComposableArrows.mk₁ (s.ι.app (ULift.up ⟨k⟩)) := by
    refine (coconeLeg_edge_eq_coconeCylinder d.1 _).trans
      (Eq.trans ?_ (component_nerveHomotopy s.ι _))
    refine Eq.trans ?_ (component_eq_app_σ (nerveCocone s) (nerveEquiv.symm (ULift.up ⟨k⟩))).symm
    rw [hs]
    rfl
  obtain ⟨pt, ι⟩ := s
  obtain rfl : pt = a := nerveEquiv.symm.injective (hx.trans ha)
  rw [← nonempty_isColimit_pairCocone_iff]
  have key : pairCocone (BinaryCofan.mk i j) = ⟨pt, ι⟩ := by
    refine congrArg (Cocone.mk pt) (NatTrans.ext (funext ?_))
    rintro ⟨⟨_ | _⟩⟩
    · exact mk₁_injective (hi.symm.trans (hl _))
    · exact mk₁_injective (hj.symm.trans (hl _))
  rwa [key]

end ComplementaryLemmas.NerveMonoidal
