import Canon.CobordismProgram.Excision.Proofs.GroupLocal
import Canon.HigherCat.InvertibleObj
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.PiWeakEquivalence

/-!
# Grouplike special diagrams are invariant under levelwise weak equivalences

A levelwise weak equivalence of diagrams on `Γ` transports being grouplike special in both
directions: the Segal maps agree up to weak equivalences and the objects up to paths.

## Main results

* `CobordismProgram.Excision.IsGrouplikeTarget.of_isWeakEquivalence`, `of_isWeakEquivalence'`
* `CobordismProgram.Excision.isGrouplikeSpecial_congr`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow
  HigherCat.NUpleSimplicialSpace

namespace CobordismProgram.Excision

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0} {β : C ⟶ C'}

/-- A levelwise weak equivalence between diagrams of Kan complexes transports Segal's condition
in both directions. -/
theorem isTarget_congr (hβ : ∀ m k, HigherCat.IsWeakEquivalence ((β.app m).app k))
    (hC : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d))
    (hC' : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C').obj d)) :
    Local.IsTarget C ↔ Local.IsTarget C' := by
  have key : ∀ (m : ℕ) (k : (Fin 0 → SimplexCategory)ᵒᵖ),
      HigherCat.IsWeakEquivalence
        (Limits.Pi.lift fun γ : Fin m => (C.map (SegalGamma.segalMorphism m γ)).app k) ↔
      HigherCat.IsWeakEquivalence
        (Limits.Pi.lift fun γ : Fin m => (C'.map (SegalGamma.segalMorphism m γ)).app k) := by
    intro m k
    have hp : HigherCat.IsWeakEquivalence
        (Limits.Pi.map fun _ : Fin m => (β.app (1 : ℕ)).app k) :=
      @isWeakEquivalence_pi_map _ _ _ _ (fun _ => hC ((1 : ℕ), k)) (fun _ => hC' ((1 : ℕ), k))
        _ fun _ => hβ _ k
    have e : (Limits.Pi.lift fun γ : Fin m => (C.map (SegalGamma.segalMorphism m γ)).app k) ≫
        Limits.Pi.map (fun _ => (β.app (1 : ℕ)).app k) =
        (β.app (m : SegalGamma)).app k ≫
          Limits.Pi.lift fun γ : Fin m => (C'.map (SegalGamma.segalMorphism m γ)).app k :=
      Limits.Pi.hom_ext _ _ fun γ => by
        rw [Category.assoc, Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_π_assoc,
          Limits.Pi.lift_π]
        exact NatTrans.congr_app (β.naturality _) k
    exact ⟨fun h => IsWeakEquivalence.of_comp_left (hβ _ k) (e ▸ h.comp hp),
      fun h => IsWeakEquivalence.of_comp_right hp (e.symm ▸ (hβ _ k).comp h)⟩
  exact ⟨fun h => ⟨hC', fun m k => (key m k).1 (h.special m k), fun _ i => i.elim0⟩,
    fun h => ⟨hC, fun m k => (key m k).2 (h.special m k), fun _ i => i.elim0⟩⟩

/-- A levelwise weak equivalence out of a grouplike target into a diagram of Kan complexes has a
grouplike target as codomain. -/
theorem IsGrouplikeTarget.of_isWeakEquivalence (h : IsGrouplikeTarget C)
    (hβ : ∀ m k, HigherCat.IsWeakEquivalence ((β.app m).app k))
    (hC' : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C').obj d)) : IsGrouplikeTarget C' := by
  refine ⟨(isTarget_congr hβ h.target.kan hC').1 h.target, fun x => ?_⟩
  obtain ⟨a, ha⟩ := (hβ (1 : ℕ) (op (zeroIndex 0))).bijective_mapπ₀.2 (SSet.π₀.mk x)
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨y, p, e, h₀, h₁, h₂⟩ := h.invertible a
  have nat : ∀ {m m' : SegalGamma} (f : m ⟶ m') (z : (C.obj m).Obj),
      objMap (C'.map f) (objMap (β.app m) z) = objMap (β.app m') (objMap (C.map f) z) :=
    fun f z => congrArg (fun t => objMap t z) (β.naturality f).symm
  refine ⟨objMap (β.app _) y, objMap (β.app _) p, objMap (β.app _) e, ?_, ?_, ?_⟩
  · rw [nat]
    exact Eq.trans (congrArg (SSet.mapπ₀ ((β.app _).app _)) h₀) ha
  · rw [nat]
    exact congrArg (SSet.mapπ₀ ((β.app _).app _)) h₁
  · rw [nat, nat]
    exact congrArg (SSet.mapπ₀ ((β.app _).app _)) h₂

/-- A levelwise weak equivalence from a diagram of Kan complexes into a grouplike target has a
grouplike target as domain. -/
theorem IsGrouplikeTarget.of_isWeakEquivalence' (h : IsGrouplikeTarget C')
    (hβ : ∀ m k, HigherCat.IsWeakEquivalence ((β.app m).app k))
    (hC : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d)) : IsGrouplikeTarget C := by
  refine ⟨(isTarget_congr hβ hC h.target.kan).2 h.target, fun x => ?_⟩
  have hbij := fun m : ℕ => (hβ (m : SegalGamma) (op (zeroIndex 0))).bijective_mapπ₀
  obtain ⟨y, p, e, h₀, h₁, h₂⟩ := h.invertible (objMap (β.app (1 : ℕ)) x)
  obtain ⟨y', hy⟩ := (hbij 1).2 (SSet.π₀.mk y)
  obtain ⟨y', rfl⟩ := SSet.π₀.mk_surjective y'
  obtain ⟨p', hp⟩ := (hbij 2).2 (SSet.π₀.mk p)
  obtain ⟨p', rfl⟩ := SSet.π₀.mk_surjective p'
  obtain ⟨e', he⟩ := (hbij 0).2 (SSet.π₀.mk e)
  obtain ⟨e', rfl⟩ := SSet.π₀.mk_surjective e'
  have hm : ∀ {a b : SegalGamma} (f : a ⟶ b) {q' : (C.obj a).Obj} {q : (C'.obj a).Obj},
      SSet.mapπ₀ ((β.app a).app _) (SSet.π₀.mk q') = SSet.π₀.mk q →
        SSet.mapπ₀ ((β.app b).app _) (SSet.π₀.mk (objMap (C.map f) q')) =
          SSet.π₀.mk (objMap (C'.map f) q) := by
    intro a b f q' q hq
    refine Eq.trans ?_ (congrArg (SSet.mapπ₀ ((C'.map f).app _)) hq)
    exact congrArg SSet.π₀.mk (congrArg (fun t => t.app (op (zeroIndex 0)) |>.app (op ⦋0⦌) q')
      (β.naturality f))
  exact ⟨y', p', e', (hbij 1).1 ((hm _ hp).trans h₀),
    (hbij 1).1 ((hm _ hp).trans (Eq.trans h₁ hy.symm)),
    (hbij 1).1 ((hm _ hp).trans (Eq.trans h₂ (hm _ he).symm))⟩

/-- Being grouplike special is invariant under levelwise weak equivalences. -/
theorem isGrouplikeSpecial_congr {A B : Local.Diagram 0} (α : A ⟶ B)
    (hα : ∀ d, HigherCat.IsWeakEquivalence (α.app d)) :
    IsGrouplikeSpecial A ↔ IsGrouplikeSpecial B := by
  have hβ : ∀ m k, HigherCat.IsWeakEquivalence
      (((Functor.curry.map (Functor.whiskerRight α kanReplacement)).app m).app k) := fun m k =>
    IsWeakEquivalence.of_comp_left (isWeakEquivalence_kanReplacementUnit_app (A.obj (m, k)))
      (kanReplacementUnit.naturality (α.app (m, k)) ▸
        (hα (m, k)).comp (isWeakEquivalence_kanReplacementUnit_app _))
  exact ⟨fun h => h.of_isWeakEquivalence hβ fun _ => kanComplex_kanReplacement_obj _,
    fun h => IsGrouplikeTarget.of_isWeakEquivalence' h hβ fun _ => kanComplex_kanReplacement_obj _⟩

end CobordismProgram.Excision
