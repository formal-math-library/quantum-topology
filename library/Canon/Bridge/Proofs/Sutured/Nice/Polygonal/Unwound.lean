/-
A measure that improves when a graph on a space is pushed so that two of its points meet.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedHomology
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Pushing a graph until two points meet

A closed graph in a space is measured by the number of its parts and by the classes of the base
group that no map to the circle, unwound on the loops of the graph, winds along.  A push of the
graph that brings two of its points together improves the measure when some map to the circle
that is one on the graph winds differently along the tracks of the two points, and the measure
improves only finitely often when the group is finitely generated.

## Main definitions

* `Sutured.Nice.IsUnwound`, `Sutured.Nice.windingClasses`, `Sutured.Nice.Improves`.

## Main results

* `Sutured.Nice.wellFounded_improves`, `Sutured.Nice.improves_of_push`.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval
open Path.Homotopic.Quotient (mk)

namespace Sutured.Nice

variable {X : Type*} [TopologicalSpace X]

/-- The map does not wind along the loops in the set. -/
def IsUnwound (f : C(X, Circle)) (G : Set X) : Prop :=
  ∀ l : C(I, X), range l ⊆ G → l 0 = l 1 → ∀ L : C(I, ℝ),
    (∀ s, Circle.exp (L s) = f (l s)) → L 1 = L 0

/-- The classes along which no map that is unwound on the set winds. -/
def windingClasses (x₀ : X) (G : Set X) :
    Subgroup (Abelianization (FundamentalGroup X x₀)) :=
  ⨅ (f : C(X, Circle)) (_ : IsUnwound f G), (Abelianization.lift (Canon.windingHom f x₀)).ker

/-- The first set has fewer parts than the second, or as many and more classes. -/
def Improves (x₀ : X) (G' G : Set X) : Prop :=
  Prod.Lex (· < ·) (fun A B : Subgroup (Abelianization (FundamentalGroup X x₀)) => B < A)
    (Nat.card (ZerothHomotopy G'), windingClasses x₀ G')
    (Nat.card (ZerothHomotopy G), windingClasses x₀ G)

/-- Improvements end. -/
theorem wellFounded_improves (x₀ : X) [Group.FG (FundamentalGroup X x₀)] :
    WellFounded (Improves x₀) := by
  have : Group.FG (Abelianization (FundamentalGroup X x₀)) :=
    Group.fg_of_surjective (f := Abelianization.of) Quot.mk_surjective
  have : Module.Finite ℤ (Additive (Abelianization (FundamentalGroup X x₀))) :=
    Module.Finite.iff_addGroup_fg.2 (GroupFG.iff_add_fg.1 ‹_›)
  have hsub : WellFounded
      fun A B : Subgroup (Abelianization (FundamentalGroup X x₀)) => B < A := by
    set e := Subgroup.toAddSubgroup.trans
      (AddSubgroup.toIntSubmodule (M := Additive (Abelianization (FundamentalGroup X x₀))))
    refine Subrelation.wf (fun h => ?_) (InvImage.wf e (wellFounded_gt
      (α := Submodule ℤ (Additive (Abelianization (FundamentalGroup X x₀))))))
    exact e.strictMono h
  exact InvImage.wf _ (wellFounded_lt.prod_lex hsub)

/-- A map to the circle read on a square has a lift. -/
theorem exists_lift_square (f : C(I × I, Circle)) :
    ∃ L : C(I × I, ℝ), ∀ q, Circle.exp (L q) = f q := by
  obtain ⟨b, hb⟩ : ∃ b, Circle.exp b = f (0, 0) := Circle.exp_surjective _
  let g : C(I, Circle) := f.comp ((ContinuousMap.const I (0 : I)).prodMk (ContinuousMap.id I))
  let L₀ := Circle.isCoveringMap_exp.liftPath g b hb.symm
  have hL₀ : ∀ a, Circle.exp (L₀ a) = g a := fun a =>
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts g b hb.symm) a
  refine ⟨Circle.isCoveringMap_exp.liftHomotopy f L₀ fun a => (hL₀ a).symm, fun q => ?_⟩
  exact congrFun (Circle.isCoveringMap_exp.liftPath_lifts
    (f.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I q.2))) (L₀ q.2) (hL₀ q.2).symm) q.1

/-- Two lifts of the same map on a connected space change by the same amount. -/
theorem lift_sub_eq {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] {L L' : A → ℝ}
    (hL : Continuous L) (hL' : Continuous L') (h : ∀ a, Circle.exp (L a) = Circle.exp (L' a))
    (a b : A) : L b - L a = L' b - L' a := by
  have h' := Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := L)
    (g₂ := fun c => L' c + (L a - L' a)) hL (hL'.add continuous_const) (funext fun c => by
      show Circle.exp (L c) = Circle.exp (L' c + (L a - L' a))
      rw [Circle.exp_add, ← h c, Circle.exp_sub, h a, div_self', mul_one]) a (by ring)
  have := congrFun h' b
  linarith

/-- On a set that is one the map winds along no path. -/
theorem lift_eq_of_eq_one {f : C(X, Circle)} {G : Set X} (hf : ∀ z ∈ G, f z = 1) {α : C(I, X)}
    (hα : range α ⊆ G) {L : C(I, ℝ)} (hL : ∀ s, Circle.exp (L s) = f (α s)) : L 1 = L 0 := by
  have := lift_sub_eq L.continuous (continuous_const (y := (0 : ℝ)))
    (fun s => by rw [hL s, hf _ (hα ⟨s, rfl⟩), Circle.exp_zero]) 0 1
  simpa [sub_eq_zero] using this

/-- A class carried from a loop is among the classes of a set that has the loop. -/
theorem mem_windingClasses {x₀ a : X} {G : Set X} (c : Path x₀ a) (l : Path a a)
    (hl : range l ⊆ G) :
    Abelianization.of (FundamentalGroup.fromPath (mk ((c.trans l).trans c.symm))) ∈
      windingClasses x₀ G := by
  simp only [windingClasses, Subgroup.mem_iInf, MonoidHom.mem_ker, Abelianization.lift_apply_of]
  intro f hf
  let g : C(I, Circle) := f.comp l.toContinuousMap
  obtain ⟨b, hb⟩ := Circle.exp_surjective (g 0)
  let L := Circle.isCoveringMap_exp.liftPath g b hb.symm
  have hL : ∀ s, Circle.exp (L s) = f (l s) := fun s =>
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts g b hb.symm) s
  have h01 := hf l.toContinuousMap hl (l.source.trans l.target.symm) L hL
  rw [Canon.windingHom_conj f c l L hL (k := 0) (by simp [h01]), ofAdd_zero]

variable [PathConnectedSpace X] {G G' : Set X} [Finite (ZerothHomotopy G)]

/-- A push that brings together two points along which a map that is one on the set winds
differently improves the set. -/
theorem improves_of_push (x₀ : X) (H : C(I × G, X)) (h0 : ∀ z : G, H (0, z) = z)
    (h1 : range (fun z => H (1, z)) = G') {p q : G} (hpq : H (1, p) = H (1, q))
    {f : C(X, Circle)} (hf : ∀ z ∈ G, f z = 1)
    (hne : ∀ Lp Lq : C(I, ℝ), (∀ t, Circle.exp (Lp t) = f (H (t, p))) →
      (∀ t, Circle.exp (Lq t) = f (H (t, q))) → Lp 1 - Lp 0 ≠ Lq 1 - Lq 0) :
    Improves x₀ G' G := by
  subst h1
  let g : G → range fun z => H (1, z) := fun z => ⟨H (1, z), z, rfl⟩
  have hg : Continuous g := (H.continuous.comp (Continuous.prodMk_right 1)).subtype_mk _
  let φ : ZerothHomotopy G → ZerothHomotopy (range fun z => H (1, z)) :=
    Quotient.map g fun a b h => h.map hg
  have hφ : Surjective φ := by
    rintro ⟨⟨_, z, rfl⟩⟩
    exact ⟨ZerothHomotopy.mk z, rfl⟩
  by_cases hinj : Injective φ
  swap
  · refine Prod.Lex.left _ _ ((Nat.card_le_card_of_surjective φ hφ).lt_of_ne fun e => hinj ?_)
    exact ((Nat.bijective_iff_surjective_and_card φ).2 ⟨hφ, e.symm⟩).1
  rw [Improves, ← Nat.card_eq_of_bijective φ ⟨hinj, hφ⟩]
  refine Prod.Lex.right _ ?_
  -- the two points are joined in the set
  obtain ⟨α⟩ : Joined p q := Quotient.exact (hinj (show φ (.mk p) = φ (.mk q) from
    congrArg (ZerothHomotopy.mk) (Subtype.ext hpq)))
  -- no class is lost
  have hle : windingClasses x₀ G ≤ windingClasses x₀ (range fun z => H (1, z)) := by
    refine le_iInf₂ fun f' hf' => iInf₂_le f' fun l hl hl01 L hL => ?_
    let a : C(I, G) := ⟨fun s => ⟨l s, hl ⟨s, rfl⟩⟩, l.continuous.subtype_mk _⟩
    obtain ⟨Λ, hΛ⟩ := exists_lift_square
      (f'.comp (H.comp ((ContinuousMap.id I).prodMap a)))
    let top : C(I, X) := ⟨fun s => H (1, a s), by fun_prop⟩
    have ha : a 0 = a 1 := Subtype.ext hl01
    have htop := hf' top (range_subset_iff.2 fun s => ⟨a s, rfl⟩)
      (congrArg (fun z => H ((1 : I), z)) ha) (Λ.comp ((ContinuousMap.const I 1).prodMk (.id I)))
      fun s => hΛ (1, s)
    have hside := lift_sub_eq (A := I) (L := fun t => Λ (t, 1)) (L' := fun t => Λ (t, 0))
      (by fun_prop) (by fun_prop) (fun t => by
        rw [hΛ, hΛ]
        exact congrArg (fun z => f' (H (t, z))) ha.symm) 0 1
    have hbot := lift_sub_eq (A := I) (L := fun s => Λ (0, s)) (L' := L) (by fun_prop)
      L.continuous (fun s => by rw [hΛ, hL]; exact congrArg f' (h0 (a s))) 0 1
    change Λ (1, 1) = Λ (1, 0) at htop
    linarith
  refine hle.lt_of_ne fun he => ?_
  -- the loop through the meeting point has a class that is new
  obtain ⟨Λ, hΛ⟩ := exists_lift_square
    (f.comp (H.comp ((ContinuousMap.id I).prodMap α.toContinuousMap)))
  have hΛ' : ∀ t s, Circle.exp (Λ (t, s)) = f (H (t, α s)) := fun t s => hΛ (t, s)
  have hbot : Λ (0, 1) = Λ (0, 0) := lift_eq_of_eq_one (α := ⟨fun s => (α s : X), by fun_prop⟩)
    hf (range_subset_iff.2 fun s => (α s).2) (L := ⟨fun s => Λ (0, s), by fun_prop⟩)
    fun s => by
      show Circle.exp (Λ (0, s)) = f (α s)
      rw [hΛ' 0 s, h0]
  have hd := hne ⟨fun t => Λ (t, 0), by fun_prop⟩ ⟨fun t => Λ (t, 1), by fun_prop⟩
    (fun t => by simpa using hΛ' t 0) fun t => by simpa using hΛ' t 1
  simp only [ContinuousMap.coe_mk] at hd
  let l : Path (H (1, p)) (H (1, p)) :=
    ⟨⟨fun s => H (1, α s), by fun_prop⟩, by simp, by simp [hpq]⟩
  let c : Path x₀ (H (1, p)) := (PathConnectedSpace.joined _ _).somePath
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Λ (1, 1) = Λ (1, 0) + k * (2 * Real.pi) := by
    refine Circle.exp_eq_exp.1 ?_
    rw [hΛ', hΛ', α.target, α.source, hpq]
  have hmem := he.symm ▸ mem_windingClasses c l (G := range fun z => H (1, z))
    (range_subset_iff.2 fun s => ⟨α s, rfl⟩)
  simp only [windingClasses, Subgroup.mem_iInf, MonoidHom.mem_ker,
    Abelianization.lift_apply_of] at hmem
  have hwind := hmem f fun l hl _ L hL => lift_eq_of_eq_one hf hl hL
  rw [Canon.windingHom_conj f c l ⟨fun s => Λ (1, s), by fun_prop⟩ (fun s => hΛ' 1 s) (k := k)
    (by simp only [ContinuousMap.coe_mk, hk]; ring), ofAdd_eq_one] at hwind
  rw [hwind, Int.cast_zero, zero_mul, add_zero] at hk
  exact hd (by linarith)

omit [Finite (ZerothHomotopy G)] [PathConnectedSpace X] in
/-- A union of finitely many images of path connected spaces has finitely many parts. -/
theorem finite_zerothHomotopy {ι : Type*} [Finite ι] {Y : Type*} [TopologicalSpace Y]
    [PathConnectedSpace Y] (c : ι → Y → X) (hc : ∀ i, Continuous (c i)) :
    Finite (ZerothHomotopy (⋃ i, range (c i) : Set X)) := by
  let y₀ : Y := Nonempty.some PathConnectedSpace.nonempty
  refine Finite.of_surjective (fun i => ZerothHomotopy.mk
    (⟨c i y₀, mem_iUnion.2 ⟨i, y₀, rfl⟩⟩ : (⋃ i, range (c i) : Set X))) ?_
  rintro ⟨z, hz⟩
  obtain ⟨i, y, rfl⟩ := mem_iUnion.1 hz
  exact ⟨i, Quotient.sound ((PathConnectedSpace.joined y₀ y).map
    (f := fun w => (⟨c i w, mem_iUnion.2 ⟨i, w, rfl⟩⟩ : (⋃ i, range (c i) : Set X)))
    ((hc i).subtype_mk _))⟩

end Sutured.Nice
