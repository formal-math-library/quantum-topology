import Canon.CategoryTheory.Groupoid.Fibration
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Category.Preorder

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.IsofibrationSanity

/-- An edge with an inverse edge (and witnessing `2`-simplices) is invertible in the homotopy
category. -/
lemma isIso_homMk_of_invStruct {X : SSet.{u}} {x y : X _⦋0⦌} {f : Edge x y}
    (I : f.InvStruct) : IsIso (Truncated.HomotopyCategory.homMk f.toTruncated) :=
  ⟨⟨Truncated.HomotopyCategory.homMk I.inv.toTruncated,
    (Truncated.HomotopyCategory.homMk_comp_homMk I.homInvId.toTruncated).trans
      (Truncated.HomotopyCategory.homMk_id _),
    (Truncated.HomotopyCategory.homMk_comp_homMk I.invHomId.toTruncated).trans
      (Truncated.HomotopyCategory.homMk_id _)⟩⟩

/-- A degenerate edge is invertible in the homotopy category. -/
lemma isIso_homMk_id {X : SSet.{u}} (x : X _⦋0⦌) :
    IsIso (Truncated.HomotopyCategory.homMk (Edge.id x).toTruncated) :=
  isIso_homMk_of_invStruct (Edge.InvStruct.invStructId x)

/-- The functor from the homotopy category of `Δ[1]` to the poset `Fin 2`, sending a vertex to
its value and an edge to the inequality between its endpoints. -/
def toFinTwo : ((truncation 2).obj (Δ[1] : SSet.{u})).HomotopyCategory ⥤ Fin 2 :=
  Truncated.HomotopyCategory.lift (fun x ↦ (show (Δ[1] : SSet.{u}) _⦋0⦌ from x) 0)
    (fun {x y} e ↦ homOfLE (by
      obtain ⟨s, hx, hy⟩ := e
      subst hx hy
      exact stdSimplex.monotone_apply (show (Δ[1] : SSet.{u}) _⦋1⦌ from s)
        (show (0 : Fin 2) ≤ 1 by decide)))
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- An edge of `Δ[1]` that is invertible in the homotopy category is a loop. -/
lemma eq_of_isIso_homMk {x y : (Δ[1] : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (h : IsIso (Truncated.HomotopyCategory.homMk e.toTruncated)) : x = y := by
  have hge : x 0 ≤ y 0 :=
    leOfHom (toFinTwo.{u}.map (Truncated.HomotopyCategory.homMk e.toTruncated))
  have hle : y 0 ≤ x 0 := leOfHom (toFinTwo.{u}.mapIso
    (@asIso _ _ _ _ (Truncated.HomotopyCategory.homMk e.toTruncated) h)).inv
  exact stdSimplex.obj₀Equiv.injective (le_antisymm hge hle)

/-- A map `Δ[m] ⟶ Δ[1]` sending every vertex to `0` is constant at `0`. -/
lemma eq_const_of_vertices {m : ℕ} (b : Δ[m] ⟶ Δ[1])
    (hb : ∀ v : Δ[m] _⦋0⦌, b.app _ v = stdSimplex.obj₀Equiv.symm 0) :
    b = const (stdSimplex.obj₀Equiv.symm 0) := by
  ext n x
  induction n using Opposite.rec with | op n => ?_
  induction n using SimplexCategory.rec with | _ d => ?_
  refine stdSimplex.ext _ _ fun j ↦ ?_
  have h := congr_arg (fun v : Δ[1] _⦋0⦌ ↦ v 0)
    (hb (Δ[m].map (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op x))
  rw [NatTrans.naturality_apply] at h
  exact h

/-- The vertex `0 : Δ[0] ⟶ Δ[1]` is an inner fibration: an inner horn contains every vertex, so
a map `Δ[n] ⟶ Δ[1]` extending a horn over `0` is constant at `0`. -/
lemma innerFibration_const_zero :
    InnerFibration (const (stdSimplex.obj₀Equiv.symm 0 : Δ[1] _⦋0⦌) : Δ[0] ⟶ Δ[1]) := by
  rw [innerFibration_iff]
  rintro _ _ _ ⟨i, -, -⟩
  constructor
  intro t b sq
  refine ⟨⟨{ l := stdSimplex.isTerminalObj₀.from _,
              fac_left := stdSimplex.isTerminalObj₀.hom_ext _ _,
              fac_right := ?_ }⟩⟩
  rw [comp_const]
  refine (eq_const_of_vertices b fun v ↦ ?_).symm
  have hv : (horn _ i).ι.app _ (horn.const _ i (v 0) _) = v :=
    stdSimplex.ext _ _ fun a ↦ by rw [Fin.fin_one_eq_zero a]; rfl
  have h := congr_arg (fun φ ↦ φ.app _ (horn.const _ i (v 0) (op ⦋0⦌))) sq.w
  simp only [comp_const] at h
  rw [← hv]
  exact h.symm.trans (stdSimplex.ext _ _ fun a ↦ rfl)

end SSet.IsofibrationSanity

open SSet.IsofibrationSanity

/-- The identity of a simplicial set (in particular of an ∞-category) is an
isofibration. -/
theorem SSet.isofibration_id (X : SSet.{u}) : SSet.Isofibration (𝟙 X) where
  toInnerFibration := ⟨SSet.innerFibrations.id_mem X⟩
  exists_isIso_lift := by
    intro x₀ y₁ g hg
    exact ⟨y₁, g, hg, rfl⟩

/-- Degenerate case: a map `X ⟶ Δ[0]` is an isofibration iff `X` is an ∞-category. -/
theorem SSet.isofibration_isTerminalObj₀_from_iff (X : SSet.{u}) :
    SSet.Isofibration (SSet.stdSimplex.isTerminalObj₀.from X) ↔ X.Quasicategory := by
  rw [SSet.quasicategory_iff_of_isTerminal _ SSet.stdSimplex.isTerminalObj₀]
  refine ⟨fun h ↦ h.toInnerFibration, fun h ↦ { toInnerFibration := h, exists_isIso_lift := ?_ }⟩
  intro x₀ y₁ g _
  exact ⟨x₀, SSet.Edge.id x₀, isIso_homMk_id x₀,
    SSet.stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _⟩

/-- Non-instance: the vertex `x₀ : Δ[0] ⟶ J` of the free-living isomorphism is not an
isofibration: the invertible edge `x₀ ⟶ x₁` has no lift, although `x₁ ≅ x₀`. -/
theorem SSet.not_isofibration_const_coherentIso_x₀ :
    ¬ SSet.Isofibration (SSet.const SSet.coherentIso.x₀ : Δ[0] ⟶ SSet.coherentIso.{u}) := by
  intro h
  have h₀ : (SSet.const SSet.coherentIso.x₀ : Δ[0] ⟶ SSet.coherentIso.{u}).app _
      (SSet.stdSimplex.obj₀Equiv.symm 0) = SSet.coherentIso.x₀ := ComposableArrows.ext₀ rfl
  obtain ⟨x₁, f, -, hf⟩ := h.exists_isIso_lift (SSet.stdSimplex.obj₀Equiv.symm 0)
    (SSet.coherentIso.hom.ofEq h₀.symm rfl)
    (isIso_homMk_of_invStruct (SSet.coherentIso.invStructHom.ofEq rfl))
  have h2 : WalkingIso.zero.{u} = WalkingIso.one :=
    congr_arg (fun F : ComposableArrows WalkingIso.{u} 1 ↦ F.obj 1) hf
  exact Bool.false_ne_true (congr_arg WalkingIso.equivBool h2)

/-- Instance with a non-invertible edge in the target: the vertex `0 : Δ[0] ⟶ Δ[1]` is an
isofibration (the only invertible edge out of `0` is degenerate), although the edge `0 ⟶ 1`
does not lift. -/
theorem SSet.isofibration_const_stdSimplex_one_zero :
    SSet.Isofibration
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0 : Δ[1] _⦋0⦌) : Δ[0] ⟶ Δ[1]) where
  toInnerFibration := innerFibration_const_zero
  exists_isIso_lift := by
    intro x₀ y₁ g hg
    have hy := eq_of_isIso_homMk g hg
    have h0 : g.edge 0 = 0 := congr_arg (fun v : Δ[1] _⦋0⦌ ↦ v 0) g.src_eq
    have h1 : g.edge 1 = 0 := congr_arg (fun v : Δ[1] _⦋0⦌ ↦ v 0) (g.tgt_eq.trans hy.symm)
    refine ⟨x₀, SSet.Edge.id x₀, isIso_homMk_id x₀, SSet.stdSimplex.ext _ _ fun a ↦ ?_⟩
    fin_cases a
    exacts [h0.symm, h1.symm]

namespace SSet.IsofibrationSanity

/-- The identity of the free-living isomorphism `J = N(WalkingIso)` (an ∞-category, the nerve of
a category) is an isofibration: it is an inner fibration, and every invertible edge out of a
vertex `x₀` of `J` (for instance the non-degenerate edge `x₀ ⟶ x₁`) lifts to itself.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 3.3.15.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
6.2.7; Bourke–Lack, Accessible ∞-cosmoi, arXiv:2111.00147.
Catalogue: ht-def-isofibration. -/
theorem idJ_prepWitness : SSet.Isofibration (𝟙 SSet.coherentIso.{0}) :=
  SSet.isofibration_id SSet.coherentIso

end SSet.IsofibrationSanity

