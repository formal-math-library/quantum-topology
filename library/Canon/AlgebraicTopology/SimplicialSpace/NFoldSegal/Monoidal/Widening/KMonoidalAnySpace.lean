import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Monoidal

open CategoryTheory Limits Opposite Simplicial SimplexCategory unitInterval
open CategoryTheory.NFoldSimplicialObject

namespace KMonoidalWidening

/-- The unit interval is path connected.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 3.25, pdf
p. 26.

Catalogue: qt-def-k-monoidal-structure-and-i-fold-delooping. -/
theorem pathConnectedSpace_unitInterval : PathConnectedSpace I :=
  isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)

/-- A weak homotopy equivalence onto a space in which every path is constant is
surjective.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 3.25, pdf
p. 26.

Catalogue: qt-def-k-monoidal-structure-and-i-fold-delooping. -/
theorem surjective_of_weq {A B : DeltaGenerated.{0}} (f : A ⟶ B)
    (hB : ∀ a b : B, Joined a b → a = b) (hf : DeltaGenerated.weakHomotopyEquivalences f) :
    Function.Surjective f.hom.hom := fun b => by
  obtain ⟨c, hc⟩ := hf.1.2 (.mk b)
  induction c with | mk a => ?_
  exact ⟨a, hB _ _ (Quotient.exact hc)⟩

/-- In the Delta-generated coreflection of a discrete space every path is constant.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 3.25, pdf
p. 26.

Catalogue: qt-def-k-monoidal-structure-and-i-fold-delooping. -/
theorem eq_of_joined_discrete {Y : Type}
    (a b : TopCat.toDeltaGenerated.obj (TopCat.discrete.obj Y)) (h : Joined a b) : a = b := by
  obtain ⟨γ⟩ := h
  have : PathConnectedSpace I := pathConnectedSpace_unitInterval
  have := PreconnectedSpace.constant (Y := TopCat.discrete.obj Y) (α := I) inferInstance
    ((DeltaGenerated.coreflectorAdjunction.counit.app (TopCat.discrete.obj Y)).hom.comp
      γ.toContinuousMap).continuous (x := 0) (y := 1)
  simp only [ContinuousMap.comp_apply, Path.coe_toContinuousMap, γ.source, γ.target] at this
  exact this

/-- The nerve of the poset `[1] = {0 < 1}`, a simplicial set.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 3.25, pdf
p. 26.

Catalogue: qt-def-k-monoidal-structure-and-i-fold-delooping. -/
abbrev intervalSS : SimplexCategoryᵒᵖ ⥤ Type :=
  { obj := fun k => Fin (k.unop.len + 1) →o Fin 2
    map := fun f => TypeCat.ofHom fun v => v.comp f.unop.toOrderHom
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

/-- The witness: the 2-fold simplicial space `X_{a,b} = N([1])_b`, the discrete nerve of
`[1] = {0 < 1}` in the second direction, constant in the first.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 3.25, pdf
p. 26.
Catalogue: qt-def-k-monoidal-structure-and-i-fold-delooping. -/
abbrev intervalSecond : NFoldSimplicialObject 2 DeltaGenerated.{0} :=
  Pi.eval (fun _ => SimplexCategoryᵒᵖ) 1 ⋙ intervalSS ⋙ TopCat.discrete ⋙
    TopCat.toDeltaGenerated

/-- The first fact: `intervalSecond` carries a 0-monoidal structure, the empty tower (no delooping,
no basepoint, no looping isomorphism). Degenerate: for `k = 0` the structure is empty data on any
2-fold simplicial space.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 3.25, pdf
p. 26.
Catalogue: qt-def-k-monoidal-structure-and-i-fold-delooping. -/
def zeroStructure : KMonoidalStructure 0 intervalSecond :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun h => absurd h (Nat.lt_irrefl 0),
    fun _ h => absurd h (by omega)⟩

/-- The second fact: the source's assumption fails at the witness. `intervalSecond` is not a 2-fold
Segal space: the space `X_{0,•}` is not essentially
constant, since the degeneracy `X_{0,0} → X_{0,1}` (two points into three, all discrete) misses
the nondegenerate 1-simplex `id : [1] → [1]`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 3.25, pdf
p. 26.
Catalogue: qt-def-k-monoidal-structure-and-i-fold-delooping. -/
theorem not_isSegalSpace_intervalSecond : ¬ IsSegalSpace intervalSecond := by
  intro h
  have hs := surjective_of_weq _ (fun a b hab => eq_of_joined_discrete a b hab)
    (h.2 0 (fun _ => op ⦋0⦌) (fun _ => op ⦋1⦌))
  obtain ⟨u, hu⟩ := hs (OrderHom.id : Fin 2 →o Fin 2)
  have e₀ := congrArg (fun v : Fin 2 →o Fin 2 => v 0) hu
  have e₁ := congrArg (fun v : Fin 2 →o Fin 2 => v 1) hu
  have key (v : Fin 1 →o Fin 2) (g : Fin 2 →o Fin 1) : (v.comp g) 0 = (v.comp g) 1 :=
    congrArg v (Subsingleton.elim _ _)
  exact absurd ((e₀.symm.trans (key u _)).trans e₁) (by decide)

/-- A corollary of the second fact: `intervalSecond` is
not a complete 2-fold Segal space.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 3.25, pdf
p. 26.
Catalogue: qt-def-k-monoidal-structure-and-i-fold-delooping. -/
theorem not_isCompleteSegalSpace_intervalSecond : ¬ IsCompleteSegalSpace intervalSecond :=
  fun h => not_isSegalSpace_intervalSecond h.1

/-- The witness is not the point: its space of objects `X_{0,0}` has the two distinct points
`0` and `1`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 3.25, pdf
p. 26.
Catalogue: qt-def-k-monoidal-structure-and-i-fold-delooping. -/
theorem intervalSecond_objects_ne :
    (OrderHom.const (Fin 1) (0 : Fin 2) : intervalSecond.obj fun _ => op ⦋0⦌) ≠
      OrderHom.const (Fin 1) (1 : Fin 2) := fun h => by
  have e := congrArg (fun v : Fin 1 →o Fin 2 => v 0) h
  exact absurd e (by decide)

end KMonoidalWidening
