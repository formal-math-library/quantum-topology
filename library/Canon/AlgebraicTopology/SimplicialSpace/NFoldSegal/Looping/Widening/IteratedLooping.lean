import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Looping

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval Topology
open CategoryTheory.NFoldSimplicialObject

namespace LoopingWideningIteratedLooping

/-- The unit interval is path connected. -/
theorem pathConnectedSpace_unitInterval : PathConnectedSpace I :=
  isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)

/-- Identities are weak homotopy equivalences. -/
theorem weq_id (X : DeltaGenerated.{0}) : DeltaGenerated.weakHomotopyEquivalences (𝟙 X) := by
  refine ⟨⟨fun a b h => ?_, fun b => ⟨b, ?_⟩⟩, fun n x => ⟨fun a b h => ?_, fun b => ⟨b, ?_⟩⟩⟩
  · induction a
    induction b
    exact h
  · induction b
    rfl
  · revert h
    exact Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin n) x)
      (s₂ := GenLoop.Homotopic.setoid (Fin n) x) a b fun _ _ h => h
  · exact Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin n) x) b
      fun _ => rfl

/-- A bijection onto a space in which every path is constant is a weak equivalence. -/
theorem weq_of_bijective {A B : DeltaGenerated.{0}} (f : A ⟶ B)
    (hB : ∀ a b : B, Joined a b → a = b) (hf : Function.Bijective f.hom.hom) :
    DeltaGenerated.weakHomotopyEquivalences f := by
  refine ⟨⟨fun a b h => ?_, fun b => ?_⟩, fun n x => ⟨fun a b h => ?_, fun b => ?_⟩⟩
  · induction a with | mk a => ?_
    induction b with | mk b => ?_
    exact congrArg _ (hf.1 (hB _ _ (Quotient.exact h)))
  · induction b with | mk b => ?_
    obtain ⟨a, rfl⟩ := hf.2 b
    exact ⟨.mk a, rfl⟩
  · induction a using Quotient.inductionOn' with | h p => ?_
    induction b using Quotient.inductionOn' with | h q => ?_
    obtain ⟨H⟩ := Quotient.exact h
    have hpq : p = q := Subtype.ext (ContinuousMap.ext fun c => hf.1 (hB _ _
      ⟨⟨⟨fun t => H (t, c), by fun_prop⟩, H.apply_zero c, H.apply_one c⟩⟩))
    rw [hpq]
  · induction b using Quotient.inductionOn' with | h q => ?_
    let c₀ : Fin n → I := fun _ => 0
    have : PathConnectedSpace I := pathConnectedSpace_unitInterval
    have hq : ∀ c, q c = q c₀ := fun c => hB _ _
      ((PathConnectedSpace.joined c c₀).map q.1.continuous)
    obtain ⟨a, ha⟩ := hf.2 (q c₀)
    refine ⟨Quotient.mk' ⟨ContinuousMap.const _ a, fun t ht => hf.1 ?_⟩, ?_⟩
    · exact ha.trans ((hq t).symm.trans (q.2 t ht))
    · refine congrArg (Quotient.mk' (s := GenLoop.Homotopic.setoid (Fin n) (f.hom.hom x)))
        (Subtype.ext (ContinuousMap.ext fun c => ?_))
      exact ha.trans (hq c).symm

/-- A map between one-point spaces is a weak homotopy equivalence. -/
theorem weq_of_subsingleton {A B : DeltaGenerated.{0}} (f : A ⟶ B) (hA : ∀ a b : A, a = b)
    (hB : ∀ a b : B, a = b) (a : A) : DeltaGenerated.weakHomotopyEquivalences f :=
  weq_of_bijective f (fun a b _ => hB a b) ⟨fun x y _ => hA x y, fun _ => ⟨a, hB _ _⟩⟩

/-- A weak equivalence onto a space in which every path is constant is surjective. -/
theorem surjective_of_weq {A B : DeltaGenerated.{0}} (f : A ⟶ B)
    (hB : ∀ a b : B, Joined a b → a = b) (hf : DeltaGenerated.weakHomotopyEquivalences f) :
    Function.Surjective f.hom.hom := fun b => by
  obtain ⟨c, hc⟩ := hf.1.2 (.mk b)
  induction c with | mk a => ?_
  exact ⟨a, hB _ _ (Quotient.exact hc)⟩

/-- In the Delta-generated coreflection of a discrete space every path is constant. -/
theorem eq_of_joined_discrete {Y : Type}
    (a b : TopCat.toDeltaGenerated.obj (TopCat.discrete.obj Y)) (h : Joined a b) : a = b := by
  obtain ⟨γ⟩ := h
  have : PathConnectedSpace I := pathConnectedSpace_unitInterval
  have := PreconnectedSpace.constant (Y := TopCat.discrete.obj Y) (α := I) inferInstance
    ((DeltaGenerated.coreflectorAdjunction.counit.app (TopCat.discrete.obj Y)).hom.comp
      γ.toContinuousMap).continuous (x := 0) (y := 1)
  simp only [ContinuousMap.comp_apply, Path.coe_toContinuousMap, γ.source, γ.target] at this
  exact this

/-- The one-point space. -/
abbrev pt : DeltaGenerated.{0} := DeltaGenerated.of PUnit.{1}

/-- The constant n-fold simplicial space at a point. -/
abbrev ptN (n : ℕ) : NFoldSimplicialObject n DeltaGenerated.{0} := (Functor.const _).obj pt

/-- The nerve of `[1] = {0 < 1}`. -/
abbrev intervalSS : SimplexCategoryᵒᵖ ⥤ Type :=
  { obj := fun k => Fin (k.unop.len + 1) →o Fin 2
    map := fun f => TypeCat.ofHom fun v => v.comp f.unop.toOrderHom
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

/-- The instance: the discrete 2-fold simplicial space `X_{a,b} = N([1])_b`, the nerve of `[1]` in
the second direction, constant in the first. -/
abbrev vertical : NFoldSimplicialObject 2 DeltaGenerated.{0} :=
  Pi.eval (fun _ => SimplexCategoryᵒᵖ) 1 ⋙ intervalSS ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated

/-- The object `0 ∈ X_{0,0} = N([1])_0 = {0, 1}` of `vertical`. -/
def vtx0 : vertical.obj fun _ => op ⦋0⦌ :=
  (OrderHom.const (Fin 1) 0 : Fin 1 →o Fin 2)

/-- (1a) The declaration at the instance: `Ω²_0(X)` of the non-Segal `X = vertical` unfolds to the
looping of `Ω_0(X)` at the identity loop `1_0 = idLoop X 0`. -/
theorem iteratedLooping_two_vertical :
    iteratedLooping (m := 0) 2 vertical vtx0 =
      homObject (homObject vertical vtx0 vtx0) (idLoop vertical vtx0) (idLoop vertical vtx0) :=
  rfl

/-- (1b) The declaration at the instance: the 0-fold space `Ω²_0(X)` of the non-Segal
`X = vertical` is inhabited, by the identity loop of the identity loop `1_{1_0}`. -/
theorem nonempty_iteratedLooping_two_vertical :
    Nonempty ((iteratedLooping (m := 0) 2 vertical vtx0).obj fun _ => op ⦋0⦌) :=
  ⟨idLoop (homObject vertical vtx0 vtx0) (idLoop vertical vtx0)⟩

/-- (2) The dropped assumption fails at the instance: `X_{a,b} = N([1])_b` is not a 2-fold Segal
space, because `X_{0,•} = N([1])` is not essentially constant (`X_{0,0} → X_{0,1}` misses the edge
`0 → 1`). -/
theorem not_isSegalSpace_vertical : ¬ NFoldSimplicialObject.IsSegalSpace vertical := by
  intro h
  have hw := h.2 0 (fun _ => op ⦋0⦌) (fun _ => op ⦋1⦌)
  have hs := surjective_of_weq _ (fun a b hab => eq_of_joined_discrete a b hab) hw
  obtain ⟨a, ha⟩ := hs (OrderHom.id : Fin 2 →o Fin 2)
  have h₀ : (show Fin 1 →o Fin 2 from a) 0 = 0 := congrArg (fun z : Fin 2 →o Fin 2 => z 0) ha
  have h₁ : (show Fin 1 →o Fin 2 from a) 0 = 1 := congrArg (fun z : Fin 2 →o Fin 2 => z 1) ha
  exact absurd (h₀.symm.trans h₁) (by decide)

/-- The two facts together: `iteratedLooping` (with `idLoop`) is evaluated at `k = 2` at an object
that the source's hypothesis (an n-fold Segal space) excludes. -/
theorem iteratedLooping_wider :
    ¬ NFoldSimplicialObject.IsSegalSpace vertical ∧
      Nonempty ((iteratedLooping (m := 0) 2 vertical vtx0).obj fun _ => op ⦋0⦌) :=
  ⟨not_isSegalSpace_vertical, nonempty_iteratedLooping_two_vertical⟩

/-- The printed case: the constant point is a 2-fold Segal space, and its `Ω²` is inhabited. -/
theorem iteratedLooping_ptN_printed :
    NFoldSimplicialObject.IsSegalSpace (ptN 2) ∧
      Nonempty ((iteratedLooping (m := 0) 2 (ptN 2) PUnit.unit).obj fun _ => op ⦋0⦌) := by
  refine ⟨?_, ⟨idLoop (homObject (ptN 2) PUnit.unit PUnit.unit) (idLoop (ptN 2) PUnit.unit)⟩⟩
  unfold NFoldSimplicialObject.IsSegalSpace
  refine ⟨fun p k m => ?_, fun p k k' => ?_⟩
  · exact weq_of_subsingleton _ (fun _ _ => Subsingleton.elim (α := PUnit) _ _)
      (fun a b => Subtype.ext (Prod.ext (funext fun _ => Subsingleton.elim (α := PUnit) _ _)
        (funext fun _ => ContinuousMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _)))
      PUnit.unit
  · exact weq_id pt

end LoopingWideningIteratedLooping
