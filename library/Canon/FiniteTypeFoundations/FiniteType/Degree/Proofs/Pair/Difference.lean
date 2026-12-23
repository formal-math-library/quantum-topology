/-
A delta step of words changes the presented class by a composite with the pair.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Factor.UpperLagrangian
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Pair.HookedWord
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Pair.Readable
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Pair.ReadingClass
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.WordFields
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.TopKernel

/-!
# Delta steps and the pair

Where a delta step puts a Borromean window in a word, three bottom arcs hook the three strands
instead.  The hooked word presents a class; composed with the class of three arcs it is the class
of the word, so it is Lagrangian, and composed with the difference of the pair it is the change
made by the step.

## Main results

* `FiniteTypeFoundations.exists_compL_eq_of_deltaStep`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath)

noncomputable section

namespace FiniteTypeFoundations

variable {E B : LagrangianClass 3 0} (hE : PresentsHom capsWord E.1)
  (hB : PresentsHom windowWord B.1)

include hE hB

/-- **A delta step keeps the class or changes it by the composite of one class with the
difference of the pair.** -/
theorem exists_compL_eq_of_deltaStep {n : ℕ} {W W' : List (Slab RibbonCat.sig)}
    {x y : LagrangianClass n 0} (h : DeltaStep (pairSigns 0) (pairSigns n) W W')
    (hx : PresentsWord (pairSigns 0) (pairSigns n) W x.1)
    (hy : PresentsWord (pairSigns 0) (pairSigns n) W' y.1) :
    x = y ∨ ∃ X : LagrangianClass n 3,
      compL (classVec X) (pairPower E B 0 1) = classVec x - classVec y := by
  cases h with
  | same h h' e =>
    exact Or.inl (Subtype.ext (hx.eq_of_ofWord_eq hy fun _ _ => e))
  | insert W₁ W₂ l s t u r h₁ h₂ =>
    have hW := wordPresentation_presentsHom
    -- the two words as morphisms
    let f : 𝟙_ RibbonCat ⟶ (ofList l ⊗ (pt s ⊗ (pt t ⊗ pt u))) ⊗ ofList r := ofWord W₁ h₁
    let g : (ofList l ⊗ (pt s ⊗ (pt t ⊗ pt u))) ⊗ ofList r ⟶ ofList (pairSigns n) := ofWord W₂ h₂
    have hx' : PresentsHom (f ≫ g : ofList (pairSigns 0) ⟶ ofList (pairSigns n)) x.1 :=
      ⟨_, h₁.append h₂, ofWord_append h₁ h₂, hx⟩
    have hy' : PresentsHom (f ≫ (ofList l ◁ LinkedRings.borromean true true (pt s) (pt t) (pt u)) ▷
        ofList r ≫ g : ofList (pairSigns 0) ⟶ ofList (pairSigns n)) y.1 := by
      have hb : IsPath (S := RibbonCat.sig) (l ++ [s, t, u] ++ r) (borromeanSlabs l s t u r)
          (l ++ [s, t, u] ++ r) := by
        simp [borromeanSlabs, doubleCrossing, IsPath, Slab.src, Slab.tgt, 
          Autonomous.WordCat.Gen.dom,
          Autonomous.WordCat.Gen.cod]
      refine ⟨_, (h₁.append hb).append h₂, ?_, hy⟩
      rw [ofWord_append (h₁.append hb) h₂, ofWord_append h₁ hb, borromean_eq_ofWord l r s t u hb]
      exact Category.assoc _ _ _
    -- the hooked word presents a class
    obtain ⟨k, new, acc, hread⟩ := hx.exists_readWord
    let e : ArcIndex n 0 ⊕ Fin k → ArcIndex n 3 ⊕ Fin k := Sum.map (Sum.map id Fin.elim0) id
    have he : Function.Injective e :=
      (Function.injective_id.sumMap fun i : Fin 0 => i.elim0).sumMap Function.injective_id
    have hread' := readWord_map he (W₁ ++ W₂)
      (((List.finRange 0).flatMap fun i => [Sum.inr i, Sum.inr i]).map Sum.inl) new
    rw [hread, Option.map_some] at hread'
    obtain ⟨V, hV, acc', hVread, hVe⟩ := exists_hookedWord_reading h₁ h₂ hread'
      fun i => Sum.inl (Sum.inr i)
    obtain ⟨z, hz⟩ := exists_presentsWord_of_reading (Sum.inl : ArcIndex n 3 → _ ⊕ Fin k)
      Sum.inl_injective hV (new := new.map e) (acc := acc') (by
        simpa only [List.map_flatMap, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
          e, Sum.map_inl, id] using hVread)
    -- composed with the caps it is the word
    have hcomp : CobordismClass.comp z E.1 = x.1 := by
      have hc := (Set.ext_iff.1 (LinkedRings.slotEq_comp_hookedSlot (χ := capsWord ≫ claspLine 3)
        (hW.slotEq_caps (pt s) (pt t) (pt u)) f g) x).2 (by
          show PresentsHom (f ≫ (ofList l ◁ 𝟙 _) ▷ ofList r ≫ g) x.1
          rw [MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp]
          exact hx')
      obtain ⟨W₀, hW₀, heW, hxW⟩ := hc
      obtain ⟨WE, hWE, heE, hEW⟩ := hE
      have hm := isPath_claspSlabs 3
      refine (hz.comp_class hEW).eq_of_ofWord_eq hxW fun _ _ => ?_
      rw [ofWord_append (hWE.append hm) hV, ofWord_append hWE hm, heE, hVe,
        ofWord_claspSlabs 3 hm, heW]
      rfl
    -- so it is Lagrangian
    obtain ⟨M, rfl⟩ := Quot.exists_rep z
    obtain ⟨N, hNE, hN⟩ := E.2
    obtain ⟨Z, hZ⟩ := Cobordism.exists_isComposite M N
    obtain ⟨P, hP, hPL⟩ := x.2
    have hZL : Z.IsLagrangian := hPL.of_equivalent (Cobordism.equivalent_of_mk_eq (hP.trans
      (hcomp.symm.trans (hNE ▸ (CobordismClass.comp_mk hZ)))))
    let X : LagrangianClass n 3 :=
      ⟨_, M, rfl, Cobordism.IsLagrangian.upper_of_isComposite hZ hZL hN.comap_top_le⟩
    -- the difference is a composite with the pair
    have h2 := hW.compL_hooked hE hB (f := f) (g := g) (x := X) ⟨V, hV, hVe, hz⟩
    rw [hW.presVec_eq hx', hW.presVec_eq hy'] at h2
    refine Or.inr ⟨X, ?_⟩
    rw [hW.pairPower_one hE hB]
    exact h2

end FiniteTypeFoundations

end
