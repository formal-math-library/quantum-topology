import Canon.CobordismGeneral.ClassifyingSpace.Proofs.Exchange
import Canon.Lemmas.HigherCat.SegalVertexLift

/-!
# Exchanges in a special `Γ`-object

In the product of three copies of a simplicial set the edge groupoid moves one entry at a time. If
the Segal map of triples is a weak equivalence, a triple with two entries in one component is
therefore joined to its exchange by a morphism whose two moving entries cancel.

## Main results

* `CobordismGeneral.exists_exchange`: that morphism.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat

noncomputable section

namespace CobordismGeneral

variable {C : SSet.{0}}

/-- The edge groupoid of the point has no loop with a nonzero sign. -/
theorem loopSign_point (D : EdgeGroupoid (Δ[0] : SSet.{0}) ⥤ SingleObj (Multiplicative (ZMod 2)))
    {x y : EdgeGroupoid (Δ[0] : SSet.{0})} (p : x ⟶ y) : loopSign D p = 0 := by
  let K : EdgeGroupoid (Δ[0] : SSet.{0}) ⥤ SingleObj (Multiplicative (ZMod 2)) :=
    (Functor.const _).obj (SingleObj.star _)
  have h : FreeGroupoid.of _ ⋙ D = FreeGroupoid.of _ ⋙ K := by
    have : IsDiscrete (SSet.hoFunctor.obj (Δ[0] : SSet.{0})) :=
      inferInstanceAs (IsDiscrete ((SSet.truncation.{0} 2).obj Δ[0]).HomotopyCategory)
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_
    obtain rfl : a = b := IsDiscrete.eq_of_hom f
    obtain rfl : f = 𝟙 a := Subsingleton.elim _ _
    simp
  have hD : D = K :=
    (FreeGroupoid.lift_unique _ D h).trans (FreeGroupoid.lift_unique _ K rfl).symm
  subst hD
  rfl

/-- Morphisms have no sign under a constant map. -/
theorem loopSign_const {X : SSet.{0}} (x : C _⦋0⦌)
    (D : EdgeGroupoid C ⥤ SingleObj (Multiplicative (ZMod 2))) {a b : EdgeGroupoid X} (p : a ⟶ b) :
    loopSign D ((edgeMap (SSet.const x : X ⟶ C)).map p) = 0 :=
  (loopSign_map_congr D ((congrArg edgeMap (SSet.comp_const
      (SSet.stdSimplex.isTerminalObj₀.from X) x).symm).trans (edgeMap_comp _ _)) p).trans
    (loopSign_point (edgeMap (SSet.const x : Δ[0] ⟶ C) ⋙ D) _)

/-- An inverse has the sign of the morphism. -/
theorem loopSign_inv {A : Type*} [Groupoid A] (D : A ⥤ SingleObj (Multiplicative (ZMod 2)))
    {x y : A} (f : x ⟶ y) : loopSign D (Groupoid.inv f) = loopSign D f := by
  have h := loopSign_comp D f (Groupoid.inv f)
  rw [Groupoid.comp_inv, loopSign_id] at h
  exact (CharTwo.add_eq_zero.1 h.symm).symm

/-- The insertion of an entry among fixed ones. -/
def insertEntry (x : Fin 3 → C _⦋0⦌) (i : Fin 3) : C ⟶ ∏ᶜ fun _ : Fin 3 => C :=
  Pi.lift fun j => if j = i then 𝟙 C else SSet.const (x j)

/-- The entries of an inserted vertex. -/
theorem π_insertEntry_app (x : Fin 3 → C _⦋0⦌) (i j : Fin 3) (v : C _⦋0⦌) :
    (Pi.π (fun _ : Fin 3 => C) j).app (op ⦋0⦌) ((insertEntry x i).app (op ⦋0⦌) v) =
      if j = i then v else x j := by
  refine (congrArg (fun t => t.app (op ⦋0⦌) v)
    (Pi.lift_π (fun j => if j = i then 𝟙 C else SSet.const (x j)) j)).trans ?_
  by_cases hji : j = i
  · rw [if_pos hji, if_pos hji]
    rfl
  · rw [if_neg hji, if_neg hji]
    simp [SSet.const]

/-- The sign at an entry of an inserted morphism. -/
theorem loopSign_π_insertEntry (x : Fin 3 → C _⦋0⦌) (i j : Fin 3)
    (D : EdgeGroupoid C ⥤ SingleObj (Multiplicative (ZMod 2))) {a b : EdgeGroupoid C} (p : a ⟶ b) :
    loopSign (edgeMap (Pi.π (fun _ : Fin 3 => C) j) ⋙ D) ((edgeMap (insertEntry x i)).map p) =
      if j = i then loopSign D p else 0 := by
  have h : edgeMap (insertEntry x i) ⋙ edgeMap (Pi.π (fun _ : Fin 3 => C) j) =
      edgeMap (if j = i then 𝟙 C else SSet.const (x j)) :=
    (edgeMap_comp _ _).symm.trans (congrArg edgeMap
      (Pi.lift_π (fun j => if j = i then 𝟙 C else SSet.const (x j)) j))
  refine Eq.trans (show _ = loopSign D ((edgeMap (insertEntry x i) ⋙
    edgeMap (Pi.π (fun _ : Fin 3 => C) j)).map p) from rfl) ?_
  by_cases hji : j = i
  · rw [if_pos hji] at h ⊢
    exact loopSign_map_congr D (h.trans edgeMap_id) p
  · rw [if_neg hji] at h ⊢
    exact (loopSign_map_congr D h p).trans (loopSign_const _ D p)

/-- A triple with two entries in one component is joined to its exchange, with cancelling signs
at the moving entries and none at the other. -/
theorem exists_exchange (B : SegalGamma ⥤ SSet.{0})
    (hB : IsWeakEquivalence (Pi.lift fun i : Fin 3 => B.map (SegalGamma.segalMorphism 3 i)))
    (u : (B.obj (3 : ℕ)) _⦋0⦌)
    (hu : SSet.π₀.mk ((B.map (SegalGamma.segalMorphism 3 0)).app (op ⦋0⦌) u) =
      SSet.π₀.mk ((B.map (SegalGamma.segalMorphism 3 1)).app (op ⦋0⦌) u)) :
    ∃ e : edgeVertex u ⟶ edgeVertex ((B.map swapFirst).app (op ⦋0⦌) u),
      ∀ D : EdgeGroupoid (B.obj (1 : ℕ)) ⥤ SingleObj (Multiplicative (ZMod 2)),
        loopSign D ((edgeMap (B.map (SegalGamma.segalMorphism 3 0))).map e) +
            loopSign D ((edgeMap (B.map (SegalGamma.segalMorphism 3 1))).map e) = 0 ∧
          loopSign D ((edgeMap (B.map (SegalGamma.segalMorphism 3 2))).map e) = 0 := by
  let ε := Pi.lift fun i : Fin 3 => B.map (SegalGamma.segalMorphism 3 i)
  have := isEquivalence_edgeMap hB
  let x : Fin 3 → (B.obj (1 : ℕ)) _⦋0⦌ := fun i =>
    (B.map (SegalGamma.segalMorphism 3 i)).app (op ⦋0⦌) u
  let x' : Fin 3 → (B.obj (1 : ℕ)) _⦋0⦌ := fun i => if i = 0 then x 1 else x i
  have hε (v : (B.obj (3 : ℕ)) _⦋0⦌) (j : Fin 3) :
      (Pi.π (fun _ : Fin 3 => B.obj (1 : ℕ)) j).app (op ⦋0⦌) (ε.app (op ⦋0⦌) v) =
        (B.map (SegalGamma.segalMorphism 3 j)).app (op ⦋0⦌) v :=
    congrArg (fun t => t.app (op ⦋0⦌) v)
      (Pi.lift_π (fun i : Fin 3 => B.map (SegalGamma.segalMorphism 3 i)) j)
  have hσ (j : Fin 3) : (B.map (SegalGamma.segalMorphism 3 j)).app (op ⦋0⦌)
      ((B.map swapFirst).app (op ⦋0⦌) u) = x (Equiv.swap 0 1 j) :=
    congrArg (fun t => t.app (op ⦋0⦌) u) ((B.map_comp _ _).symm.trans
      (congrArg (fun t => B.map t) (swapFirst_comp_segalMorphism j)))
  have ha : (insertEntry x 0).app (op ⦋0⦌) (x 0) = ε.app (op ⦋0⦌) u :=
    pi_vertex_ext _ fun j => by
      rw [π_insertEntry_app, hε]
      fin_cases j <;> rfl
  have hm : (insertEntry x 0).app (op ⦋0⦌) (x 1) = (insertEntry x' 1).app (op ⦋0⦌) (x 1) :=
    pi_vertex_ext _ fun j => by
      rw [π_insertEntry_app, π_insertEntry_app]
      fin_cases j <;> rfl
  have hb : (insertEntry x' 1).app (op ⦋0⦌) (x 0) =
      ε.app (op ⦋0⦌) ((B.map swapFirst).app (op ⦋0⦌) u) :=
    pi_vertex_ext _ fun j => by
      rw [π_insertEntry_app, hε, hσ]
      fin_cases j <;> rfl
  obtain ⟨c⟩ := nonempty_hom_of_π₀_eq hu
  obtain ⟨e, he⟩ := (edgeMap ε).map_surjective
    (eqToHom ((edgeMap_obj ε u).trans
        ((congrArg edgeVertex ha.symm).trans (edgeMap_obj _ _).symm)) ≫
      (edgeMap (insertEntry x 0)).map c ≫
      eqToHom ((edgeMap_obj _ _).trans ((congrArg edgeVertex hm).trans (edgeMap_obj _ _).symm)) ≫
      (edgeMap (insertEntry x' 1)).map (Groupoid.inv c) ≫
      eqToHom ((edgeMap_obj _ _).trans ((congrArg edgeVertex hb).trans (edgeMap_obj ε _).symm)))
  refine ⟨e, fun D => ?_⟩
  have key (j : Fin 3) : loopSign D ((edgeMap (B.map (SegalGamma.segalMorphism 3 j))).map e) =
      (if j = 0 then loopSign D c else 0) + (if j = 1 then loopSign D c else 0) := by
    refine (loopSign_map_congr D ((congrArg edgeMap (Pi.lift_π
      (fun i : Fin 3 => B.map (SegalGamma.segalMorphism 3 i)) j).symm).trans
        (edgeMap_comp ε (Pi.π (fun _ : Fin 3 => B.obj (1 : ℕ)) j))) e).trans ?_
    refine (congrArg (fun p => loopSign
      (edgeMap (Pi.π (fun _ : Fin 3 => B.obj (1 : ℕ)) j) ⋙ D) p) he).trans ?_
    rw [loopSign_comp, loopSign_comp, loopSign_comp, loopSign_comp, loopSign_eqToHom,
      loopSign_eqToHom, loopSign_eqToHom, loopSign_π_insertEntry, loopSign_π_insertEntry,
      loopSign_inv]
    simp
  rw [key, key, key]
  exact ⟨by simp [CharTwo.add_self_eq_zero], by simp⟩

end CobordismGeneral
