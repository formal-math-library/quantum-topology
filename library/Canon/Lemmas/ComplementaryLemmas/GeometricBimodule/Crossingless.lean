import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Closure
import Canon.Lemmas.Khovanov.ArcAlgebra.AddCircle
import Canon.Lemmas.Tangle.MatchingPlanar

/-!
# The bimodule of a code without crossings

A code without crossings and without closed components describes a flat tangle without circles.
Each closed component adds one circle to every closure, so it replaces the bimodule by two copies of
it, shifted by one up and down.  So the bimodule of every code without crossings is geometric.
-/

open CategoryTheory TangleB KhovanovArc

noncomputable section

namespace ComplementaryLemmas.GeometricBimodule

variable {m n : ℕ}

/-- **One more circle** gives two shifted copies of the bimodule. -/
def withCircleIso (D : PD (2 * n) (2 * m)) (s : D.State) :
    codeBimodule D.withCircle (withCircleState D s) ≅
      ((Khovanov.ArcBimodule.shift 1).obj (codeBimodule D s)).prod
        ((Khovanov.ArcBimodule.shift (-1)).obj (codeBimodule D s)) :=
  isoOfEquiv (N := ((Khovanov.ArcBimodule.shift 1).obj (codeBimodule D s)).prod
      ((Khovanov.ArcBimodule.shift (-1)).obj (codeBimodule D s)))
    { toFun := fun f => (fun g => f (withCircleGenEquiv D s (g, true)),
        fun g => f (withCircleGenEquiv D s (g, false)))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p w => bif ((withCircleGenEquiv D s).symm w).2 then
        p.1 ((withCircleGenEquiv D s).symm w).1 else p.2 ((withCircleGenEquiv D s).symm w).1
      left_inv := fun f => funext fun w => by
        obtain ⟨⟨g, t⟩, rfl⟩ := (withCircleGenEquiv D s).surjective w
        cases t <;> simp
      right_inv := fun p => by
        refine Prod.ext (funext fun g => ?_) (funext fun g => ?_) <;> simp }
    (fun x f => Prod.ext (funext fun g => leftMul_withCircle D s _ f true g)
      (funext fun g => leftMul_withCircle D s _ f false g))
    (fun f y => Prod.ext (funext fun g => rightMul_withCircle D s f _ true g)
      (funext fun g => rightMul_withCircle D s f _ false g))
    fun j f => by
      refine Submodule.mem_prod.trans ⟨fun h w hw => ?_, fun h => ⟨fun g hg => ?_, fun g hg => ?_⟩⟩
      · obtain ⟨⟨g, t⟩, rfl⟩ := (withCircleGenEquiv D s).surjective w
        rw [degree_withCircle]
        cases t
        · have h' : g.degree = j - -1 := h.2 g hw
          simp only [Bool.false_eq_true, if_false]
          omega
        · have h' : g.degree = j - 1 := h.1 g hw
          simp only [if_true]
          omega
      · have h' := h _ hg
        rw [degree_withCircle, if_pos rfl] at h'
        omega
      · have h' := h _ hg
        rw [degree_withCircle, if_neg Bool.false_ne_true] at h'
        omega

/-- A flat tangle without circles has no circles. -/
theorem numCircles_eq_zero {T : FlatTangle m n} (h : FlatTangle.HasNoCircles T.carrier) :
    T.numCircles = 0 := by
  have h' : IsEmpty ↥(T.carrier \ FlatTangle.discardCircles T.carrier) := by
    rw [show FlatTangle.discardCircles T.carrier = T.carrier from h, sdiff_self]
    exact Set.isEmpty_coe_sort.2 rfl
  have : IsEmpty (_root_.ConnectedComponents ↥(T.carrier \ FlatTangle.discardCircles T.carrier)) :=
    ⟨fun x => Quotient.inductionOn x fun y => h'.false y⟩
  exact Nat.card_of_isEmpty

/-- **The bimodule of a code without crossings is geometric.** -/
theorem isGeometric_codeBimodule {D : PD (2 * n) (2 * m)} (hD : D.numCrossings = 0) (s : D.State) :
    (codeBimodule D s).IsGeometric := by
  suffices h : ∀ L, (codeBimodule { D with loops := L } s).IsGeometric from h D.loops
  intro L
  induction L with
  | zero =>
    obtain ⟨T, hT, hd⟩ := FlatTangle.exists_hasNoCircles_draws ⟨D.partner s, D.partner_isDiagram s⟩
    refine isGeometric_of_iso (flatIso (κ := ⟨D.partner s, D.partner_isDiagram s⟩) (T := T)
      ⟨?_, fun w => ?_, hd, (numCircles_eq_zero hT).symm⟩).symm (isGeometric_flat T)
    · show IsEmpty (Fin D.numCrossings)
      rw [hD]
      exact Fin.isEmpty'
    · obtain ⟨N, edge, h1, h2, front, l, hp⟩ := D
      obtain rfl : N = 0 := hD
      show edge (Sum.inr w) = Sum.inr (Sum.elim (fun _ => w) id (edge (Sum.inr w)))
      rcases edge (Sum.inr w) with x | q
      · exact x.1.elim0
      · rfl
  | succ L ih =>
    exact isGeometric_of_iso (withCircleIso { D with loops := L } s).symm
      (isGeometric_prod (isGeometric_shift 1 ih) (isGeometric_shift (-1) ih))

end ComplementaryLemmas.GeometricBimodule
