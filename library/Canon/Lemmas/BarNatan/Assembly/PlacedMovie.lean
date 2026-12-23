/-
Movies of tangle diagrams placed into larger diagrams.
-/
import Canon.Lemmas.BarNatan.Assembly.PlacedStep

/-!
# Movies of tangle diagrams inside larger diagrams

Every movie of tangle diagrams can be placed into a hole of a planar arc diagram, next to given
tangle diagrams in the other holes, and the entries of its chain map are those that the planar arc
diagram induces from the chain map of the given movie.

## Main results

* `BarNatan.TangleContext.exists_isPlaced`: movies can be placed into larger diagrams.
-/

open CategoryTheory

namespace BarNatan

/-- The entries of a map followed by three maps. -/
theorem sum_sum_sum_comp {s : List Bool} {X Y A B Z : OrientedTangleDiagram s} (f : X.Entries Y)
    (g : Y.Entries A) (h : A.Entries B) (k : B.Entries Z) (a : X.State) (c : Z.State) :
    ∑ y, (∑ x, (∑ b, f a b ≫ g b x) ≫ h x y) ≫ k y c =
      ∑ b, f a b ≫ ∑ x, ∑ y, g b x ≫ h x y ≫ k y c := by
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
  exact Finset.sum_comm.trans ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans
    Finset.sum_comm)

namespace TangleContext

variable {s s' : List Bool} (E : TangleContext s s') {X : OrientedTangleDiagram s}

/-- **Every movie of tangle diagrams can be placed into every larger diagram**, and the larger
diagram induces the entries of the placed movie from those of the given one. -/
theorem exists_isPlaced : ∀ {Y : OrientedTangleDiagram s} (m : TangleMovie X Y),
    ∃ M : TangleMovie (E.fill X) (E.fill Y), E.IsPlaced m M ∧ M.entry = E.fillEntry m.entry
  | _, @Quiver.Path.nil _ (tangleMovieQuiver _) _ =>
    ⟨_, .nil X, (funext fun a => funext fun a' => E.arcs.tangleActEntry_cubeDelta E.piece
      (E.region X) (E.seam X) (E.isRegionGluing X) a a').symm⟩
  | Z, @Quiver.Path.cons _ (tangleMovieQuiver _) _ Y _ m t => by
    obtain ⟨M, hM, hE⟩ := exists_isPlaced m
    obtain ⟨A, B, ρ, τ, ρ', h1, h2, h3, hK, h⟩ := E.arcs.isStepEntries_tangleActEntry E.piece t
      (E.region Y) (E.seam Y) (E.isRegionGluing Y) (E.region Z) (E.seam Z) (E.isRegionGluing Z)
    refine ⟨_, hM.snoc t ρ τ ρ' h1 h2 h3 fun u u' => ?_, funext fun a => funext fun c => ?_⟩
    · refine Iff.trans ?_ ((hK _ _).trans (E.arcs.share_iff (E.region Y) (E.seam Y)
        (E.isRegionGluing Y) (E.region Z) (E.seam Z) (E.isRegionGluing Z) (fun i => ?_) u u').symm)
      · constructor
        · rintro ⟨v, v', h1, h2, h3⟩
          exact ⟨_, _, (ρ.keeps_iff u v).1 h1, (τ.keeps_iff v v').1 h2, (ρ'.keeps_iff v' u').1 h3⟩
        · rintro ⟨b, b', h1, h2, h3⟩
          obtain ⟨v, rfl⟩ := A.curve_surjective b
          obtain ⟨v', rfl⟩ := B.curve_surjective b'
          exact ⟨v, v', (ρ.keeps_iff u v).2 h1, (τ.keeps_iff v v').2 h2, (ρ'.keeps_iff v' u').2 h3⟩
      · exact Fin.cases (fun _ _ => Iff.rfl) (fun j => (E.piece j).eq_iff_marks) i
    · refine Eq.trans ?_ (E.arcs.sum_tangleActEntry_comp_tangleActEntry (TangleMovie.entry m)
        t.entry E.piece (E.region X) (E.seam X) (E.isRegionGluing X) (E.region Y) (E.seam Y)
        (E.isRegionGluing Y) (E.region Z) (E.seam Z) (E.isRegionGluing Z) a c)
      refine (sum_sum_sum_comp M.entry ρ.entry τ.entry ρ'.entry a c).trans ?_
      exact Finset.sum_congr rfl fun b _ => congrArg₂ (· ≫ ·) (congrFun (congrFun hE a) b) (h b c)

end TangleContext

end BarNatan
