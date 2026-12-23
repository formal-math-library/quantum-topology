import Canon.Lemmas.Checks.PointedMorita.ChainFaces
import Canon.Lemmas.Checks.PointedMorita.LineRows
import Canon.Lemmas.Checks.PointedMorita.Proofs.Pushforward

/-!
# Flag grids on the line are rows of intervals

A flag grid of boxes in the Euclidean space with one coordinate, with the marked hyperplane on which
this coordinate is zero, is a row of intervals of the line with one marked point.

## Main definitions and results

* `FactorizationHomology.lineMap`: the line as the Euclidean space with one coordinate.
* `FactorizationHomology.CubeFlagGrid.toRow`: the functor from flag grids to rows of intervals.
* `FactorizationHomology.CubeFlagGrid.nerveMap_toRow_toOver`,
  `FactorizationHomology.CubeFlagGrid.nerveMap_toRow_toFam`: it keeps the shapes and the intervals.
-/

open CategoryTheory SSet Simplicial TopologicalSpace InfinityCat HigherCat Checks.PointedMorita

noncomputable section

namespace FactorizationHomology

/-- The line as the Euclidean space with one coordinate. -/
def lineMap : C(ℝ, ULift.{0} (Fin 1 → ℝ)) := ⟨fun t => ⟨fun _ => t⟩, by fun_prop⟩

/-- The shape of a 1-morphism has sides only in the first direction. -/
theorem flagIndex_one_of_pos {a : ℕ} (d : Fin a) (hd : 0 < (d : ℕ)) : flagIndex a 1 d = ⦋0⦌ :=
  if_neg (Nat.not_lt.2 hd)

/-- The shape of a 1-morphism in one direction is `[1]`. -/
private theorem flagIndex_one_one : flagIndex 1 1 = fun _ : Fin 1 => ⦋1⦌ :=
  funext fun d => if_pos d.2

namespace CubeFlagGrid

/-- The interval of a step of a flag grid contains the marked point if the step crosses it. -/
theorem isPart_box (g : CubeFlagGrid.{0} 1 1) (c : DeltaN.Cell g.base.1.unop.shape) :
    LineRow.IsPart (N := 1)
      ((globularHom flagIndex_one_of_pos g.base.2 0).toOrderHom (c 0).castSucc)
      ((globularHom flagIndex_one_of_pos g.base.2 0).toOrderHom (c 0).succ)
      (Opens.comap lineMap (g.box c)) := by
  obtain ⟨f, hf, h⟩ := g.fits
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h 0 (fun e he => absurd he (Fin.not_lt_zero e)) (c 0)
  refine ⟨_, _, g.lo_lt_hi 0 (c 0), Set.ext fun t =>
    ⟨fun h => h 0 trivial, fun h => Fin.forall_fin_one.2 fun _ => h⟩, fun k => ?_⟩
  obtain rfl := Subsingleton.elim k 0
  have h₅ (j) : flagUpper 1 1 0 j = j := if_pos one_pos
  rw [h₅] at h₂ h₄
  rw [← hf]
  change ((_ : Fin 2) < (f 0).toOrderHom (c 0).castSucc → _) ∧
    ((f 0).toOrderHom (c 0).castSucc ≤ _ → _ < (f 0).toOrderHom (c 0).succ → _) ∧
      ((f 0).toOrderHom (c 0).succ ≤ _ → _)
  generalize (f 0).toOrderHom (c 0).castSucc = i at *
  generalize (f 0).toOrderHom (c 0).succ = j at *
  change Fin 2 at i j
  fin_cases i <;> fin_cases j <;> simp_all [le_of_lt]

/-- **The row of intervals of a flag grid** in one direction with a marked point. -/
def toRow : CubeFlagGrid.{0} 1 1 ⥤ LineRow 1 where
  obj g :=
    { cells := (Over.map ((DeltaN.lift.{0} 1).map (eqToHom flagIndex_one_one))).obj
        ((ofGlobular flagIndex_one_of_pos).obj g.base).unop
      part := fun c => Opens.comap lineMap (g.box c)
      isPart := fun c => by
        have h : eqToHom flagIndex_one_one (0 : Fin 1) = 𝟙 ⦋1⦌ := Functor.eqToHom_proj _ _
        change LineRow.IsPart ((eqToHom flagIndex_one_one (0 : Fin 1)).toOrderHom _)
          ((eqToHom flagIndex_one_one (0 : Fin 1)).toOrderHom _) _
        rw [h]
        exact isPart_box g c
      lt := fun _ _ h _ hx _ hy => (hx 0 trivial).2.trans ((g.hi_lt_lo 0 _ _ h).trans (hy 0 trivial).1) }
  map f := ⟨(Over.map ((DeltaN.lift.{0} 1).map (eqToHom flagIndex_one_one))).map
      ((ofGlobular flagIndex_one_of_pos).map f.1).unop,
    fun c d h t ht k _ => by
      have := f.2 k _ _ (FlagGrid.cutIndex_of_cutCell h k)
      exact ⟨this.1.trans_lt (ht k trivial).1, (ht k trivial).2.trans_le this.2⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The monotone map to `[1]` of the row of a flag grid is that of the grid. -/
theorem nerveMap_toRow_toOver : nerveMap toRow ≫ nerveMap LineRow.toOver =
    nerveMap FlagGrid.toBase ≫ nerveMap (ofGlobular flagIndex_one_of_pos) ≫
      (NDelta.overFunctor.{0} 1).map (eqToHom flagIndex_one_one) :=
  rfl

/-- The intervals of the row of a flag grid are the preimages of its boxes. -/
theorem nerveMap_toRow_toFam : nerveMap toRow ≫ nerveMap LineRow.toFam =
    nerveMap FlagGrid.toFam ≫ nerveMap (OpenFam.preimage lineMap) :=
  rfl

end CubeFlagGrid

end FactorizationHomology
