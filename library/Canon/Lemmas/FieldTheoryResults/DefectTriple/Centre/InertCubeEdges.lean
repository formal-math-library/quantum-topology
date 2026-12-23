/-
CoCartesian edges between families of single cubes are inert.
-/
import Canon.InfinityCat.LaxSymmetricMonoidalFunctor
import Canon.Lemmas.FactorizationHomology.CubeFamilies
import Canon.Lemmas.FactorizationHomology.CubeFamiliesFold

/-!
# CoCartesian edges between single cubes are inert

The tensor product of cubes is their disjoint union, and one cube is no union of several or of
none: a coCartesian edge between families of single cubes has each member of the target under
exactly one member of the source.

## Main results

* `FieldTheoryResults.DefectTriple.isInert_index_of_singles`
-/

universe w

open CategoryTheory SSet Simplicial Opposite Topology InfinityCat FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {n : ℕ}

/-- The cube in which a morphism puts the centre of a cube of a member, if it keeps it. -/
def centreLanding {l : ℕ} {N N' : Fin l → ℕ}
    (h : RectFam.cubes.{w} (n := n) N ⟶ RectFam.cubes N') (j : Fin l) (c : Fin (N j)) :
    Option (Σ j' : Fin l, Fin (N' j')) :=
  Sum.elim (fun _ => none) (fun s => some ⟨s.1, (s.2.map (c, Cube.const 0 (by norm_num))).1⟩)
    (h.1.1 j)

/-- It is constant along paths. -/
theorem centreLanding_eq_of_joined {l : ℕ} {N N' : Fin l → ℕ}
    {h h' : RectFam.cubes.{w} (n := n) N ⟶ RectFam.cubes N'} (hh : Joined h h') (j : Fin l)
    (c : Fin (N j)) : centreLanding h j c = centreLanding h' j c := by
  let _ : TopologicalSpace (Option (Σ j' : Fin l, Fin (N' j'))) := ⊥
  have : DiscreteTopology (Option (Σ j' : Fin l, Fin (N' j'))) := ⟨rfl⟩
  have hs : Continuous (Sum.elim
      (fun _ : PUnit.{1} => (none : Option (Σ j' : Fin l, Fin (N' j'))))
      fun s : Σ j' : Fin l, Emb1 (Sum.inl (N j) : Piece n) (Sum.inl (N' j')) =>
        some ⟨s.1, (s.2.map (c, Cube.const 0 (by norm_num))).1⟩) :=
    continuous_const.sumElim (continuous_sigma fun j' =>
      (continuous_of_discreteTopology
        (f := fun a : Fin (N' j') => (some ⟨j', a⟩ : Option (Σ j' : Fin l, Fin (N' j'))))).comp
        (continuous_fst.comp ((continuous_eval_const _).comp (Emb1.continuous_map _ _))))
  have hc : Continuous fun g : RectFam.cubes.{w} (n := n) N ⟶ RectFam.cubes N' =>
      centreLanding g j c :=
    hs.comp (RectFam.continuous_slot (a := RectFam.cubes.{w} (n := n) N)
      (b := RectFam.cubes N') j)
  obtain ⟨γ⟩ := hh
  have := ((IsLocallyConstant.iff_continuous _).2 (hc.comp γ.continuous))
    |>.apply_eq_of_preconnectedSpace 0 1
  simpa using this

/-- A morphism through families of single cubes puts all cubes of a member in one cube. -/
theorem centreLanding_comp_eq {l : ℕ} {N N' : Fin l → ℕ}
    (g : RectFam.cubes.{w} (n := n) N ⟶ RectFam.cubes fun _ : Fin l => 1)
    (g' : RectFam.cubes.{w} (n := n) (fun _ : Fin l => 1) ⟶ RectFam.cubes N') (j : Fin l)
    (c c' : Fin (N j)) : centreLanding (g ≫ g') j c = centreLanding (g ≫ g') j c' := by
  change Sum.elim _ _ (FrFam.Slot.comp g'.1.1 (g.1.1 j)) =
    Sum.elim _ _ (FrFam.Slot.comp g'.1.1 (g.1.1 j))
  rcases hg : g.1.1 j with u | ⟨j₁, ε⟩
  · rfl
  rcases hg' : g'.1.1 j₁ with u | ⟨j₂, ε'⟩
  · rw [FrFam.Slot.comp_inr_inl g'.1.1 j₁ ε hg']
    rfl
  rw [FrFam.Slot.comp_inr_inr g'.1.1 j₁ ε hg']
  have hr : ε'.IsRect := by
    have h := g'.2 j₁
    rw [hg'] at h
    exact h
  obtain ⟨c₀, ρ, hρ⟩ := hr.1.exists_rectMap (0 : Fin 1)
  have hy : ∀ p : Fin 1 × Cube n, (ε'.map p).1 = c₀ := fun p => by
    obtain ⟨a, y⟩ := p
    obtain rfl : a = 0 := Subsingleton.elim _ _
    exact congrArg Prod.fst (hρ y)
  exact congrArg (fun a => some (⟨j₂, a⟩ : Σ j' : Fin l, Fin (N' j')))
    ((hy _).trans (hy _).symm)

/-- **A coCartesian edge between families of single cubes is inert.** -/
theorem isInert_index_of_singles {m l : ℕ}
    (f : RectFam.cubes.{w} (n := n) (fun _ : Fin m => 1) ⟶ RectFam.cubes fun _ : Fin l => 1)
    (hm : (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f.1) ∈
      (cubeFamilies.{w} n).obj (op ⦋1⦌))
    (hf : IsCoCartesianEdge (cubeFamilies.proj.{w} n) ⟨_, hm⟩) (j : Fin l) :
    ∃! i : Fin m, FrFam.Hom.index f.1 i = some j := by
  classical
  obtain ⟨i, hi, -⟩ := exists_cube_of_isCoCartesianEdge_cubeFamilies f.1 (fun _ => ⟨1, rfl⟩)
    (fun _ => ⟨1, rfl⟩) f.2 hf j ⟨Emb1.id _⟩
  refine ⟨i, hi, fun i' (hi' : FrFam.Hom.index f.1 i' = some j) => ?_⟩
  let α : Fin m → Option (Fin l) := FrFam.Hom.index f.1
  let N : Fin l → ℕ := fun j' => Fintype.card (Σ _ : {a // α a = some j'}, Fin 1)
  let e : ∀ j', (Σ _ : {a // α a = some j'}, Fin 1) ≃ Fin (N j') := fun j' => Fintype.equivFin _
  obtain ⟨g, g', -, hj⟩ := RectFam.exists_homotopyInverse_of_isCoCartesianEdge (N := N) (α := α)
    e f rfl hm hf
  have hid : ∀ c : Fin (N j), centreLanding (𝟙 (RectFam.cubes.{w} (n := n) N)) j c =
      some ⟨j, c⟩ := fun c => rfl
  have key := centreLanding_comp_eq g g' j (e j ⟨⟨i', hi'⟩, 0⟩) (e j ⟨⟨i, hi⟩, 0⟩)
  rw [← centreLanding_eq_of_joined hj, ← centreLanding_eq_of_joined hj, hid, hid] at key
  have h := (e j).injective (eq_of_heq (Sigma.mk.inj (Option.some_injective _ key)).2)
  exact congrArg (fun z : (Σ _ : {a // α a = some j}, Fin 1) => z.1.1) h

end FieldTheoryResults.DefectTriple

end
