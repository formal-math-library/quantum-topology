import Canon.Lemmas.ComplementaryLemmas.Spectral.SubsetGrid.Constant
import Canon.Lemmas.ComplementaryLemmas.Spectral.TypeCoalgebra

/-!
# Maps of commutative algebras of types

The maps of commutative algebras between families of types, in the category of types with
functions and subsets, are the maps of families.

## Main results

* `ComplementaryLemmas.SubsetGrid.constantAlgebra` is full and faithful.
-/

noncomputable section

open CategoryTheory Opposite MonoidalCategory Simplicial SSet Limits
open scoped CategoryTheory.Prod

namespace ComplementaryLemmas

namespace SubsetGrid

variable {A B : TypeFamily} (φ : constantAlgebra.obj A ⟶ constantAlgebra.obj B)

/-- The map of grids in `m` rows. -/
abbrev rowMap (m : FinBasedSet.Skel) :
    (⟨m, A.n, fun _ => A.ty⟩ : SubsetGrid) ⟶ ⟨m, B.n, fun _ => B.ty⟩ :=
  φ.nat.app m

/-- The maps of grids lie over the map of columns. -/
theorem proj_map_rowMap (m : FinBasedSet.Skel) : proj.map (rowMap φ m) = 𝟙 m ×ₘ φ.base.op :=
  (@IsHomLift.eq_of_isHomLift _ _ _ _ proj _ _ (𝟙 m ×ₘ φ.base.op) (rowMap φ m)
    (φ.isHomLift m)).symm

theorem rowMap_row (m : FinBasedSet.Skel) : (rowMap φ m).row = 𝟙 m :=
  congrArg Prod.fst (proj_map_rowMap φ m)

theorem rowMap_col (m : FinBasedSet.Skel) : (rowMap φ m).col = φ.base :=
  congrArg (fun p => p.2.unop) (proj_map_rowMap φ m)

/-- The maps of grids are natural in the rows. -/
theorem rowMap_naturality {l m : FinBasedSet.Skel} (f : l ⟶ m) :
    constantMap f (𝟙 A) ≫ rowMap φ m = rowMap φ l ≫ constantMap f (𝟙 B) :=
  φ.nat.naturality f

/-- The grid with `m` equal rows. -/
abbrev rows (m : FinBasedSet.Skel) (A : TypeFamily) : SubsetGrid :=
  ⟨m, A.n, fun _ => A.ty⟩

theorem val_rho {m : FinBasedSet.Skel} (i : Fin m) :
    val (FinBasedSet.rho m i) i = some (0 : Fin 1) :=
  (TypeFamily.rho_apply i i).trans (if_pos rfl)

/-- The functions of a map of algebras are the same in every row. -/
theorem fn_eq_of_naturality {m : FinBasedSet.Skel} (i : Fin m) {f : rows m A ⟶ rows m B}
    {g : rows (1 : ℕ) A ⟶ rows (1 : ℕ) B} (hf : f.row = 𝟙 m) (hg : g.row = 𝟙 _)
    (h : constantMap (FinBasedSet.rho m i) (𝟙 A) ≫ g = f ≫ constantMap (FinBasedSet.rho m i) (𝟙 B))
    (hc : f.col = g.col) (j : Fin A.n) (z : ∀ j' : Fin B.n, val f.col j' = some j → B.ty j') :
    f.fn i i (hf ▸ rfl) j z =
      g.fn (0 : Fin 1) (0 : Fin 1) (hg ▸ rfl) j fun j' hj' => z j' (hc ▸ hj') := by
  have hf' : val f.row i = some i := hf ▸ rfl
  have hg' : val g.row (0 : Fin 1) = some (0 : Fin 1) := hg ▸ rfl
  have h1 := Hom.comp_fn f (constantMap (FinBasedSet.rho m i) (𝟙 B)) hf' (val_rho i) j z
  have h2 := Hom.comp_fn (constantMap (FinBasedSet.rho m i) (𝟙 A)) g (val_rho i) hg' j
    fun j' hj' => z j' (hc ▸ hj')
  exact h1.symm.trans ((Hom.congr_fn h.symm i (0 : Fin 1) _ j z).trans h2)

/-- A map of algebras keeps the unit, so its subsets are everything. -/
theorem sub_of_naturality_fold {f : rows (0 : ℕ) A ⟶ rows (0 : ℕ) B}
    {g : rows (1 : ℕ) A ⟶ rows (1 : ℕ) B}
    (h : constantMap (FinBasedSet.fold 0) (𝟙 A) ≫ g = f ≫ constantMap (FinBasedSet.fold 0) (𝟙 B))
    (j : Fin A.n) (z : ∀ j' : Fin B.n, val g.col j' = some j → B.ty j') :
    g.sub (0 : Fin 1) j z :=
  ((Hom.congr_sub h (0 : Fin 1) j z).2 ⟨fun _ _ => trivial, fun i => Fin.elim0 i⟩).1 j rfl

/-- The subsets of a map of algebras are everything in every row. -/
theorem sub_of_naturality_rho {m : FinBasedSet.Skel} (i : Fin m) {f : rows m A ⟶ rows m B}
    {g : rows (1 : ℕ) A ⟶ rows (1 : ℕ) B}
    (h : constantMap (FinBasedSet.rho m i) (𝟙 A) ≫ g = f ≫ constantMap (FinBasedSet.rho m i) (𝟙 B))
    (hg : ∀ j z, g.sub (0 : Fin 1) j z) (j : Fin A.n)
    (z : ∀ j' : Fin B.n, val f.col j' = some j → B.ty j') : f.sub i j z :=
  ((Hom.congr_sub h.symm (0 : Fin 1) j z).2 ⟨fun _ _ => hg _ _, fun _ _ => trivial⟩).2 i (val_rho i)

instance : constantAlgebra.Full where
  map_surjective {A B} φ := by
    have hg : val (rowMap φ (1 : ℕ)).row (0 : Fin 1) = some (0 : Fin 1) := rowMap_row φ _ ▸ rfl
    refine ⟨⟨φ.base, fun j z => (rowMap φ (1 : ℕ)).fn (0 : Fin 1) (0 : Fin 1) hg j fun j' hj' =>
      z j' (rowMap_col φ (1 : ℕ) ▸ hj')⟩, ColumnAlgebra.Hom.ext rfl (NatTrans.ext (funext fun m =>
        Hom.ext' (rowMap_row φ m).symm (rowMap_col φ m).symm (fun i i' hi j z => ?_)
          fun i j z => ⟨fun _ => ?_, fun _ => trivial⟩))⟩
    · obtain rfl : i = i' := Option.some_injective _ hi
      exact (fn_eq_of_naturality i (rowMap_row φ m) (rowMap_row φ _) (rowMap_naturality φ _)
        ((rowMap_col φ m).trans (rowMap_col φ _).symm) j
          fun j' hj' => z j' ((congrArg (fun c => val c j') (rowMap_col φ m)).symm.trans hj')).symm
    · exact sub_of_naturality_rho i (rowMap_naturality φ _)
        (sub_of_naturality_fold (rowMap_naturality φ _)) j _

instance : constantAlgebra.Faithful where
  map_injective {A B f g} h := by
    have h1 := congrArg (fun φ => rowMap φ (1 : ℕ)) h
    exact TypeFamily.Hom.ext' (congrArg Hom.col h1) fun j z =>
      Hom.congr_fn h1 (0 : Fin 1) (0 : Fin 1) rfl j z

end SubsetGrid

end ComplementaryLemmas

end
