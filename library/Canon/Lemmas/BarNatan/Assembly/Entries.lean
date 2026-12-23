/-
Maps between the brackets of records that are put together.
-/
import Canon.Lemmas.BarNatan.Assembly.RenamingEntry

/-!
# Maps between the brackets of records put together

A map between the brackets of two tangle diagrams is given by its entries, a morphism from every
smoothing of the first diagram to every smoothing of the second.  An oriented planar arc diagram
composes such entries from entries in its holes, and this respects products, units, and composition
in two stages.

## Main definitions and results

* `BarNatan.OrientedTangleDiagram.Entries`: entries between the smoothings of two records.
* `BarNatan.OrientedPlanarArcCode.Assembly.entries`: the entries composed from entries in the holes.
* `BarNatan.OrientedPlanarArcCode.Assembly.sum_entries_comp`: products.
* `BarNatan.OrientedPlanarArcCode.Assembly.entries_assoc`: composition in two stages.
-/

open CategoryTheory

namespace BarNatan

open ArcDiagram

/-- The entries of a map between the brackets of two records: a morphism from every smoothing of the
first record to every smoothing of the second. -/
abbrev OrientedTangleDiagram.Entries {s : List Bool} (X Y : OrientedTangleDiagram s) : Type :=
  ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')

theorem ArcDiagram.smoothingHom_sum {k : ℕ} {ι : Type} {ks : ι → ℕ} [Fintype ι] [DecidableEq ι]
    (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {O O' : ∀ i, Smoothing (ks i)} {α : ι → Type}
    [∀ i, Fintype (α i)] (f : ∀ i, α i → (Cob3l.of (O i) ⟶ Cob3l.of (O' i))) :
    D.smoothingHom hD (fun i => ∑ u, f i u) =
      ∑ u : ∀ i, α i, D.smoothingHom hD fun i => f i (u i) :=
  (D.isSlotAdditive_coblOp hD).map_sum f

namespace OrientedPlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}
  {D : OrientedPlanarArcCode ι ss s}

namespace Assembly

variable {V V' V'' : ∀ i, OrientedTangleDiagram (ss i)} {U U' U'' : OrientedTangleDiagram s}
  (A : D.Assembly V U) (A' : D.Assembly V' U') (A'' : D.Assembly V'' U'')

/-- The states of the records in the holes. -/
def part (a : U.State) (i : ι) : (V i).State := fun c => a (A.cross ⟨i, c⟩)

theorem apply_cross (a : U.State) (x : Σ i, Fin (V i).numCrossings) :
    a (A.cross x) = A.part a x.1 x.2 := rfl

/-- The entries between the smoothings of two records put together that `D` composes from entries
between the smoothings of the records in its holes. -/
noncomputable def entries (k : ∀ i, (V i).Entries (V' i)) : U.Entries U' := fun a a' =>
  A.entry A' (A.apply_cross a) (A'.apply_cross a') fun i => k i (A.part a i) (A'.part a' i)

/-- **Products of entries** are composed hole by hole. -/
theorem sum_entries_comp (k : ∀ i, (V i).Entries (V' i)) (k' : ∀ i, (V' i).Entries (V'' i))
    (a : U.State) (c : U''.State) : ∑ u, A.entries A' k a u ≫ A'.entries A'' k' u c =
      A.entries A'' (fun i b d => ∑ u, k i b u ≫ k' i u d) a c := by
  let e : U'.State ≃ ∀ i, (V' i).State :=
    ⟨A'.part, fun b c => b (A'.cross.symm c).1 (A'.cross.symm c).2, fun u => funext fun c =>
      congrArg u (A'.cross.apply_symm_apply c), fun b => funext fun i => funext fun c =>
      congrArg (fun x : Σ i, Fin (V' i).numCrossings => b x.1 x.2)
        (A'.cross.symm_apply_apply ⟨i, c⟩)⟩
  unfold entries
  simp only [entry_comp_entry]
  unfold entry
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, smoothingHom_sum]
  exact congrArg (fun f => (A.stateIso _).hom ≫ f ≫ (A''.stateIso _).symm.hom)
    (e.sum_comp fun u => D.toArcDiagram.smoothingHom D.toPlanarArcCode.planar fun i =>
      k i (A.part a i) (u i) ≫ k' i (u i) (A''.part c i))

/-- The entries composed from identities are a left unit. -/
theorem sum_unit_comp_entries {A : D.Assembly V U} {A' : D.Assembly V U'} {A'' : D.Assembly V'' U''}
    (k : ∀ i, (V i).Entries (V'' i)) (a : U.State) (c : U''.State) :
    ∑ u, A.entries A' (fun i => cubeDelta fun u => Cob3l.of ((V i).smoothing u)) a u ≫
      A'.entries A'' k u c = A.entries A'' k a c := by
  rw [sum_entries_comp]
  exact congrArg (fun k => A.entries A'' k a c) (funext fun i => funext fun b => funext fun d =>
    sum_cubeDelta_comp _ (Finset.mem_univ b) fun u => k i u d)

/-- The entries composed from identities are a right unit. -/
theorem sum_entries_comp_unit {A : D.Assembly V U} {A' : D.Assembly V' U'} {A'' : D.Assembly V' U''}
    (k : ∀ i, (V i).Entries (V' i)) (a : U.State) (c : U''.State) :
    ∑ u, A.entries A' k a u ≫
      A'.entries A'' (fun i => cubeDelta fun u => Cob3l.of ((V' i).smoothing u)) u c =
      A.entries A'' k a c := by
  rw [sum_entries_comp]
  exact congrArg (fun k => A.entries A'' k a c) (funext fun i => funext fun b => funext fun d =>
    sum_comp_cubeDelta _ (Finset.mem_univ d) fun u => k i b u)

end Assembly

section Assoc

variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ts : ∀ i, κ i → List Bool}
  {E : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i)}
  {P P' : ∀ x : Σ i, κ i, OrientedTangleDiagram (ts x.1 x.2)}
  {V V' : ∀ i, OrientedTangleDiagram (ss i)} {U U' : OrientedTangleDiagram s}
  (A : D.Assembly V U) (B : ∀ i, (E i).Assembly (fun j => P ⟨i, j⟩) (V i))
  (A' : D.Assembly V' U') (B' : ∀ i, (E i).Assembly (fun j => P' ⟨i, j⟩) (V' i))
  {ι' : Type} [Fintype ι'] [DecidableEq ι'] (τ : (Σ i, κ i) ≃ ι')

/-- **Entries composed in two stages** are composed by the diagram with the inner diagrams placed
into its holes. -/
theorem Assembly.entries_assoc (k : ∀ x, (P x).Entries (P' x)) :
    A.entries A' (fun i => (B i).entries (B' i) fun j => k ⟨i, j⟩) =
      (A.assoc B τ).entries (A'.assoc B' τ) fun c => k (τ.symm c) := by
  funext a a'
  exact A.entry_assoc B A' B' τ (A.apply_cross a) (A'.apply_cross a')
    (b := fun x => (B x.1).part (A.part a x.1) x.2)
    (b' := fun x => (B' x.1).part (A'.part a' x.1) x.2)
    (fun i => (B i).apply_cross _) (fun i => (B' i).apply_cross _)
    fun x => k x ((B x.1).part (A.part a x.1) x.2) ((B' x.1).part (A'.part a' x.1) x.2)

end Assoc

end OrientedPlanarArcCode

end BarNatan
