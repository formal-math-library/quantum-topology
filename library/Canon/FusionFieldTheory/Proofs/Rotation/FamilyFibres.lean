/-
Values on cells over given values on their boundaries, along families of cells.
-/
import Canon.FusionFieldTheory.Proofs.Rotation.SquarePairs
import Canon.Lemmas.HigherCat.CospanInvariance

/-!
# Values on cells relative to their boundaries, along a family

For a cell `c` with boundary `v` in `N`, a map out of `T` with a path from its restriction to `N`
to `r` gives a value on `c` with a path from its boundary to the value of `r`. Along a family of
cells over a contractible space whose boundaries stay in `N`, the classes of these relative values
at two parameters correspond bijectively, keeping the classes of the values.

* `FusionFieldTheory.cellFibre`: the relative value on a cell.
* `FusionFieldTheory.CellTransport`: correspondences of relative values on two cells.
* `FusionFieldTheory.nonempty_cellTransport_of_family`: along a family.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite HigherCat
  HomotopicalAlgebra CobordismLow

open Canon (mapSpace)

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

variable {n : ℕ} {Z : Local.Diagram n} {O B N T : Local.Diagram n} {i : O ⟶ B} {a : N ⟶ T}
  (r : (mapSpace N Z) _⦋0⦌)

/-- The classes of values on cells with boundary `v` relative to the value of `r`. -/
abbrev RelativeValues (i : O ⟶ B) (v : O ⟶ N) : Type :=
  SSet.π₀ (hoPullback (mapSpace.precomp i Z)
    (SSet.const ((mapSpace.precomp v Z).app (op ⦋0⦌) r) : Δ[0] ⟶ _))

/-- The value on a cell of a point over `r`, with its path of boundaries. -/
def cellFibre {v : O ⟶ N} {c : B ⟶ T} (w : v ≫ a = i ≫ c) :
    hoPullback (mapSpace.precomp a Z) (SSet.const r : Δ[0] ⟶ _) ⟶
      hoPullback (mapSpace.precomp i Z)
        (SSet.const ((mapSpace.precomp v Z).app (op ⦋0⦌) r) : Δ[0] ⟶ _) :=
  hoPullback.map (mapSpace.precomp c Z) (𝟙 _) (mapSpace.precomp v Z)
    (by rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, w])
    (by rw [SSet.const_comp, Category.id_comp])

/-- A correspondence of relative values on two cells: a bijection which carries the value of each
point to its value and keeps the classes of values. -/
structure CellTransport {v v' : O ⟶ N} {c c' : B ⟶ T} (w : v ≫ a = i ≫ c)
    (w' : v' ≫ a = i ≫ c') where
  /-- The bijection of classes. -/
  equiv : RelativeValues r i v ≃ RelativeValues r i v'
  /-- It carries values to values. -/
  map_cellFibre : ∀ y, equiv (SSet.mapπ₀ (cellFibre r w) y) = SSet.mapπ₀ (cellFibre r w') y
  /-- It keeps the classes of the values. -/
  mapπ₀_fst : ∀ κ, SSet.mapπ₀ (hoPullback.fst _ _) (equiv κ) = SSet.mapπ₀ (hoPullback.fst _ _) κ

/-- Correspondences compose. -/
def CellTransport.trans {v v' v'' : O ⟶ N} {c c' c'' : B ⟶ T} {w : v ≫ a = i ≫ c}
    {w' : v' ≫ a = i ≫ c'} {w'' : v'' ≫ a = i ≫ c''} (e : CellTransport r w w')
    (e' : CellTransport r w' w'') : CellTransport r w w'' where
  equiv := e.equiv.trans e'.equiv
  map_cellFibre y := by rw [Equiv.trans_apply, e.map_cellFibre, e'.map_cellFibre]
  mapπ₀_fst κ := by rw [Equiv.trans_apply, e'.mapπ₀_fst, e.mapπ₀_fst]

/-- Equal cells correspond. -/
theorem nonempty_cellTransport_of_eq [Mono a] {v v' : O ⟶ N} {c c' : B ⟶ T}
    (w : v ≫ a = i ≫ c) (w' : v' ≫ a = i ≫ c') (h : c = c') :
    Nonempty (CellTransport r w w') := by
  subst h
  obtain rfl : v = v' := (cancel_mono a).1 (w.trans w'.symm)
  exact ⟨⟨Equiv.refl _, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

/-- **Along a family of cells** over a contractible space whose boundaries stay in `N`, the
relative values at two parameters correspond. -/
theorem nonempty_cellTransport_of_family {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hC : Local.IsTarget C) (hZC : Z = Local.model C) {S : SSet.{0}}
    (hS : Canon.IsContractibleSSet S) {H : B ⋙ tensorRight S ⟶ T} {G : O ⋙ tensorRight S ⟶ N}
    (hG : G ≫ a = Functor.whiskerRight i (tensorRight S) ≫ H) (s t : S _⦋0⦌)
    (ws : (Local.insertParam O s ≫ G) ≫ a = i ≫ Local.insertParam B s ≫ H)
    (wt : (Local.insertParam O t ≫ G) ≫ a = i ≫ Local.insertParam B t ≫ H) :
    Nonempty (CellTransport r ws wt) := by
  subst hZC
  have (X : Local.Diagram n) : SSet.KanComplex (mapSpace X (Local.model C)) :=
    Canon.mapSpace.kanComplex (Local.isInjectivelyFibrant_model hC)
  have := kanComplex_stdSimplex_zero.{0}
  let M := Local.model C
  -- the values on the whole family
  let F := hoPullback (mapSpace.precomp (Functor.whiskerRight i (tensorRight S)) M)
    (SSet.const ((mapSpace.precomp G M).app (op ⦋0⦌) r) : Δ[0] ⟶ _)
  let res (c : S _⦋0⦌) : F ⟶ hoPullback (mapSpace.precomp i M)
      (SSet.const ((mapSpace.precomp (Local.insertParam O c ≫ G) M).app (op ⦋0⦌) r) : Δ[0] ⟶ _) :=
    hoPullback.map (mapSpace.precomp (Local.insertParam B c) M) (𝟙 _)
      (mapSpace.precomp (Local.insertParam O c) M)
      (by rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp,
        Local.insertParam_naturality i c])
      (by rw [SSet.const_comp, Category.id_comp, ← NatTrans.comp_app_apply,
        ← Canon.mapSpace.precomp_comp])
  have key (c : S _⦋0⦌) (X : Local.Diagram n) := (Bridge.isWeakEquivalence_iff _).1
    ((isLocal_insertParam_of_contractible hS X c).isWeakEquivalence hC)
  have hres (c : S _⦋0⦌) : Function.Bijective (SSet.mapπ₀ (res c)) :=
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (key c B) (isWeakEquivalence_id _)
      (key c O) _ _).bijective_mapπ₀
  let ev : hoPullback (mapSpace.precomp a M) (SSet.const r : Δ[0] ⟶ _) ⟶ F :=
    hoPullback.map (mapSpace.precomp H M) (𝟙 _) (mapSpace.precomp G M)
      (by rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, hG])
      (by rw [SSet.const_comp, Category.id_comp])
  have hev (c : S _⦋0⦌) (wc : (Local.insertParam O c ≫ G) ≫ a = i ≫ Local.insertParam B c ≫ H) :
      ev ≫ res c = cellFibre r wc := by
    refine hoPullback.hom_ext ?_ ?_ ?_ <;>
      simp [ev, res, cellFibre, Canon.mapSpace.precomp_comp, ← Functor.map_comp, M]
  -- restrictions of families to any parameter agree in classes
  have hfst : ∀ z : SSet.π₀ (mapSpace (B ⋙ tensorRight S) M),
      SSet.mapπ₀ (mapSpace.precomp (Local.insertParam B t) M) z =
        SSet.mapπ₀ (mapSpace.precomp (Local.insertParam B s) M) z := by
    intro z
    let pr : B ⋙ tensorRight S ⟶ B := { app := fun d ↦ fst (B.obj d) S }
    have hpr : Local.IsLocal pr := Local.isLocal_of_levelwise fun d ↦
      (Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_fst_of_contractible hS (B.obj d))
    obtain ⟨z, rfl⟩ :=
      ((Bridge.isWeakEquivalence_iff _).1 (hpr.isWeakEquivalence hC)).bijective_mapπ₀.2 z
    have e (c : S _⦋0⦌) : Local.insertParam B c ≫ pr = 𝟙 B :=
      NatTrans.ext (funext fun d ↦ lift_fst _ _)
    rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, ← Canon.mapSpace.precomp_comp,
      ← Canon.mapSpace.precomp_comp, e t, e s]
  refine ⟨⟨(Equiv.ofBijective _ (hres s)).symm.trans (Equiv.ofBijective _ (hres t)),
    fun y ↦ ?_, fun κ ↦ ?_⟩⟩
  · have e : (Equiv.ofBijective _ (hres s)).symm (SSet.mapπ₀ (cellFibre r ws) y) =
        SSet.mapπ₀ ev y := by
      rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply, ← SSet.mapπ₀_comp_apply, hev s ws]
    rw [Equiv.trans_apply, e, Equiv.ofBijective_apply, ← SSet.mapπ₀_comp_apply, hev t wt]
  · obtain ⟨x, rfl⟩ := (Equiv.ofBijective _ (hres s)).surjective κ
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.ofBijective_apply,
      Equiv.ofBijective_apply, ← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply,
      hoPullback.map_fst, hoPullback.map_fst, SSet.mapπ₀_comp_apply, SSet.mapπ₀_comp_apply, hfst]

end FusionFieldTheory
