import Canon.Bridge.Proofs.HigherCat.Duals.StrictAdjoint
import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.Other.Proofs.HigherCategory.SegalSpace.Delooping
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.CellAdjointsBasic

/-!
# Higher cells with adjoints

A `k`-morphism which has adjoints in the sense of the library `Canon.MultiSimplicialSpace`, that
is, as a 1-morphism of an iterated space of morphisms and up to paths, has adjoints up to paths
in the bisimplicial space of `k`- and `(k + 1)`-morphisms. The delooping of a diagram on
`Γ × (Δ^op)^n` is the bar construction of the induced functor from `Γ`.

## Main results

* `HigherCat.Bridge.hasAdjointCells_of_hasAdjointsAt`
* `HigherCat.Bridge.deloopIso`
-/

open CategoryTheory Simplicial Opposite
open Canon.MultiSimplicialSpace (Hom homι)

namespace HigherCat.Bridge

/-- The multi-index of `k`-morphisms, written in the two ways. -/
theorem cell_eq_cellIndex (k n : ℕ) (i : Fin n) :
    (cellIndexFunctor k n).obj (⦋1⦌, ⦋0⦌) i = Canon.MultiSimplex.cell k n i := by
  apply SimplexCategory.ext
  rw [Canon.MultiSimplex.cell_len]
  simp only [cellIndexFunctor, Functor.pi'_obj]
  split_ifs <;> first | rfl | omega

/-- The comparison of the two multi-indices of `k`-morphisms. -/
def cellMor (k n : ℕ) :
    (cellIndexFunctor k n).obj (⦋1⦌, ⦋0⦌) ⟶ Canon.MultiSimplex.cell k n :=
  fun i => eqToHom (cell_eq_cellIndex k n i)

/-- A `k`-morphism as a point of the bisimplicial space of `k`- and `(k + 1)`-morphisms. -/
def cellPoint {k n : ℕ} {X : NUpleSimplicialSpace.{0} n}
    (c : (X.obj (op (Canon.MultiSimplex.cell k n))) _⦋0⦌) :
    (((X.cells k) _⦋1⦌) _⦋0⦌) _⦋0⦌ :=
  (X.map (cellMor k n).op).app (op ⦋0⦌) c

/-- Images along composable operators compose. -/
theorem map_map_app {n : ℕ} (X : NUpleSimplicialSpace.{0} n) {a b c : Fin n → SimplexCategory}
    (r : b ⟶ a) (s : c ⟶ b) (z : (X.obj (op a)) _⦋0⦌) :
    (X.map s.op).app (op ⦋0⦌) ((X.map r.op).app (op ⦋0⦌) z) =
      (X.map (s ≫ r).op).app (op ⦋0⦌) z := by
  rw [op_comp, X.map_comp]
  rfl

/-- `k`-morphisms in one component give points in one component. -/
theorem π₀_mk_cellPoint_congr {k n : ℕ} {X : NUpleSimplicialSpace.{0} n}
    {c c' : (X.obj (op (Canon.MultiSimplex.cell k n))) _⦋0⦌}
    (e : SSet.π₀.mk c = SSet.π₀.mk c') :
    SSet.π₀.mk (cellPoint c) = SSet.π₀.mk (cellPoint c') :=
  (SSet.mapπ₀_mk _ _).symm.trans
    ((congrArg (SSet.mapπ₀ (X.map (cellMor k n).op)) e).trans (SSet.mapπ₀_mk _ _))

/-- The comparison of the two multi-indices for cells of 1-morphisms and 2-morphisms. -/
theorem firstTwoIso_cellVertex {n : ℕ} {X : Canon.MultiSimplicialSpace.{0} (n + 2)}
    (f : X.Simplices 1) :
    (((firstTwoIso X).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (cellVertex f) =
      cellPoint (k := 1) f := by
  refine (map_map_app X _ _ f).trans ?_
  refine congrArg (fun r => (X.map (Quiver.Hom.op r)).app (op ⦋0⦌) f) ?_
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · exact Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _

/-- The multi-indices of cells of a space of morphisms, put behind an entry `⦋1⦌`, are those of
the cells one dimension up. -/
theorem cellIndex_succ (k n : ℕ) (hk : 0 < k) (p : SimplexCategory × SimplexCategory)
    (i : Fin (n + 1)) :
    (cellIndexFunctor k n ⋙ Prod.sectR ⦋1⦌ _ ⋙ Canon.MultiSimplex.cons n).obj p i =
      (cellIndexFunctor (k + 1) (n + 1)).obj p i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · change ⦋1⦌ = _
    simp only [cellIndexFunctor, Functor.pi'_obj]
    rw [if_pos (by simpa using hk)]
    rfl
  · change (cellIndexFunctor k n).obj p i = _
    simp only [cellIndexFunctor, Functor.pi'_obj, Fin.val_succ, Nat.add_lt_add_iff_right,
      Nat.add_right_cancel_iff]

/-- The comparison of the multi-indices of cells one dimension up, as functors. -/
def cellIndexSuccIso (k n : ℕ) (hk : 0 < k) :
    cellIndexFunctor k n ⋙ Prod.sectR ⦋1⦌ _ ⋙ Canon.MultiSimplex.cons n ≅
      cellIndexFunctor (k + 1) (n + 1) :=
  NatIso.ofComponents
    (fun p => CategoryTheory.Pi.isoMk
      (X := (cellIndexFunctor k n ⋙ Prod.sectR ⦋1⦌ _ ⋙ Canon.MultiSimplex.cons n).obj p)
      (Y := (cellIndexFunctor (k + 1) (n + 1)).obj p)
      fun i => eqToIso (cellIndex_succ k n hk p i))
    fun {p q} f => by
      have key : ∀ {F G : SimplexCategory × SimplexCategory ⥤ SimplexCategory} (_ : F = G)
          (hp : F.obj p = G.obj p) (hq : F.obj q = G.obj q),
          F.map f ≫ eqToHom hq = eqToHom hp ≫ G.map f := by
        rintro F _ rfl hp hq
        simp
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact key (F := (Functor.const _).obj ⦋1⦌)
          (G := if ((0 : Fin (n + 1)) : ℕ) + 1 < k + 1 then (Functor.const _).obj ⦋1⦌
            else if ((0 : Fin (n + 1)) : ℕ) + 1 = k + 1 then CategoryTheory.Prod.fst _ _
            else if ((0 : Fin (n + 1)) : ℕ) = k + 1 then CategoryTheory.Prod.snd _ _
            else (Functor.const _).obj ⦋0⦌)
          (if_pos (by simpa using hk)).symm (by rw [if_pos (by simpa using hk)])
          (by rw [if_pos (by simpa using hk)])
      · exact key (F := if (i : ℕ) + 1 < k then (Functor.const _).obj ⦋1⦌
            else if (i : ℕ) + 1 = k then CategoryTheory.Prod.fst _ _
            else if (i : ℕ) = k then CategoryTheory.Prod.snd _ _
            else (Functor.const _).obj ⦋0⦌)
          (G := if (i.succ : ℕ) + 1 < k + 1 then (Functor.const _).obj ⦋1⦌
            else if (i.succ : ℕ) + 1 = k + 1 then CategoryTheory.Prod.fst _ _
            else if (i.succ : ℕ) = k + 1 then CategoryTheory.Prod.snd _ _
            else (Functor.const _).obj ⦋0⦌)
          (by simp only [Fin.val_succ, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff])
          (by simp only [Fin.val_succ, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff])
          (by simp only [Fin.val_succ, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff])

/-- The cells of a space of morphisms are cells one dimension up. -/
def homCellsMap {n : ℕ} (k : ℕ) (hk : 0 < k) (X : Canon.MultiSimplicialSpace.{0} (n + 1))
    (x y : X.Object) :
    NUpleSimplicialSpace.cells k (Hom x y) ⟶ NUpleSimplicialSpace.cells (k + 1) X :=
  cellsMap k (homι x y) ≫ Functor.curry.map (Functor.whiskerLeft _
    (Functor.whiskerRight (NatTrans.op (cellIndexSuccIso k n hk).inv) X))

/-- The comparison sends the point of a cell to the point of its image. -/
theorem homCellsMap_cellPoint {n k : ℕ} {X : Canon.MultiSimplicialSpace.{0} (n + 1)}
    (x y : X.Object) (d : ((Hom x y).obj (op (Canon.MultiSimplex.cell (k + 1) n))) _⦋0⦌) :
    (((homCellsMap (k + 1) k.succ_pos X x y).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (cellPoint d) =
      cellPoint (X := X) (k := k + 2)
        (((homι x y).app (op (Canon.MultiSimplex.cell (k + 1) n))).app (op ⦋0⦌) d) := by
  refine (congrArg _ (congrArg (fun φ => φ.app (op ⦋0⦌) d)
    ((homι x y).naturality (cellMor (k + 1) n).op))).trans ?_
  refine (map_map_app X _ _ _).trans ?_
  refine congrArg (fun r => (X.map (Quiver.Hom.op r)).app (op ⦋0⦌)
    (((homι x y).app (op (Canon.MultiSimplex.cell (k + 1) n))).app (op ⦋0⦌) d)) ?_
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · change eqToHom (cellIndex_succ (k + 1) n k.succ_pos (⦋1⦌, ⦋0⦌) 0).symm ≫
      eqToHom (rfl : (⦋1⦌ : SimplexCategory) = ⦋1⦌) =
        eqToHom (cell_eq_cellIndex (k + 2) (n + 1) 0)
    exact eqToHom_trans _ _
  · change eqToHom (cellIndex_succ (k + 1) n k.succ_pos (⦋1⦌, ⦋0⦌) i.succ).symm ≫
      eqToHom (cell_eq_cellIndex (k + 1) n i) =
        eqToHom (cell_eq_cellIndex (k + 2) (n + 1) i.succ)
    exact eqToHom_trans _ _

variable {P : ∀ {m : ℕ} {X : Canon.MultiSimplicialSpace.{0} (m + 2)} {x y : X.Object},
  (Hom x y).Object → Prop}

/-- A property of strict 1-morphisms putting them at a given place of an adjunction cell puts the
cells having it in higher dimensions at that place, up to paths. -/
theorem exists_cell_of_holdsAt {a b : Fin 5}
    (hP : ∀ {m : ℕ} {X : Canon.MultiSimplicialSpace.{0} (m + 2)} (_ : Canon.IsInjectivelyFibrant X)
      (_ : ∀ l, (Canon.MultiSimplicialSpace.direction X 0 l).IsSegalSpace) {x y : X.Object}
      {f : (Hom x y).Object}, P f →
      ∃ ω, AdmitsAdjoints.IsAdjunctionCell (firstTwo X) ω ∧
        edgeOf (firstTwo X) ω a b = cellVertex f.1) :
    ∀ (k : ℕ) {n : ℕ} {X : Canon.MultiSimplicialSpace.{0} n},
      Canon.IsInjectivelyFibrant X →
      (∀ (i : Fin n), i.val = 0 → ∀ l, (Canon.MultiSimplicialSpace.direction X i l).IsSegalSpace) →
      (0 < k → X.IsNFoldSegalSpace) → k + 1 < n →
      ∀ {c : (X.obj (op (Canon.MultiSimplex.cell (k + 1) n))) _⦋0⦌},
        Canon.MultiSimplicialSpace.HoldsAt P (k + 1) X c →
        ∃ ω, AdmitsAdjoints.IsAdjunctionCell (NUpleSimplicialSpace.cells (k + 1) X) ω ∧
          SSet.π₀.mk (edgeOf (NUpleSimplicialSpace.cells (k + 1) X) ω a b) =
            SSet.π₀.mk (cellPoint c) := by
  intro k
  induction k with
  | zero =>
    intro n X hX hS hN hn c h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    obtain ⟨x, y, f, hf, h⟩ := Canon.MultiSimplicialSpace.holdsAt_one_iff.1 h
    obtain ⟨ω, hω, e⟩ := hP hX (hS 0 rfl) h
    refine ⟨_, UnitCounitCell.map (firstTwoIso X).hom hω, ?_⟩
    rw [edgeOf_map, e]
    exact (congrArg SSet.π₀.mk (firstTwoIso_cellVertex f.1)).trans (π₀_mk_cellPoint_congr hf)
  | succ k ih =>
    intro n X hX hS hN hn c h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    obtain ⟨x, y, d, hd, h⟩ := Canon.MultiSimplicialSpace.holdsAt_succ_iff.1 h
    have hN' := (hN k.succ_pos).hom hX x y
    obtain ⟨ω, hω, e⟩ := ih (Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom x y hX)
      (fun i _ => hN'.isSegal i) (fun _ => hN') (by omega) h
    refine ⟨_, UnitCounitCell.map (homCellsMap (k + 1) k.succ_pos X x y) hω, ?_⟩
    rw [π₀_mk_edgeOf_map, e, SSet.mapπ₀_mk, homCellsMap_cellPoint]
    exact π₀_mk_cellPoint_congr hd

/-- A cell with both adjoints of an injectively fibrant space, a Segal space in its first
direction and n-fold for cells of dimension above one, has adjoints up to paths. -/
theorem hasAdjointCells_of_hasAdjointsAt {k n : ℕ} {X : Canon.MultiSimplicialSpace.{0} n}
    (hX : Canon.IsInjectivelyFibrant X)
    (hS : ∀ (i : Fin n), i.val = 0 →
      ∀ l, (Canon.MultiSimplicialSpace.direction X i l).IsSegalSpace)
    (hN : 0 < k → X.IsNFoldSegalSpace) (hn : k + 1 < n)
    {c : (X.obj (op (Canon.MultiSimplex.cell (k + 1) n))) _⦋0⦌}
    (h : Canon.MultiSimplicialSpace.HasAdjointsAt (k + 1) X c) :
    HasAdjointCells (NUpleSimplicialSpace.cells (k + 1) X) (cellPoint c) :=
  ⟨exists_cell_of_holdsAt (fun hX hS _ _ _ ⟨_, hg⟩ =>
      let ⟨ω, hω, e, _⟩ := exists_isAdjunctionCell hX hS hg
      ⟨ω, hω, e⟩) k hX hS hN hn h.1,
    exists_cell_of_holdsAt (fun hX hS _ _ _ ⟨_, hg⟩ =>
      let ⟨ω, hω, _, e⟩ := exists_isAdjunctionCell hX hS hg
      ⟨ω, hω, e⟩) k hX hS hN hn h.2⟩

/-- All cells with adjoints give adjoints up to paths in the dimension. -/
theorem admitsAdjointCells_of_forall {k n : ℕ} (hk : 0 < k) (hn : k < n)
    {X : Canon.MultiSimplicialSpace.{0} n} (hX : Canon.IsInjectivelyFibrant X)
    (hS : ∀ (i : Fin n), i.val = 0 →
      ∀ l, (Canon.MultiSimplicialSpace.direction X i l).IsSegalSpace)
    (hN : 1 < k → X.IsNFoldSegalSpace) (h : ∀ c, Canon.MultiSimplicialSpace.HasAdjointsAt k X c) :
    AdmitsAdjointCells (NUpleSimplicialSpace.cells k X) := fun p => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
  let r : Canon.MultiSimplex.cell (k + 1) n ⟶ (cellIndexFunctor (k + 1) n).obj (⦋1⦌, ⦋0⦌) :=
    fun i => eqToHom (cell_eq_cellIndex (k + 1) n i).symm
  have e : cellPoint (X := X) ((X.map r.op).app (op ⦋0⦌) p) = p := by
    refine (map_map_app X r _ p).trans ?_
    rw [show cellMor (k + 1) n ≫ r = 𝟙 _ from funext fun i => by simp [cellMor, r],
      op_id, X.map_id]
    rfl
  exact e ▸ hasAdjointCells_of_hasAdjointsAt hX hS (fun hk => hN (by omega)) hn (h _)

section Deloop

variable {n : ℕ}

/-- The two forms of the functor from the opposite simplex category to `Γ` agree. -/
theorem toCanonGamma_map_ofSimplex {a b : SimplexCategoryᵒᵖ} (θ : a ⟶ b) :
    toCanonGamma.map (SegalGamma.ofSimplex.map θ) = Canon.SegalGamma.ofSimplexHom θ.unop := by
  apply Canon.SegalGamma.Hom.ext
  funext (j : Fin a.unop.len)
  change finSuccEquiv b.unop.len (cutIndex θ.unop.toOrderHom j.succ) = _
  have hlt := lt_iff_val_lt_card θ.unop.toOrderHom j.succ
  have hle : (Finset.univ.filter fun i => θ.unop.toOrderHom i < j.succ).card ≤ b.unop.len + 1 := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (b.unop.len + 1)))
      fun i => θ.unop.toOrderHom i < j.succ
  unfold cutIndex
  generalize (Finset.univ.filter fun i => θ.unop.toOrderHom i < j.succ).card = c at hlt hle ⊢
  refine Option.ext fun i => Iff.trans ?_ (Canon.SegalGamma.ofSimplexHom_eq_some_iff _ j i).symm
  rw [finSuccEquiv_eq_some]
  have h₁ := hlt i.castSucc
  have h₂ := hlt i.succ
  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h₁ h₂
  rw [Fin.ext_iff, Fin.val_ofNat, Fin.val_succ, Canon.SegalGamma.Covers]
  rcases hle.lt_or_eq with hc | rfl
  · rw [Nat.mod_eq_of_lt hc]
    omega
  · rw [Nat.mod_self]
    omega

/-- The delooping of a diagram on `Γ × (Δ^op)^n` is the bar construction of the induced functor
from `Γ`. -/
def deloopIso (A : Canon.GammaSpace.{0} n) : A.deloop ≅ deloopingSpace (ofGammaSpace A) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {v w} g => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change A.map _ = A.map _ ≫ A.map _
    refine Eq.trans ?_ (A.map_comp _ _)
    refine congrArg A.map (CategoryTheory.Prod.hom_ext ?_ ?_)
    · exact ((Category.comp_id _).trans (toCanonGamma_map_ofSimplex _)).symm
    · exact (Category.id_comp _).symm

end Deloop

end HigherCat.Bridge
