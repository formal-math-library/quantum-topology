/-
A map which is an equivalence of fundamental groupoids over an open cover is one.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Cover.SquareLift
import Mathlib.Topology.UnitInterval

/-!
# Fundamental groupoids glued over a cover

Let `f : X → Y` be continuous and `W` an open cover of `Y`. If over every intersection of at most
four members of the cover `f` gives an equivalence of fundamental groupoids, then `f` gives one.
A square of `Y` is cut into small squares; their corners and sides are lifted.

## Main results

* `FactorizationHomology.Bridge.isEquivalence_map_of_cover`.
-/

open CategoryTheory Set
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}

theorem comp_id_inv {C : Type*} [Groupoid C] {a b : C} (p : a ⟶ b) {s : b ⟶ b} (h : s = 𝟙 b) :
    p ≫ s ≫ Groupoid.inv p = 𝟙 a := by
  simp [h]

/-- A path of a space read on the plane through the first coordinate. -/
def planePath {Z : Type*} [TopologicalSpace Z] {x y : Z} (q : Path x y) : C(ℝ × ℝ, Z) :=
  ⟨fun z => q (projIcc 0 1 zero_le_one z.1), q.continuous.comp (by fun_prop)⟩

/-- The class of the segment along the first axis is that of the path. -/
theorem planeSeg_planePath {Z : Type*} [TopologicalSpace Z] {x y : Z} (q : Path x y)
    {v w : ℝ × ℝ} (hv : v.1 = 0) (hw : w.1 = 1) :
    planeSeg (planePath q) v w =
      eqToHom (congrArg FundamentalGroupoid.mk
        (show planePath q v = x by simp [planePath, hv])) ≫
      FundamentalGroupoid.fromPath (.mk q) ≫
        eqToHom (congrArg FundamentalGroupoid.mk
          (show y = planePath q w by simp [planePath, hw])) := by
  let line : Path (⟨v, mem_univ v⟩ : (univ : Set (ℝ × ℝ))) ⟨w, mem_univ w⟩ :=
    { toFun := fun s => ⟨((s : ℝ), (1 - (s : ℝ)) * v.2 + s * w.2), mem_univ _⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (Prod.ext (by simp [hv]) (by simp))
      target' := Subtype.ext (Prod.ext (by simp [hw]) (by simp)) }
  refine (congrArg (fun p => (valFunctor (univ : Set Z)).map
    ((FundamentalGroupoid.map (restrictTo (planePath q) (mapsTo_univ _ univ))).map p))
    (convex_hom_eq convex_univ _ (FundamentalGroupoid.fromPath (.mk line)))).trans
      (Eq.trans ?_ (FundamentalGroupoid.conj_eqToHom
        (show planePath q v = x by simp [planePath, hv])
        (show planePath q w = y by simp [planePath, hw])).symm)
  exact congrArg Quotient.mk'' (Path.ext (funext fun s => congrArg q (projIcc_val zero_le_one s)))

variable {ι : Type*} {W : ι → Set Y}
  (hW : ∀ a b c d, (overFunctor f (W a ∩ W b ∩ (W c ∩ W d))).IsEquivalence)

include hW in
theorem overFunctor_of_inter (a b : ι) : (overFunctor f (W a ∩ W b)).IsEquivalence := by
  have h := hW a b a b
  rwa [inter_self] at h

include hW in
theorem overFunctor_of_mem (a : ι) : (overFunctor f (W a)).IsEquivalence := by
  have h := overFunctor_of_inter hW a a
  rwa [inter_self] at h

section Grid

variable {H : C(ℝ × ℝ, Y)}

include hW in
/-- Lifted segments over two members of the cover agree. -/
theorem edge_eq_of_common {a b : ι} {C C' : Set (ℝ × ℝ)} (hC : Convex ℝ C) (hC' : Convex ℝ C')
    (hCV : MapsTo H C (W a)) (hCV' : MapsTo H C' (W b)) {v w : ℝ × ℝ} (p : LiftedPoint f H v)
    (q : LiftedPoint f H w) (hp : p.set ⊆ W a) (hp' : p.set ⊆ W b) (hq : q.set ⊆ W a)
    (hq' : q.set ⊆ W b) (hv : v ∈ C) (hv' : v ∈ C') (hw : w ∈ C) (hw' : w ∈ C') :
    edge (overFunctor_of_mem hW a) hC hCV p q hp hq hv hw =
      edge (overFunctor_of_mem hW b) hC' hCV' p q hp' hq' hv' hw' := by
  have hI : MapsTo H (C ∩ C') (W a ∩ W b) := fun z hz => ⟨hCV hz.1, hCV' hz.2⟩
  have h2 := overFunctor_of_inter hW a b
  exact (edge_mono h2 (hC.inter hC') hI p q (subset_inter hp hp') (subset_inter hq hq')
      ⟨hv, hv'⟩ ⟨hw, hw'⟩ (overFunctor_of_mem hW a) hC hCV inter_subset_left
      inter_subset_left).trans
    (edge_mono h2 (hC.inter hC') hI p q (subset_inter hp hp') (subset_inter hq hq')
      ⟨hv, hv'⟩ ⟨hw, hw'⟩ (overFunctor_of_mem hW b) hC' hCV' inter_subset_right
      inter_subset_right).symm

variable (t : ℕ → I)

/-- A point of the grid. -/
def gridPoint (j k : ℕ) : ℝ × ℝ := (t j, t k)

/-- A closed square of the grid. -/
def gridSquare (j k : ℕ) : Set (ℝ × ℝ) :=
  Icc (t j : ℝ) (t (j + 1)) ×ˢ Icc (t k : ℝ) (t (k + 1))

theorem convex_gridSquare (j k : ℕ) : Convex ℝ (gridSquare t j k) :=
  (convex_Icc _ _).prod (convex_Icc _ _)

variable {t} (ht : Monotone t)

include ht in
theorem mem_gridSquare {j k j' k' : ℕ} (hj : j ≤ j') (hj' : j' ≤ j + 1) (hk : k ≤ k')
    (hk' : k' ≤ k + 1) : gridPoint t j' k' ∈ gridSquare t j k :=
  ⟨⟨ht hj, ht hj'⟩, ⟨ht hk, ht hk'⟩⟩

variable (H) (W) in
/-- A grid with a member of the cover for each square. -/
structure SmallGrid (t : ℕ → I) where
  /-- The member at a square. -/
  index : ℕ → ℕ → ι
  mapsTo : ∀ j k, MapsTo H (gridSquare t j k) (W (index j k))

/-- The members at the squares about a point of the grid. -/
def SmallGrid.around (G : SmallGrid W H t) (j k : ℕ) : Set Y :=
  W (G.index (j - 1) (k - 1)) ∩ W (G.index (j - 1) k) ∩
    (W (G.index j (k - 1)) ∩ W (G.index j k))

variable (G : SmallGrid W H t)

include ht in
theorem SmallGrid.mem_around (j k : ℕ) : H (gridPoint t j k) ∈ G.around j k :=
  ⟨⟨G.mapsTo _ _ (mem_gridSquare ht (Nat.sub_le ..) (by omega) (Nat.sub_le ..) (by omega)),
    G.mapsTo _ _ (mem_gridSquare ht (Nat.sub_le ..) (by omega) le_rfl (Nat.le_succ _))⟩,
    G.mapsTo _ _ (mem_gridSquare ht le_rfl (Nat.le_succ _) (Nat.sub_le ..) (by omega)),
    G.mapsTo _ _ (mem_gridSquare ht le_rfl (Nat.le_succ _) le_rfl (Nat.le_succ _))⟩

theorem SmallGrid.around_subset (j k j' k' : ℕ) (hj : j' ≤ j) (hj' : j ≤ j' + 1) (hk : k' ≤ k)
    (hk' : k ≤ k' + 1) : G.around j k ⊆ W (G.index j' k') := by
  intro y hy
  rcases (by omega : j' = j ∨ j' = j - 1) with rfl | rfl <;>
    rcases (by omega : k' = k ∨ k' = k - 1) with rfl | rfl
  exacts [hy.2.2, hy.2.1, hy.1.2, hy.1.1]

/-- Lifted points at all points of the grid. -/
structure GridLift where
  /-- The lifted points. -/
  point : ∀ j k, LiftedPoint f H (gridPoint t j k)
  set_eq : ∀ j k, (point j k).set = G.around j k

variable {G} (L : GridLift G (f := f))

include hW ht in
/-- The lift of a horizontal side. -/
def GridLift.across (j k : ℕ) :
    FundamentalGroupoid.mk (L.point j k).point.1 ⟶
      FundamentalGroupoid.mk (L.point (j + 1) k).point.1 :=
  edge (overFunctor_of_mem hW (G.index j k)) (convex_gridSquare t j k) (G.mapsTo j k) _ _
    ((L.set_eq j k).trans_subset
      (G.around_subset _ _ _ _ le_rfl (Nat.le_succ _) le_rfl (Nat.le_succ _)))
    ((L.set_eq (j + 1) k).trans_subset
      (G.around_subset _ _ _ _ (Nat.le_succ _) le_rfl le_rfl (Nat.le_succ _)))
    (mem_gridSquare ht le_rfl (Nat.le_succ _) le_rfl (Nat.le_succ _))
    (mem_gridSquare ht (Nat.le_succ _) le_rfl le_rfl (Nat.le_succ _))

include hW ht in
/-- The lift of a vertical side. -/
def GridLift.up (j k : ℕ) :
    FundamentalGroupoid.mk (L.point j k).point.1 ⟶
      FundamentalGroupoid.mk (L.point j (k + 1)).point.1 :=
  edge (overFunctor_of_mem hW (G.index j k)) (convex_gridSquare t j k) (G.mapsTo j k) _ _
    ((L.set_eq j k).trans_subset
      (G.around_subset _ _ _ _ le_rfl (Nat.le_succ _) le_rfl (Nat.le_succ _)))
    ((L.set_eq j (k + 1)).trans_subset
      (G.around_subset _ _ _ _ le_rfl (Nat.le_succ _) (Nat.le_succ _) le_rfl))
    (mem_gridSquare ht le_rfl (Nat.le_succ _) le_rfl (Nat.le_succ _))
    (mem_gridSquare ht le_rfl (Nat.le_succ _) (Nat.le_succ _) le_rfl)

include hW ht in
/-- The lifted sides of a square commute. -/
theorem GridLift.square (j k : ℕ) :
    L.across hW ht j k ≫ L.up hW ht (j + 1) k = L.up hW ht j k ≫ L.across hW ht j (k + 1) := by
  have s : ∀ j' k', j ≤ j' → j' ≤ j + 1 → k ≤ k' → k' ≤ k + 1 →
      (L.point j' k').set ⊆ W (G.index j k) := fun j' k' h₁ h₂ h₃ h₄ =>
    (L.set_eq j' k').trans_subset (G.around_subset _ _ _ _ h₁ h₂ h₃ h₄)
  have m : ∀ j' k', j ≤ j' → j' ≤ j + 1 → k ≤ k' → k' ≤ k + 1 →
      gridPoint t j' k' ∈ gridSquare t j k := fun _ _ h₁ h₂ h₃ h₄ => mem_gridSquare ht h₁ h₂ h₃ h₄
  have e₁ : L.up hW ht (j + 1) k = edge (overFunctor_of_mem hW (G.index j k))
      (convex_gridSquare t j k) (G.mapsTo j k) _ _
      (s (j + 1) k (by omega) le_rfl le_rfl (by omega))
      (s (j + 1) (k + 1) (by omega) le_rfl (by omega) le_rfl)
      (m _ _ (by omega) le_rfl le_rfl (by omega)) (m _ _ (by omega) le_rfl (by omega) le_rfl) :=
    edge_eq_of_common hW ..
  have e₂ : L.across hW ht j (k + 1) = edge (overFunctor_of_mem hW (G.index j k))
      (convex_gridSquare t j k) (G.mapsTo j k) _ _
      (s j (k + 1) le_rfl (by omega) (by omega) le_rfl)
      (s (j + 1) (k + 1) (by omega) le_rfl (by omega) le_rfl)
      (m _ _ le_rfl (by omega) (by omega) le_rfl) (m _ _ (by omega) le_rfl (by omega) le_rfl) :=
    edge_eq_of_common hW ..
  rw [e₁, e₂]
  exact (edge_comp ..).trans (edge_comp ..).symm

include hW ht in
/-- The lifted sides of a row, composed. -/
def GridLift.row (k : ℕ) : ∀ j,
    FundamentalGroupoid.mk (L.point 0 k).point.1 ⟶ FundamentalGroupoid.mk (L.point j k).point.1
  | 0 => 𝟙 _
  | j + 1 => GridLift.row k j ≫ L.across hW ht j k

include hW ht in
theorem GridLift.row_up (k j : ℕ) :
    L.row hW ht k j ≫ L.up hW ht j k = L.up hW ht 0 k ≫ L.row hW ht (k + 1) j := by
  induction j with
  | zero => simp [GridLift.row]
  | succ j ih =>
    simp only [GridLift.row, Category.assoc]
    rw [L.square hW ht, ← Category.assoc, ih, Category.assoc]

include hW ht in
theorem GridLift.map_row (k j : ℕ) :
    (FundamentalGroupoid.map f).map (L.row hW ht k j) =
      (valFunctor (L.point 0 k).set).map (L.point 0 k).link ≫
        planeSeg H (gridPoint t 0 k) (gridPoint t j k) ≫
          Groupoid.inv ((valFunctor (L.point j k).set).map (L.point j k).link) := by
  induction j with
  | zero =>
    exact ((FundamentalGroupoid.map f).map_id _).trans (comp_id_inv
      ((valFunctor (L.point 0 k).set).map (L.point 0 k).link)
      ((congrArg (valFunctor (univ : Set Y)).map (segHom_self H convex_univ
        (mapsTo_univ H univ) (mem_univ (gridPoint t 0 k)))).trans
          ((valFunctor (univ : Set Y)).map_id _))).symm
  | succ j ih =>
    exact ((FundamentalGroupoid.map f).map_comp _ _).trans ((congrArg₂ (· ≫ ·) ih
      (map_edge ..)).trans ((comp_inv_cancel _ _ _ _ _).trans
        (congrArg (fun s => _ ≫ s ≫ _) (planeSeg_comp H _ _ _))))

end Grid

/-! ### Exact lifted points -/

/-- A lifted point over the image itself, with the trivial link. -/
def LiftedPoint.IsExact {H : C(ℝ × ℝ, Y)} {v : ℝ × ℝ} (a : LiftedPoint f H v) : Prop :=
  ∃ e : f a.point.1 = H v, a.link = eqToHom (congrArg FundamentalGroupoid.mk (Subtype.ext e))

theorem LiftedPoint.isExact_and_of_eq {H : C(ℝ × ℝ, Y)} {v : ℝ × ℝ} {a : LiftedPoint f H v}
    {V : Set Y} {hv : H v ∈ V} {x y : X} {e : f x = H v}
    (h : a = LiftedPoint.ofEq V hv x e) (hxy : x = y) : a.IsExact ∧ a.point.1 = y :=
  h ▸ ⟨⟨e, rfl⟩, hxy⟩

/-- The segment of a constant map is trivial. -/
theorem planeSeg_const {Z : Type*} [TopologicalSpace Z] (z : Z) (v w : ℝ × ℝ) :
    planeSeg (ContinuousMap.const (ℝ × ℝ) z) v w = 𝟙 (FundamentalGroupoid.mk z) := by
  have e : ∀ {a b : FundamentalGroupoid (univ : Set (ℝ × ℝ))} (p : a ⟶ b),
      (valFunctor (univ : Set Z)).map ((FundamentalGroupoid.map
        (restrictTo (ContinuousMap.const (ℝ × ℝ) z) (mapsTo_univ _ univ))).map p) =
        𝟙 (FundamentalGroupoid.mk z) := fun p => by
    induction p using Quotient.ind
    exact congrArg Quotient.mk'' (Path.ext rfl)
  exact e _

theorem conj_comp_conj {C : Type*} [Category C] {x u v w y v' : C} (e₀ : x = u) {s : u ⟶ v}
    (e₁ : v = v') (e₂ : v' = v) {s' : v ⟶ w} (e₃ : w = y) :
    (eqToHom e₀ ≫ s ≫ eqToHom e₁) ≫ eqToHom e₂ ≫ s' ≫ eqToHom e₃ =
      eqToHom e₀ ≫ (s ≫ s') ≫ eqToHom e₃ := by
  subst e₀ e₁ e₃
  simp

section Grid

variable {H : C(ℝ × ℝ, Y)} {t : ℕ → I} (ht : Monotone t) {G : SmallGrid W H t}
  (L : GridLift G (f := f))

include hW ht in
theorem GridLift.map_row_exact (k j : ℕ) (h₀ : (L.point 0 k).IsExact)
    (h₁ : (L.point j k).IsExact) :
    (FundamentalGroupoid.map f).map (L.row hW ht k j) =
      eqToHom (congrArg FundamentalGroupoid.mk h₀.1) ≫
        planeSeg H (gridPoint t 0 k) (gridPoint t j k) ≫
          eqToHom (congrArg FundamentalGroupoid.mk h₁.1.symm) :=
  (L.map_row hW ht k j).trans (congrArg₂ (· ≫ ·) (map_eq_eqToHom _ h₀.2)
    (congrArg (planeSeg H _ _ ≫ ·) (inv_map_eq_eqToHom _ h₁.2)))

include hW ht in
/-- A row with a given lift. -/
theorem GridLift.row_eq_of_lift (k : ℕ) (h : C(ℝ × ℝ, X))
    (hh : ∀ z : ℝ × ℝ, z.2 = t k → f (h z) = H z)
    (hp : ∀ j, (L.point j k).IsExact ∧ (L.point j k).point.1 = h (gridPoint t j k)) (j : ℕ) :
    L.row hW ht k j = eqToHom (congrArg FundamentalGroupoid.mk (hp 0).2) ≫
      planeSeg h (gridPoint t 0 k) (gridPoint t j k) ≫
        eqToHom (congrArg FundamentalGroupoid.mk (hp j).2.symm) := by
  induction j with
  | zero =>
    have e : planeSeg h (gridPoint t 0 k) (gridPoint t 0 k) = 𝟙 _ :=
      (congrArg (valFunctor (univ : Set X)).map (segHom_self h convex_univ
        (mapsTo_univ h univ) (mem_univ (gridPoint t 0 k)))).trans
          ((valFunctor (univ : Set X)).map_id _)
    rw [e]
    simp [GridLift.row]
  | succ j ih =>
    have hC : Convex ℝ (Icc (t j : ℝ) (t (j + 1)) ×ˢ ({(t k : ℝ)} : Set ℝ)) :=
      (convex_Icc _ _).prod (convex_singleton _)
    have hsub : Icc (t j : ℝ) (t (j + 1)) ×ˢ ({(t k : ℝ)} : Set ℝ) ⊆ gridSquare t j k :=
      prod_mono subset_rfl (singleton_subset_iff.2 ⟨le_rfl, ht (Nat.le_succ k)⟩)
    have e : L.across hW ht j k = eqToHom (congrArg FundamentalGroupoid.mk (hp j).2) ≫
        planeSeg h (gridPoint t j k) (gridPoint t (j + 1) k) ≫
          eqToHom (congrArg FundamentalGroupoid.mk (hp (j + 1)).2.symm) :=
      (edge_mono (overFunctor_of_mem hW _) hC ((G.mapsTo j k).mono hsub subset_rfl) _ _
          ((L.set_eq j k).trans_subset
            (G.around_subset _ _ _ _ le_rfl (Nat.le_succ _) le_rfl (Nat.le_succ _)))
          ((L.set_eq (j + 1) k).trans_subset
            (G.around_subset _ _ _ _ (Nat.le_succ _) le_rfl le_rfl (Nat.le_succ _)))
          ⟨⟨le_rfl, ht (Nat.le_succ j)⟩, rfl⟩ ⟨⟨ht (Nat.le_succ j), le_rfl⟩, rfl⟩
          (overFunctor_of_mem hW (G.index j k)) (convex_gridSquare t j k) (G.mapsTo j k) hsub
          subset_rfl).trans
        (edge_eq_of_lift _ _ _ _ _ _ _ _ _ h (fun z hz => hh z hz.2) (hp j).2 (hp (j + 1)).2
          (hp j).1.2 (hp (j + 1)).1.2)
    rw [GridLift.row, ih, e]
    refine (conj_comp_conj _ _ _ _).trans ?_
    rw [planeSeg_comp]

include hW ht in
/-- A vertical side with a constant lift. -/
theorem GridLift.up_eq_of_const (j k : ℕ) (x : X)
    (hh : ∀ z : ℝ × ℝ, z.1 = t j → f x = H z)
    (hp : ∀ k, (L.point j k).IsExact ∧ (L.point j k).point.1 = x) :
    L.up hW ht j k = eqToHom (congrArg FundamentalGroupoid.mk
      ((hp k).2.trans (hp (k + 1)).2.symm)) := by
  have hC : Convex ℝ (({(t j : ℝ)} : Set ℝ) ×ˢ Icc (t k : ℝ) (t (k + 1))) :=
    (convex_singleton _).prod (convex_Icc _ _)
  have hsub : ({(t j : ℝ)} : Set ℝ) ×ˢ Icc (t k : ℝ) (t (k + 1)) ⊆ gridSquare t j k :=
    prod_mono (singleton_subset_iff.2 ⟨le_rfl, ht (Nat.le_succ j)⟩) subset_rfl
  refine (edge_mono (overFunctor_of_mem hW _) hC ((G.mapsTo j k).mono hsub subset_rfl) _ _
      ((L.set_eq j k).trans_subset
        (G.around_subset _ _ _ _ le_rfl (Nat.le_succ _) le_rfl (Nat.le_succ _)))
      ((L.set_eq j (k + 1)).trans_subset
        (G.around_subset _ _ _ _ le_rfl (Nat.le_succ _) (Nat.le_succ _) le_rfl))
      ⟨rfl, le_rfl, ht (Nat.le_succ k)⟩ ⟨rfl, ht (Nat.le_succ k), le_rfl⟩
      (overFunctor_of_mem hW (G.index j k)) (convex_gridSquare t j k) (G.mapsTo j k) hsub
      subset_rfl).trans
    ((edge_eq_of_lift _ _ _ _ _ _ _ _ _ (ContinuousMap.const (ℝ × ℝ) x)
      (fun z hz => hh z hz.1) (hp k).2 (hp (k + 1)).2 (hp k).1.2 (hp (k + 1)).1.2).trans ?_)
  rw [planeSeg_const]
  exact (congrArg _ (Category.id_comp _)).trans (eqToHom_trans _ _)

end Grid

/-! ### The equivalence -/

variable (hopen : ∀ i, IsOpen (W i)) (hcover : ∀ y, ∃ i, y ∈ W i)

include hopen hcover in
/-- A map of the plane has a small grid. -/
theorem exists_smallGrid (H : C(ℝ × ℝ, Y)) :
    ∃ (t : ℕ → I) (N : ℕ), t 0 = 0 ∧ Monotone t ∧ t N = 1 ∧ Nonempty (SmallGrid W H t) := by
  obtain ⟨t, h0, hmono, ⟨N, hN⟩, hc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval_prod_self
    (c := fun i => (fun z : I × I => H ((z.1 : ℝ), (z.2 : ℝ))) ⁻¹' W i)
    (fun i => (hopen i).preimage (by fun_prop))
    fun z _ => mem_iUnion.2 (hcover _)
  choose a ha using hc
  refine ⟨t, N, h0, hmono, hN N le_rfl, ⟨⟨a, fun j k z hz => ?_⟩⟩⟩
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hz
  exact ha j k (a := ((⟨z.1, (t j).2.1.trans h₁, h₂.trans (t (j + 1)).2.2⟩ : I),
    (⟨z.2, (t k).2.1.trans h₃, h₄.trans (t (k + 1)).2.2⟩ : I))) ⟨⟨h₁, h₂⟩, h₃, h₄⟩

include hW in
/-- A lifted point over the members about a point of the grid. -/
theorem exists_liftedPoint {H : C(ℝ × ℝ, Y)} {t : ℕ → I} (ht : Monotone t)
    (G : SmallGrid W H t) (j k : ℕ) :
    ∃ a : LiftedPoint f H (gridPoint t j k), a.set = G.around j k :=
  have : (overFunctor f (G.around j k)).IsEquivalence :=
    hW (G.index (j - 1) (k - 1)) (G.index (j - 1) k) (G.index j (k - 1)) (G.index j k)
  ⟨⟨G.around j k, G.mem_around ht j k,
    ((overFunctor f (G.around j k)).objPreimage ⟨⟨_, G.mem_around ht j k⟩⟩).as,
    ((overFunctor f (G.around j k)).objObjPreimageIso ⟨⟨_, G.mem_around ht j k⟩⟩).hom⟩, rfl⟩

include hW hopen hcover in
theorem full_map_of_cover : (FundamentalGroupoid.map f).Full := by
  refine ⟨fun {x x'} m => ?_⟩
  induction m using Quotient.ind with
  | _ p =>
  obtain ⟨t, N, h0, hmono, hN, ⟨G⟩⟩ := exists_smallGrid hopen hcover (planePath p)
  choose b hb using exists_liftedPoint hW hmono G
  have e0 : ∀ k, f x.as = planePath p (gridPoint t 0 k) := fun k => by
    simp [planePath, gridPoint, h0]
  have eN : ∀ j k, t j = 1 → f x'.as = planePath p (gridPoint t j k) := fun j k h => by
    simp [planePath, gridPoint, h]
  let L : GridLift G (f := f) :=
    { point := fun j k =>
        if h : j = 0 then LiftedPoint.ofEq (G.around j k) (G.mem_around hmono j k) x.as (h ▸ e0 k)
        else if h' : t j = 1 then
          LiftedPoint.ofEq (G.around j k) (G.mem_around hmono j k) x'.as (eN j k h')
        else b j k
      set_eq := fun j k => by split_ifs <;> first | rfl | exact hb j k }
  have hN0 : N ≠ 0 := fun h => zero_ne_one (α := I) (h0.symm.trans (h ▸ hN))
  have hx : (L.point 0 0).IsExact ∧ (L.point 0 0).point.1 = x.as :=
    LiftedPoint.isExact_and_of_eq (show L.point 0 0 = LiftedPoint.ofEq (G.around 0 0)
      (G.mem_around hmono 0 0) x.as (e0 0) from rfl) rfl
  have hx' : (L.point N 0).IsExact ∧ (L.point N 0).point.1 = x'.as :=
    LiftedPoint.isExact_and_of_eq ((dif_neg hN0).trans (dif_pos hN)) rfl
  refine ⟨eqToHom (congrArg FundamentalGroupoid.mk hx.2.symm) ≫ L.row hW hmono 0 N ≫
    eqToHom (congrArg FundamentalGroupoid.mk hx'.2), ?_⟩
  refine (map_conj (FundamentalGroupoid.map f) _ _
    (congrArg FundamentalGroupoid.mk (congrArg f hx.2))
    (congrArg FundamentalGroupoid.mk (congrArg f hx'.2).symm)
    (n := FundamentalGroupoid.fromPath (.mk p)) ?_).trans ?_
  · refine (L.map_row_exact hW hmono 0 N hx.1 hx'.1).trans ?_
    rw [planeSeg_planePath p (by simp [gridPoint, h0]) (by simp [gridPoint, hN])]
    simp
    rfl
  · exact (Category.id_comp _).trans (Category.comp_id _)

include hW hopen hcover in
theorem faithful_map_of_cover : (FundamentalGroupoid.map f).Faithful := by
  refine ⟨fun {x x'} m m' h => ?_⟩
  induction m using Quotient.ind with
  | _ q =>
  induction m' using Quotient.ind with
  | _ q' =>
  obtain ⟨F⟩ := Path.Homotopic.Quotient.exact h
  let H : C(ℝ × ℝ, Y) :=
    ⟨fun z => F (projIcc 0 1 zero_le_one z.2, projIcc 0 1 zero_le_one z.1),
      F.continuous.comp (by fun_prop)⟩
  obtain ⟨t, N, h0, hmono, hN, ⟨G⟩⟩ := exists_smallGrid hopen hcover H
  choose b hb using exists_liftedPoint hW hmono G
  have hN0 : N ≠ 0 := fun h => zero_ne_one (α := I) (h0.symm.trans (h ▸ hN))
  have hl : ∀ z : ℝ × ℝ, z.1 = 0 → f x.as = H z := fun z hz => by simp [H, hz]
  have hr : ∀ z : ℝ × ℝ, z.1 = 1 → f x'.as = H z := fun z hz => by simp [H, hz]
  have hbot : ∀ z : ℝ × ℝ, z.2 = 0 → f (planePath q z) = H z := fun z hz => by
    simp [H, hz, planePath]
  have htop : ∀ z : ℝ × ℝ, z.2 = 1 → f (planePath q' z) = H z := fun z hz => by
    simp [H, hz, planePath]
  let L : GridLift G (f := f) :=
    { point := fun j k =>
        if h₁ : j = 0 then LiftedPoint.ofEq (G.around j k) (G.mem_around hmono j k) x.as
          (hl _ (by simp [gridPoint, h₁, h0]))
        else if h₂ : t j = 1 then LiftedPoint.ofEq (G.around j k) (G.mem_around hmono j k) x'.as
          (hr _ (by simp [gridPoint, h₂]))
        else if h₃ : k = 0 then LiftedPoint.ofEq (G.around j k) (G.mem_around hmono j k)
          (planePath q (gridPoint t j k)) (hbot _ (by simp [gridPoint, h₃, h0]))
        else if h₄ : t k = 1 then LiftedPoint.ofEq (G.around j k) (G.mem_around hmono j k)
          (planePath q' (gridPoint t j k)) (htop _ (by simp [gridPoint, h₄]))
        else b j k
      set_eq := fun j k => by split_ifs <;> first | rfl | exact hb j k }
  have pl : ∀ k, (L.point 0 k).IsExact ∧ (L.point 0 k).point.1 = x.as := fun k =>
    LiftedPoint.isExact_and_of_eq (show L.point 0 k = LiftedPoint.ofEq (G.around 0 k)
      (G.mem_around hmono 0 k) x.as (hl _ (by simp [gridPoint, h0])) from rfl) rfl
  have pr : ∀ k, (L.point N k).IsExact ∧ (L.point N k).point.1 = x'.as := fun k =>
    LiftedPoint.isExact_and_of_eq ((dif_neg hN0).trans (dif_pos hN)) rfl
  have pb : ∀ j, (L.point j 0).IsExact ∧
      (L.point j 0).point.1 = planePath q (gridPoint t j 0) := fun j => by
    by_cases h₁ : j = 0
    · exact LiftedPoint.isExact_and_of_eq (dif_pos h₁) (by simp [gridPoint, planePath, h₁, h0])
    by_cases h₂ : t j = 1
    · exact LiftedPoint.isExact_and_of_eq ((dif_neg h₁).trans (dif_pos h₂))
        (by simp [gridPoint, planePath, h₂])
    · exact LiftedPoint.isExact_and_of_eq ((dif_neg h₁).trans ((dif_neg h₂).trans (dif_pos rfl)))
        rfl
  have pt : ∀ j, (L.point j N).IsExact ∧
      (L.point j N).point.1 = planePath q' (gridPoint t j N) := fun j => by
    by_cases h₁ : j = 0
    · exact LiftedPoint.isExact_and_of_eq (dif_pos h₁) (by simp [gridPoint, planePath, h₁, h0])
    by_cases h₂ : t j = 1
    · exact LiftedPoint.isExact_and_of_eq ((dif_neg h₁).trans (dif_pos h₂))
        (by simp [gridPoint, planePath, h₂])
    · exact LiftedPoint.isExact_and_of_eq
        ((dif_neg h₁).trans ((dif_neg h₂).trans ((dif_neg hN0).trans (dif_pos hN)))) rfl
  -- the rows are all the same path class from `x` to `x'`
  let R : ℕ → (x ⟶ x') := fun k => eqToHom (congrArg FundamentalGroupoid.mk (pl k).2.symm) ≫
    L.row hW hmono k N ≫ eqToHom (congrArg FundamentalGroupoid.mk (pr k).2)
  have hR : ∀ k, R k = R (k + 1) := fun k => by
    have e := L.row_up hW hmono k N
    rw [L.up_eq_of_const hW hmono 0 k x.as (fun z hz => hl z (by simpa [h0] using hz)) pl,
      L.up_eq_of_const hW hmono N k x'.as (fun z hz => hr z (by simpa [hN] using hz)) pr] at e
    simp only [R, (comp_eqToHom_iff _ _ _).1 e, Category.assoc, eqToHom_trans,
      eqToHom_trans_assoc]
  have hconst : R 0 = R N := Nat.rec (motive := fun k => R 0 = R k) rfl
    (fun k ih => ih.trans (hR k)) N
  have h1 : R 0 = FundamentalGroupoid.fromPath (.mk q) := by
    simp only [R]
    rw [L.row_eq_of_lift hW hmono 0 (planePath q) (fun z hz => hbot z (by simpa [h0] using hz))
        pb N,
      planeSeg_planePath q (by simp [gridPoint, h0]) (by simp [gridPoint, hN])]
    simp
  have h2 : R N = FundamentalGroupoid.fromPath (.mk q') := by
    simp only [R]
    rw [L.row_eq_of_lift hW hmono N (planePath q') (fun z hz => htop z (by simpa [hN] using hz))
        pt N,
      planeSeg_planePath q' (by simp [gridPoint, h0]) (by simp [gridPoint, hN])]
    simp
  exact h1.symm.trans (hconst.trans h2)

include hW hopen hcover in
/-- A map that is an equivalence of fundamental groupoids over the members of an open cover and
their intersections is one. -/
theorem isEquivalence_map_of_cover : (FundamentalGroupoid.map f).IsEquivalence where
  faithful := faithful_map_of_cover hW hopen hcover
  full := full_map_of_cover hW hopen hcover
  essSurj := ⟨fun y => by
    obtain ⟨i, hi⟩ := hcover y.as
    have := overFunctor_of_mem hW i
    exact ⟨(valFunctor (f ⁻¹' W i)).obj ((overFunctor f (W i)).objPreimage ⟨⟨y.as, hi⟩⟩),
      ⟨(valFunctor (W i)).mapIso ((overFunctor f (W i)).objObjPreimageIso ⟨⟨y.as, hi⟩⟩)⟩⟩⟩

end FactorizationHomology.Bridge

end
