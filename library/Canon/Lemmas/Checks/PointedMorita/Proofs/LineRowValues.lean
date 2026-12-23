import Canon.Bridge.Proofs.FactorizationHomology.LocallyConstant.RestrictBoxes
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.InertRows
import Canon.Lemmas.Checks.PointedMorita.LineRows

/-!
# Algebras on the open subsets of the line on rows of intervals

An algebra on the open subsets of the line inverts the morphisms of rows of intervals that keep the
steps and only enlarge the intervals if it inverts the inclusions of the intervals.  It sends some
morphism of rows over every inert morphism to a coCartesian edge.

## Main results

* `FactorizationHomology.LineRow.isInvertibleEdge_toFam_of_isPart`
* `FactorizationHomology.LineRow.exists_isCoCartesianEdge_toFam`
-/

open CategoryTheory Opposite SSet Simplicial TopologicalSpace Topology InfinityCat

namespace FactorizationHomology.LineRow

/-! ### Rows over objects and inert morphisms -/

section Rows

variable {N : ℕ}

/-- There is a row over every monotone map to `[N]`. -/
theorem exists_cells_eq (X : Over (DeltaN.of.{0} fun _ : Fin 1 => ⦋N⦌)) :
    ∃ r : LineRow N, r.cells = X := by
  let w := (X.hom 0).toOrderHom
  let m : ℝ := (X.left.shape 0).len + 2
  let p (e : Fin ((X.left.shape 0).len + 1)) : ℝ := (w e : ℕ) - 1 + ((e : ℕ) + 1) / m
  have hm : 0 < m := by positivity
  have hp : StrictMono p := fun e e' h => by
    have h₁ : ((w e : ℕ) : ℝ) ≤ (w e' : ℕ) := Nat.cast_le.2 (w.monotone h.le)
    have h₂ : ((e : ℕ) + 1 : ℝ) / m < ((e' : ℕ) + 1) / m :=
      div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ h) hm
    simp only [p]
    linarith
  have hlt (e) (k : Fin N) (h : k.castSucc < w e) : (k : ℝ) < p e := by
    have h₁ : ((k : ℕ) + 1 : ℝ) ≤ (w e : ℕ) := by exact_mod_cast h
    have h₂ : (0 : ℝ) < ((e : ℕ) + 1) / m := by positivity
    simp only [p]
    linarith
  have hgt (e) (k : Fin N) (h : w e ≤ k.castSucc) : p e < k := by
    have h₁ : ((w e : ℕ) : ℝ) ≤ (k : ℕ) := by exact_mod_cast h
    have h₂ : ((e : ℕ) + 1 : ℝ) / m < 1 := (div_lt_one hm).2 (by
      have : ((e : ℕ) : ℝ) < (X.left.shape 0).len + 1 := by exact_mod_cast e.is_lt
      simp only [m]
      linarith)
    simp only [p]
    linarith
  refine ⟨⟨X, fun c => ⟨Set.Ioo (p (c 0).castSucc) (p (c 0).succ), isOpen_Ioo⟩, fun c =>
    ⟨_, _, hp Fin.castSucc_lt_succ, rfl, fun k => ⟨fun h => (hlt _ k h).le, fun h h' =>
      ⟨hgt _ k h, hlt _ k h'⟩, fun h => (hgt _ k h).le⟩⟩, fun c c' h x hx y hy => ?_⟩, rfl⟩
  exact hx.2.trans_le ((hp.monotone (show (c 0).succ ≤ (c' 0).castSucc from h)).trans hy.1.le)

/-- **Inert morphisms of rows.**  Every inert morphism over `[N]` comes from a morphism of rows that
keeps the intervals of the steps that it does not forget. -/
theorem exists_isInertEdgeOver_toFam (r : LineRow N)
    {Y : Over (DeltaN.of.{0} fun _ : Fin 1 => ⦋N⦌)} (f : Y ⟶ r.cells) (hf : DeltaN.IsInert f.left) :
    ∃ (s : LineRow N) (g : r ⟶ s), ComposableArrows.mk₁ (toOver.map g) = ComposableArrows.mk₁ f.op ∧
      IsInertEdgeOver (OpenFam.proj ℝ) (ComposableArrows.mk₁ (toFam.map g)) := by
  choose κ h₀ h₁ using ComparisonTheorems.IntervalModules.IntervalRow.exists_cell_of_isInert hf
  have hcut : ∀ c d, DeltaN.cutCell f.left c = some d ↔ c = κ d := fun c d => by
    rw [DeltaN.cutCell_eq_some_iff]
    constructor
    · intro h
      have := h 0
      rw [h₀, h₁] at this
      refine funext fun k => ?_
      obtain rfl := Subsingleton.elim k 0
      exact le_antisymm (Fin.succ_le_succ_iff.1 this.2) (Fin.castSucc_le_castSucc_iff.1 this.1)
    · rintro rfl k
      obtain rfl := Subsingleton.elim k 0
      exact ⟨(h₀ d).le, (h₁ d).ge⟩
  have hw : ∀ i, (Y.hom 0).toOrderHom i =
      (r.cells.hom 0).toOrderHom ((f.left 0).toOrderHom i) := fun i =>
    congrArg (fun φ : Y.left ⟶ DeltaN.of.{0} fun _ : Fin 1 => ⦋N⦌ => (φ 0).toOrderHom i)
      (Over.w f).symm
  let s : LineRow N := ⟨Y, fun d => r.part (κ d), fun d => by
    have := r.isPart (κ d)
    rwa [← h₀, ← h₁, ← hw, ← hw] at this, fun d d' hd => r.lt _ _ (by
      have := (f.left 0).toOrderHom.monotone (show (d 0).succ ≤ (d' 0).castSucc from hd)
      rwa [h₀, h₁] at this)⟩
  refine ⟨s, ⟨f, fun c d h => ((hcut c d).1 h ▸ le_rfl : r.part c ≤ r.part (κ d))⟩, rfl,
    OpenFam.isInertEdgeOver_of_keeps _ (DeltaN.existsUnique_cut_map_eq_some_of_isInert hf)
      fun i j h => ?_⟩
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
  change r.part (κ ((DeltaN.cellEquiv Y.left.shape).symm (DeltaN.cellEquiv _ d))) = r.part _
  rw [Equiv.symm_apply_apply, (hcut _ d).1 hd]

end Rows

/-! ### The edges of an algebra on rows -/

variable {C : SymmetricMonoidalInfinityCategory.{0}} {A : nerve (OpenFam ℝ) ⟶ C.total}

/-- An algebra on the open subsets of the line inverts the morphisms of rows that keep the steps and
enlarge their intervals if it inverts the inclusions of the parts for each step. -/
theorem isInvertibleEdge_toFam_of_isPart {N : ℕ} (hA : IsOperadMap (OpenFam.proj ℝ) C.proj A)
    {r s : LineRow N} (f : r ⟶ s) (h : s.cells = r.cells) (hf : f.1 = eqToHom h)
    (H : ∀ (c : DeltaN.Cell r.cells.left.shape) ⦃U W : Opens ℝ⦄ (hUW : U ≤ W),
      IsPart ((r.cells.hom 0).toOrderHom (c 0).castSucc) ((r.cells.hom 0).toOrderHom (c 0).succ) U →
        IsPart ((r.cells.hom 0).toOrderHom (c 0).castSucc)
          ((r.cells.hom 0).toOrderHom (c 0).succ) W →
            IsInvertibleEdge (Edge.mk' (A.app _ (ComposableArrows.mk₁
              (OpenFam.single.map (homOfLE hUW)))))) :
    IsInvertibleEdge (Edge.mk' (A.app _ (ComposableArrows.mk₁ (toFam.map f)))) := by
  obtain ⟨X, U, hU, hU'⟩ := r
  obtain ⟨Y, W, hW, hW'⟩ := s
  obtain rfl : Y = X := h
  obtain ⟨f, hfU⟩ := f
  obtain rfl : f = 𝟙 Y := hf
  exact isInvertibleEdge_app_of_members hA _ (Equiv.refl _)
    (fun a => congrFun ((DeltaN.cut 1).map_id (op Y.left)) a) fun _ => H _ _ (hU _) (hW _)

/-- Every inert morphism over `[N]` comes from a morphism of rows that an algebra on the open
subsets of the line sends to a coCartesian edge. -/
theorem exists_isCoCartesianEdge_toFam {N : ℕ} (hA : IsOperadMap (OpenFam.proj ℝ) C.proj A)
    {e : (NDelta.over.{0} fun _ : Fin 1 => ⦋N⦌) _⦋1⦌}
    (he : NDelta.IsInertEdge ((NDelta.overProj _).app _ e)) :
    ∃ d : (nerve (LineRow N)) _⦋1⦌, (nerveMap toOver).app _ d = e ∧
      IsCoCartesianEdge C.proj ((nerveMap toFam ≫ A).app _ d) := by
  obtain ⟨⟨X⟩, ⟨Y⟩, ⟨f⟩, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨r, rfl⟩ := exists_cells_eq X
  obtain ⟨s, g, h, hg⟩ := r.exists_isInertEdgeOver_toFam f he
  refine ⟨ComposableArrows.mk₁ g, (nerveMap_app_mk₁ _ _).trans h, ?_⟩
  exact (congrArg (fun d => IsCoCartesianEdge C.proj (A.app _ d)) (nerveMap_app_mk₁ toFam g)).mpr
    (hA.2 _ hg).2

end FactorizationHomology.LineRow
