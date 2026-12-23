/-
Pinned squares with idle columns at two pins.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinConjugation
import Canon.FusionFieldTheory.Proofs.Extension.EquivalenceArrows
import Canon.FusionFieldTheory.Proofs.Extension.RowHead
import Canon.FusionFieldTheory.Proofs.Extension.RowSquare

/-!
# Squares with idle columns at two pins

Pinned squares over one image with idle columns at two pins of one point are conjugate by the
pinned edge between the two pins, by comparisons which depend only on the rows. So composites of
such squares and the purity of two different arrows pass from the one pin to the other.

## Main results

* `FusionFieldTheory.Extension.exists_conj_of_repinnedSquares`: **the conjugation.**
* `FusionFieldTheory.Extension.comp_eq_id_and_pure_of_conj`: **composites and purity.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open SimplexCategory (σ δ const)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Squares

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
  {a a' : MarkedBicat (isMarked_pinned hrows hcols)} {q q' : levelPoint (pinned Y) 0}

/-- Rows over one image with ends at two pins have a common row between the two pins, the long
side of a triangle with either beside the edge between the pins. -/
private theorem exists_repinTriangles {E : a ⟶ a'} (hE : IsPinPath q q' E.edge)
    (hq : mapPoint (pinnedι Y) q = mapPoint (pinnedι Y) q') (R : a ⟶ a) (R' : a' ⟶ a')
    (h : mapPoint (pinnedι Y) R.edge = mapPoint (pinnedι Y) R'.edge ∧
      ∀ v, levelMap (const ⦋0⦌ ⦋1⦌ v) R.edge = q ∧ levelMap (const ⦋0⦌ ⦋1⦌ v) R'.edge = q') :
    ∃ (H : a ⟶ a') (T T' : levelPoint (pinned Y) 2),
      (mapPoint (pinnedι Y) H.edge = mapPoint (pinnedι Y) R.edge ∧
        ∀ v, levelMap (const ⦋0⦌ ⦋1⦌ v) H.edge = ![q, q'] v) ∧
      (mapPoint (pinnedι Y) T = levelMap (σ (1 : Fin 2)) (mapPoint (pinnedι Y) R.edge) ∧
        ∀ v, levelMap (const ⦋0⦌ ⦋2⦌ v) T = ![q, q, q'] v) ∧
      (mapPoint (pinnedι Y) T' = levelMap (σ (0 : Fin 2)) (mapPoint (pinnedι Y) R.edge) ∧
        ∀ v, levelMap (const ⦋0⦌ ⦋2⦌ v) T' = ![q, q', q'] v) ∧
      edgeOf _ T 0 1 = R.edge ∧ edgeOf _ T 1 2 = E.edge ∧ edgeOf _ T 0 2 = H.edge ∧
      edgeOf _ T' 0 1 = E.edge ∧ edgeOf _ T' 1 2 = R'.edge ∧ edgeOf _ T' 0 2 = H.edge := by
  let x := mapPoint (pinnedι Y) q
  have hv : ∀ v, levelMap (const ⦋0⦌ ⦋1⦌ v) (mapPoint (pinnedι Y) R.edge) = x := fun v ↦
    (levelMap_mapPoint _ _ _).trans (congrArg _ (h.2 v).1)
  obtain ⟨r, hr, hrv⟩ := exists_pinned_point (mapPoint (pinnedι Y) R.edge) ![q, q'] fun v ↦ by
    rw [hv]; fin_cases v; exacts [rfl, hq.symm]
  have tri : ∀ (θ : ⦋2⦌ ⟶ ⦋1⦌) (g : Fin 3 → levelPoint (pinned Y) 0),
      (∀ v, g v = q ∨ g v = q') → ∃ T : levelPoint (pinned Y) 2,
        mapPoint (pinnedι Y) T = levelMap θ (mapPoint (pinnedι Y) R.edge) ∧
          ∀ v, levelMap (const ⦋0⦌ ⦋2⦌ v) T = g v := fun θ g hg ↦
    exists_pinned_point _ g fun v ↦ by
      rw [IsPinned.levelMap_levelMap (SimplexCategory.const_comp _ θ v), hv]
      rcases hg v with e | e <;> rw [e]
      exact hq.symm
  obtain ⟨T, hT, hTv⟩ := tri (σ (1 : Fin 2)) ![q, q, q'] fun v ↦ by
    fin_cases v; exacts [.inl rfl, .inl rfl, .inr rfl]
  obtain ⟨T', hT', hTv'⟩ := tri (σ (0 : Fin 2)) ![q, q', q'] fun v ↦ by
    fin_cases v; exacts [.inl rfl, .inr rfl, .inr rfl]
  have hs : ∀ (θ : ⦋2⦌ ⟶ ⦋1⦌) {S : levelPoint (pinned Y) 2} {g : Fin 3 → _}
      (_ : mapPoint (pinnedι Y) S = levelMap θ (mapPoint (pinnedι Y) R.edge))
      (_ : ∀ v, levelMap (const ⦋0⦌ ⦋2⦌ v) S = g v) (i j : Fin 3) (φ : ⦋1⦌ ⟶ ⦋1⦌)
      (hφ : SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left ≫ θ = φ)
      (hc : ∀ v, const ⦋0⦌ ⦋1⦌ v ≫ SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left =
        const ⦋0⦌ ⦋2⦌ (![i, j] v))
      {e : levelPoint (pinned Y) 1}
      (_ : mapPoint (pinnedι Y) e = levelMap φ (mapPoint (pinnedι Y) R.edge))
      (_ : ∀ v, levelMap (const ⦋0⦌ ⦋1⦌ v) e = g (![i, j] v)),
      edgeOf _ S i j = e := fun θ S g hS hSv i j φ hφ hc e he hev ↦
    pinned_point_ext ((levelMap_mapPoint _ _ _).symm.trans ((congrArg (levelMap _) hS).trans
        ((IsPinned.levelMap_levelMap hφ _).trans he.symm))) fun v ↦
      (IsPinned.levelMap_levelMap (hc v) _).trans ((hSv _).trans (hev v).symm)
  have hid : ∀ z : levelPoint Y 1, levelMap (𝟙 ⦋1⦌) z = z := fun z ↦ by
    simp [levelMap]
  have hEi : ∀ φ : ⦋1⦌ ⟶ ⦋1⦌, (∃ v, φ = σ (0 : Fin 1) ≫ const ⦋0⦌ ⦋1⦌ v) →
      mapPoint (pinnedι Y) E.edge = levelMap φ (mapPoint (pinnedι Y) R.edge) := by
    rintro _ ⟨v, rfl⟩
    rw [hE.1, ← IsPinned.levelMap_levelMap rfl, hv]
  have hEv : ∀ v, levelMap (const ⦋0⦌ ⦋1⦌ v) E.edge = ![q, q'] v :=
    Fin.forall_fin_two.2 ⟨(congrArg (levelMap · E.edge) (by decide)).trans hE.2.1,
      (congrArg (levelMap · E.edge) (by decide)).trans hE.2.2⟩
  let H : a ⟶ a' := ⟨r, by
      rw [← R.start_eq]
      exact congrArg (markOf _) (((congrArg (levelMap · r) (by decide)).trans (hrv 0)).trans
        ((congrArg (levelMap · R.edge) (by decide)).trans (h.2 0).1).symm),
    by
      rw [← R'.end_eq]
      exact congrArg (markOf _) (((congrArg (levelMap · r) (by decide)).trans (hrv 1)).trans
        ((congrArg (levelMap · R'.edge) (by decide)).trans (h.2 1).2).symm)⟩
  refine ⟨H, T, T', ⟨hr, hrv⟩, ⟨hT, hTv⟩, ⟨hT', hTv'⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hs _ hT hTv 0 1 (𝟙 _) (by decide) (by decide) (hid _).symm
      (Fin.forall_fin_two.2 ⟨(h.2 0).1, (h.2 1).1⟩)
  · exact hs _ hT hTv 1 2 _ (by decide) (by decide) (hEi _ ⟨1, rfl⟩)
      (Fin.forall_fin_two.2 ⟨hEv 0, hEv 1⟩)
  · exact hs _ hT hTv 0 2 (𝟙 _) (by decide) (by decide) (hr.trans (hid _).symm)
      (Fin.forall_fin_two.2 ⟨hrv 0, hrv 1⟩)
  · exact hs _ hT' hTv' 0 1 _ (by decide) (by decide) (hEi _ ⟨0, rfl⟩)
      (Fin.forall_fin_two.2 ⟨hEv 0, hEv 1⟩)
  · exact hs _ hT' hTv' 1 2 (𝟙 _) (by decide) (by decide) (h.1.symm.trans (hid _).symm)
      (Fin.forall_fin_two.2 ⟨(h.2 0).2, (h.2 1).2⟩)
  · exact hs _ hT' hTv' 0 2 (𝟙 _) (by decide) (by decide) (hr.trans (hid _).symm)
      (Fin.forall_fin_two.2 ⟨hrv 0, hrv 1⟩)

/-- **Squares with idle columns at two pins** over one image are conjugate by the edge between the
pins, by comparisons which depend only on the rows. -/
theorem exists_conj_of_repinnedSquares (hq : mapPoint (pinnedι Y) q = mapPoint (pinnedι Y) q')
    (ha : markOf (pinnedMark Y) q = a.mark) (ha' : markOf (pinnedMark Y) q' = a'.mark) :
    ∃ (E : a ⟶ a') (J : ∀ (R : a ⟶ a) (R' : a' ⟶ a'),
      (mapPoint (pinnedι Y) R.edge = mapPoint (pinnedι Y) R'.edge ∧
        ∀ v, levelMap (const ⦋0⦌ ⦋1⦌ v) R.edge = q ∧ levelMap (const ⦋0⦌ ⦋1⦌ v) R'.edge = q') →
        (R ≫ E ≅ E ≫ R')),
      IsInvertible E ∧
      ∀ {K K' : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌} (_ : imageAt (pinnedι Y) K = imageAt (pinnedι Y) K')
        (_ : ∀ v, columnAt v K = degenerateColumn 1 q)
        (_ : ∀ v, columnAt v K' = degenerateColumn 1 q')
        {R S : a ⟶ a} {R' S' : a' ⟶ a'} (hs : edgeSource (pinned Y _⦋1⦌) K = R.edge)
        (ht : edgeTarget (pinned Y _⦋1⦌) K = S.edge)
        (hs' : edgeSource (pinned Y _⦋1⦌) K' = R'.edge)
        (ht' : edgeTarget (pinned Y _⦋1⦌) K' = S'.edge) (hR) (hS),
        (HoPoint.edgeHom (p := R.point) (q := S.point) K hs ht : R ⟶ S) ▷ E ≫ (J S S' hS).hom =
          (J R R' hR).hom ≫
            E ◁ (HoPoint.edgeHom (p := R'.point) (q := S'.point) K' hs' ht' : R' ⟶ S') := by
  obtain ⟨E, E', ⟨η⟩, ⟨ε⟩, hE, -⟩ :=
    exists_equivalence_of_pins (hrows := hrows) (hcols := hcols) hq ha ha'
  choose H T T' hH hT hT' t01 t12 t02 u01 u12 u02 using
    fun R R' h ↦ exists_repinTriangles (hrows := hrows) (hcols := hcols) hE hq R R' h
  refine ⟨E, fun R R' h ↦ (isoOfCell (rowComp (t01 R R' h) (t12 R R' h) (t02 R R' h))).symm ≪≫
    isoOfCell (rowComp (u01 R R' h) (u12 R R' h) (u02 R R' h)), ⟨E', ⟨η⟩, ⟨ε⟩⟩, ?_⟩
  intro K K' hKK hKv hKv' R S R' S' hs ht hs' ht' hR hS
  let U := imageAt (pinnedι Y) K
  have hU : ∀ v, columnAt v U = imageAt (pinnedι Y) (degenerateColumn 1 q) := fun v ↦
    (columnAt_imageAt _ _ _).trans (congrArg _ (hKv v))
  have hcol : imageAt (pinnedι Y) (degenerateColumn 1 q') =
      imageAt (pinnedι Y) (degenerateColumn 1 q) :=
    (rowAt_imageAt _ _ q').symm.trans ((congrArg (rowAt _) hq.symm).trans (rowAt_imageAt _ _ q))
  have grid : ∀ {n : ℕ} (θ : ⦋n⦌ ⟶ ⦋1⦌) (g : Fin (n + 1) → levelPoint (pinned Y) 0),
      (∀ v, g v = q ∨ g v = q') → ∃ G : ((pinned Y _⦋n⦌) _⦋1⦌) _⦋0⦌,
        imageAt (pinnedι Y) G = faceAt θ U ∧ ∀ v, columnAt v G = degenerateColumn 1 (g v) :=
    fun θ g hg ↦ exists_pinned_gridFamily _ _ fun v ↦ by
      rw [columnAt_faceAt, hU]
      rcases hg v with e | e <;> rw [e]
      exact hcol
  obtain ⟨L, hL, hLv⟩ := grid (𝟙 ⦋1⦌) ![q, q'] fun v ↦ by
    fin_cases v; exacts [.inl rfl, .inr rfl]
  obtain ⟨M, hM, hMv⟩ := grid (σ (1 : Fin 2)) ![q, q, q'] fun v ↦ by
    fin_cases v; exacts [.inl rfl, .inl rfl, .inr rfl]
  obtain ⟨M', hM', hMv'⟩ := grid (σ (0 : Fin 2)) ![q, q', q'] fun v ↦ by
    fin_cases v; exacts [.inl rfl, .inr rfl, .inr rfl]
  have hf : ∀ z : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌, faceAt (𝟙 ⦋1⦌) z = z := fun z ↦ by simp [faceAt]
  have hcd : ∀ {n : ℕ} (g : Fin (n + 1) → levelPoint (pinned Y) 0)
      {G : ((pinned Y _⦋n⦌) _⦋1⦌) _⦋0⦌} (_ : ∀ v, columnAt v G = degenerateColumn 1 (g v))
      (j : Fin 2) (v), columnAt v (rowAt (const ⦋0⦌ ⦋1⦌ j) G) = g v := fun g G hG j v ↦ by
    rw [columnAt_rowAt, hG, rowAt_degenerateColumn, degenerateColumn_zero]
  -- rows of grids
  have row : ∀ {n : ℕ} {θ : ⦋n⦌ ⟶ ⦋1⦌} {g : Fin (n + 1) → levelPoint (pinned Y) 0}
      {G : ((pinned Y _⦋n⦌) _⦋1⦌) _⦋0⦌} (_ : imageAt (pinnedι Y) G = faceAt θ U)
      (_ : ∀ v, columnAt v G = degenerateColumn 1 (g v)) (j : Fin 2)
      {r : levelPoint (pinned Y) 1} (_ : rowAt (const ⦋0⦌ ⦋1⦌ j) K = r)
      {t : levelPoint (pinned Y) n}
      (_ : mapPoint (pinnedι Y) t = levelMap θ (mapPoint (pinnedι Y) r))
      (_ : ∀ v, levelMap (const ⦋0⦌ ⦋n⦌ v) t = g v),
      rowAt (const ⦋0⦌ ⦋1⦌ j) G = t := by
    intro n θ g G hG hGv j r hr t ht htv
    refine pinned_gridFamily_ext ?_ fun v ↦ (hcd g hGv j v).trans (htv v).symm
    subst hr
    refine (rowAt_imageAt _ _ _).symm.trans ((congrArg (rowAt _) hG).trans ?_)
    rw [rowAt_faceAt, rowAt_imageAt]
    exact ht.symm
  have hLr : ∀ (j : Fin 2) {r : a ⟶ a} {r' : a' ⟶ a'} 
      (hr : rowAt (const ⦋0⦌ ⦋1⦌ j) K = r.edge)
      (h : mapPoint (pinnedι Y) r.edge = mapPoint (pinnedι Y) r'.edge ∧
        ∀ v, levelMap (const ⦋0⦌ ⦋1⦌ v) r.edge = q ∧ levelMap (const ⦋0⦌ ⦋1⦌ v) r'.edge = q'),
      rowAt (const ⦋0⦌ ⦋1⦌ j) L = (H r r' h).edge := fun j r r' hr h ↦
    row (θ := 𝟙 ⦋1⦌) (t := (H r r' h).edge) hL hLv j hr
      ((hH r r' h).1.trans (show mapPoint (pinnedι Y) r.edge =
        levelMap (𝟙 ⦋1⦌) (mapPoint (pinnedι Y) r.edge) by simp [levelMap]))
      (hH r r' h).2
  have side : ∀ {θ : ⦋2⦌ ⟶ ⦋1⦌} {g : Fin 3 → levelPoint (pinned Y) 0}
      {G : ((pinned Y _⦋2⦌) _⦋1⦌) _⦋0⦌} (_ : imageAt (pinnedι Y) G = faceAt θ U)
      (_ : ∀ v, columnAt v G = degenerateColumn 1 (g v)) (α : ⦋1⦌ ⟶ ⦋2⦌)
      {B : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌}
      (_ : imageAt (pinnedι Y) B = faceAt (α ≫ θ) U)
      (_ : ∀ v, columnAt v B = degenerateColumn 1 (g (α.toOrderHom v))),
      squareImage α G = B := by
    intro θ g G hG hGv α B hB hBv
    refine pinned_gridFamily_ext ?_ fun v ↦
      ((columnAt_faceAt α v G).trans (hGv _)).trans (hBv v).symm
    rw [hB, ← faceAt_faceAt, ← hG]
    exact (faceAt_imageAt _ _ _).symm
  -- the square standing still at the edge between the pins
  let B := rowAt (const ⦋1⦌ ⦋0⦌ 0) E.edge
  have hEv : ∀ v, levelMap (const ⦋0⦌ ⦋1⦌ v) E.edge = ![q, q'] v :=
    Fin.forall_fin_two.2 ⟨(congrArg (levelMap · E.edge) (by decide)).trans hE.2.1,
      (congrArg (levelMap · E.edge) (by decide)).trans hE.2.2⟩
  have hBv : ∀ v, columnAt v B = degenerateColumn 1 (![q, q'] v) := fun v ↦
    (columnAt_rowAt _ _ _).trans (congrArg (rowAt _) (hEv v))
  have hBi : ∀ v : Fin 2, imageAt (pinnedι Y) B = faceAt (σ (0 : Fin 1) ≫ const ⦋0⦌ ⦋1⦌ v) U := by
    intro v
    rw [← faceAt_faceAt]
    refine Eq.trans ?_ (congrArg (faceAt _) (hU v)).symm
    refine (rowAt_imageAt _ _ _).symm.trans ((congrArg (rowAt _) hE.1).trans ?_)
    rw [← rowAt_imageAt, rowAt_faceAt]
  have hBs : ∀ j : Fin 2, rowAt (const ⦋0⦌ ⦋1⦌ j) B = E.edge := fun j ↦ by
    refine (congrArg (fun t ↦ t.app (op ⦋0⦌) E.edge) ((pinned Y _⦋1⦌).map_comp
      (const ⦋1⦌ ⦋0⦌ 0).op (const ⦋0⦌ ⦋1⦌ j).op)).symm.trans ?_
    rw [← op_comp, Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (_ ≫ _) (𝟙 _), op_id,
      CategoryTheory.Functor.map_id]
    rfl
  have hB1 : (HoPoint.edgeHom (p := E.point) (q := E.point) B (hBs 0) (hBs 1) : E ⟶ E) = 𝟙 E := by
    obtain ⟨_, e⟩ := edgeHom_idle (Z := pinned Y _⦋1⦌) (p := E.point) (q := E.point) (x := E.edge)
      (k := B) (congrArg (rowAt · E.edge)
        (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) (const ⦋1⦌ ⦋0⦌ 0) (σ (0 : Fin 1)))) (hBs 0) (hBs 1)
    exact e.trans (eqToHom_refl _ _)
  have e₁ := edgeHom_comp_rowComp (h := isMarked_pinned hrows hcols) (t01 R R' hR) (t12 R R' hR)
    (t02 R R' hR) M (Q := T S S' hS) (row hM hMv 0 hs (hT R R' hR).1 (hT R R' hR).2)
    (row hM hMv 1 ht (hT S S' hS).1 (hT S S' hS).2) (t01 S S' hS) (t12 S S' hS) (t02 S S' hS)
    (side hM hMv _ (hL.trans (congrArg (faceAt · U) (by decide))) fun v ↦ (hLv v).trans
      (congrArg (degenerateColumn 1) (by fin_cases v <;> rfl)))
    (side hM hMv _ (((hf _).symm.trans rfl).trans (congrArg (faceAt · U) (by decide))) fun v ↦
      (hKv v).trans (congrArg (degenerateColumn 1) (by fin_cases v <;> rfl)))
    (side hM hMv _ ((hBi 1).trans (congrArg (faceAt · U) (by decide))) fun v ↦ (hBv v).trans
      (congrArg (degenerateColumn 1) (by fin_cases v <;> rfl)))
    (hLr 0 hs hR) (hLr 1 ht hS) hs ht (hBs 0) (hBs 1)
  have e₀ := edgeHom_comp_rowComp (h := isMarked_pinned hrows hcols) (u01 R R' hR) (u12 R R' hR)
    (u02 R R' hR) M' (Q := T' S S' hS) (row hM' hMv' 0 hs (hT' R R' hR).1 (hT' R R' hR).2)
    (row hM' hMv' 1 ht (hT' S S' hS).1 (hT' S S' hS).2) (u01 S S' hS) (u12 S S' hS) (u02 S S' hS)
    (side hM' hMv' _ (hL.trans (congrArg (faceAt · U) (by decide))) fun v ↦ (hLv v).trans
      (congrArg (degenerateColumn 1) (by fin_cases v <;> rfl)))
    (side hM' hMv' _ ((hBi 0).trans (congrArg (faceAt · U) (by decide))) fun v ↦ (hBv v).trans
      (congrArg (degenerateColumn 1) (by fin_cases v <;> rfl)))
    (side hM' hMv' _ ((hKK.symm.trans (hf _).symm).trans (congrArg (faceAt · U) (by decide)))
      fun v ↦ (hKv' v).trans (congrArg (degenerateColumn 1) (by fin_cases v <;> rfl)))
    (hLr 0 hs hR) (hLr 1 ht hS) (hBs 0) (hBs 1) hs' ht'
  rw [horCell_eq_comp] at e₁ e₀
  let k : R ⟶ S := HoPoint.edgeHom (p := R.point) (q := S.point) K hs ht
  let k' : R' ⟶ S' := HoPoint.edgeHom (p := R'.point) (q := S'.point) K' hs' ht'
  let l : H R R' hR ⟶ H S S' hS := HoPoint.edgeHom (p := (H R R' hR).point)
    (q := (H S S' hS).point) L (hLr 0 hs hR) (hLr 1 ht hS)
  let A : H R R' hR ≅ R ≫ E :=
    isoOfCell (rowComp (t01 R R' hR) (t12 R R' hR) (t02 R R' hR))
  let A' : H S S' hS ≅ S ≫ E :=
    isoOfCell (rowComp (t01 S S' hS) (t12 S S' hS) (t02 S S' hS))
  let C : H R R' hR ≅ E ≫ R' :=
    isoOfCell (rowComp (u01 R R' hR) (u12 R R' hR) (u02 R R' hR))
  let C' : H S S' hS ≅ E ≫ S' :=
    isoOfCell (rowComp (u01 S S' hS) (u12 S S' hS) (u02 S S' hS))
  have f₁ : l ≫ A'.hom = A.hom ≫ k ▷ E := by
    refine Eq.trans e₁ (congrArg (A.hom ≫ ·) ?_)
    rw [hB1, Bicategory.whiskerLeft_id, Category.comp_id]
  have f₀ : l ≫ C'.hom = C.hom ≫ E ◁ k' := by
    refine Eq.trans e₀ (congrArg (C.hom ≫ ·) ?_)
    rw [hB1, Bicategory.id_whiskerRight, Category.id_comp]
  change k ▷ E ≫ A'.inv ≫ C'.hom = (A.inv ≫ C.hom) ≫ E ◁ k'
  have g₁ : A.inv ≫ l = k ▷ E ≫ A'.inv := (Iso.inv_comp_eq A).2
    (((Iso.eq_comp_inv A').2 f₁).trans (Category.assoc _ _ _))
  refine Eq.trans ?_ (((congrArg (A.inv ≫ ·) f₀).trans (Category.assoc _ _ _).symm))
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ C'.hom) g₁.symm).trans (Category.assoc _ _ _)

end Squares

section Transfer

universe u

variable {C AR : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {hA : IsSymmetricMonoidalComplete AR} {i : C ⟶ AR} {s t : AR ⟶ C} (hs : i ≫ s = 𝟙 C)
  (ht : i ≫ t = 𝟙 C) {a a' : LabelBicat hC oneLabel}

/-- **Composites and purity pass along conjugations.** If two pairs of cells are conjugate by an
invertible 1-morphism and one pair composes to an identity and is pure, so is the other. -/
theorem comp_eq_id_and_pure_of_conj {E : a ⟶ a'} (hE : IsInvertible E) {F G : a ⟶ a}
    {F' G' : a' ⟶ a'} (j : F ≫ E ≅ E ≫ F') (k : G ≫ E ≅ E ≫ G') {Kd : F ⟶ G} {Kb : G ⟶ F}
    {Kd' : F' ⟶ G'} {Kb' : G' ⟶ F'} (hd : Kd ▷ E ≫ k.hom = j.hom ≫ E ◁ Kd')
    (hb : Kb ▷ E ≫ j.hom = k.hom ≫ E ◁ Kb') :
    (Kd' ≫ Kb' = 𝟙 F' → Kd ≫ Kb = 𝟙 F) ∧
    ((∀ p q : F' ⟶ G', HasTwoCells hA hs ht Kd' p → HasTwoCells hA hs ht Kd' q →
        HasTwoCells hA hs ht p q) →
      ∀ p q : F ⟶ G, HasTwoCells hA hs ht Kd p → HasTwoCells hA hs ht Kd q →
        HasTwoCells hA hs ht p q) := by
  obtain ⟨g', ⟨η⟩, ⟨ε⟩⟩ := hE
  have hE : IsInvertible E := ⟨g', ⟨η⟩, ⟨ε⟩⟩
  refine ⟨fun h ↦ ?_, fun h p q hp hq ↦ ?_⟩
  · refine (Bicategory.postcompEquivalenceOfIso η ε a).functor.map_injective ?_
    refine (cancel_mono j.hom).1 ?_
    change (Kd ≫ Kb) ▷ E ≫ j.hom = 𝟙 F ▷ E ≫ j.hom
    rw [Bicategory.comp_whiskerRight, Category.assoc, hb, reassoc_of% hd,
      ← Bicategory.whiskerLeft_comp, h, Bicategory.whiskerLeft_id, Category.comp_id,
      Bicategory.id_whiskerRight, Category.id_comp]
  · have e : ∀ p : F ⟶ G, ∃ p' : F' ⟶ G', p ▷ E = j.hom ≫ E ◁ p' ≫ k.inv := fun p ↦ by
      obtain ⟨p', hp'⟩ := (Bicategory.precompEquivalenceOfIso η ε a').functor.map_surjective
        (j.inv ≫ p ▷ E ≫ k.hom)
      exact ⟨p', by rw [show E ◁ p' = j.inv ≫ p ▷ E ≫ k.hom from hp']; simp⟩
    obtain ⟨p', hp'⟩ := e p
    obtain ⟨q', hq'⟩ := e q
    have hd' : Kd ▷ E = j.hom ≫ E ◁ Kd' ≫ k.inv := by simp [← reassoc_of% hd]
    rw [← hasTwoCells_whiskerRight_iff hs ht hE, hp'] at hp ⊢
    rw [← hasTwoCells_whiskerRight_iff hs ht hE, hq'] at hq
    rw [hq']
    rw [hd', ← Iso.symm_inv j, ← Iso.symm_hom k, hasTwoCells_conj_iff hs ht,
      hasTwoCells_whiskerLeft_iff hs ht hE] at hp hq
    rw [← Iso.symm_inv j, ← Iso.symm_hom k, hasTwoCells_conj_iff hs ht,
      hasTwoCells_whiskerLeft_iff hs ht hE]
    exact h p' q' hp hq

end Transfer

end FusionFieldTheory.Extension
