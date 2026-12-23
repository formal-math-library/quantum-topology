import Canon.CobordismProgram.Wall.Proofs.Transfer.StarPosition

/-!
# Charts of families moved to new positions

When patches get new positions which are a function of their old points, every chart of the whole
old family with the new positions is a chart of the new one, and the two families are then
repositioned along it: the frame read in the chart and the labels are the same.  So the star charts
of the old family are star charts of the new one.

## Main results

* `CobordismProgram.Collar.isRepositioned_reposition`: the families are repositioned along charts.
* `CobordismProgram.Collar.starData_reposition`: the conditions of the star part.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (value)
open CobordismGeneral (labelType CriticalData HasCriticalPointsIn)
open CobordismGeneral.Generation (Coord BirthChart)
open CobordismGeneral.Sites (IsPatchOf coordinateFrame labelled value_labelled)
open CobordismProgram.Transfer (IsRepositioned)
open scoped Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Collar

section Chart

variable {n m c N : ℕ} {P : Type*} [TopologicalSpace P] [T2Space P] {k : Fin (n + 1) → ℕ}
  {A : Patches P (n + 1) m} {pos : Fin A.num → Coord (n + 1) × P → Fin c → ℝ}
  {D : MovingGrid P k} (hA : A.IsPlaced D) (hB : (reposition A c pos).IsPlaced D)
  {tag : Fin A.num → Coord (n + 1) × P → Fin (n + 1) → Coord (n + 1)}
  (ha : ∀ i, ContinuousOn (tag i) (A.dom i)) {a : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, P)) {i : Fin A.num} (hone : ∀ j, j = i)
  {G : ((Fin A.coords → ℝ) × Coord (n + 1)) × P → Fin c → ℝ}
  {O : Set (((Fin A.coords → ℝ) × Coord (n + 1)) × P)} (hO : IsOpen O)
  (hG : IsSmoothAlongFibres G O)
  (hpoint : ∀ q ∈ A.dom i, (A.param i q, q.2) ∈ O ∧ pos i q = G (A.param i q, q.2))
  {dom : Set (Coord (n + 1) × Canon.TopologicalSimplex a.len)}
  {φ : Coord (n + 1) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord (n + 1)}

include hone hO hG hpoint in
/-- **The families are repositioned along every chart of the old one.** -/
theorem isRepositioned_reposition
    (hφ : IsPatchOf (labelled hA ha g).family.total univ dom φ) :
    IsRepositioned (labelled hA ha g) (labelled hB ha g) dom φ fun q ↦
      (G (projLinear (n + 1) A.coords (inclLinear (n + 1) N (φ q)), g q.2), (φ q).2) := by
  have hr := isPatchOf_reposition hA hB ha g hone hO hG hpoint hφ
  let L : (Fin N → ℝ) × Coord (n + 1) →L[ℝ] (Fin A.coords → ℝ) × Coord (n + 1) :=
    (projLinear (n + 1) A.coords).comp (inclLinear (n + 1) N)
  -- the point of the chart over a point of the patch, with its new positions
  have hlift : ∀ q ∈ dom, ∃ u, (u, g q.2) ∈ A.dom i ∧ L (φ q) = A.param i (u, g q.2) ∧
      A.point i (u, g q.2) = inclLinear (n + 1) N (φ q) ∧
      (reposition A c pos).point i (u, g q.2) =
        inclLinear (n + 1) c (G (L (φ q), g q.2), (φ q).2) := fun q hq ↦ by
    obtain ⟨-, hmem⟩ := hφ.mem_inter hq
    rw [inclPoint_eq] at hmem
    obtain ⟨l, u, hu, he⟩ := (hA.mem_total_family_iff g _).1 hmem
    rw [hone l] at hu he
    simp only at hu he
    have hL : L (φ q) = A.param i (u, g q.2) := by
      show projLinear (n + 1) A.coords (inclLinear (n + 1) N (φ q)) = _
      rw [← he]
      exact projLinear_inclLinear _
    refine ⟨u, hu, hL, he, congrArg (inclLinear (n + 1) c)
      (Prod.ext (x := (pos i (u, g q.2), A.time i (u, g q.2))) ?_ (congrArg Prod.snd he :))⟩
    show pos i (u, g q.2) = G (L (φ q), g q.2)
    rw [(hpoint _ hu).2, hL]
  refine
    { left := hφ
      right := hr
      intervals := rfl
      time := fun _ _ ↦ rfl
      frame := fun q hq l ↦ ?_
      label := fun q hq ↦ ?_ }
  · obtain ⟨u, hu, hL, he, he'⟩ := hlift q hq
    have hv := value_labelled hA ha g ⟨_, (hφ.mem_inter hq).2⟩ (i := i) (u := u)
      (by simpa only [inclPoint_eq] using hu) (by simpa only [inclPoint_eq] using he)
    have hv' := value_labelled hB ha g ⟨_, (hr.mem_inter hq).2⟩ (i := i) (u := u)
      (by simpa only [inclPoint_eq] using hu)
      (by simpa only [inclPoint_eq, L, ContinuousLinearMap.comp_apply] using he')
    have hs : ∀ (M : ℕ) (z : ((Fin M → ℝ) × Coord (n + 1)) × Canon.TopologicalSimplex a.len),
        (inclPoint M z).2 = z.2 := fun M z ↦ by rw [inclPoint_eq]
    simp only [hs] at hv hv'
    rw [hr.coordinateValue_eq hq, hv']
    have hd := hφ.fibreDeriv_frame hq l
    rw [hv] at hd
    set w := A.frame i (u, g q.2) l
    set v := coordinateFrame (labelled hA ha g) φ q l
    have hLv : L (fibreDeriv φ q v) = A.deriv i (u, g q.2) w := by
      show projLinear (n + 1) A.coords (inclLinear (n + 1) N (fibreDeriv φ q v)) = _
      rw [hd]
      exact projLinear_inclLinear _
    have hsnd : (fibreDeriv φ q v).2 = (A.deriv i (u, g q.2) w).2 := (congrArg Prod.snd hd :)
    have hmaps : (L (φ q), g q.2) ∈ O := hL ▸ (hpoint _ hu).1
    have hpath : HasFDerivAt (fun x ↦ G (x, g q.2)) (fibreDeriv G (L (φ q), g q.2)) (L (φ q)) :=
      hG.hasFDerivAt (q := (L (φ q), g q.2)) hmaps
    have hnew : HasFDerivAt (fun x ↦ (G (L (φ (x, q.2)), g q.2), (φ (x, q.2)).2))
        (((fibreDeriv G (L (φ q), g q.2)).comp (L.comp (fibreDeriv φ q))).prod
          ((ContinuousLinearMap.snd ℝ _ _).comp (fibreDeriv φ q))) q.1 :=
      (HasFDerivAt.comp q.1 (g := fun x ↦ G (x, g q.2)) hpath
        (L.hasFDerivAt.comp q.1 (hφ.smooth.hasFDerivAt hq))).prodMk
          (hφ.smooth.hasFDerivAt hq).snd
    have hpatch : HasFDerivAt (fun x ↦ (reposition A c pos).param i (x, g q.2))
        (((fibreDeriv G (L (φ q), g q.2)).comp (A.deriv i (u, g q.2))).prod
          ((ContinuousLinearMap.snd ℝ _ _).comp (A.deriv i (u, g q.2)))) u := by
      have hparam := (hA.smooth i).hasFDerivAt (q := (u, g q.2)) hu
      rw [hL] at hpath ⊢
      refine ((HasFDerivAt.comp u (g := fun x ↦ G (x, g q.2)) hpath hparam).prodMk
        hparam.snd).congr_of_eventuallyEq ?_
      filter_upwards [(Continuous.prodMk_left (g q.2)).continuousAt.preimage_mem_nhds
        ((hA.isOpen i).mem_nhds hu)] with x hx using Prod.ext (hpoint _ hx).2 rfl
    refine congrArg (inclLinear (n + 1) c)
      ((DFunLike.congr_fun hnew.fderiv v).trans
        (Eq.trans ?_ (DFunLike.congr_fun hpatch.fderiv w).symm))
    show (fibreDeriv G (L (φ q), g q.2) (L (fibreDeriv φ q v)), (fibreDeriv φ q v).2) = _
    rw [hLv, hsnd]
    rfl
  · obtain ⟨u, hu, -, he, he'⟩ := hlift q hq
    have hv := value_labelled hA ha g ⟨_, (hφ.mem_inter hq).2⟩ (i := i) (u := u)
      (by simpa only [inclPoint_eq] using hu) (by simpa only [inclPoint_eq] using he)
    have hv' := value_labelled hB ha g ⟨_, (hr.mem_inter hq).2⟩ (i := i) (u := u)
      (by simpa only [inclPoint_eq] using hu)
      (by simpa only [inclPoint_eq, L, ContinuousLinearMap.comp_apply] using he')
    rw [hr.coordinateValue_eq hq, hv', hφ.coordinateValue_eq hq, hv]
    simp only [inclPoint_eq]

end Chart

section Birth

variable {j m c : ℕ} {P : Type*} [TopologicalSpace P] [T2Space P] {k : Fin (j + 1 + 1) → ℕ}
  {A : Patches P (j + 1 + 1) m} {pos : Fin A.num → Coord (j + 1 + 1) × P → Fin c → ℝ}
  {D : MovingGrid P k} (hA : A.IsPlaced D) (hB : (reposition A c pos).IsPlaced D)
  {tag : Fin A.num → Coord (j + 1 + 1) × P → Fin (j + 1 + 1) → Coord (j + 1 + 1)}
  (ha : ∀ i, ContinuousOn (tag i) (A.dom i)) {a : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, P)) {i : Fin A.num} (hone : ∀ l, l = i)
  {G : ((Fin A.coords → ℝ) × Coord (j + 1 + 1)) × P → Fin c → ℝ}
  {O : Set (((Fin A.coords → ℝ) × Coord (j + 1 + 1)) × P)} (hO : IsOpen O)
  (hG : IsSmoothAlongFibres G O)
  (hpoint : ∀ q ∈ A.dom i, (A.param i q, q.2) ∈ O ∧ pos i q = G (A.param i q, q.2))
  {p : Fin (j + 2)} {Q : CriticalData (j + 2) → Prop}

include hone hO hG hpoint in
/-- **The conditions of the star part pass to the new positions.** -/
theorem starData_reposition (C : BirthChart p Q (labelled hA ha g))
    (hσ : HasCriticalPointsIn (fun J : CriticalData (j + 1 + 1) ↦
      J.IsAllowed ((p : ℕ) + 1) ∧ J.IsBirthSlope (p : ℕ)) (labelled hA ha g)) :
    Nonempty (BirthChart p Q (labelled hB ha g)) ∧
      HasCriticalPointsIn (fun J : CriticalData (j + 1 + 1) ↦
        J.IsAllowed ((p : ℕ) + 1) ∧ J.IsBirthSlope (p : ℕ)) (labelled hB ha g) :=
  (isRepositioned_reposition hA hB ha g hone hO hG hpoint C.isPatch).starData C hσ

end Birth

end CobordismProgram.Collar
