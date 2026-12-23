import Canon.CobordismGeneral.Generation.Proofs.Star.Part
import Canon.CobordismGeneral.Generation.Proofs.Analysis.InclDeriv
import Canon.CobordismGeneral.Sites.Proofs.Patches.Labelled
import Canon.CobordismGeneral.Sites.Proofs.Patches.Moved
import Canon.CobordismGeneral.Sites.Proofs.Patches.Transition
import Canon.CobordismProgram.Wall.Proofs.Transfer.Reposition

/-!
# Families which differ in their positions

Two families with patches over the same coordinates, with the same times, the same frames in the
coordinates and the same labels, have the same data at their critical points, whatever their
positions.  So a chart of a star of one gives a chart of a star of the other, with the same fold.
Placed patches which all have one map and get other positions give such families.

## Main definitions

* `CobordismProgram.Transfer.IsRepositioned σ τ dom φ φ'`: the two patches.

## Main results

* `CobordismProgram.Transfer.isRepositioned_labelled`: labelled patches with other positions.
* `CobordismProgram.Transfer.labelled_reposition_eq`: equal families stay equal.
* `CobordismProgram.Transfer.IsRepositioned.birthChart`: the chart of the other family.
* `CobordismProgram.Transfer.IsRepositioned.hasCriticalPointsIn`: the same conditions hold.
* `CobordismProgram.Transfer.IsRepositioned.starData`: the conditions of the star part.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (fieldBord value)
open CobordismGeneral (labelType CriticalData IsKernelDetermined HasCriticalPointsIn IsCriticalIn)
open CobordismGeneral.Generation (Coord BirthChart inclLinear_congr_of_hasFDerivAt)
open CobordismGeneral.Sites (IsPatchOf coordinateFrame coordinateValue labelled value_labelled)
open scoped ContDiff Topology

noncomputable section

open CobordismProgram.Collar (reposition)

namespace CobordismProgram.Transfer

/-! ### Patches at other positions -/

section Placed

variable {n m : ℕ} {P : Type*} [TopologicalSpace P] {k : Fin n → ℕ} {A : Patches P n m}
  {D : MovingGrid P k}

/-- Patches which all have one map parametrise the whole of their families by it. -/
theorem isPatchOf_labelled_common [T2Space P] (hA : A.IsPlaced D)
    {tag : Fin A.num → Coord n × P → Fin n → Coord n} (ha : ∀ i, ContinuousOn (tag i) (A.dom i))
    {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))
    {φ : Coord n × P → (Fin A.coords → ℝ) × Coord n} (hφ : ∀ i, A.param i = φ) :
    IsPatchOf (labelled hA ha g).family.total univ
      {q | (q.1, g q.2) ∈ ⋃ i, A.dom i} (fun q ↦ φ (q.1, g q.2)) where
  isOpen := (isOpen_iUnion hA.isOpen).preimage
    (f := fun q : Coord n × Canon.TopologicalSimplex a.len ↦ (q.1, g q.2)) (by fun_prop)
  smooth := by
    have h₀ := fun i ↦ hφ i ▸ hA.smooth i
    have h : IsSmoothAlongFibres φ (⋃ i, A.dom i) := ⟨fun q hq ↦ by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hq
        exact (h₀ i).1 q hi, fun r q hq ↦ by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hq
        exact (((h₀ i).2 r).continuousAt ((hA.isOpen i).mem_nhds hi)).continuousWithinAt⟩
    exact (h.pullback g.continuous).mono fun _ hq ↦ hq
  injOn := fun ⟨u, s⟩ hu ⟨u', s'⟩ hu' e ↦ by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain rfl : s = s' := e₂
    obtain ⟨i, hi⟩ := mem_iUnion.1 hu
    obtain ⟨i', hi'⟩ := mem_iUnion.1 hu'
    exact Prod.ext (hA.inj hi hi' (by rw [hφ, hφ]; exact e₁)).2 rfl
  injective_fibreDeriv := fun q hq ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    have h := hA.injective_deriv (q := (q.1, g q.2)) hi
    rw [Patches.deriv, hφ] at h
    exact h
  image_eq := Set.ext fun p ↦ by
    rw [univ_inter]
    refine Iff.trans ?_ (hA.mem_total_family_iff g p).symm
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      refine ⟨i, q.1, ?_, ?_⟩ <;> simp only [inclPoint_eq]
      · exact hi
      · rw [Patches.point, hφ]
    · rintro ⟨i, u, hu, he⟩
      refine ⟨(u, p.2), mem_iUnion.2 ⟨i, hu⟩, ?_⟩
      simp only [inclPoint_eq]
      refine Prod.ext ?_ rfl
      rw [← he, Patches.point, hφ]

end Placed

/-! ### Two families -/

variable {n m N M : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}

/-- Two families have patches over the same coordinates with the same times, frames and labels. -/
structure IsRepositioned (σ τ : StructuredFamily (fieldStructure (labelType n)) m k a)
    (dom : Set (Coord n × Canon.TopologicalSimplex a.len))
    (φ : Coord n × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord n)
    (φ' : Coord n × Canon.TopologicalSimplex a.len → (Fin M → ℝ) × Coord n) : Prop where
  /-- The patch of the first family. -/
  left : IsPatchOf σ.family.total univ dom φ
  /-- The patch of the second. -/
  right : IsPatchOf τ.family.total univ dom φ'
  /-- They are over the same intervals. -/
  intervals : τ.family.intervals = σ.family.intervals
  /-- The times are the same. -/
  time : ∀ q ∈ dom, (φ' q).2 = (φ q).2
  /-- The frame of the second family has the coordinates of that of the first. -/
  frame : ∀ q ∈ dom, ∀ i, inclLinear n M (fibreDeriv φ' q (coordinateFrame σ φ q i)) =
    (coordinateValue τ φ' q).1 i
  /-- The labels are the same. -/
  label : ∀ q ∈ dom, (coordinateValue τ φ' q).2 = (coordinateValue σ φ q).2

namespace IsRepositioned

variable {σ τ : StructuredFamily (fieldStructure (labelType n)) m k a}
  {dom : Set (Coord n × Canon.TopologicalSimplex a.len)}
  {φ : Coord n × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord n}
  {φ' : Coord n × Canon.TopologicalSimplex a.len → (Fin M → ℝ) × Coord n}
  (h : IsRepositioned σ τ dom φ φ') {q : Coord n × Canon.TopologicalSimplex a.len} (hq : q ∈ dom)
include h hq

/-- The frames have the same coordinates. -/
theorem coordinateFrame_eq : coordinateFrame τ φ' q = coordinateFrame σ φ q :=
  funext fun i ↦ h.right.injective_fibreDeriv q hq
    (LeftInverse.injective projLinear_inclLinear <| by
      rw [h.right.fibreDeriv_frame hq, h.frame q hq i, h.right.coordinateValue_eq hq])

/-- The derivative of the times is the same. -/
theorem fibreDeriv_snd (v : Coord n) : (fibreDeriv φ' q v).2 = (fibreDeriv φ q v).2 := by
  have h₁ := ((h.right.smooth.hasFDerivAt hq).snd).congr_of_eventuallyEq
    (f₁ := fun x ↦ (φ (x, q.2)).2) (eventually_of_mem
      ((h.left.isOpen.preimage (Continuous.prodMk_left q.2)).mem_nhds hq)
      fun x hx ↦ (h.time (x, q.2) hx).symm)
  exact DFunLike.congr_fun (h₁.unique (h.left.smooth.hasFDerivAt hq).snd) v

/-- A vector of the frame in one family is one in the other. -/
theorem eq_coordinateFrame {x : τ.family.total} (hx : inclPoint M (φ' q, q.2) = x.1)
    {B : Fin n → Coord n} (hB : ∀ i, inclLinear n M (fibreDeriv φ' q (B i)) = (value τ x).1 i) :
    (value τ x).2 = (value σ ⟨_, (h.left.mem_inter hq).2⟩).2 ∧
      B = coordinateFrame σ φ q := by
  obtain rfl : x = ⟨_, (h.right.mem_inter hq).2⟩ := Subtype.ext hx.symm
  refine ⟨?_, ?_⟩
  · rw [← h.right.coordinateValue_eq hq, ← h.left.coordinateValue_eq hq]
    exact h.label q hq
  · rw [← h.coordinateFrame_eq hq]
    exact funext fun i ↦ h.right.injective_fibreDeriv q hq
      (LeftInverse.injective projLinear_inclLinear <|
        (hB i).trans (h.right.fibreDeriv_frame hq i).symm)

end IsRepositioned

section Labelled

variable {P : Type*} [TopologicalSpace P] [T2Space P] {A : Patches P n m} {D : MovingGrid P k}
  {G : Fin A.num → Coord n × P → Fin M → ℝ}

/-- **Labelled patches at other positions give repositioned families**, when all patches have one
map and one map of positions. -/
theorem isRepositioned_labelled (hA : A.IsPlaced D) (hA' : (reposition A M G).IsPlaced D)
    {tag : Fin A.num → Coord n × P → Fin n → Coord n} (ha : ∀ i, ContinuousOn (tag i) (A.dom i))
    (g : C(Canon.TopologicalSimplex a.len, P))
    {φ : Coord n × P → (Fin A.coords → ℝ) × Coord n} (hφ : ∀ i, A.param i = φ)
    {ψ : Coord n × P → Fin M → ℝ} (hψ : ∀ i, G i = ψ) :
    IsRepositioned (labelled hA ha g) (labelled (A := reposition A M G) hA' ha g)
      {q | (q.1, g q.2) ∈ ⋃ i, A.dom i} (fun q ↦ φ (q.1, g q.2))
      (fun q ↦ (ψ (q.1, g q.2), (φ (q.1, g q.2)).2)) := by
  have hφ' : ∀ i, (reposition A M G).param i = fun q ↦ (ψ q, (φ q).2) := fun i ↦
    funext fun q ↦ Prod.ext (congrFun (hψ i) q) (congrArg Prod.snd (congrFun (hφ i) q) : _)
  have hl := isPatchOf_labelled_common hA ha g hφ
  have hr := isPatchOf_labelled_common (A := reposition A M G) hA' ha g hφ'
  refine
    { left := hl
      right := hr
      intervals := rfl
      time := fun _ _ ↦ rfl
      frame := fun q hq l ↦ ?_
      label := fun q hq ↦ ?_ }
  all_goals
    obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    have hv := value_labelled hA ha g ⟨_, (hl.mem_inter hq).2⟩ (i := i) (u := q.1)
      (by simpa [inclPoint_eq] using hi) (by simp [inclPoint_eq, Patches.point, hφ])
    have hv' := value_labelled (A := reposition A M G) hA' ha g ⟨_, (hr.mem_inter hq).2⟩ (i := i)
      (u := q.1) (by simpa [inclPoint_eq] using hi)
      (by simp [inclPoint_eq, Patches.point, Patches.time, hψ, hφ])
    have hs : ∀ (N : ℕ) (z : ((Fin N → ℝ) × Coord n) × Canon.TopologicalSimplex a.len),
        (inclPoint N z).2 = z.2 := fun N z ↦ by rw [inclPoint_eq]
    simp only [hs] at hv hv'
  · have e : coordinateFrame (labelled hA ha g) (fun q ↦ φ (q.1, g q.2)) q l =
        A.frame i (q.1, g q.2) l := hl.injective_fibreDeriv q hq <|
      LeftInverse.injective projLinear_inclLinear <| by
        rw [hl.fibreDeriv_frame hq, hv, Patches.deriv, hφ]
        rfl
    rw [e, hr.coordinateValue_eq hq, hv', Patches.deriv, hφ']
    rfl
  · rw [hr.coordinateValue_eq hq, hv', hl.coordinateValue_eq hq, hv]

variable {P' : Type*} [TopologicalSpace P'] [T2Space P'] {M' : ℕ} {A' : Patches P' n m}
  {D' : MovingGrid P' k} {G' : Fin A'.num → Coord n × P' → Fin M' → ℝ}

/-- **Repositioned families are equal** when the families are and the new positions agree at
common points. -/
theorem labelled_reposition_eq (hA : A.IsPlaced D) (hA' : A'.IsPlaced D')
    (hB : (reposition A M G).IsPlaced D) (hB' : (reposition A' M' G').IsPlaced D')
    {tag : Fin A.num → Coord n × P → Fin n → Coord n} (ha : ∀ i, ContinuousOn (tag i) (A.dom i))
    {tag' : Fin A'.num → Coord n × P' → Fin n → Coord n}
    (ha' : ∀ i, ContinuousOn (tag' i) (A'.dom i))
    {g : C(Canon.TopologicalSimplex a.len, P)} {g' : C(Canon.TopologicalSimplex a.len, P')}
    (e : labelled hA ha g = labelled hA' ha' g')
    {φ : Coord n × P → (Fin A.coords → ℝ) × Coord n} (hφ : ∀ i, A.param i = φ)
    {φ' : Coord n × P' → (Fin A'.coords → ℝ) × Coord n} (hφ' : ∀ i, A'.param i = φ')
    {ψ : Coord n × P → Fin M → ℝ} (hψ : ∀ i, G i = ψ)
    {ψ' : Coord n × P' → Fin M' → ℝ} (hψ' : ∀ i, G' i = ψ')
    (hpos : ∀ u u' s, (u, g s) ∈ ⋃ i, A.dom i → (u', g' s) ∈ ⋃ i, A'.dom i →
      inclLinear n A'.coords (φ' (u', g' s)) = inclLinear n A.coords (φ (u, g s)) →
        inclLinear n M' (ψ' (u', g' s), 0) = inclLinear n M (ψ (u, g s), 0)) :
    labelled (A := reposition A M G) hB ha g = labelled (A := reposition A' M' G') hB' ha' g' := by
  have hl := isPatchOf_labelled_common hA ha g hφ
  have hl' : IsPatchOf (labelled hA ha g).family.total univ _ _ :=
    e.symm ▸ isPatchOf_labelled_common hA' ha' g' hφ'
  -- over common points the new points agree
  have hpoint : ∀ {u u' : Coord n} {s} {i : Fin A.num} {i' : Fin A'.num}, (u, g s) ∈ A.dom i →
      (u', g' s) ∈ A'.dom i' → A'.point i' (u', g' s) = A.point i (u, g s) →
        (reposition A' M' G').point i' (u', g' s) = (reposition A M G).point i (u, g s) :=
    fun {u u' s i i'} hu hu' he ↦ by
      simp only [Patches.point, hφ, hφ'] at he
      have h := hpos u u' s (mem_iUnion.2 ⟨i, hu⟩) (mem_iUnion.2 ⟨i', hu'⟩) he
      simp only [Patches.point, Patches.time, hψ, hψ', hφ, hφ']
      exact Prod.ext (funext fun r ↦ by
        simpa [CobordismGeneral.Sites.inclLinear_fst] using congrFun (congrArg Prod.fst h) r)
        (congrArg Prod.snd he :)
  refine CobordismGeneral.Sites.eq_labelled (A := reposition A' M' G') hB' ha' g'
    (show (labelled hA ha g).family.intervals = _ by rw [e]; rfl)
    (fun β ↦ Set.ext fun x ↦ ?_) fun i' u' x hu' he' ↦ ?_
  · refine ((reposition A M G).mem_piece_iff g (fun i ↦ A.label i = β) x).trans
      (Iff.trans ?_ ((reposition A' M' G').mem_piece_iff g' (fun i ↦ A'.label i = β) x).symm)
    have hpart : A.piece g (fun i ↦ A.label i = β) = A'.piece g' fun i ↦ A'.label i = β :=
      congrArg (fun σ ↦ σ.family.part β) e
    constructor
    · rintro ⟨i, u, hi, hu, he⟩
      obtain ⟨i', u', hi', hu', he'⟩ := (A'.mem_piece_iff g' (fun i ↦ A'.label i = β)
        (A.point i (u, g x.2), x.2)).1 (hpart ▸ (A.mem_piece_iff g _ _).2 ⟨i, u, hi, hu, rfl⟩)
      exact ⟨i', u', hi', hu', (hpoint hu hu' he').trans he⟩
    · rintro ⟨i', u', hi', hu', he'⟩
      obtain ⟨i, u, hi, hu, he⟩ := (A.mem_piece_iff g (fun i ↦ A.label i = β)
        (A'.point i' (u', g' x.2), x.2)).1
          (hpart.symm ▸ (A'.mem_piece_iff g' _ _).2 ⟨i', u', hi', hu', rfl⟩)
      exact ⟨i, u, hi, hu, (hpoint hu hu' he.symm).symm.trans he'⟩
  obtain ⟨i, u, hu, he⟩ := (hB.mem_total_family_iff g x).1 x.2
  -- the coordinates over one point of the old family
  have hmem' : ((A.point i (u, g x.1.2), x.1.2) : Point n a.len) ∈
      (labelled hA' ha' g').family.total :=
    e ▸ (hA.mem_total_family_iff g _).2 ⟨i, u, hu, rfl⟩
  obtain ⟨i₁, u₁, hu₁, he₁⟩ := (hA'.mem_total_family_iff g' _).1 hmem'
  obtain ⟨rfl, rfl⟩ := hB'.inj hu₁ hu' (LeftInverse.injective projLinear_inclLinear
    ((hpoint hu hu₁ he₁).trans (he.trans he'.symm)))
  have hval : ∀ (σ σ' : StructuredFamily (fieldStructure (labelType n)) m k a), σ = σ' →
      ∀ z hz hz', Opens.value σ' ⟨z, hz'⟩ = Opens.value σ ⟨z, hz⟩ := by
    rintro _ _ rfl _ _ _
    rfl
  have hmem : ((A.point i (u, g x.1.2), x.1.2) : Point n a.len) ∈
      (labelled hA ha g).family.total := (hA.mem_total_family_iff g _).2 ⟨i, u, hu, rfl⟩
  have hold := (value_labelled hA' ha' g' ⟨_, hmem'⟩ hu' he₁).symm.trans
    ((hval _ _ e _ hmem hmem').trans (value_labelled hA ha g ⟨_, hmem⟩ hu rfl))
  rw [value_labelled (A := reposition A M G) hB ha g x hu he]
  refine Prod.ext (funext fun l ↦ ?_) (congrArg Prod.snd hold).symm
  have h₀ : inclPoint A'.coords (φ' (u₁, g' x.1.2), x.1.2) =
      inclPoint A.coords (φ (u, g x.1.2), x.1.2) := by
    simp only [inclPoint_eq, ← hφ i, ← hφ' i₁]
    exact Prod.ext he₁ rfl
  obtain ⟨T, hT, hTu, hTev⟩ := IsPatchOf.exists_transition hl' hl
    (mem_iUnion.2 ⟨i, hu⟩) (mem_iUnion.2 ⟨i₁, hu'⟩) h₀
  have hnear : ∀ᶠ v in 𝓝 u, (v, g x.1.2) ∈ A.dom i ∧ (T v, g' x.1.2) ∈ A'.dom i₁ :=
    ((Continuous.prodMk_left (g x.1.2)).continuousAt.eventually
      ((hA.isOpen i).mem_nhds hu)).and ((hT.continuousAt.prodMk continuousAt_const).eventually
        ((hA'.isOpen i₁).mem_nhds (show (T u, g' x.1.2) ∈ A'.dom i₁ by rw [hTu]; exact hu')))
  have hTd := (hT.differentiableAt (by simp)).hasFDerivAt
  have hframe : A'.frame i₁ (u₁, g' x.1.2) l = fderiv ℝ T u (A.frame i (u, g x.1.2) l) := by
    refine hA'.injective_deriv hu' (LeftInverse.injective projLinear_inclLinear ?_)
    refine (congrFun (congrArg Prod.fst hold) l).trans ?_
    exact inclLinear_congr_of_hasFDerivAt ((hA.smooth i).hasFDerivAt (q := (u, g x.1.2)) hu)
      (HasFDerivAt.comp (g := fun y ↦ A'.param i₁ (y, g' x.1.2)) u
        (by rw [hTu]; exact (hA'.smooth i₁).hasFDerivAt (q := (u₁, g' x.1.2)) hu') hTd)
      (hTev.mono fun v hv ↦ by
        simpa [inclPoint_eq, hφ, hφ'] using hv.2.symm) _
  show inclLinear n M _ = inclLinear n M' _
  rw [hframe]
  exact inclLinear_congr_of_hasFDerivAt
    ((hB.smooth i).hasFDerivAt (q := (u, g x.1.2)) hu)
    (HasFDerivAt.comp (g := fun y ↦ (reposition A' M' G').param i₁ (y, g' x.1.2)) u
      (by rw [hTu]; exact (hB'.smooth i₁).hasFDerivAt (q := (u₁, g' x.1.2)) hu') hTd)
    ((hnear.and hTev).mono fun v hv ↦ (hpoint hv.1.1 hv.1.2 (by
      simpa [inclPoint_eq, hφ, hφ', Patches.point] using hv.2.2)).symm) _

end Labelled

section Birth

variable {j : ℕ} {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)} {Q : CriticalData (j + 2) → Prop}
  {σ τ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a} (C : BirthChart p Q σ)
  {φ' : Coord (j + 2) × Canon.TopologicalSimplex a.len → (Fin M → ℝ) × Coord (j + 2)}
  (h : IsRepositioned σ τ C.dom C.map φ')
include h

/-- **The chart of a family with other positions.** -/
def IsRepositioned.birthChart : BirthChart p Q τ where
  size := M
  dom := C.dom
  map := φ'
  func := C.func
  shift := C.shift
  form :=
    { C.form with
      isPatch := h.right
      last := fun q hq ↦ (congrFun (h.time q hq) _).trans (C.form.last q hq)
      row := fun q hq i hi ↦ (congrFun (h.time q hq) _).trans (C.form.row q hq i hi)
      data := fun q hq hax x hx B hB c hc ↦ by
        obtain ⟨hlabel, rfl⟩ := h.eq_coordinateFrame hq hx hB
        rw [hlabel, show (ContinuousLinearMap.snd ℝ (Fin M → ℝ) (Coord (j + 1 + 1))).comp
            (fibreDeriv φ' q) = (ContinuousLinearMap.snd ℝ (Fin C.size → ℝ)
              (Coord (j + 1 + 1))).comp (fibreDeriv C.map q) from
          ContinuousLinearMap.ext fun v ↦ h.fibreDeriv_snd hq v]
        exact C.form.data q hq hax _ rfl _ (C.isPatch.fibreDeriv_frame hq) c hc }
  star := by rw [h.intervals]; exact C.star

/-- The moved birth chart has the same profile. -/
@[simp]
theorem IsRepositioned.profile_birthChart : (h.birthChart C).profile = C.profile := rfl

/-- The moved birth chart has the same folds. -/
@[simp]
theorem IsRepositioned.foldSet_birthChart (s : Canon.TopologicalSimplex a.len) :
    (h.birthChart C).foldSet s = C.foldSet s := rfl

/-- The data at the critical points are the same. -/
theorem IsRepositioned.hasCriticalPointsIn {Q' : CriticalData (j + 2) → Prop}
    (hQ : IsKernelDetermined Q') (hσ : HasCriticalPointsIn Q' σ) : HasCriticalPointsIn Q' τ := by
  intro x
  obtain ⟨q, hq, hx⟩ := (h.birthChart C).exists_eq x
  refine ((h.birthChart C).isPatch.isCriticalIn_iff_axisJet (h.birthChart C).smooth
    (h.birthChart C).axis (h.birthChart C).time_last hq hx hQ).2 fun hax hd ↦ ?_
  have hC := (C.isPatch.isCriticalIn_iff_axisJet C.smooth C.axis C.time_last hq
    (x := ⟨_, (C.isPatch.mem_inter hq).2⟩) rfl hQ).1 (hσ _) hax hd
  obtain rfl : x = ⟨_, (h.right.mem_inter hq).2⟩ := Subtype.ext hx.symm
  change Q' (CobordismGeneral.ofJet (CobordismGeneral.Generation.axisJet _ p (q.1 p)
    ((ContinuousLinearMap.snd ℝ (Fin M → ℝ) (Coord (j + 1 + 1))).comp (fibreDeriv φ' q))
    (coordinateFrame τ φ' q) _ _))
  rw [h.coordinateFrame_eq hq, (h.eq_coordinateFrame hq rfl fun i ↦
      h.right.fibreDeriv_frame hq i).1,
    show (ContinuousLinearMap.snd ℝ (Fin M → ℝ) (Coord (j + 1 + 1))).comp (fibreDeriv φ' q) =
        (ContinuousLinearMap.snd ℝ (Fin C.size → ℝ) (Coord (j + 1 + 1))).comp
          (fibreDeriv C.map q) from
      ContinuousLinearMap.ext fun v ↦ h.fibreDeriv_snd hq v]
  exact hC

/-- **The conditions of the star part**: a chart and slopes at the births. -/
theorem IsRepositioned.starData
    (hσ : HasCriticalPointsIn (fun J : CriticalData (j + 1 + 1) ↦
      J.IsAllowed ((p : ℕ) + 1) ∧ J.IsBirthSlope (p : ℕ)) σ) :
    Nonempty (BirthChart p Q τ) ∧ HasCriticalPointsIn (fun J : CriticalData (j + 1 + 1) ↦
      J.IsAllowed ((p : ℕ) + 1) ∧ J.IsBirthSlope (p : ℕ)) τ :=
  ⟨⟨h.birthChart C⟩, h.hasCriticalPointsIn C
    ((CobordismGeneral.Generation.isOpenCondition_isAllowed _).isKernelDetermined.and
      (CobordismGeneral.Generation.isKernelDetermined_isBirthSlope _)) hσ⟩

end Birth

end CobordismProgram.Transfer
