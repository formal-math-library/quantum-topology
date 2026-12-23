import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace EmptyDisk

section Gen
variable {A : Type} [AddCommGroup A] {X : Type} [TopologicalSpace X]

/-- on an empty space there is exactly one cocycle -/
def uniqueCoc [IsEmpty X] : Unique (Coc A X) where
  default := 0
  uniq _ := coc_ext fun x _ _ => (IsEmpty.false x).elim

/-- on a simply connected space every cocycle is a coboundary -/
lemma eq_cob [SimplyConnectedSpace X] (x₀ : X) (ρ : Coc A X) :
    ρ = cob (fun x => ev ρ (PathConnectedSpace.somePath x₀ x)) := by
  refine coc_ext fun x y γ => ?_
  rw [ev_cob, eq_sub_iff_add_eq, add_comm, ← ev_trans]
  exact (ev_homotopic ρ (SimplyConnectedSpace.paths_homotopic _ _)).symm

lemma cob_const (a : A) : cob (fun _ : X => a) = 0 :=
  coc_ext fun _ _ γ => by rw [ev_cob, sub_self]; rfl

end Gen

omit [NeZero n] in
lemma hol_cob (Y : ExtendedSurface) (i : Y.boundaryIndex) (g : Y.carrier → ZMod n) :
    hol Y i (cob g) = 0 := by
  rw [hol, pull_cob, ev_cob, sub_self]

lemma chi_zero_left (a : ZMod n) : chi n 0 a = 1 := by simp [chi]

end EmptyDisk

open DijkgraafWitten.EmptyDisk

theorem emptyDim : EmptyDim n := by
  intro Y hY
  let _ := uniqueCoc (A := ZMod n) (X := Y.toExtendedSurface.carrier)
  have : IsEmpty Y.toExtendedSurface.boundaryIndex :=
    ⟨fun i => isEmptyElim (bp Y.toExtendedSurface i)⟩
  have htop : Vsp n Y = ⊤ := by
    refine eq_top_iff.2 fun φ _ => ?_
    refine ⟨fun ρ g => ?_, fun _ i => isEmptyElim i⟩
    rw [wt, finprod_of_isEmpty, one_mul, Subsingleton.elim (ρ + cob g) ρ]
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_unique]

namespace EmptyDisk

section Disk
variable {n}
variable (Y : LES n) (i : Y.toExtendedSurface.boundaryIndex)

omit [NeZero n] in
/-- a disk is contractible -/
lemma disk_contr (hY : Y.toExtendedSurface.IsDisk) :
    ContractibleSpace Y.toExtendedSurface.carrier := by
  obtain ⟨e, -⟩ := hY
  have : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  exact e.contractibleSpace

/-- the boundary index of a disk has one element -/
def diskUnique (hY : Y.toExtendedSurface.IsDisk) :
    Unique Y.toExtendedSurface.boundaryIndex where
  default := i
  uniq j := (hY.choose_spec.choose_spec.1 j).trans (hY.choose_spec.choose_spec.1 i).symm

lemma wt_disk (hY : Y.toExtendedSurface.IsDisk) (g : Y.toExtendedSurface.carrier → ZMod n) :
    wt n Y g = chi n (Y.label i).2 (g (bp Y.toExtendedSurface i)) := by
  let _ := diskUnique Y i hY
  exact finprod_unique _

/-- on a disk an element of V is determined by its value at the trivial bundle -/
lemma disk_apply (hY : Y.toExtendedSurface.IsDisk) {φ} (hφ : φ ∈ Vsp n Y)
    (ρ : Coc (ZMod n) Y.toExtendedSurface.carrier) :
    ∃ g, φ ρ = wt n Y g * φ 0 := by
  have := disk_contr Y hY
  obtain ⟨x₀⟩ := (inferInstance : Nonempty Y.toExtendedSurface.carrier)
  refine ⟨fun x => ev ρ (PathConnectedSpace.somePath x₀ x), ?_⟩
  rw [← hφ.equiv, zero_add, ← eq_cob x₀ ρ]

lemma disk_one (hY : Y.toExtendedSurface.IsDisk) (hl : Y.label i = one) :
    Module.finrank ℂ (Vsp n Y) = 1 := by
  have h2 : (Y.label i).2 = 0 := by rw [hl]; rfl
  have h1 : (Y.label i).1 = 0 := by rw [hl]; rfl
  have hc : ∀ ρ j, hol Y.toExtendedSurface j ρ = (Y.label j).1 := by
    intro ρ j
    have := disk_contr Y hY
    obtain rfl : j = i := (diskUnique Y i hY).uniq j
    rw [h1, eq_cob (bp Y.toExtendedSurface j) ρ, hol_cob]
  have hone : (fun _ => (1 : ℂ)) ∈ Vsp n Y :=
    ⟨fun ρ g => by rw [wt_disk Y i hY, h2, chi_zero_left, one_mul],
      fun ρ j h => (h (hc ρ j)).elim⟩
  let f : Vsp n Y →ₗ[ℂ] ℂ :=
    { toFun := fun φ => φ.1 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Bijective f := by
    refine ⟨fun φ ψ h => Subtype.ext (funext fun ρ => ?_), fun c => ⟨c • ⟨_, hone⟩, ?_⟩⟩
    · obtain ⟨g, hg⟩ := disk_apply Y hY φ.2 ρ
      obtain ⟨g', hg'⟩ := disk_apply Y hY ψ.2 ρ
      rw [hg, hg', wt_disk Y i hY, wt_disk Y i hY, h2, chi_zero_left, chi_zero_left]
      exact congrArg (1 * ·) h
    · show c * 1 = c
      rw [mul_one]
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_self]

lemma disk_ne_one (hY : Y.toExtendedSurface.IsDisk) (hl : Y.label i ≠ one) :
    Module.finrank ℂ (Vsp n Y) = 0 := by
  have := disk_contr Y hY
  have hz : Vsp n Y = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun φ hφ => funext fun ρ => ?_
    by_cases h1 : (Y.label i).1 = 0
    · have h2 : (Y.label i).2 ≠ 0 := fun h2 => hl (Prod.ext h1 h2)
      obtain ⟨a, ha⟩ := chi_ne_one n h2
      have h := hφ.equiv ρ (fun _ => a)
      rw [cob_const, add_zero, wt_disk Y i hY] at h
      have : (1 - chi n (Y.label i).2 a) * φ ρ = 0 := by rw [sub_mul, ← h]; ring
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm ha))
    · refine hφ.supp ρ i ?_
      rw [eq_cob (bp Y.toExtendedSurface i) ρ, hol_cob]
      exact Ne.symm h1
  rw [hz, finrank_bot]

end Disk

end EmptyDisk

namespace EmptyDisk
/-- SurfTop is not used: hol of a coboundary vanishes for any paramC -/
theorem diskDim (_h1 : SurfTop) : DiskDim n := fun Y hY i =>
  ⟨disk_one Y i hY, disk_ne_one Y i hY⟩

end EmptyDisk

end DijkgraafWitten
