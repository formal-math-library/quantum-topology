import Canon.CobordismLow.Structured.Proofs.Generic.Thinning
import Canon.CobordismLow.Structured.Proofs.Stage.Piece
import Canon.CobordismLow.Structured.Proofs.Tower.RobustKan
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Surfaces without maxima and surfaces reaching their upper cuts

The last time of a surface has no maximum in a weak sense when every point lies on a smooth curve
of the member along which the second derivative of the last time is positive there.  The reversal
of time turns the surfaces whose components meet their source into those whose components, between
any two cuts in each direction, meet the upper cut of the last direction.  Both conditions cut out
classes of bordisms with fields of any kind, decided at single parameters.

## Main definitions

* `CobordismProgram.Noncompact.cell`: the part with a label over a parameter and between cuts.
* `CobordismProgram.Noncompact.IsUpper`, `upperSub`: all components of cells meet the upper cut.
* `CobordismProgram.Noncompact.IsRisingAt`, `IsRising`, `risingSub`: no maxima in the weak sense.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (fieldBord fieldBord_map_apply)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Noncompact

variable {m m' l : ℕ} {k k' : Fin 2 → ℕ} {a b : SimplexCategory} {D : FieldType 2}

/-- The part with a label of a family at a parameter, over the open box between the cuts with two
indices in each direction. -/
def cell (σ : BordismFamily 2 m k l) (β : Fin m) (s : TopologicalSimplex l)
    (lo hi : ∀ i, Fin (k i + 1)) : Set (Ambient 2) :=
  {x | (x, s) ∈ σ.part β ∧
    ∀ i, x.2 i ∈ Ioo ((σ.intervals i).lo (lo i) s) ((σ.intervals i).hi (hi i) s)}

/-- Each component of each cell has a point in or above the upper interval of the last
direction. -/
def IsUpper (σ : BordismFamily 2 m k l) : Prop :=
  ∀ (β : Fin m) (s : TopologicalSimplex l) (lo hi : ∀ i, Fin (k i + 1)), (∀ i, lo i ≤ hi i) →
    ∀ x ∈ cell σ β s lo hi, ∃ y ∈ connectedComponentIn (cell σ β s lo hi) x,
      (σ.intervals 1).lo (hi 1) s ≤ y.2 1

/-- Reindexing keeps the families whose components meet the upper cuts. -/
theorem IsUpper.reindex {σ : BordismFamily 2 m k b.len} (h : IsUpper σ)
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    IsUpper (σ.reindex φ g f) := by
  rintro β' s lo hi hle x ⟨⟨-, β, hφ, hx⟩, hbox⟩
  obtain ⟨y, hy, hy'⟩ := h β (TopologicalSimplex.map f s) (fun i ↦ g i (lo i))
    (fun i ↦ g i (hi i)) (fun i ↦ (g i).monotone (hle i)) x ⟨hx, hbox⟩
  refine ⟨y, connectedComponentIn_mono x ?_ hy, hy'⟩
  exact fun z hz ↦ ⟨⟨fun i ↦
    ⟨((σ.intervals i).monotone_lo _ ((g i).monotone (Fin.zero_le _))).trans_lt (hz.2 i).1,
      (hz.2 i).2.trans_le ((σ.intervals i).monotone_hi _ ((g i).monotone (Fin.le_last _)))⟩,
    β, hφ, hz.1⟩, hz.2⟩

/-- Upper cuts are met if they are in each member at a single parameter. -/
theorem isUpper_iff_atParam (σ : StructuredFamily (fieldStructure D) m k a) :
    IsUpper σ.family ↔ ∀ s, IsUpper (atParam σ s).family :=
  ⟨fun h s β _ lo hi hle x hx ↦ h β s lo hi hle x hx,
    fun h β s lo hi hle x hx ↦ h s β (stdSimplex.vertex 0) lo hi hle x hx⟩

variable (D) in
/-- The bordisms with fields whose components of cells meet the upper cuts. -/
def upperSub : Local.Sub (fieldBord D) :=
  Local.Sub.ofMem
    (fun {_ _} σ ↦ IsUpper (StructuredFamily.family
      (σ : StructuredFamily (fieldStructure D) _ _ _)))
    (fun f _ h ↦ h.reindex some (fun _ ↦ OrderHom.id) f.unop)
    fun _ _ σ h ↦ by
      rw [fieldBord_map_apply]
      exact h.reindex _ _ _

/-- Some smooth curve in a set through a point gives the last time a positive second derivative
there. -/
def IsRisingAt (S : Set (Ambient 2)) (x : Ambient 2) : Prop :=
  ∃ γ : ℝ → Ambient 2, γ 0 = x ∧ (∀ᶠ r in 𝓝 0, γ r ∈ S) ∧
    (∀ j, ContDiffAt ℝ ∞ (fun r ↦ (γ r).1 j) 0) ∧ ContDiffAt ℝ ∞ (fun r ↦ (γ r).2) 0 ∧
    0 < iteratedDeriv 2 (fun r ↦ (γ r).2 1) 0

/-- A set which contains another one near a point rises there with it. -/
theorem IsRisingAt.mono {S T : Set (Ambient 2)} {x : Ambient 2} (h : IsRisingAt S x)
    (hST : ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ T) : IsRisingAt T x := by
  obtain ⟨γ, hγ0, hS, h₁, h₂, h₃⟩ := h
  have hγ : ContinuousAt γ 0 :=
    (continuousAt_pi.2 fun j ↦ (h₁ j).continuousAt).prodMk h₂.continuousAt
  refine ⟨γ, hγ0, ?_, h₁, h₂, h₃⟩
  filter_upwards [hS, hγ.eventually (hγ0 ▸ hST)] with r hr hT using hT hr

/-- Every point of every member rises. -/
def IsRising (σ : BordismFamily 2 m k l) : Prop :=
  ∀ p ∈ σ.total, IsRisingAt (fibre σ.total p.2) p.1

/-- Pieces of rising families are rising. -/
theorem IsRising.piece {i : ℕ} {σ : StructuredFamily (fieldStructure D) m k a}
    {τ : StructuredFamily (fieldStructure D) m' k' b}
    {c : C(TopologicalSimplex b.len, TopologicalSimplex a.len)} (h : IsRising σ.family)
    (hτ : Stage.IsPiece i σ τ c) : IsRising τ.family := fun p hp ↦
  (h (p.1, c p.2) (hτ.mem_total p hp)).mono
    ((continuous_id.prodMk continuous_const).continuousAt.eventually (hτ.eventually p hp))

/-- A family rises if its member at each parameter does. -/
theorem isRising_iff_atParam (σ : StructuredFamily (fieldStructure D) m k a) :
    IsRising σ.family ↔ ∀ s, IsRising (atParam σ s).family := by
  refine ⟨fun h s ↦ h.piece (Stage.isPiece_pullField 0 σ (ContinuousMap.const _ s)),
    fun h p hp ↦ ?_⟩
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
  refine (h p.2 (p.1, stdSimplex.vertex 0) (mem_iUnion.2 ⟨β, hβ⟩)).mono
    (Eventually.of_forall fun y hy ↦ ?_)
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 hy
  exact mem_iUnion.2 ⟨γ, hγ⟩

variable (D) in
/-- The bordisms with fields all of whose points rise. -/
def risingSub : Local.Sub (fieldBord D) :=
  Local.Sub.ofMem
    (fun {_ _} σ ↦ IsRising (StructuredFamily.family
      (σ : StructuredFamily (fieldStructure D) _ _ _)))
    (fun f σ h ↦ h.piece (Stage.isPiece_simplicial 0 f σ))
    fun f _ σ h ↦ h.piece (Stage.isPiece_map 0 f σ)

/-- Membership in the class of the upper cuts is decided at each parameter. -/
theorem mem_upperSub_iff {d : Local.Index 2} {l : ℕ} (x : ((fieldBord D).obj d) _⦋l⦌) :
    (upperSub D).Mem x ↔ ∀ s : TopologicalSimplex l, (upperSub D).Mem
      ((Stage.fieldPullbacks D).pull (ContinuousMap.const (TopologicalSimplex 0) s) x) :=
  isUpper_iff_atParam (a := ⦋l⦌) _

/-- Membership in the rising class is decided at each parameter. -/
theorem mem_risingSub_iff {d : Local.Index 2} {l : ℕ} (x : ((fieldBord D).obj d) _⦋l⦌) :
    (risingSub D).Mem x ↔ ∀ s : TopologicalSimplex l, (risingSub D).Mem
      ((Stage.fieldPullbacks D).pull (ContinuousMap.const (TopologicalSimplex 0) s) x) :=
  isRising_iff_atParam (a := ⦋l⦌) _

end CobordismProgram.Noncompact
