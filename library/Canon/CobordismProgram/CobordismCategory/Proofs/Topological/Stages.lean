import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.Stabilise
import Canon.CobordismProgram.CobordismCategory.Proofs.Stages.Colimits
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Collars
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.MemberGraph

/-!
# Families of long manifolds with cuts along stabilisation

Adding a last coordinate maps the smooth, the continuous and the straight families of long manifolds
with cuts in `ℝ^(N+1)` to those in `ℝ^(N+2)`.  At each stage the smooth families with smooth cuts
and the straight families model all continuous families.

## Main definitions

* `CobordismProgram.Topological.smoothSeq θ n`, `CobordismProgram.Topological.continuousSeq θ p`,
  `CobordismProgram.Topological.straightSeq θ p`: the families with cuts along stabilisation.

## Main results

* `CobordismProgram.Topological.isWeakEquivalence_smoothToContinuous`
* `CobordismProgram.Topological.isWeakEquivalence_straightToContinuous`
-/

open CategoryTheory Limits Set CobordismProgram.Submanifolds CobordismProgram.CutsResolution
open CobordismProgram.Stages

noncomputable section

namespace CobordismProgram.Topological

variable {N d p q : ℕ} {P : Type} [TopologicalSpace P]

section

variable {D : FieldKind (EuclideanSpace ℝ (Fin (N + 1)))}

end

variable {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

/-- Adding a last coordinate keeps invariance in time. -/
theorem stabilise_add_single {μ : Member (kind θ (N + 1))} {e : EuclideanSpace ℝ (Fin (N + 1 + 1))}
    {c : ℝ} (h : μ (projSucc (N + 1) e + EuclideanSpace.single 0 c) = μ (projSucc (N + 1) e)) :
    stabilise θ (N + 1) μ (e + EuclideanSpace.single 0 c) = stabilise θ (N + 1) μ e := by
  have h₁ : inclSucc (N + 1) (EuclideanSpace.single 0 c) = EuclideanSpace.single 0 c := by
    ext i
    induction i using Fin.lastCases with
    | last => rw [inclSucc_last, PiLp.single_apply, if_neg (Fin.last_pos).ne']
    | cast i =>
      simp only [inclSucc_castSucc, PiLp.single_apply, Fin.castSucc_eq_zero_iff]
  have h₂ : projSucc (N + 1) (e + EuclideanSpace.single 0 c) =
      projSucc (N + 1) e + EuclideanSpace.single 0 c := by
    rw [map_add, ← h₁, projSucc_inclSucc]
  by_cases he : inclSucc (N + 1) (projSucc (N + 1) e) = e <;>
    simp [stabilise, pushMember, h₂, h₁, h, he]

variable {v : P → (Fin (p + 1) → ℝ) × Member (kind θ (N + 1))}

/-- Adding a last coordinate keeps families with cuts. -/
theorem isMember_cuts_stabilise
    (hv : (cutsClass (confinedClass (kind θ (N + 1)) d 1) HasRegularLevel p).IsMember v) :
    (cutsClass (confinedClass (kind θ (N + 1 + 1)) d 1) HasRegularLevel p).IsMember
      fun s ↦ ((v s).1, stabilise θ (N + 1) (v s).2) :=
  ⟨hv.1, hv.2.1, fun s ↦ ⟨(hv.2.2.1 s).1, fun i ↦ ((hv.2.2.1 s).2 i).stabilise⟩,
    isFamily_stabilise θ hv.2.2.2.1, hv.2.2.2.2.pushMember⟩

/-- Adding a last coordinate keeps straight families. -/
theorem isMember_straight_stabilise (hv : (straightClass (kind θ (N + 1)) d p).IsMember v) :
    (straightClass (kind θ (N + 1 + 1)) d p).IsMember
      fun s ↦ ((v s).1, stabilise θ (N + 1) (v s).2) :=
  ⟨⟨isMember_cuts_stabilise hv.1.1, fun s₀ ↦ by
    obtain ⟨ε, hε, h⟩ := hv.1.2 s₀
    exact ⟨ε, hε, h.mono fun s hs i e c h₁ h₂ ↦ stabilise_add_single (hs i _ c h₁ h₂)⟩⟩,
    fun s _ c h ↦ stabilise_add_single (hv.2 s _ c h)⟩

variable (θ)

/-- The smooth families with smooth cuts along stabilisation. -/
def smoothSeq (n : SimplexCategoryᵒᵖ) : ℕ ⥤ SSet.{0} :=
  Functor.ofSequence (X := fun N ↦ (smoothCuts (kind θ (N + 1)) d).obj n) fun N ↦
    (stabiliseCuts θ N).app n

/-- The continuous families with cuts along stabilisation. -/
def continuousSeq (p : ℕ) : ℕ ⥤ SSet.{0} :=
  Functor.ofSequence fun N ↦
    (cutsClass (confinedClass (kind θ (N + 1)) d 1) HasRegularLevel p).pushHom
      (cutsClass (confinedClass (kind θ (N + 1 + 1)) d 1) HasRegularLevel p)
        (fun x ↦ (x.1, stabilise θ (N + 1) x.2)) fun _ h ↦ isMember_cuts_stabilise h

/-- The families straight beyond the outer cuts along stabilisation. -/
def straightSeq (p : ℕ) : ℕ ⥤ SSet.{0} :=
  Functor.ofSequence fun N ↦ (straightClass (kind θ (N + 1)) d p).pushHom
    (straightClass (kind θ (N + 1 + 1)) d p) (fun x ↦ (x.1, stabilise θ (N + 1) x.2))
      fun _ h ↦ isMember_straight_stabilise h

/-- The smooth families are continuous. -/
def smoothToContinuous (n : SimplexCategoryᵒᵖ) : smoothSeq θ n ⟶ continuousSeq θ n.unop.len :=
  NatTrans.ofSequence (F := smoothSeq θ n) (fun N ↦ (restrictCuts (kind θ (N + 1)) d).app n)
    fun N ↦ by
      simp only [smoothSeq, continuousSeq]
      rw [Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]
      rfl

/-- The straight families are families with cuts. -/
def straightToContinuous (p : ℕ) : straightSeq θ p ⟶ continuousSeq θ p :=
  NatTrans.ofSequence (F := straightSeq θ p) (fun N ↦
    FamilyClass.inclHom (F := straightClass (kind θ (N + 1)) d p)
        (G := collaredClass (kind θ (N + 1)) d p) (fun _ h ↦ h.1) ≫
      FamilyClass.inclHom (F := collaredClass (kind θ (N + 1)) d p)
        (G := cutsClass (confinedClass (kind θ (N + 1)) d 1) HasRegularLevel p) fun _ h ↦ h.1)
    fun N ↦ by
      simp only [straightSeq, continuousSeq]
      rw [Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]
      rfl

/-- At each stage the smooth families with smooth cuts model all families with cuts. -/
theorem isWeakEquivalence_smoothToContinuous (n : SimplexCategoryᵒᵖ) (N : ℕ) :
    HigherCat.IsWeakEquivalence ((smoothToContinuous θ n).app N) :=
  (HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_restrictCuts _ d n)

/-- At each stage the straight families model all families with cuts. -/
theorem isWeakEquivalence_straightToContinuous (p N : ℕ) :
    HigherCat.IsWeakEquivalence ((straightToContinuous θ p).app N) :=
  (HigherCat.Bridge.isWeakEquivalence_iff _).1
    ((isWeakEquivalence_straight d p (kind θ (N + 1))).comp
      (isWeakEquivalence_collared d p (kind θ (N + 1))))

end CobordismProgram.Topological
