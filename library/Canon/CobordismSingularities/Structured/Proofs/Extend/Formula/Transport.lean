import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.MovedCorner
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Vectors
import Canon.CobordismSingularities.Structured.Proofs.Extend.Reidentify.Defs
import Canon.CobordismSingularities.Structured.Proofs.Extend.Stage.Naturality
import Canon.CobordismSingularities.Structured.Proofs.Extend.Transport.Collars

/-!
# The sources of the new values of a stage

The bordism with the new values and identifications has the old points and vectors in its strata,
with the old labels, and the vectors of its bands are vectors of the old ones.  So what holds of
the moved vectors at the old sources can be used for a transport of the new bordism.

## Main results

* `CobordismSingularities.Extend.fst_mem_of_mem_reStrata`: no point and no vector changes.
* `CobordismSingularities.Extend.IsStage.exists_same_label`: no label changes.
* `CobordismSingularities.Extend.exists_bandVector_eq_of_reWalls`: the vectors of the bands.
-/

open Bundle Function HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k} {i : Fin k}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {W : ℝ} {τ A C : (Fin (l + 1) → ℝ) → ℝ}
  {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
  {p p₁ : X.toStructured.Tuple m K l}
  {κ : Fin ((i : ℕ) + 1) → Fin m → FamilyVector n l → PointVector}
  (hp₁ : p₁.1 = (p.intervals, reStrata X i W p κ, reWalls X i W p κ))

include hp₁ in
/-- The new identifications of the wall of the band give vectors of the old wall. -/
theorem exists_bandVector_eq_of_reWalls {j : Fin ((i : ℕ) + 1)} {β : Fin m}
    {q : FamilyVector n l × PointVector} (hq : q ∈ wallSource p₁ i j β) :
    ∃ q' ∈ wallSource p i j β, ∀ a b, bandVector p₁ i j β q a b = bandVector p i j β q' a b := by
  have hw : (q, wallFun p₁ i j β q) ∈ p₁.walls i j β := mem_walls_iff.2 ⟨hq, rfl⟩
  rw [show p₁.walls = reWalls X i W p κ from congrArg (fun x => x.2.2) hp₁, reWalls,
    if_neg (lt_irrefl i), dif_pos (Nat.le_of_lt_succ j.isLt)] at hw
  obtain ⟨e, he, -⟩ := hw
  obtain ⟨hq', hval⟩ := mem_walls_iff.1 he
  exact ⟨_, hq', fun a b => by simp [bandVector, setCoord, wallImage, hval]⟩

include hp₁ in
/-- No point and no vector of the strata changes. -/
theorem fst_mem_of_mem_reStrata (hflat : IsFlat W p) (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n)
    {j : Fin ((i : ℕ) + 1)} {β : Fin m}
    {z : X.toStructured.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l}
    (hz : z ∈ p₁.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β) :
    z.1 ∈ Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β := by
  rw [show p₁.strata = reStrata X i W p κ from congrArg (fun x => x.2.1) hp₁, reStrata,
    dif_pos (show ((j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1)) : ℕ) ≤ i from
      Nat.le_of_lt_succ j.isLt)] at hz
  obtain ⟨hout, hin⟩ := hz
  rcases le_or_gt W (z.1.1.1 (radialCoord k i)) with hW | hW
  · exact ⟨z, hout hW, rfl⟩
  obtain ⟨ha, zS, -, ht1, ht2, ⟨e, he⟩, -⟩ := hin hW
  change ((zS.1, e), _) ∈ p.walls i j β at he
  obtain ⟨hq, hval⟩ := mem_walls_iff.1 he
  obtain ⟨z₀, hz₀, hz₀e⟩ := bandVector_mem hflat (isRegularLink_toStructured hk hX i j) hq ha hW
    (z.1.2.1 (radialCoord k i))
  refine ⟨z₀, hz₀, hz₀e.trans ?_⟩
  refine Prod.ext (Prod.ext ?_ ht1) (Prod.ext ?_ ht2)
  · simp [bandVector, setCoord, wallImage, hval]
  · simp [bandVector, setCoord, wallImage, hval]

omit κ hp₁ in
/-- **The new values keep the labels.** -/
theorem IsStage.exists_same_label (h : IsStage X i R W τ A C G p) (hX : ∀ i x, X.IsLink i x)
    (hk : k ≤ n) (hp₁ : p₁.1 = (p.intervals, reStrata X i W p (reLink X i R W τ G p),
      reWalls X i W p (reLink X i R W τ G p))) {j : Fin ((i : ℕ) + 1)} {β : Fin m}
    {z : X.toStructured.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l}
    (hz : z ∈ p₁.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β) :
    ∃ z₀ ∈ p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β,
      z₀.1 = z.1 ∧ z₀.2.proj = z.2.proj := by
  rw [show p₁.strata = reStrata X i W p (reLink X i R W τ G p) from
    congrArg (fun x => x.2.1) hp₁, reStrata,
    dif_pos (show ((j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1)) : ℕ) ≤ i from
      Nat.le_of_lt_succ j.isLt)] at hz
  obtain ⟨hout, hin⟩ := hz
  rcases le_or_gt W (z.1.1.1 (radialCoord k i)) with hW | hW
  · exact ⟨z, hout hW, rfl, rfl⟩
  obtain ⟨ha, zS, hS, ht1, ht2, ⟨e, he⟩, hlink⟩ := hin hW
  change ((zS.1, e), _) ∈ p.walls i j β at he
  change (((reLink X i R W τ G p j β z.1, _) : PointVector × _), z.2) ∈
    X.toStructured.link i j at hlink
  obtain ⟨hq, hval⟩ := mem_walls_iff.1 he
  have hz1 : bandVector p i j β (zS.1, e) (z.1.1.1 (radialCoord k i))
      (z.1.2.1 (radialCoord k i)) = z.1 :=
    Prod.ext (Prod.ext (by simp [bandVector, setCoord, wallImage, hval]) ht1)
      (Prod.ext (by simp [bandVector, setCoord, wallImage, hval]) ht2)
  obtain ⟨z₀, hz₀, hz₀e⟩ := bandVector_mem h.flat (isRegularLink_toStructured hk hX i j) hq ha hW
    (z.1.2.1 (radialCoord k i))
  refine ⟨z₀, hz₀, hz₀e.trans hz1, ?_⟩
  obtain ⟨z₀1, z₀2⟩ := z₀
  change z₀1 = _ at hz₀e
  subst hz₀e
  obtain ⟨zS', hS', hzS', hlink₀⟩ := (mem_strata_bandVector_iff h.flat hq ha hW).1 hz₀
  obtain rfl := eq_of_fst_eq (p.2.1 i.succ) β hS' hS hzS'
  rw [← hz1] at hlink
  exact (h.label_reLink hX hk hq _ _ _ hlink _ hlink₀ rfl
    rfl rfl ⟨zS', hS', rfl, rfl⟩).symm

end CobordismSingularities.Extend
