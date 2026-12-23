import Canon.HigherFusion.Ribbon.Proofs.ArrowClass
import Canon.HigherFusion.Ribbon.Proofs.EndedVertices

/-!
# Standard vertices of the faces

The standard vertices of a face are the vertical lines over points of the middle line with the
standard framing and unit speeds.  Every word is the word of one of them, and every vertex of the
face is joined to one, along the straightening of its configuration.

## Main definitions

* `HigherFusion.Ribbon.PointConfig.IsUnitLine`, `HigherFusion.Ribbon.IsStandardVertex`.

## Main results

* `HigherFusion.Ribbon.exists_isStandardVertex_iso`: every word is the word of a standard vertex.
* `HigherFusion.Ribbon.exists_isStandardVertex_joined`: every vertex is joined to a standard one.
-/

open CategoryTheory Simplicial Opposite Set Function HigherBord HigherCat
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

variable {m : ℕ}

/-- Points on the middle line with the standard framing and unit speeds. -/
def PointConfig.IsUnitLine (Q : PointConfig m) : Prop :=
  Q.IsLine ∧ ∀ i, Q.speed i = 1 ∨ Q.speed i = -1

/-- The vertical lines over such points. -/
def IsStandardVertex (j : Fin 2) (x : (endedModel ⦋0⦌ (endSelection j) : SSet.{0}) _⦋0⦌) : Prop :=
  ∃ (m : ℕ) (Q : PointConfig m), Q.IsUnitLine ∧ x = configVertex j Q

/-- Every word is the word of points on the line with unit speeds. -/
theorem exists_isUnitLine_word (w : List Bool) :
    ∃ (m : ℕ) (Q : PointConfig m) (hQ : Q.IsUnitLine), hQ.1.straightening.word = w := by
  let Q : PointConfig w.length :=
    { point := fun i => (((i : ℕ) + 1 : ℝ) / (w.length + 1), 0)
      frame := fun _ => (0, -1)
      speed := fun i => if w.get i then -1 else 1
      point_injective := fun i j h => by
        have h' := congrArg Prod.fst h
        simp only at h'
        rw [div_left_inj' (by positivity), add_left_inj, Nat.cast_inj] at h'
        exact Fin.ext h'
      point_mem := fun i => by
        refine ⟨⟨by positivity, ?_⟩, by norm_num⟩
        rw [div_lt_one (by positivity)]
        exact_mod_cast Nat.succ_lt_succ i.isLt
      frame_ne := fun _ => by simp
      speed_ne := fun i => by split_ifs <;> norm_num }
  have hQ : Q.IsUnitLine :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun i => by simp only [Q]; split_ifs <;> simp⟩
  refine ⟨w.length, Q, hQ, ?_⟩
  obtain ⟨σ, hσ, hget⟩ := hQ.1.straightening.exists_ranking
  have hlen : hQ.1.straightening.word.length = w.length := by
    simpa using Fintype.card_congr σ
  have hmono : StrictMono fun k : Fin w.length => σ (k.cast hlen.symm) := by
    intro a b hab
    have h : ((σ (a.cast hlen.symm) : ℕ) + 1 : ℝ) / (w.length + 1) <
        ((σ (b.cast hlen.symm) : ℕ) + 1 : ℝ) / (w.length + 1) :=
      hσ (show a.cast hlen.symm < b.cast hlen.symm from hab)
    rw [div_lt_div_iff_of_pos_right (by positivity), add_lt_add_iff_right, Nat.cast_lt] at h
    exact h
  have hid : ∀ k : Fin w.length, ((σ (k.cast hlen.symm) : Fin w.length) : ℕ) = k :=
    Fin.coe_orderIso_apply (StrictMono.orderIsoOfSurjective _ hmono
      (σ.surjective.comp fun k => ⟨k.cast hlen, Fin.ext rfl⟩))
  refine List.ext_get hlen fun k h₁ h₂ => ?_
  rw [hget]
  have e : σ ⟨k, h₁⟩ = ⟨k, h₂⟩ := Fin.ext (hid ⟨k, h₂⟩)
  rw [e]
  show decide ((if w.get ⟨k, h₂⟩ then (-1 : ℝ) else 1) < 0) = _
  cases w.get ⟨k, h₂⟩ <;> simp

/-- **Every word occurs** at a standard vertex. -/
theorem exists_isStandardVertex_iso (j : Fin 2) (w : TangleB.FT) :
    ∃ x, IsStandardVertex j x ∧
      Nonempty (endWord ((endedModel ⦋0⦌ (endSelection j)).ι.app _ x) ≅ w) := by
  obtain ⟨m, Q, hQ, hw⟩ := exists_isUnitLine_word w
  exact ⟨configVertex j Q, ⟨m, Q, hQ, rfl⟩,
    ⟨changeIso (hasConfig_configVertex_line j hQ.1 hQ.2) hQ.1.straightening ≪≫ eqToIso hw⟩⟩

/-- **Every vertex is joined to a standard one.** -/
theorem exists_isStandardVertex_joined (j : Fin 2)
    (x : (endedModel ⦋0⦌ (endSelection j) : SSet.{0}) _⦋0⦌) :
    ∃ x', IsStandardVertex j x' ∧
      Relation.EqvGen (fun u v => Nonempty (SSet.Edge u v)) x x' := by
  obtain ⟨n, P, rfl⟩ := exists_eq_configVertex j x
  obtain ⟨S⟩ := P.exists_straightening
  let Γ : EndMoves n :=
    { point := fun i q => S.moves.point i (1 - q.2, 0)
      frame := fun i q => S.moves.frame i (1 - q.2, 0)
      speed := fun i _ => P.speed i
      point_contDiff := fun i => (S.moves.point_contDiff i).comp
        ((contDiff_const.sub contDiff_snd).prodMk contDiff_const)
      frame_continuous := fun i => (S.moves.frame_continuous i).comp
        ((continuous_const.sub continuous_snd).prodMk continuous_const)
      speed_continuous := fun _ => continuous_const
      frame_ne := fun i _ => S.moves.frame_ne i _
      speed_ne := fun i _ => P.speed_ne i
      point_injective := fun _ => S.moves.point_injective _
      point_mem := fun i _ => S.moves.point_mem i _ }
  let Q : PointConfig n :=
    { point := fun i => (S.base i, 0)
      frame := fun _ => (0, -1)
      speed := fun i => if P.speed i < 0 then -1 else 1
      point_injective := fun i k h => S.base_injective.1 (congrArg Prod.fst h)
      point_mem := fun i => ⟨S.base_injective.2 i, by norm_num⟩
      frame_ne := fun _ => by simp
      speed_ne := fun i => by split_ifs <;> norm_num }
  have hQ : Q.IsUnitLine :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun i => by simp only [Q]; split_ifs <;> simp⟩
  have hΓ : Γ.IsUpright := fun _ _ _ => ⟨rfl, rfl⟩
  have h₀ : configVertex j (Γ.configAt 0) = configVertex j P := Subtype.ext
    (congrArg (OrientedTangSimplex.reindex (endedSelect (endSelection j))) (configSimplex_congr
      (funext fun i => (S.fixed i (1 - 0) 0 (by norm_num)).1)
      (funext fun i => (S.fixed i (1 - 0) 0 (by norm_num)).2)
      fun i => mul_self_pos.2 (P.speed_ne i)))
  have h₁ : configVertex j (Γ.configAt 1) = configVertex j Q := Subtype.ext
    (congrArg (OrientedTangSimplex.reindex (endedSelect (endSelection j))) (configSimplex_congr
      (funext fun i => (S.standard i (1 - 1) 0 (by norm_num)).1)
      (funext fun i => (S.standard i (1 - 1) 0 (by norm_num)).2) fun i => by
        show 0 < P.speed i * if P.speed i < 0 then (-1 : ℝ) else 1
        rcases (P.speed_ne i).lt_or_gt with h | h
        · simp [h]
        · simp [h, h.not_gt]))
  obtain ⟨e⟩ := nonempty_edge_configVertex j Γ hΓ
  refine ⟨configVertex j Q, ⟨n, Q, hQ, rfl⟩, .rel _ _ ?_⟩
  rw [← h₀, ← h₁]
  exact ⟨e⟩

end HigherFusion.Ribbon

end
