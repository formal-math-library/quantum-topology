import Canon.CobordismSingularities.Walls.Proofs.Glue.Banded
import Canon.CobordismSingularities.Walls.Proofs.Glue.Halves

/-!
# Bordisms with a domain wall glued from their two sides

Two tuples of bordisms with free boundary with exact collars, the same intervals and the same
walls are the positive part and the positive part of the reflection of a tuple of bordisms with a
domain wall; by `eq_of_plus_eq` there is only one.

## Main results

* `CobordismSingularities.Walls.exists_glue`: the two sides glue.
-/

open Bundle Function HigherBord CobordismProgram
open CobordismProgram.Fold (FrGraph)

noncomputable section

namespace CobordismSingularities.Walls

open Test

variable {n d l m : ℕ} {k : Fin d → ℕ}

/-- Two tuples with a domain wall with the same intervals, whose points near the hyperplane are
those over their points on it and whose triples on it are the same, give a tuple with a domain
wall that is the first one on the half-space and the second one on the opposite half-space. -/
theorem exists_wallTuple_glue (w v : StableWallTuple n d m k l) (hI : v.1.1.1 = w.1.1.1)
    (hw : ∀ β, IsBanded w.1.1.1 (w.1.1.2 β)) (hv : ∀ β, IsBanded v.1.1.1 (v.1.1.2 β))
    (hwv : ∀ β, ∀ z : FrGraph n d l, z.1.1.1 0 = 0 → (z ∈ w.1.1.2 β ↔ z ∈ v.1.1.2 β)) :
    ∃ u : StableWallTuple n d m k l, u.1.1.1 = w.1.1.1 ∧
      ∀ β, u.1.1.2 β = w.1.1.2 β ∩ GraphInf.halfSpace _ _ d l ∪
        v.1.1.2 β ∩ {z | z.1.1.1 0 ≤ 0} := by
  let G : Fin m → Set (FrGraph n d l) := fun β =>
    w.1.1.2 β ∩ GraphInf.halfSpace _ _ d l ∪ v.1.1.2 β ∩ {z | z.1.1.1 0 ≤ 0}
  obtain ⟨⟨rw', hw'⟩, hwd⟩ := w.1.2
  obtain ⟨⟨rv, hv'⟩, hvd⟩ := v.1.2
  have hsimp : ∀ β, ∃ ρ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (max rw' rv + 1) (n + 1) d k l,
      ρ.I = w.1.1.1 ∧ ρ.graphInf = G β := by
    intro β
    obtain ⟨σ₀, hσI₀, hσG₀⟩ := hw' β
    obtain ⟨τ₀, hτI₀, hτG₀⟩ := hv' β
    obtain ⟨σ, hσI, hσG⟩ := StrSimplex.exists_graphInf_eq
      ((le_max_left rw' rv).trans (Nat.le_succ _)) σ₀
    obtain ⟨τ, hτI, hτG⟩ := StrSimplex.exists_graphInf_eq
      ((le_max_right rw' rv).trans (Nat.le_succ _)) τ₀
    have hσI' : σ.I = w.1.1.1 := hσI.trans hσI₀
    have hτI' : τ.I = w.1.1.1 := (hτI.trans hτI₀).trans hI
    have hσG' : σ.graphInf = w.1.1.2 β := hσG.trans hσG₀
    have hτG' : τ.graphInf = v.1.1.2 β := hτG.trans hτG₀
    obtain ⟨ε, hε, hεpos, hεb⟩ := hw β
    obtain ⟨δ, hδ, hδpos, hδb⟩ := hv β
    rw [hI] at hδ hδpos hδb
    let W : Set (Total (max rw' rv + 1) d l) :=
      {x | x.2 ∈ boxFamily w.1.1.1 ∧ |x.1 0| < min (ε x.2) (δ x.2)}
    have hW : IsOpen W := by
      have hopen : IsOpen {x : Total (max rw' rv + 1) d l | x.2 ∈ boxFamily w.1.1.1} :=
        (isOpen_boxes _).preimage continuous_snd
      have hcont : ContinuousOn
          (fun x : Total (max rw' rv + 1) d l => min (ε x.2) (δ x.2) - |x.1 0|)
          {x | x.2 ∈ boxFamily w.1.1.1} :=
        ((continuous_min.comp_continuousOn (hε.prodMk hδ)).comp continuous_snd.continuousOn
          fun _ hx => hx).sub
          (((continuous_apply 0).comp continuous_fst).abs).continuousOn
      have := hcont.isOpen_inter_preimage hopen isOpen_Ioi (t := Set.Ioi 0)
      simpa [W, Set.ofPred_and, Set.preimage, sub_pos] using this
    have hmem : ∀ (ρ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (max rw' rv + 1) (n + 1) d k l)
        (x : Total (max rw' rv + 1) d l), x ∈ ρ.M ↔ x.toInf ∈ GraphInf.support _ _ ρ.graphInf :=
      fun ρ x => by
        rw [GraphInf.support, ρ.image_graphInf]
        exact (Total.toInf_injective.mem_set_image).symm
    have hzero : ∀ x : Total (max rw' rv + 1) d l, x.toInf.1 0 = x.1 0 := fun x => by
      simp [Total.toInf, extendZero]
    have hagree : σ.M ∩ W = τ.M ∩ W := by
      ext x
      refine and_congr_left fun hx => ?_
      obtain ⟨hb, hlt⟩ := hx
      obtain ⟨h1, h2⟩ := lt_min_iff.1 (hzero x ▸ hlt)
      rw [hmem, hmem, hσG', hτG', hεb x.toInf hb h1, hδb x.toInf hb h2]
      have hflat : ∀ {z : FrGraph n d l}, z.1.1 = (update x.toInf.1 0 0, x.toInf.2) →
          z.1.1.1 0 = 0 := fun h => (congrArg (fun y : TotalInf d l => y.1 0) h).trans (by simp)
      constructor
      · rintro ⟨z, hz, hzx⟩
        exact ⟨z, (hwv β z (hflat hzx)).1 hz, hzx⟩
      · rintro ⟨z, hz, hzx⟩
        exact ⟨z, (hwv β z (hflat hzx)).2 hz, hzx⟩
    obtain ⟨ρ, hρI, -, hρG⟩ := exists_strSimplex_glue σ τ (hτI'.trans hσI'.symm) hW
      (fun x hb h0 => ⟨hσI' ▸ hb, by
        rw [h0, abs_zero]
        exact lt_min (hεpos _ (hσI' ▸ hb)) (hδpos _ (hσI' ▸ hb))⟩)
      hagree fun z h0 => by rw [hσG', hτG']; exact hwv β z h0
    exact ⟨ρ, hρI.trans hσI', by rw [hρG, hσG', hτG']⟩
  have hsupp : ∀ β, ∀ z ∈ G β, z ∈ w.1.1.2 β ∧ 0 ≤ z.1.1.1 0 ∨ z ∈ v.1.1.2 β ∧ z.1.1.1 0 ≤ 0 :=
    fun β z hz => hz
  have hdisj : Pairwise (Function.onFun Disjoint fun β => GraphInf.support _ _ (G β)) := by
    intro β β' hne
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hzz⟩
    have e : z'.1.1.1 0 = z.1.1.1 0 := congrArg (fun y : TotalInf d l => y.1 0) hzz
    rcases hsupp β z hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hsupp β' z' hz' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Set.disjoint_left.1 (hwd hne) ⟨z, h1, rfl⟩ ⟨z', h1', hzz⟩
    · exact Set.disjoint_left.1 (hvd hne) ⟨z, (hwv β z (by linarith)).1 h1, rfl⟩ ⟨z', h1', hzz⟩
    · exact Set.disjoint_left.1 (hvd hne) ⟨z, h1, rfl⟩ ⟨z', (hwv β' z' (by linarith)).1 h1', hzz⟩
    · exact Set.disjoint_left.1 (hvd hne) ⟨z, h1, rfl⟩ ⟨z', h1', hzz⟩
  have hwall : ∀ β (z : FrGraph n d l), z.1.1.1 0 = 0 → (z ∈ G β ↔ z ∈ w.1.1.2 β) :=
    fun β z h0 => ⟨fun hz => (hsupp β z hz).elim And.left fun h => (hwv β z h0).2 h.1,
      fun hz => Or.inl ⟨hz, h0.ge⟩⟩
  have hpt : ∀ {z z' : FrGraph n d l}, z.1.1.1 0 = 0 → z'.1.1 = z.1.1 → z'.1.1.1 0 = 0 :=
    fun h0 h => by rw [h]; exact h0
  refine ⟨⟨⟨(w.1.1.1, G), ⟨_, hsimp⟩, hdisj⟩, fun β => ⟨⟨?_, ?_⟩, fun z hz h0 =>
    (w.2 β).2 z ((hwall β z h0).1 hz) h0⟩⟩, rfl, fun β => rfl⟩
  · intro z hz h0
    obtain ⟨z', hz', hp, hne⟩ := (w.2 β).1.1 z ((hwall β z h0).1 hz) h0
    exact ⟨z', (hwall β z' (hpt h0 hp)).2 hz', hp, hne⟩
  · intro i j z hz h0 h1 h2
    obtain ⟨z', hz', hp, hne, hv⟩ := (w.2 β).1.2 i j z ((hwall β z h0).1 hz) h0 h1 h2
    exact ⟨z', (hwall β z' (hpt h0 hp)).2 hz', hp, hne, hv⟩

/-- **Gluing the two sides.** Two tuples with free boundary with exact collars, the same intervals
and the same walls are the positive part and the positive part of the reflection of a tuple with
a domain wall. -/
theorem exists_glue (p q : StableFrBdryTuple n d m k l) (hI : p.1.1.1 = q.1.1.1)
    (hp : ∀ β, IsCollared p.1.1.1 (p.1.1.2 β)) (hq : ∀ β, IsCollared q.1.1.1 (q.1.1.2 β))
    (hwall : ∀ β, ∀ z : FrGraph n d l, z.1.1.1 0 = 0 → z.1.2.1 0 = 0 →
      (z ∈ p.1.1.2 β ↔ z ∈ q.1.1.2 β)) :
    ∃ w : StableWallTuple n d m k l, w.plus = p ∧ (reflTuple w).plus = q := by
  obtain ⟨w, hwp, hwb⟩ := exists_banded_plus_eq p hp
  obtain ⟨v, hvq, hvb⟩ := exists_banded_plus_eq q hq
  have hpI : w.1.1.1 = p.1.1.1 := congrArg (fun t : StableFrBdryTuple n d m k l => t.1.1.1) hwp
  have hqI : v.1.1.1 = q.1.1.1 := congrArg (fun t : StableFrBdryTuple n d m k l => t.1.1.1) hvq
  have hpG : ∀ β, w.1.1.2 β ∩ GraphInf.halfSpace _ _ d l = p.1.1.2 β := fun β =>
    congrArg (fun t : StableFrBdryTuple n d m k l => t.1.1.2 β) hwp
  have hqG : ∀ β, v.1.1.2 β ∩ GraphInf.halfSpace _ _ d l = q.1.1.2 β := fun β =>
    congrArg (fun t : StableFrBdryTuple n d m k l => t.1.1.2 β) hvq
  have hwv : ∀ β, ∀ z : FrGraph n d l, z.1.1.1 0 = 0 →
      (z ∈ w.1.1.2 β ↔ z ∈ (reflTuple v).1.1.2 β) := fun β z h0 => by
    have h1 : z ∈ w.1.1.2 β ↔ z ∈ p.1.1.2 β := by
      rw [← hpG β]
      exact ⟨fun h => ⟨h, h0.ge⟩, And.left⟩
    have h2 : reflTriple z ∈ v.1.1.2 β ↔ reflTriple z ∈ q.1.1.2 β := by
      rw [← hqG β]
      exact ⟨fun h => ⟨h, (neg_eq_zero.2 h0).ge⟩, And.left⟩
    show _ ↔ z ∈ reflTriple '' v.1.1.2 β
    rw [h1, image_reflTriple, Set.mem_preimage, h2]
    exact reflTriple_mem_iff_of_wall (hp β) (hI ▸ hq β) (hwall β) (p.1.subset_box β)
      (hI ▸ q.1.subset_box β) h0
  obtain ⟨u, huI, huG⟩ := exists_wallTuple_glue w (reflTuple v)
    (show v.1.1.1 = w.1.1.1 by rw [hpI, hqI, hI]) hwb (fun β => (hvb β).image_reflTriple) hwv
  have hu1 : u.plus = p := by
    refine Subtype.ext (Subtype.ext (Prod.ext (huI.trans hpI) (funext fun β => ?_)))
    show u.1.1.2 β ∩ _ = _
    rw [huG, ← hpG β]
    ext z
    constructor
    · rintro ⟨h | ⟨h, hle⟩, h0⟩
      · exact h
      · exact ⟨(hwv β z (le_antisymm hle h0)).2 h, h0⟩
    · exact fun h => ⟨Or.inl h, h.2⟩
  have hu2 : (reflTuple u).plus = q := by
    refine Subtype.ext (Subtype.ext (Prod.ext ((huI.trans hpI).trans hI) (funext fun β => ?_)))
    show reflTriple '' u.1.1.2 β ∩ _ = _
    rw [huG, image_reflTriple, ← hqG β]
    ext z
    refine and_congr_left fun (h0 : 0 ≤ z.1.1.1 0) => ?_
    have hle : (reflTriple z).1.1.1 0 ≤ 0 := neg_nonpos.2 h0
    constructor
    · rintro (⟨h, hge⟩ | ⟨h, -⟩)
      · have := (hwv β _ (le_antisymm hle hge)).1 h
        change reflTriple z ∈ reflTriple '' v.1.1.2 β at this
        simpa [image_reflTriple] using this
      · change reflTriple z ∈ reflTriple '' v.1.1.2 β at h
        simpa [image_reflTriple] using h
    · exact fun h => Or.inr ⟨⟨z, h, rfl⟩, hle⟩
  exact ⟨u, hu1, hu2⟩

end CobordismSingularities.Walls
