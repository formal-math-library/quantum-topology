import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetReadingLift

/-!
# An identification is read as offsets with lifts

Over classes of frames in a compact set the offsets and vectors of the walls of an identification
on a set of parameters need finitely many coordinates and have one width of the bands, so they are
read as a smooth family of maps with continuous lifts, in enough coordinates for the families of
the identification.

## Main results

* `IsIdentificationOn.exists_isPointReading`: offsets and lifts with the walls exist.
-/

open CategoryTheory Set Canon.Bordism
open CobordismSingularities.Structured.Excision (ConfigShape Walls IsLinkData IsLinkFamily boxComb)
open HigherBord (extendZero)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n}
  {Q : Set (Canon.TopologicalSimplex a.len)}

/-- **Offsets and lifts with the walls exist**, in enough coordinates for the families. -/
theorem IsIdentificationOn.exists_isPointReading (hk : k < n) (hX : IsLinkData X)
    (hF : IsLinkFamily X) (hB : HasBandedLinks X) (hσ : IsClassConfig σ)
    (hω : IsIdentificationOn σ ω Q) {L : Set (FrameClass X)} (hL : IsCompact L)
    (hLσ : ∀ x ∈ doubleOn σ Q, pointClasses σ x ⊆ L) :
    ∃ (M N r : ℕ) (hM : k ≤ M) (hr : k ≤ r)
      (ι : Fin (k + 1) → Point n a.len → (Fin M → ℝ) → (Fin r → ℝ))
      (h : Fin (k + 1) → Point n a.len × (Fin r → ℝ) →
        (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ)),
      IsPointReading σ ω Q ι h hM hr ∧
      ∀ β (j : Fin (k + 1)), ∃ r₀ ≤ r,
        (∀ z ∈ identifiedReps σ ω β k, z.1.2 ∈ Q → ∀ w ∈ z.2.walls j, ∀ p, r₀ ≤ p →
          w.2.1 (linkCoord (k + 1) k p) = 0 ∧ w.2.2 (linkCoord (k + 1) k p) = 0) ∧
        IsFamilyOverOn (n - k) (k - j) (classDouble σ β k) (offsetPairs σ ω β j r₀) Q ∧
        ∀ x ∈ offsetPairs σ ω β j r₀, x.1.2 ∈ Q → ∀ v : Excision.ConfigValue (pointShape n k),
          ∀ u : X.Frame (Fin.last k).succ, (x.1, (v, u)) ∈ liftStrata σ β →
            Excision.codim v = k → ∀ e U V,
              ((e, U), (linkEmb (k + 1) k (extendZero r₀ x.2), V)) ∈
                  ω ((collarMove k x.1.1.1, x.1.1.2), x.1.2) u j →
                (boxComb (k + 1) v.2 U.2, fun q : Fin r₀ ↦ linkBack k V q) ∈
                  overTangent (offsetPairs σ ω β j r₀) x := by
  classical
  obtain ⟨M, hM, hMb⟩ := hB.exists_bound hL
  have hlinks : ∀ x ∈ doubleOn σ Q, ∀ b ∈ pointClasses σ x, ∀ j, ∀ e ∈ linkDoubleSet X j b,
      ∀ q, M ≤ q → e q = 0 := fun x hx b hb j e he ↦ (hMb b (hLσ x hx hb) j e he).1
  obtain ⟨N, -, hbase, hvec⟩ := exists_baseBound hk hσ
  obtain ⟨c₀, hc₀, hwidth⟩ := exists_linkWidth hX hF hB hL
  choose r₀ hrsupp hrfam hrtan using hω.family
  let r := max k (Finset.univ.sup fun q : Fin m × Fin (k + 1) ↦ r₀ q.1 q.2)
  have hr : k ≤ r := le_max_left _ _
  have hr₀ : ∀ β j, r₀ β j ≤ r := fun β j ↦
    le_max_of_le_right (Finset.le_sup (f := fun q : Fin m × Fin (k + 1) ↦ r₀ q.1 q.2)
      (Finset.mem_univ (β, j)))
  have hcol : ∀ x v u, IsLiftOver σ x v u → x.2 ∈ Q → ∀ (i : Fin k) (j : Fin (k + 1)),
      j ≤ i.castSucc → ∀ e rep, (e, rep) ∈ X.link (Fin.last k) u j →
        e (radialCoord k i) < c₀ → InCollar u i j c₀ e := fun x v u hl hQ ↦
    hwidth u (hLσ x (hl.mem_doubleOn hk hσ hQ) (by rw [hl.pointClasses_eq hk hσ]; rfl))
  have hslides : ∀ q₀ ∈ σ.family.intervals.box, ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧
      ∀ x v u, IsLiftOver σ x v u → x.2 ∈ Q → timeParam x ∈ O → HasSlides ω x u c := by
    intro q₀ hq₀
    obtain ⟨O, hO, hmem, c, hc, htr⟩ := hω.exists_translatedWidth hq₀
    refine ⟨O, hO, hmem, min c₀ c, lt_min hc₀ hc, fun x v u hl hQ hxO ↦
      ⟨fun i j hji e rep he hec ↦ ?_, fun i j hji e U pt V hw h0 t b ht htc ↦
        htr x v u hl hQ hxO i j hji e U pt V hw h0 t b ht (htc.trans_le (min_le_right _ _))⟩⟩
    have h := hcol x v u hl hQ i j hji e rep he (hec.trans_le (min_le_left _ _))
    exact ⟨fun t ht htc ↦ h.slide t ht (htc.trans_le (min_le_left _ _)), h.corner⟩
  have hbound : ∀ (j : Fin (k + 1)) x v u, IsLiftOver σ x v u → x.2 ∈ Q →
      ∀ w ∈ pointWalls ω x u j, linkLift k r (linkRead k r w.2.1) = w.2.1 ∧
        linkLift k r (linkRead k r w.2.2) = w.2.2 := by
    intro j x v u hl hQ w hw
    obtain ⟨β, hβ⟩ := hl.exists_mem_identifiedReps (ω := ω)
    have hext : ∀ o : ℕ → ℝ, (∀ p, r ≤ p → o (linkCoord (k + 1) k p) = 0) →
        extendZero r (linkRead k r o) = linkBack k o := fun o ho ↦ funext fun p ↦ by
      unfold extendZero
      split_ifs with hp
      · rfl
      · exact (ho p (not_lt.1 hp)).symm
    obtain ⟨h₁, h₂, -⟩ := hω.pointWall_support hl hQ hw
    have h := fun p hp ↦ hrsupp β j _ hβ hQ w hw p ((hr₀ β j).trans hp)
    exact ⟨by rw [linkLift_apply, hext _ fun p hp ↦ (h p hp).1, h₁],
      by rw [linkLift_apply, hext _ fun p hp ↦ (h p hp).2, h₂]⟩
  choose ι hι using hω.exists_offsetMap hk hX hσ (hM := hM) (hr := hr) hlinks hF hc₀ hcol
  choose h hlift hfold hflip hzero hcont using fun j : Fin (k + 1) ↦
    hω.exists_offsetLift hk hX hσ (hM := hM) (hr := hr) (N := N) hlinks hvec hslides
      (fun x v u hl hQ w hw ↦ (hbound j x v u hl hQ w hw).1) (hι j).1 (hι j).2 hF
  exact ⟨M, N, r, hM, hr, ι, h,
    { links := hlinks
      base := hbase
      vec := hvec
      bound := hbound
      slides := hslides
      smooth := fun j ↦ (hι j).1
      offset := fun j ↦ (hι j).2
      lift := hlift
      lift_fold := hfold
      lift_flip := fun i j ↦ hflip j i
      lift_zero := hzero
      continuous_lift := hcont },
    fun β j ↦ ⟨r₀ β j, hr₀ β j, hrsupp β j, hrfam β j, hrtan β j⟩⟩

end CobordismSingularities.Collar
