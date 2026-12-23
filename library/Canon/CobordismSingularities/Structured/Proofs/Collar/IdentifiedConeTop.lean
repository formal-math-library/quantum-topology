import Canon.CobordismSingularities.Structured.Proofs.Collar.IdentifiedCollar
import Canon.CobordismSingularities.Structured.Proofs.Collar.IdentifiedShadow
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetPoints

/-!
# The collar of the deepest stratum of the family given by an identification

Near the deepest stratum the moved points next to it are the moved points of the deepest stratum
moved out along the radial coordinate, with the radial vector, and the identification does not
change along these rays.  So there the strata are the products of the deepest stratum with the
cones on its links.

## Main results

* `CobordismSingularities.Collar.exists_cone_identifiedReps`: the representatives near the wall.
* `CobordismSingularities.Collar.collar_last_identifiedFamily`: the collar of the deepest stratum.
-/

open Set Canon.Bordism
open CobordismSingularities.Structured.Excision (ConfigShape ConfigValue StratumRep Walls
  IsLinkData IsLinkFamily forgetCollar mkValue withRadial codim strata coneSet productSet)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n}
  (hk : k < n) (hσ : IsClassConfig σ) (hω : IsIdentification σ ω) {β : Fin m}

include hk hσ hω in
/-- **The representatives near the wall.** Near a time and parameter, where the radial coordinate
is small, the identified representatives next to the wall are those of the wall moved out along
the radial coordinate, with the radial vector. -/
theorem exists_cone_identifiedReps {q₀ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len}
    (hq₀ : q₀ ∈ σ.family.intervals.box) :
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧
      (∀ w ∈ identifiedReps σ ω β k, timeParam w.1 ∈ O → w.1.1.1 0 < c →
        ∃ w₀ ∈ identifiedReps σ ω β (k + 1), ∃ r : ℝ, 0 ≤ r ∧
          w = (((Pi.single 0 r + w₀.1.1.1, w₀.1.1.2), w₀.1.2), w₀.2.addRadial (k + 1))) ∧
      ∀ w ∈ identifiedReps σ ω β (k + 1), timeParam w.1 ∈ O → ∀ r : ℝ, 0 ≤ r → r < c →
        ((((Pi.single 0 r + w.1.1.1, w.1.1.2), w.1.2) : Point n a.len),
          w.2.addRadial (k + 1)) ∈ identifiedReps σ ω β k := by
  obtain ⟨O₁, hO₁, hq₁, c₁, hc₁, hlift⟩ := exists_wall_of_mem_liftStrata hk hσ (β := β) hq₀
  obtain ⟨O₂, hO₂, hq₂, c₂, hc₂, hcone⟩ := (hσ β).exists_coneLift hk hq₀
  obtain ⟨O₃, hO₃, hq₃, c₃, hc₃, hconst⟩ := hω.const q₀ hq₀
  have hzero : ∀ zW ∈ liftStrata σ β, Excision.codim zW.2.1 = k + 1 →
      ∀ d : Fin n, n - (k + 1) ≤ (d : ℕ) → zW.2.1.2 d = 0 :=
    fun zW hW hcW d hd ↦ (((hσ β).frame_mem_liftStrata hk hW hcW).2 d).2 hd
  refine ⟨O₁ ∩ O₂ ∩ O₃, (hO₁.inter hO₂).inter hO₃, ⟨⟨hq₁, hq₂⟩, hq₃⟩, min c₁ (min c₂ c₃),
    lt_min hc₁ (lt_min hc₂ hc₃), fun w hw hwO hwc ↦ ?_, fun w hw hwO r hr hrc ↦ ?_⟩
  · obtain ⟨zS, hS, hcS, h₁, hrep⟩ := exists_lift_of_mem_identifiedReps hw
    have hrad : zS.1.1.1 0 = w.1.1.1 0 := by
      rw [h₁]
      exact (Excision.collarMove_apply_zero _).symm
    have htime : timeParam zS.1 = timeParam w.1 := by
      rw [h₁]
      rfl
    obtain ⟨zW, hW, hcW, hu, h0, r, hr, -, htW, hpos, hf⟩ := hlift zS hS hcS
      (htime ▸ hwO.1.1) (hrad ▸ hwc.trans_le (min_le_left _ _))
    have hrc : r < c₃ := by
      have h : collarMove k zS.1.1.1 0 = r := by
        rw [show collarMove k zS.1.1.1 = Pi.single 0 r + collarMove k zW.1.1.1 from
          congrArg (fun p : Point n a.len ↦ p.1.1) hpos]
        simp [Excision.collarMove_apply_zero, h0]
      rw [← h, Excision.collarMove_apply_zero, hrad]
      exact hwc.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨_, mem_identifiedReps_of_mem_liftStrata hW hcW, r, hr, Prod.ext (h₁.trans hpos) ?_⟩
    rw [hrep]
    refine Structured.Excision.Rep.ext hu.symm ?_ ?_
    · show moveFrame k zS.2.1.2 = withRadial (k + 1) (k + 1) (moveFrame k zW.2.1.2)
      rw [hf, moveFrame_coneFrame_eq_withRadial (hzero zW hW hcW)]
    · show ω _ zS.2.2 = ω _ zW.2.2
      rw [hpos, ← hu]
      exact hconst β (((collarMove k zW.1.1.1, zW.1.1.2), zW.1.2),
        (moveFrame k zW.2.1.2, zW.2.2)) ⟨zW, hW, hcW, rfl, rfl⟩
        (show timeParam zW.1 ∈ O₃ by rw [htW, htime]; exact hwO.2) r hr hrc
  · obtain ⟨zW, hW, hcW, h₁, hrep⟩ := exists_lift_of_mem_identifiedReps hw
    rw [h₁] at hwO
    obtain ⟨v, hv, hvc, hvf⟩ := hcone zW hW hcW hwO.1.2 r hr
      (hrc.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hpos : collarMove k (Pi.single 0 r + zW.1.1.1) =
        Pi.single 0 r + collarMove k zW.1.1.1 := by
      rw [collarMove_add, collarMove_single_zero]
    have h := mem_identifiedReps_of_mem_liftStrata (ω := ω) hv hvc
    convert h using 2
    · rw [h₁, hpos]
    · rw [hrep]
      refine Structured.Excision.Rep.ext rfl ?_ ?_
      · show withRadial (k + 1) (k + 1) (moveFrame k zW.2.1.2) = moveFrame k v.2
        rw [hvf, moveFrame_coneFrame_eq_withRadial (hzero zW hW hcW)]
      · show ω _ zW.2.2 = ω _ zW.2.2
        dsimp only
        rw [hpos]
        exact (hconst β (((collarMove k zW.1.1.1, zW.1.1.2), zW.1.2),
          (moveFrame k zW.2.1.2, zW.2.2)) ⟨zW, hW, hcW, rfl, rfl⟩ hwO.2 r hr
          (hrc.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).symm

/-- **The collar of the deepest stratum.** Near a time and parameter, where the top radial
coordinate is small, the strata of the family given by an identification are the products of its
deepest stratum with the cones on the links. -/
theorem collar_last_identifiedFamily (hX : IsLinkData X) (hL : IsLinkFamily X)
    {q₀ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len}
    (hq₀ : q₀ ∈ σ.family.intervals.box) :
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧ ∀ z : Point n a.len × ConfigValue X,
      timeParam z.1 ∈ O → codim z.2 ≤ ((Fin.last k : Fin (k + 1)) : ℕ) →
        z.1.1.1 (radialCoord (k + 1) (Fin.last k : Fin (k + 1))) < c →
          (z ∈ strata (forgetCollar (identifiedFamily hk hσ hω hX hL)) β ↔
            z ∈ coneSet (Fin.last k)
              (strata (forgetCollar (identifiedFamily hk hσ hω hX hL)) β)) := by
  have h0 : radialCoord (k + 1) (Fin.last k : Fin (k + 1)) = 0 := Nat.sub_self _
  obtain ⟨O, hO, hqO, c, hc, hfwd, hbwd⟩ := exists_cone_identifiedReps hk hσ hω (β := β) hq₀
  have hpt : ∀ {β' c'} {w : Point n a.len × StratumRep X (Fin.last k).succ},
      w ∈ identifiedReps σ ω β' c' → ∀ {z : Point n a.len × ConfigValue X},
        z ∈ productSet (Fin.last k) {w} → timeParam z.1 = timeParam w.1 ∧
          z.1.1.1 0 = w.1.1.1 0 := by
    rintro β' c' w hw z ⟨_, rfl, j, e, r, -, pt, r', hover, hz, -⟩
    rw [hz]
    refine ⟨rfl, ?_⟩
    show pt 0 + _ = _
    rw [show pt 0 = 0 from ((hω.walls β' c' _ hw).support j _ hover.offset 0
      (notMem_range_linkCoord_of_mem_collarCoords (Set.mem_insert 0 _))).1, zero_add]
  refine ⟨O, hO, hqO, c, hc, fun z hzO hzc hzr ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩⟩
  · rw [strata_identifiedFamily] at hz
    rcases mem_identifiedStrata_codim hz with ⟨hc', -⟩ | ⟨-, w, hw, hprod⟩
    · have hle : codim z.2 ≤ k := hzc
      omega
    · have hzw : z ∈ productSet (Fin.last k) {w} := ⟨w, rfl, hprod⟩
      obtain ⟨ht, hr⟩ := hpt hw hzw
      rw [h0, hr] at hzr
      obtain ⟨w₀, hw₀, r, hr₀, he⟩ := hfwd w hw (ht ▸ hzO) hzr
      refine ⟨w, ⟨(w₀.1, mkValue (Fin.last k).succ w₀.2), ?_, w₀.2, rfl, r, hr₀, ?_⟩, hprod⟩
      · rw [strata_identifiedFamily]
        exact Or.inl ⟨w₀, hw₀, rfl, rfl⟩
      · rw [h0]
        exact he
  · obtain ⟨w, ⟨zS, hS, r₀, hval, r, hr, he⟩, hprod⟩ := hz
    have hw₀ : (zS.1, r₀) ∈ identifiedReps σ ω β (k + 1) :=
      mem_identifiedReps_of_mem_strata_top hk hσ hω hX hL
        (show (zS.1, mkValue (Fin.last k).succ r₀) ∈ _ by rw [← hval]; exact hS)
    have htop := (hσ β).apply_eq_zero_top hk hw₀ (p := 0) fun h ↦ h.elim
      (fun h ↦ by omega) fun h ↦ by omega
    rw [h0] at he
    subst he
    obtain ⟨j, e, rL, -, pt, r', hover, hz, -⟩ := id hprod
    have hz0 : z.1.1.1 0 = r := by
      rw [hz]
      show pt 0 + ((Pi.single 0 r : ℕ → ℝ) 0 + zS.1.1.1 0) = r
      rw [show pt 0 = 0 from ((hω.walls β _ _ hw₀).support _ _ hover.offset 0
        (notMem_range_linkCoord_of_mem_collarCoords (Set.mem_insert 0 _))).1, htop]
      simp
    rw [strata_identifiedFamily]
    refine Or.inr ⟨_, hbwd _ hw₀ ?_ r hr ?_, hprod⟩
    · rw [hz] at hzO
      exact hzO
    · rwa [h0, hz0] at hzr

end CobordismSingularities.Collar
