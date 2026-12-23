import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Frames
import Canon.CobordismSingularities.Structured.Proofs.Collar.IdentifiedContinuity

/-!
# Widths over the moved representatives

A property of representatives and widths which is kept by smaller widths and holds with one width
over the points near each point holds near every time and parameter of the box with one width for
all representatives of the moved stratum next to the wall, as these are proper over the box.  So
does a property of their frames which holds near every frame and is unchanged by rotations.

## Main results

* `CobordismSingularities.Collar.exists_width_of_eventually`: one width near each time.
* `CobordismSingularities.Collar.exists_width_identifiedReps`: for properties of frames.
-/

open Set Filter Canon.Bordism
open CobordismSingularities.Excision (fold)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep Walls)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n}

/-- **One width near each time and parameter**, for a property which holds with one width over
the points near each point. -/
theorem exists_width_of_eventually (hk : k < n) (hσ : IsClassConfig σ)
    {P : Point n a.len × StratumRep X (Fin.last k).succ → ℝ → Prop}
    (hmono : ∀ w c c', c' ≤ c → P w c → P w c')
    (hloc : ∀ β, ∀ w ∈ identifiedReps σ ω β k, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ q in 𝓝 w.1, ∀ w' ∈ identifiedReps σ ω β k, w'.1 = q → P w' c)
    {q₀ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len} (hq₀ : q₀ ∈ σ.family.intervals.box) :
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧
      ∀ β, ∀ w ∈ identifiedReps σ ω β k, timeParam w.1 ∈ O → P w c := by
  obtain ⟨T, hT, hqT, hTbox⟩ := exists_compact_subset σ.family.intervals.isOpen_box hq₀
  let S : Fin m → Set (Point n a.len) := fun β ↦
    (fun p : Point n a.len ↦ ((collarMove k p.1.1, p.1.2), p.2)) ''
      ((classDouble σ β k ∩ timeParam ⁻¹' T) ∩ {p | 0 ≤ p.1.1 0})
  have hmove : Continuous fun p : Point n a.len ↦
      (((collarMove k p.1.1, p.1.2), p.2) : Point n a.len) :=
    ((((continuous_moveCoord (wallCoord_injective k) _).comp
      (continuous_fst.comp continuous_fst))).prodMk (continuous_snd.comp continuous_fst)).prodMk
        continuous_snd
  have hS : ∀ β, IsCompact (S β) := fun β ↦
    (((((hσ β).isBordismFamilyOfDim_classDouble hk.le).proper T hT hTbox).inter_right
      (isClosed_le continuous_const ((continuous_apply 0).comp
        (continuous_fst.comp continuous_fst)))).image hmove)
  -- one width over each of the compact sets
  have hwidth : ∀ β, ∃ c : ℝ, 0 < c ∧
      ∀ w ∈ identifiedReps σ ω β k, w.1 ∈ S β → P w c := fun β ↦ by
    refine (hS β).induction_on (p := fun A ↦ ∃ c : ℝ, 0 < c ∧
      ∀ w ∈ identifiedReps σ ω β k, w.1 ∈ A → P w c)
      ⟨1, one_pos, fun _ _ h ↦ absurd h (notMem_empty _)⟩ ?_ ?_ fun z hz ↦ ?_
    · rintro A B hAB ⟨c, hc, h⟩
      exact ⟨c, hc, fun w hw hwA ↦ h w hw (hAB hwA)⟩
    · rintro A B ⟨c, hc, h⟩ ⟨c', hc', h'⟩
      refine ⟨min c c', lt_min hc hc', fun w hw hwAB ↦ ?_⟩
      rcases hwAB with hwA | hwB
      · exact hmono _ _ _ (min_le_left _ _) (h w hw hwA)
      · exact hmono _ _ _ (min_le_right _ _) (h' w hw hwB)
    · obtain ⟨zS, ⟨⟨hzd, -⟩, hz0⟩, rfl⟩ := hz
      obtain ⟨v, u, hS', hc⟩ := (hσ β).exists_mem_liftStrata hzd
      have hfix : fold (k + 1 - k) zS.1.1 = zS.1.1 := funext fun q ↦ by
        show (if q < k + 1 - k then |zS.1.1 q| else zS.1.1 q) = _
        split_ifs with hq
        · obtain rfl : q = 0 := by omega
          exact abs_of_nonneg hz0
        · rfl
      rw [hfix] at hS'
      have hw := mem_identifiedReps_of_mem_liftStrata (ω := ω) hS' hc
      obtain ⟨c, hc₀, hev⟩ := hloc β _ hw
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hev, c, hc₀, fun w hw hwz ↦ hwz w hw rfl⟩
  choose c hc hP using hwidth
  refine ⟨interior T, isOpen_interior, hqT, Finset.univ.inf' Finset.univ_nonempty
    (fun o : Option (Fin m) ↦ o.elim 1 c), (Finset.lt_inf'_iff _).2 fun o _ ↦ by
      cases o; exacts [one_pos, hc _], fun β w hw hwO ↦ ?_⟩
  refine hmono _ _ _ (Finset.inf'_le (fun o : Option (Fin m) ↦ o.elim 1 c)
    (Finset.mem_univ (some β))) (hP β w hw ?_)
  obtain ⟨zS, hS', hcS, h₁, -⟩ := exists_lift_of_mem_identifiedReps hw
  obtain ⟨hd, hpos⟩ := (hσ β).mem_classDouble_of_mem_liftStrata hk.le hS' hcS
  refine ⟨zS.1, ⟨⟨hd, ?_⟩, hpos 0 (by omega)⟩, h₁.symm⟩
  show timeParam zS.1 ∈ T
  rw [h₁] at hwO
  exact interior_subset hwO

/-- One width for a property of the frames which is unchanged by rotations and holds near each
frame with one width. -/
theorem exists_width_identifiedReps (hk : k < n) (hσ : IsClassConfig σ)
    {P : X.Frame (Fin.last k).succ → ℝ → Prop}
    (hmono : ∀ f c c', c' ≤ c → P f c → P f c')
    (hinv : ∀ (g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ) f c,
      P (g • f) c → P f c)
    (hloc : ∀ f₀, ∃ U, IsOpen U ∧ f₀ ∈ U ∧ ∃ c : ℝ, 0 < c ∧ ∀ f ∈ U, P f c)
    {q₀ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len} (hq₀ : q₀ ∈ σ.family.intervals.box) :
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧
      ∀ β, ∀ w ∈ identifiedReps σ ω β k, timeParam w.1 ∈ O → P w.2.frame c := by
  refine exists_width_of_eventually (P := fun w c ↦ P w.2.frame c) hk hσ
    (fun w c c' hle h ↦ hmono _ c c' hle h) (fun β w hw ↦ ?_) hq₀
  obtain ⟨U, hU, hfU, c, hc, hP⟩ := hloc w.2.frame
  refine ⟨c, hc, (IsClassConfigPart.eventually_exists_smul_mem hk hσ hw
    (Structured.Excision.Rep.continuous_frame_vec.fst.continuousAt.preimage_mem_nhds
      (hU.mem_nhds hfU))).mono fun q hq w' hw' h ↦ ?_⟩
  obtain ⟨g, hg⟩ := hq β w' hw' h
  exact hinv g _ _ (hP _ hg)

end CobordismSingularities.Collar
