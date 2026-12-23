import Canon.CobordismSingularities.Structured.Proofs.Extend.WallFacts.Translate
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.FibreWidth

/-!
# The walls of the moved fibres are nested

Where two radial coordinates are small a move keeps both and commutes with the moves along their
lines, so the nesting of the identifications inside the fibres is that of the moved ones.

## Main results

* `CobordismSingularities.StrataSmoothing.IsMove.exists_isNested`: the nesting.
-/

open Set Filter Bundle HigherBord
open scoped Topology

namespace CobordismSingularities.StrataSmoothing

/-- Emptying one entry and filling an empty other one. -/
theorem single_add_sub_eq_update {f : ℕ → ℝ} {r r' : ℕ} {a : ℝ} (hne : r' ≠ r) (hr : f r = a)
    (hr' : f r' = 0) (a' : ℝ) :
    Pi.single r' a' + f - Pi.single r a = Function.update (Function.update f r 0) r' a' := by
  funext q
  rcases eq_or_ne q r' with rfl | hq'
  · simp [hr', hne]
  · rcases eq_or_ne q r with rfl | hq
    · simp [hne.symm, hr]
    · simp [hq, hq']

variable {n k l N : ℕ} {X : StructuredSingularityDatum n (k + 1)} {β : C(ExtSimplex l, X.TopFrame)}
  {σ : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ}

/-- **The moved walls are nested.**  Within the widths of the move and of the fibres the
identifications of the moved walls agree with those inside the links. -/
theorem IsMove.exists_isNested (h : IsMove X (fun s ↦ (β s).proj) univ N σ) (i : Fin k)
    (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ,
      ContinuousOn ε (boxFamily (StructuredSingularityDatum.linkIntervalsOver n k l)) ∧
      (∀ q ∈ boxFamily (StructuredSingularityDatum.linkIntervalsOver n k l), 0 < ε q) ∧
      X.below.toStructuredShape.IsNested i i' j ε
        (X.smoothedCylinder β (moveGraph X (fun s ↦ (β s).proj) N σ) i.succ)
        (X.smoothedWalls β (moveGraph X (fun s ↦ (β s).proj) N σ) i
          (j.castLE (Nat.succ_le_succ i'.isLt.le)))
        (X.smoothedWalls β (moveGraph X (fun s ↦ (β s).proj) N σ) i i'.succ)
        (X.smoothedWalls β (moveGraph X (fun s ↦ (β s).proj) N σ) (i'.castLE i.isLt.le) j) := by
  obtain ⟨ε, hεc, hεp, hband⟩ := h.exists_width
  obtain ⟨c, hc⟩ := exists_fibreWidth X
    (u := fun s ↦ (β s).proj) (OrthonormalFrameB.continuous_proj.comp β.continuous)
  refine ⟨fun q ↦ min (ε q.2) (c q.2),
    (((continuousOn_univ.1 hεc).comp continuous_snd).min
      (c.continuous.comp continuous_snd)).continuousOn,
    fun q _ ↦ lt_min (hεp _ (mem_univ _)) (hc _).1, ?_⟩
  intro zS hS eS heS y e' p p' a a' b b' ha0 ha ha0' ha' hb hy hp hp'
  obtain ⟨hbox, -, eT, heT, b₀, v₀, hv₀, hlink⟩ := hS
  obtain ⟨-, hhalf, eT', e₁, heT', hlw₁, he₁⟩ := hy
  obtain rfl := h.eq_of_image_eq (mem_univ _) heT' heT
  obtain ⟨-, -, e₂, e₃, he₂, hlw₂, he₃⟩ := hp
  set s := zS.1.1.2.2
  have haε := lt_min_iff.1 ha
  have ha'ε := lt_min_iff.1 ha'
  have hs := hband s (mem_univ s)
  -- the point of the deeper wall has no radial component, so it is kept
  obtain ⟨-, -, h10, h20⟩ := linkWall_facts hlw₁
  obtain ⟨hy1, hy2, -, hslide₁⟩ := (hs i _ (by
    rw [Fin.le_def]
    exact i'.isLt) e₁ y he₁).1 (h10.trans_lt (hεp s (mem_univ s)))
  have he₂' := hslide₁ a b ha0 haε.1
  rw [← Extend.single_add_eq_update h10, ← Extend.single_add_eq_update h20,
    ← Extend.single_add_eq_update (hy1.trans h10),
    ← Extend.single_add_eq_update (hy2.trans h20)] at he₂'
  obtain rfl := h.eq_of_image_eq (mem_univ _) he₂ he₂'
  -- the point of the stratum keeps both radial coordinates
  obtain ⟨g1, g2, g10, g20⟩ := linkWall_facts hlw₂
  set r := radialCoord k i
  set r' := radialCoord k (i' : ℕ)
  have hmem : r ∈ stratumCoords k ((i'.castLE i.isLt.le : Fin k) + 1 : ℕ) := Or.inl (by
    show radialCoord k i < k - ((i' : ℕ) + 1)
    have := i.isLt
    have := i'.isLt
    unfold radialCoord
    omega)
  have hne : r' ≠ r := by
    have := i.isLt
    have := i'.isLt
    show radialCoord k (i' : ℕ) ≠ radialCoord k (i : ℕ)
    unfold radialCoord
    omega
  have h31 : e₃.1 r = a := by
    rw [← indicator_of_mem hmem e₃.1, g1]
    show (Pi.single r a : ℕ → ℝ) r + e₁.1 r = a
    simp [h10, r]
  have h32 : e₃.2 r = b := by
    rw [← indicator_of_mem hmem e₃.2, g2]
    show (Pi.single r b : ℕ → ℝ) r + e₁.2 r = b
    simp [h20, r]
  have hji : j.val ≤ i' := Nat.lt_succ_iff.1 j.isLt
  obtain ⟨hp1, hp2, -, hslide₃⟩ := (hs i _ (by
    rw [Fin.le_def]
    exact hji.trans i'.isLt.le) e₃ p he₃).1 (by rw [h31]; exact haε.1)
  obtain ⟨hp1', hp2', -, hslide⟩ := (hs (i'.castLE i.isLt.le) _ (by
    rw [Fin.le_def]
    exact hji) _ _ (hslide₃ 0 0 le_rfl (hεp s (mem_univ s)))).1 (by
      show Function.update e₃.1 r 0 r' < ε s
      rw [Function.update_of_ne hne]
      exact g10.trans_lt (hεp s (mem_univ s)))
  have hmove := hslide a' b' ha0' ha'ε.1
  change Function.update p.1 r 0 r' = Function.update e₃.1 r 0 r' at hp1'
  change Function.update p.2 r 0 r' = Function.update e₃.2 r 0 r' at hp2'
  rw [Function.update_of_ne hne, Function.update_of_ne hne] at hp1' hp2'
  change ((s, (Function.update (Function.update e₃.1 r 0) r' a',
      Function.update (Function.update e₃.2 r 0) r' b')),
    (Function.update (Function.update p.1 r 0) r' a',
      Function.update (Function.update p.2 r 0) r' b')) ∈ _ at hmove
  rw [← single_add_sub_eq_update hne h31 g10, ← single_add_sub_eq_update hne h32 g20,
    ← single_add_sub_eq_update hne (hp1.trans h31) (hp1'.trans g10),
    ← single_add_sub_eq_update hne (hp2.trans h32) (hp2'.trans g20)] at hmove
  -- the fibre at a slice time
  let t : (Fin n → ℝ) × ExtSimplex 0 := (Collar.sliceTime n k, ExtSimplex.vertex 0)
  have hflat : ∀ d : Fin n, (d : ℕ) < k → t.1 d = 1 / 2 ∧ zS.1.2.2 d = 0 := fun d hd ↦
    ⟨if_neg hd.ne, (hhalf d hd).2⟩
  obtain ⟨-, -, hres⟩ := ((hc s).2 (β s) rfl).2 i i' j (((eT'.1, t), (eT'.2, zS.1.2.2)), zS.2)
    ⟨Collar.sliceTime_mem_box _ _, fun d hd ↦ (hflat d hd).1, b₀, v₀, hv₀, hlink⟩
    eS heS e₁ e' e₃ p' a a' b b' ha0 haε.2 ha0' ha'ε.2 hb
    ⟨Collar.sliceTime_mem_box _ _, hflat, hlw₁⟩ ⟨Collar.sliceTime_mem_box _ _, hflat, hlw₂⟩ hp'
  exact ⟨hbox, hhalf, eT', _, heT, hres, hmove⟩

end CobordismSingularities.StrataSmoothing
