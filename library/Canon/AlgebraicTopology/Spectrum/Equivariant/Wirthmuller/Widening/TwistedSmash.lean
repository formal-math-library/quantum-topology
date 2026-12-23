import Canon.AlgebraicTopology.Spectrum.Equivariant.Wirthmuller

noncomputable section

namespace WirthmullerWidening.TwistedSmash

open CategoryTheory

/-- The one-point orthogonal spectrum `∗`: every level is a point. -/
def pointSpectrum : OrthogonalSpectrum.{0} where
  X _ := PUnit.{1}
  base _ := PUnit.unit
  act _ _ x := x
  «σ» _ _ _ _ _ _ := PUnit.unit
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd
  continuous_σ _ _ _ _ := continuous_const
  σ_base _ _ _ _ _ := rfl
  σ_infty _ _ _ _ _ := rfl
  σ_zero _ _ := rfl
  σ_assoc _ _ _ _ _ _ _ _ _ _ := rfl
  σ_equivariant _ _ _ _ _ _ _ _ _ _ := rfl

/-- The one-point orthogonal `G`-spectrum `∗` (trivial action). -/
def pointG (G : Type) [Group G] [TopologicalSpace G] : OrthogonalGSpectrum.{0} G :=
  (OrthogonalSpectrum.trivialAction G).obj pointSpectrum

/-- `A ▷_{K,W} C` at `G = K = ℝˣ`, `W = 0`, `A` a point, `C = ∗`: every level is a point. -/
def pointTwistedSmash :
    OrthogonalGSpectrum.TwistedSmash (G := ℝˣ) (1 : ℝˣ →* Matrix.orthogonalGroup (Fin 0) ℝ)
      PUnit.{1} PUnit.unit (pointG ℝˣ) where
  spectrum := pointG ℝˣ
  proj _ _ := PUnit.unit
  isQuotientMap_proj _ :=
    Topology.IsQuotientMap.of_inverse (f := fun _ => (PUnit.unit, PUnit.unit))
      continuous_const continuous_const fun _ => rfl
  proj_eq_iff _ _ _ :=
    ⟨fun _ => Relation.EqvGen.rel _ _ (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩), fun _ => rfl⟩
  proj_smul _ _ _ := rfl
  proj_act _ _ _ _ _ := rfl
  proj_structureMap _ _ _ _ _ _ := rfl

/-- The source's assumption fails at this `G` and `K`: `ℝˣ` is not compact (its values are
unbounded). -/
theorem units_not_compactSpace : ¬ CompactSpace ℝˣ := by
  intro h
  have hc : IsCompact (Set.range (Units.val : ℝˣ → ℝ)) := isCompact_range Units.continuous_val
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall 0
  have hpos : (0 : ℝ) < |r| + 1 := by positivity
  have hm := hr ⟨Units.mk0 (|r| + 1) hpos.ne', rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Units.val_mk0, Real.norm_eq_abs,
    abs_of_pos hpos] at hm
  linarith [le_abs_self r]

/-- Both facts at once: `A ▷_{K,W} C` is inhabited at `G = K = ℝˣ`, and `ℝˣ` is not compact. -/
theorem twistedSmash_units :
    Nonempty (OrthogonalGSpectrum.TwistedSmash (G := ℝˣ)
      (1 : ℝˣ →* Matrix.orthogonalGroup (Fin 0) ℝ) PUnit.{1} PUnit.unit (pointG ℝˣ)) ∧
      ¬ CompactSpace ℝˣ :=
  ⟨⟨pointTwistedSmash⟩, units_not_compactSpace⟩

end WirthmullerWidening.TwistedSmash
