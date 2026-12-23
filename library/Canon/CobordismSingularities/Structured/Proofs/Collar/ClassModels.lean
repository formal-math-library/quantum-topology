import Canon.CobordismSingularities.Proofs.Excision.ConfigModels
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassMove

/-!
# Immersed pieces of members of class configurations

Only the positions and labels of a class configuration matter for its strata.  Read with the
label and no frame it has strata, and over compact times its collars give them shifted collars of
one width, so they are stratified and the members have immersed models.

## Main definitions

* `CobordismSingularities.Collar.labelFamily σ`: a family of classes read as labels.

## Main results

* `CobordismSingularities.Collar.IsClassConfig.exists_models`: immersed models over open sets of
  compact times, for all widths below one bound.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow.Opens (value mapValue)
open CobordismLow.Generic (IsChartBound)
open CobordismSingularities.Excision
open CobordismSingularities.Generic (HasImmersedModels stratumDim stratumPiece stratumDim_le)

noncomputable section

namespace CobordismSingularities.Collar

variable {n k m : ℕ} {X : SingularityShape n (k + 1)} {P : Type} [TopologicalSpace P]
  [MulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]
  {K : Fin n → ℕ} {a : SimplexCategory}

/-- The label of a class, with no frame. -/
def classLabel : C((classType X P).Value, (configType X).Value) where
  toFun := Quotient.lift (fun x ↦ ((x.1.1, 0) : ConfigValue X)) fun x y ⟨_, h, _⟩ ↦
    Prod.ext (show x.1.1 = y.1.1 from (congrArg Prod.fst h :)) rfl
  continuous_toFun :=
    ((continuous_fst.comp continuous_fst).prodMk continuous_const).quotient_lift _

/-- A family of classes read as labels. -/
def labelFamily (σ : StructuredFamily (fieldStructure (classType X P)) m K a) :
    StructuredFamily (fieldStructure (configType X)) m K a :=
  mapValue classLabel σ fun _ ↦ trivial

variable {σ : StructuredFamily (fieldStructure (classType X P)) m K a} {β : Fin m}

/-- The folded points with labels are those with representatives. -/
theorem mem_strata_labelFamily_iff {z : Point n a.len × ConfigValue X} :
    z ∈ strata (labelFamily σ) β ↔
      z.2.2 = 0 ∧ ∃ v u, v.1 = z.2.1 ∧ (z.1, (v, u)) ∈ liftStrata σ β := by
  obtain ⟨x, l, f⟩ := z
  constructor
  · rintro ⟨p, hp, he⟩
    obtain ⟨v, u, hv⟩ := exists_classMk_eq (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩)
    have hl : value (labelFamily σ) ⟨p, σ.family.mem_total_of_mem_part hp⟩ = (v.1, 0) :=
      (congrArg classLabel hv.symm :)
    rw [hl] at he
    obtain ⟨hx, hlf⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlf
    exact ⟨rfl, v, u, rfl, p, hp, hv.symm, hx⟩
  · rintro ⟨hf, v, u, hvl, p, hp, hv, hx⟩
    obtain rfl : f = 0 := hf
    obtain rfl : v.1 = l := hvl
    refine ⟨p, hp, ?_⟩
    have hl : value (labelFamily σ) ⟨p, σ.family.mem_total_of_mem_part hp⟩ = (v.1, 0) :=
      (congrArg classLabel hv :)
    rw [hl]
    exact Prod.ext hx rfl

/-- Read as labels a class configuration has strata. -/
theorem IsClassConfigPart.hasStrata_labelFamily (hσ : IsClassConfigPart σ β) :
    HasStrata (labelFamily σ) β := by
  have hval : ∀ (p : (labelFamily σ).family.total) (v : ConfigValue X) (u : P),
      value σ p = classMk v u → value (labelFamily σ) p = (v.1, 0) :=
    fun p v u h ↦ (congrArg classLabel h :)
  refine ⟨fun p hp ↦ ?_, fun p hp y hy hfold ↦ ?_, fun p hp ↦ ?_⟩
  all_goals obtain ⟨v, u, hv⟩ := exists_classMk_eq (value σ p)
  · rw [hval p v u hv.symm]
    have h := hσ.standIn p hp
    rw [← hv] at h
    exact h
  · rw [hval p v u hv.symm] at hy hfold
    obtain ⟨hq, hqv⟩ := hσ.invariant p hp v u hv.symm y hy hfold
    exact ⟨hq, congrArg classLabel hqv⟩
  · rw [hval p v u hv.symm]
    have h := hσ.support p hp
    rw [← hv] at h
    exact h

/-- Within the widths of the collars of all parts the labels have shifted collars. -/
theorem IsClassConfig.hasShiftedCollar_labelFamily (hσ : IsClassConfig σ) {c : ℝ}
    {s : TopologicalSimplex a.len} {W : Set (Fin n → ℝ)}
    (hcol : ∀ (i : Fin (k + 1)) (β : Fin m) (z : Point n a.len × (ConfigValue X × P)),
      z.1.1.2 ∈ W → z.1.2 = s → codim z.2.1 ≤ i → z.1.1.1 (radialCoord (k + 1) i) < c →
        (z ∈ liftStrata σ β ↔ (z.1, z.2.1) ∈ coneSet i (classSlice σ β z.2.2))) :
    HasShiftedCollar (labelFamily σ) s W c := by
  intro i β z hzW hzs hzi hzc hz
  obtain ⟨-, v, u, hvl, hmem⟩ := mem_strata_labelFamily_iff.1 hz
  have hcod : codim v = codim z.2 :=
    congrArg (fun w : WithDiscreteTopology (Σ j, X.Label j) ↦ (w.ofTopology.1 : ℕ)) hvl
  obtain ⟨x, xE, r₀, ⟨⟨⟨xS, tS⟩, sS⟩, vS⟩, hS, hr₀, hx, h₁, hup⟩ :=
    exists_shifted_coneSet ((hcol i β (z.1, (v, u)) hzW hzs (hcod.trans_le hzi) hzc).1 hmem)
  simp only [Prod.ext_iff] at h₁
  obtain ⟨⟨hpos, ht⟩, hs⟩ := h₁
  subst hzs
  refine ⟨x, xE, xS, r₀, (vS.1, 0), hr₀, hx,
    mem_strata_labelFamily_iff.2 ⟨rfl, vS, u, rfl, ?_⟩, hpos,
    fun y t vy htW hy hyx r hr hrc ↦ ?_⟩
  · show (((xS, z.1.1.2), z.1.2), vS) ∈ classSlice σ β u
    rw [ht, hs]
    exact hS
  obtain ⟨-, w, u', hwl, hw⟩ := mem_strata_labelFamily_iff.1 hy
  obtain ⟨val, hval, hv⟩ := hup (classSlice σ β u') (((y, t), z.1.2), w) hw
    ((congrArg WithTopology.ofTopology hwl).trans hyx) r hr
  refine ⟨(val.1, 0), hval.trans hcod, mem_strata_labelFamily_iff.2 ⟨rfl, val, u', rfl,
    (hcol i β (((Pi.single (radialCoord (k + 1) i) r + linkEmb (k + 1) i xE + y, t), z.1.2),
      (val, u')) htW rfl ((hval.trans hcod).trans_le hzi) ?_).2 hv⟩⟩
  have hy0 := (hσ β).hasStrata_labelFamily.strata_radialCoord hy
    (show ((vy.1.ofTopology.1 : Fin (k + 1 + 1)) : ℕ) = _ by rw [hyx]; rfl)
  simpa [linkEmb_radialCoord, show y (radialCoord (k + 1) i) = 0 from hy0] using hrc

/-- **Models.** Over a compact set of times and parameters in the box there is a bound of widths
below which the members have immersed models over open sets of times. -/
theorem IsClassConfig.exists_models (hk : k + 1 ≤ n) (hσ : IsClassConfig σ) {M : ℕ}
    (hkM : k + 1 ≤ M) (hN : IsChartBound σ.family (n + 2 + M))
    {Kt : Set ((Fin n → ℝ) × TopologicalSimplex a.len)} (hKt : IsCompact Kt)
    (hKbox : Kt ⊆ σ.family.intervals.box) :
    ∃ c : ℝ, 0 < c ∧ ∀ d e : ℕ → ℝ,
      (∀ i ∈ Finset.Icc 1 (k + 1), 0 < d i ∧ d i ≤ e i ∧ e i < c ^ 2) →
      ∀ (s : TopologicalSimplex a.len) (W : Set (Fin n → ℝ)), IsOpen W →
        (∀ t ∈ W, (t, s) ∈ Kt) →
        HasImmersedModels (configFeature (k + 1) d e n M)
          {v | inclPoint (n + 2 + M) (v, s) ∈ σ.family.total ∧ v.2 ∈ W} := by
  choose c hc hcol using fun ib : Fin (k + 1) × Fin m ↦
    (hσ ib.2).exists_collarWidth ib.1 hKt hKbox
  obtain ⟨c₀, hc₀, hle⟩ : ∃ c₀, 0 < c₀ ∧ ∀ ib, c₀ ≤ c ib := by
    refine ⟨Finset.univ.inf' Finset.univ_nonempty
      (fun o : Option (Fin (k + 1) × Fin m) ↦ o.elim 1 c),
      (Finset.lt_inf'_iff _).2 fun o _ ↦ o.rec one_pos hc, fun ib ↦ ?_⟩
    exact Finset.inf'_le (fun o : Option (Fin (k + 1) × Fin m) ↦ o.elim 1 c)
      (Finset.mem_univ (some ib))
  refine ⟨c₀, hc₀, fun d e hde s W hW hWK ↦ ?_⟩
  have hst : ∀ β, HasStrata (labelFamily σ) β := fun β ↦ (hσ β).hasStrata_labelFamily
  have hshift : HasShiftedCollar (labelFamily σ) s W c₀ :=
    hσ.hasShiftedCollar_labelFamily fun i β z hzW hzs hzi hzc ↦
      hcol (i, β) z (show (z.1.1.2, z.1.2) ∈ Kt by rw [hzs]; exact hWK _ hzW) hzi
        (hzc.trans_le (hle _))
  have hA := isStratified_configStratum (M := M) hst hk hN hW hc₀ hshift fun i hi ↦ (hde i hi).2.2
  refine hasImmersedModels_of_cover hst hk (fun i hi ↦ (hde i hi).1)
    (fun i hi ↦ (hde i hi).1.trans_le (hde i hi).2.1) (stratumDim (k + 1) M n)
    (stratumPiece (k + 1) (configStratum (M := M) (labelFamily σ) W s)) (stratumDim_le hk)
    hA.isSubmanifold_stratumPiece fun j hj z hz ↦ ?_
  exact hA.exists_piece hkM (fun i hi ↦ (hde i hi).1) (fun i hi ↦ (hde i hi).2.1) hj hz

end CobordismSingularities.Collar
