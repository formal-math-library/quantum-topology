/-
Existence of fibre BV integrals of glued functionals.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.FibreIntegral.Frames
import Canon.Lemmas.FieldTheory.BVBFV.Closure

/-!
# Existence of the fibre BV integral

Let a functional of the residual fields of two pieces and of composite fields be the exponential
of the quadratic function of the seam times a factor which has no quadratic term at order zero
and, at each order and after given entries, vanishes on long lists of residual fields.  Then its
fibre BV integral exists: on every list and at each order finitely many contractions occur.

## Main results

* `BVBFV.coeff_iterate_seriesContraction_eq_zero`: contractions only see lists of lines.
* `BVBFV.exists_isResidualPushforward_of_factor`: fibre integrals exist.
-/

open Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- A coefficient of a multiple of a series without that coefficient is zero. -/
theorem coeff_smul_eq_zero {K : ℕ} {x : StateRing} (a : ℝ) (hx : PowerSeries.coeff K x = 0) :
    PowerSeries.coeff K (a • x) = 0 := by
  rw [Algebra.smul_def, PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul, hx, mul_zero]

/-- An iterated contraction vanishes at an order when the functional does after lines of twice
the number. -/
theorem coeff_iterate_seriesContraction_eq_zero {m : ℕ} (de : Fin m → ℤ)
    (q : Matrix (Fin m) (Fin m) ℝ) (W : GradedSpace.{0})
    (g : List (W.prod (lineSpace de)).Point → StateRing) (K j : ℕ)
    {l : List (W.prod (lineSpace de)).Point}
    (h : ∀ rs : List (Fin m), rs.length = 2 * j →
      PowerSeries.coeff K (g (rs.map (fun r => ⟨Sum.inr r, (1 : ℝ)⟩) ++ l)) = 0) :
    PowerSeries.coeff K ((seriesContraction de q W)^[j] g l) = 0 := by
  induction j generalizing l with
  | zero => simpa using h [] rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    simp only [seriesContraction, map_sum]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => coeff_smul_eq_zero _
      (ih fun rs hrs => ?_)
    have h' := h (rs ++ [r, s]) (by rw [List.length_append, hrs]; simp; omega)
    simpa using h'

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) (c : ResidualBases gf)
  {ι : Type} [Fintype ι] {m : ℕ} (de : Fin m → ℤ)
  (e : Fin m → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ)
  (M : Bool × ι × c.gaugeData.Res → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ)

/-- A residual entry of the variables before reduction. -/
abbrev residualEntry (y : (Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) × ℝ) :
    (gluedVariables c₁ c₂ G ι).Point :=
  ⟨Sum.inl y.1, y.2⟩

variable {c₁ c₂ c}

/-- Lines go to residual entries. -/
theorem exists_eq_of_mem_choices_reductionMap (rs : List (Fin m))
    (l : List ((c.gaugeData.variables ι).prod (lineSpace de)).Point)
    {k : List (gluedVariables c₁ c₂ G ι).Point}
    (hk : k ∈ (reductionMap G c₁ c₂ c ι de e M).choices
      (rs.map (fun r => ⟨Sum.inr r, (1 : ℝ)⟩) ++ l)) :
    ∃ res : List ((Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) × ℝ),
      res.length = rs.length ∧ ∃ k' ∈ (reductionMap G c₁ c₂ c ι de e M).choices l,
        k = res.map (residualEntry G c₁ c₂) ++ k' := by
  induction rs generalizing k with
  | nil => exact ⟨[], rfl, k, hk, rfl⟩
  | cons r rs ih =>
    simp only [List.map_cons, List.cons_append, GradedMap.choices, List.mem_flatMap,
      List.mem_map] at hk
    obtain ⟨x, hx, k₀, hk₀, rfl⟩ := hk
    obtain ⟨res, hres, k', hk', rfl⟩ := ih hk₀
    simp only [GradedMap.apply, reductionMap, List.map_map, List.mem_map, Function.comp] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact ⟨(y, e r y • (1 : ℝ)) :: res, by simp [hres], k', hk', rfl⟩

variable (c₁ c₂ c)

/-- **The fibre BV integral exists** for a functional that is the exponential of the quadratic
function of the seam times a factor without quadratic term at order zero, vanishing at each order
on long lists of residual entries before given ones. -/
theorem exists_isResidualPushforward_of_factor
    {F R : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hR : R ∈ formalFunctionals (gluedVariables c₁ c₂ G ι) StateRing)
    (hF : F = mul (exp (seamQuadratic G c₁ c₂)) R)
    (hR₂ : ∀ y y', PowerSeries.coeff 0
      (R [residualEntry G c₁ c₂ y, residualEntry G c₁ c₂ y']) = 0)
    (hRb : ∀ (l : List (gluedVariables c₁ c₂ G ι).Point) (K : ℕ), ∃ N : ℕ,
      ∀ res : List ((Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) × ℝ), N < res.length →
        PowerSeries.coeff K (R (res.map (residualEntry G c₁ c₂) ++ l)) = 0) :
    ∃ Ψ₀, IsResidualPushforward G c₁ c₂ c F Ψ₀ := by
  classical
  obtain ⟨b₁, b₂, b, Φ, hb₁, hb₂, hb, hΦ, m, de, e, f, q, hdeg, horth, hdual, hspan, hsymm,
    hdet, hq⟩ := G.exists_residualFrame c₁ c₂ c ι
  set M := identificationMatrix c₁ c₂ c ι Φ with hMdef
  set L := reductionMap G c₁ c₂ c ι de e M
  have hMdeg : ∀ x y, coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠
      coordinateDegree c.gaugeData.deg x → M x y = 0 := fun x y h => by
    rw [hMdef, identificationMatrix_eq hb₁ hb₂ hΦ]
    exact componentCoordinates_eq_zero hb₁ hb₂ _ _ y
      (by rwa [← c.coordinateVector_degree x.2.1])
  have hcomap : comap L (seamQuadratic G c₁ c₂) = seriesQuadratic de q _ :=
    comap_seamQuadratic G hMdeg (fun r y => (hdeg r y).1)
      (sum_seamMatrix_identificationMatrix G hb₁ hb₂ hΦ) hq
  have hfin : ∀ (l : List (c.gaugeData.variables ι).Point) (K : ℕ),
      {j : ℕ | PowerSeries.coeff K ((seriesContraction de q _)^[j] (comap L R)
        (l.map fun x => ⟨Sum.inl x.1, x.2⟩)) ≠ 0}.Finite := by
    intro l K
    choose N hN using fun k => hRb k K
    refine (Set.finite_Iic ((L.choices (l.map fun x => ⟨Sum.inl x.1, x.2⟩)).map N).sum).subset
      fun j hj => ?_
    by_contra hlt
    rw [Set.mem_Iic, not_le] at hlt
    refine hj (coeff_iterate_seriesContraction_eq_zero de q _ _ K j fun rs hrs => ?_)
    rw [comap, map_list_sum, List.map_map]
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
    obtain ⟨res, hres, k', hk', rfl⟩ := exists_eq_of_mem_choices_reductionMap G de e M rs _ hk
    refine hN k' res ?_
    have : N k' ≤ ((L.choices (l.map fun x => ⟨Sum.inl x.1, x.2⟩)).map N).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hk')
    omega
  refine ⟨fun l => PowerSeries.mk fun K => ∑ᶠ j : ℕ,
      hbarMonomial ((Complex.I / 2) ^ j / (j.factorial : ℂ)) j * PowerSeries.coeff K
        ((seriesContraction de q _)^[j] (comap L R) (l.map fun x => ⟨Sum.inl x.1, x.2⟩)),
    b₁, b₂, b, Φ, hb₁, hb₂, hb, hΦ, m, de, e, f, q, comap L R, hdeg, horth, hdual, hspan, hsymm,
    hdet, comap_mem L hR, fun r s => ?_, ?_, fun l K => ⟨hfin l K, ?_⟩⟩
  · rw [comap, map_list_sum, List.map_map]
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
    obtain ⟨res, hres, k', hk', rfl⟩ :=
      exists_eq_of_mem_choices_reductionMap G de e M [r, s] [] hk
    obtain rfl : k' = [] := by simpa [GradedMap.choices] using hk'
    obtain ⟨y, y', rfl⟩ := List.length_eq_two.1 hres
    simpa using hR₂ y y'
  · rw [hF, comap_mul, comap_exp L (twist_seamQuadratic G), hcomap]
  · rw [PowerSeries.coeff_mk]

end BVBFV
