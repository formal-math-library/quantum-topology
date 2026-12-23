import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetWalls
import Canon.CobordismSingularities.Structured.Proofs.Collar.WallRays

/-!
# Offsets which agree give the same walls

Offsets are unchanged by collapsing the radial coordinate below a small width.  Offsets which
agree on the doubles of the links over parameters in a set, with lifts that agree there, give the
same walls at the moved points over them.

## Main results

* `CobordismSingularities.Collar.IsOffsetData.exists_wallWidth`: a width for collapsing offsets.
* `CobordismSingularities.Collar.offsetWalls_congr`: the same walls.
-/

open Set Filter Canon.Bordism
open CobordismSingularities.Structured.Excision (ConfigShape IsLinkData)
open HigherBord (extendZero extendZero_injective)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m M N r : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {ι ι' : Fin (k + 1) → Point n a.len → (Fin M → ℝ) → (Fin r → ℝ)}
  {h h' : Fin (k + 1) → Point n a.len × (Fin r → ℝ) →
    (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ)}
  {hM : k ≤ M} {hr : k ≤ r} {Q : Set (Canon.TopologicalSimplex a.len)}

/-- **Below some width offsets do not see collapsing.** -/
theorem IsOffsetData.exists_wallWidth (hk : k < n) (hσ : IsClassConfig σ)
    (H : IsOffsetData σ Q ι h hM hr) (hQ : IsClosed Q) :
    ∃ c, IsWallWidth σ c ∧ ∀ x ∈ doubleOn σ Q, ∀ j, ∀ e ∈ pointLink σ j M x,
      collapsePoint c x ∈ doubleOn σ Q ∧ ι j (collapsePoint c x) e = ι j x e := by
  obtain ⟨c, hc, hP⟩ := hσ.exists_wallWidth_le hk
    (fun q c₀ ↦ ∀ x ∈ doubleOn σ Q, timeParam x = q → |x.1.1 0| < c₀ → ∀ j,
      ∀ e ∈ pointLink σ j M (setRadial x 0), ι j x e = ι j (setRadial x 0) e)
    fun q₀ hq₀ ↦ by
      by_cases hQ₀ : q₀.2 ∈ Q
      · obtain ⟨O, hO, hmem, c, hc, hray⟩ := H.ray q₀ hq₀ hQ₀
        exact ⟨O, hO, hmem, c, hc, fun q hq _ x hx hxq hxc j e he ↦
          (hray x hx (hxq ▸ hq) hxc j e he).1⟩
      · exact ⟨Prod.snd ⁻¹' Qᶜ, hQ.isOpen_compl.preimage continuous_snd, hQ₀, 1, one_pos,
          fun q hq _ x hx hxq _ ↦ absurd hx.1 (show x.2 ∈ Qᶜ by
            rw [show x.2 = q.2 from congrArg Prod.snd hxq]; exact hq)⟩
  refine ⟨c, hc, fun x hx j e he ↦ ?_⟩
  obtain ⟨hxQ, β, hβ⟩ := hx
  have hbox : timeParam x ∈ σ.family.intervals.box :=
    ((hσ β).isBordismFamilyOfDim_classDouble hk.le).mem_box x hβ
  have hy : collapsePoint c x ∈ doubleOn σ Q :=
    ⟨hxQ, β, (hc.collapsePoint_mem hk.le hσ hbox β).2 hβ⟩
  refine ⟨hy, ?_⟩
  rcases hc.eq_foldOne_or_lt hbox with hf | ⟨hx0, hr'⟩
  · rw [hf]
    exact (H.fold j x ⟨hxQ, β, hβ⟩ e he).symm
  · obtain ⟨c₀, hle, hP₀⟩ := hP _ (mem_chartBox hbox)
    have hq : timeParam x = (x.1.2, simplexRetract (simplexCoords x.2)) := by
      rw [simplexRetract_simplexCoords]
      rfl
    have hzero : pointClasses σ (setRadial x 0) = pointClasses σ x :=
      (hc.rays x hbox hx0 0 (by rw [abs_zero]; exact hc.pos _ (mem_chartBox hbox))).2
    have he' : e ∈ pointLink σ j M (setRadial x 0) := by
      obtain ⟨b, hb, hb'⟩ := he
      exact ⟨b, hzero ▸ hb, hb'⟩
    have hset : setRadial (collapsePoint c x) 0 = setRadial x 0 := by
      simp [collapsePoint, setRadial]
    have h₁ := hP₀ x ⟨hxQ, β, hβ⟩ hq (hx0.trans_le hle) j e he'
    have h₂ := hP₀ (collapsePoint c x) hy hq
      (by simpa [collapsePoint, setRadial] using hr'.trans_le hle) j e (by rwa [hset])
    rw [hset] at h₂
    rw [h₂, h₁]

/-- **Agreeing offsets give the same walls.** -/
theorem offsetWalls_congr (hk : k < n) (hσ : IsClassConfig σ) (hX : IsLinkData X)
    (hlinks : ∀ x ∈ doubleOn σ Q, ∀ b ∈ pointClasses σ x, ∀ j, ∀ e ∈ linkDoubleSet X j b,
      ∀ q, M ≤ q → e q = 0) (hM : k ≤ M)
    (hι : ∀ j, ∀ x ∈ doubleOn σ Q, Differentiable ℝ (ι j x) ∧ Differentiable ℝ (ι' j x))
    (hag : ∀ j, ∀ x ∈ doubleOn σ Q, ∀ e ∈ pointLink σ j M x,
      ι' j x e = ι j x e ∧ h' j (x, ι j x e) = h j (x, ι j x e))
    {β : Fin m} {c : ℕ}
    {z : Point n a.len × ((Fin n → Ambient n) × X.Frame (Fin.last k).succ)}
    (hz : z ∈ movedLift σ β c) (hzQ : z.1.2 ∈ Q) :
    offsetWalls σ ι' h' z.1 z.2.2 = offsetWalls σ ι h z.1 z.2.2 := by
  funext j'
  have key : ∀ (hj : j' < k + 1) (β' : Fin m), ∀ zS ∈ liftStrata σ β',
      z.1 = ((collarMove k zS.1.1.1, zS.1.1.2), zS.1.2) → zS.2.2 = z.2.2 →
      ∀ e U : Fin M → ℝ, ∀ W : Ambient n, ∀ rep,
        (extendZero M e, rep) ∈ X.link (Fin.last k) z.2.2 ⟨j', hj⟩ →
        W ∈ Submodule.span ℝ (range rep.vec) → W.1 = extendZero M U →
        ι' ⟨j', hj⟩ zS.1 e = ι ⟨j', hj⟩ zS.1 e ∧
          fderiv ℝ (ι' ⟨j', hj⟩ zS.1) e U = fderiv ℝ (ι ⟨j', hj⟩ zS.1) e U ∧
          h' ⟨j', hj⟩ (zS.1, ι ⟨j', hj⟩ zS.1 e) = h ⟨j', hj⟩ (zS.1, ι ⟨j', hj⟩ zS.1 e) := by
    intro hj β' zS hS hmove hu e U W rep hrep hW hU
    obtain ⟨x, v, hv, hc, hx⟩ := (hσ β).exists_lift_of_movedLift hk hz
    obtain rfl : zS.1 = x := hσ.fst_eq_of_move_eq hk hS hv (hmove.symm.trans hx)
    have hs : zS.1.2 = z.1.2 := (congrArg Prod.snd hmove :).symm
    obtain ⟨hd, hfold⟩ := (hσ β).mem_doubleOn hk hv hc
    have hxd : zS.1 ∈ doubleOn σ Q := ⟨hs ▸ hzQ, hd.2⟩
    have hcl : pointClasses σ zS.1 = {Quotient.mk _ z.2.2} :=
      hσ.pointClasses_eq hk (by rw [hfold]; exact hv) hc
    obtain ⟨e', he', hmem, -⟩ := exists_eq_extendZero_of_link hcl (hlinks _ hxd) hX hM hrep
    obtain rfl : e = e' := extendZero_injective M he'
    obtain ⟨U', hU', hW', -⟩ := (mem_span_vec_iff hcl (hlinks _ hxd) hX hrep).1 hW
    obtain rfl : U = U' := extendZero_injective M (hU.symm.trans hW')
    obtain ⟨h₁, h₂⟩ := hag ⟨j', hj⟩ _ hxd e hmem
    exact ⟨h₁, fderiv_eq_of_eventuallyEq ((hι _ _ hxd).2 e) ((hι _ _ hxd).1 e) h₁
      (eventuallyEq_nhdsWithin_of_eqOn fun y hy ↦ (hag _ _ hxd y hy).1) hU', h₂⟩
  ext w
  constructor <;>
  · rintro ⟨hj, β', zS, hS, hmove, hu, rep, hrep, hspan, e, U, he, hU, hw⟩
    obtain ⟨h₁, h₂, h₃⟩ := key hj β' zS hS hmove hu e U w.1.2 rep (he ▸ hrep) hspan hU
    refine ⟨hj, β', zS, hS, hmove, hu, rep, hrep, hspan, e, U, he, hU, hw.trans ?_⟩
    simp only [h₁, h₂, h₃]

end CobordismSingularities.Collar
