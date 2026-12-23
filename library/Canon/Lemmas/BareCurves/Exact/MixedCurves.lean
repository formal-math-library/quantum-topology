/-
Limits of curves for mixed structures.
-/
import Canon.Lemmas.BareCurves.Chain.Move
import Canon.Lemmas.BareCurves.CurveLimits
import Canon.Lemmas.BareCurves.Exact.MixedFamily
import Canon.Lemmas.BareCurves.Exact.NearFamily
import Canon.Lemmas.FurtherProofs.SkeinCount.ConstantPerturbation

/-!
# Curves for mixed structures

The branches of a small perturbation are replaced by structures with other coefficients.  Curves for
these structures have limits of the same kind.

## Main definition

* `BareCurves.Family.mixedBranch`: the structures.

## Main result

* `BareCurves.Family.IsNear.isNearCurve_mixedBranch`: limits of their curves.
-/

open AlgebraicTopology Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : ℝ → EndoField E X} {L : Set X} {m₀ m : ℕ}

/-- The branch `k` of `Λ` for `s = 0` and `y = 0`, and for `s = 1` the structure `J₀`, **moved** by
the templates `R₀` with the labels `D` and by the templates `R` with the coefficients `y`. -/
def Family.mixedBranch (Λ : Family σ J J₀ L) (R₀ : Fin m₀ → EndoField E X)
    (D : Labels σ J L Λ.number (Fin m₀ → ℝ)) (R : Fin m → EndoField E X) (t : ℝ) (u : BareMap L)
    (k : Fin Λ.number) (s : ℝ) (y : Fin m → ℝ) (p : u.carrier) : EndoField E X :=
  mixedField (J₀ t) (fun x => ∑ j, D.label t u k p j • R₀ j x) (Λ.branch t u k p)
    (fun x => ∑ j, y j • R j x) s

namespace Family.IsNear

variable [FiniteDimensional ℝ E] {Λ : Family σ J J₀ L} {R₀ : Fin m₀ → EndoField E X}
  {D : Labels σ J L Λ.number (Fin m₀ → ℝ)} {R : Fin m → EndoField E X} {B δ : ℝ}
  (h : Λ.IsNear R₀ D δ) (hR : IsSmallTemplate σ J L R B δ)
  (hJ : ∀ t, IsAlmostComplexStructure (J t)) (hσ : ∀ t, (σ t).IsTamed (J t)) (hδ : 0 ≤ δ)
  (hδ' : δ ≤ 1 / 100)

include h hR hJ hσ hδ hδ'

/-- These structures are near the given ones. -/
theorem mixedBranch_mul_self {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (u : BareMap L) (k : Fin Λ.number)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {y : Fin m → ℝ} (hy : ∀ j, |y j| ≤ B) (p : u.carrier) (x : X) :
    let A := Λ.mixedBranch R₀ D R t u k s y p x
    (A.comp A = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)) ∧
      IsWithin (σ t) (J t) (20 * δ) x A (J t x) := by
  have hJ₀ := (h.isSmoothFamily t).isAlmostComplexStructure.comp_self x
  have h1 := isWithin_mixedStructure (hJ t) (hσ t) hJ₀ (Λ.comp_self t u k p x) hδ hδ'
    (h.isWithin t ht x) (h.isWithin_branch t ht u k p x) (h.isWithin_label t ht u k p x)
    (hR.isWithin t ht y hy x) hs
  exact ⟨conjugateStructure_mul_self (E := E) h1.1 hJ₀, h1.2.1⟩

/-- They are smooth. -/
theorem contMDiff_mixedBranch {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (u : BareMap L) (k : Fin Λ.number)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {y : u.carrier → Fin m → ℝ}
    (hy : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin m → ℝ) ∞ y) (hyB : ∀ p j, |y p j| ≤ B) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun q : u.carrier × X =>
      Bundle.TotalSpace.mk' (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
        (E →L[ℝ] E) q.2 (Λ.mixedBranch R₀ D R t u k s (y q.1) q.1 q.2) := fun q => by
  have hJ₀ := (h.isSmoothFamily t).isAlmostComplexStructure
  refine contMDiffAt_mixedStructure (hJ t) (hσ t) (A := fun _ => J₀ t)
    (C := fun p x => ∑ j, D.label t u k p j • R₀ j x) (B := Λ.branch t u k)
    (Y := fun p x => ∑ j, y p j • R j x) ?_ (hJ₀.comp_self _) (Λ.comp_self t u k q.1 q.2) hδ hδ' hs
    ⟨h.isWithin t ht _, h.isWithin_label t ht _ _ _ _, h.isWithin_branch t ht _ _ _ _,
      hR.isWithin t ht _ (hyB _) _⟩
  rintro _ (rfl | rfl | rfl | rfl)
  exacts [(hJ₀.contMDiff q.2).comp q contMDiffAt_snd,
    contMDiffAt_sum_smul (D.contMDiff t u k q.1) fun j => h.isTemplate.isSmoothEndoAt j q.2,
    Λ.contMDiff t u k q, contMDiffAt_sum_smul (hy q.1) fun j => hR.isSmoothEndoAt j q.2]

/-- **Limits of curves for mixed structures** are such curves. -/
theorem isNearCurve_mixedBranch
    {𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2)} {n : ℤ} {ε : ℝ}
    (hε : 20 * δ ≤ ε) {ι : Type*} {l : Filter ι} [l.NeBot] {τ : ι → ℝ} {u : ι → BareMap L}
    {k : ι → Fin Λ.number} {s : ι → ℝ} {y : ∀ a, (u a).carrier → Fin m → ℝ}
    (hu : ∀ a, IsNearCurve σ J 𝒜 n ε (τ a) (u a) fun p =>
      Λ.mixedBranch R₀ D R (τ a) (u a) (k a) (s a) (y a p) p) {K : Set X} (hK : IsCompact K)
    (huK : ∀ a p, (u a).toFun p ∈ K) (hμ : ∀ a, ∃ μ, IsAreaMeasure (u a) (σ (τ a)) μ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {v : BareMap L} {P : Finset v.carrier}
    {ψ : ∀ a, v.carrier → (u a).carrier} (hv : IsCurveLimit σ J ε l τ u
      (fun a p => Λ.mixedBranch R₀ D R (τ a) (u a) (k a) (s a) (y a p) p) t v P ψ)
    {k₀ : Fin Λ.number} (hk : Λ.IsBranchLimit D l t P (fun a => (τ a, ⟨u a, ψ a⟩)) k k₀) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hss : Tendsto s l (𝓝 s₀)) {y₀ : v.carrier → Fin m → ℝ}
    (hy₀ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin m → ℝ) ∞ y₀) (hy₀B : ∀ p j, |y₀ p j| ≤ B)
    (hyy : ∀ O, IsOpen O → ↑P ⊆ O → ∀ η > 0, ∀ᶠ a in l, ∀ p ∉ O, ∀ j,
      R j ((u a).toFun (ψ a p)) = 0 ∨ |y a (ψ a p) j - y₀ p j| ≤ η) :
    IsNearCurve σ J 𝒜 n ε t v fun p => Λ.mixedBranch R₀ D R t v k₀ s₀ (y₀ p) p := by
  classical
  have hJ₀ := (h.isSmoothFamily t).isAlmostComplexStructure
  choose μ hμ using hμ
  have h0 (p x) := h.mixedBranch_mul_self hR hJ hσ hδ hδ' ht v k₀ hs₀ (hy₀B p) p x
  refine ⟨ht, fun p x => (h0 p x).1,
    fun p => isWithin_mono (hσ t) (by positivity) hε (h0 p _).2, ?_,
    hv.eventually_hasClass.exists.elim fun a ha => (hu a).le_eulerCharacteristic.trans ha.1,
    hv.eventually_hasClass.exists.elim fun a ha => (hu a).exists_hasClass.imp fun A hA =>
      ⟨hA.1, ha.2 A hA.2⟩⟩
  refine hv.isHolomorphic _ (fun _ _ => 0) μ _ (fun a => (hu a).isWithin) hμ
    (fun a => continuous_const) (fun a p => isWithin_self (hσ _) 0 _ _) (by simp)
    (fun p x => (h0 p x).1) (h.contMDiff_mixedBranch hR hJ hσ hδ hδ' ht v k₀ hs₀ hy₀ hy₀B)
    fun O hO hPO η hη => ?_
  obtain ⟨r, hr, hr'⟩ := exists_forall_isWithin_mixedStructure (hJ t) (hσ t) (A := fun _ => J₀ t)
    (C := fun p x => ∑ j, D.label t v k₀ p j • R₀ j x) (B := Λ.branch t v k₀)
    (Y := fun p x => ∑ j, y₀ p j • R j x) (hO.isClosed_compl.isCompact.prod hK) (by
      rintro _ (rfl | rfl | rfl | rfl) q -
      exacts [(hJ₀.contMDiff q.2).continuousAt.comp continuousAt_snd,
        (contMDiffAt_sum_smul (D.contMDiff t v k₀ q.1) fun j =>
          h.isTemplate.isSmoothEndoAt j q.2).continuousAt,
        (Λ.contMDiff t v k₀ q).continuousAt,
        (contMDiffAt_sum_smul (hy₀ q.1) fun j => hR.isSmoothEndoAt j q.2).continuousAt])
    (fun q _ => hJ₀.comp_self _) (fun q _ => Λ.comp_self t v k₀ q.1 q.2) hδ hδ' hs₀
    (fun q _ => ⟨h.isWithin t ht _, h.isWithin_label t ht _ _ _ _, h.isWithin_branch t ht _ _ _ _,
      hR.isWithin t ht _ (hy₀B _) _⟩) hη
  obtain ⟨r₁, hr₁, h1⟩ := h.isTemplate.exists_forall_isWithin_sum (hJ t) (hσ t) hr
  obtain ⟨r₂, hr₂, h2⟩ := hR.exists_forall_isWithin_sum (hJ t) (hσ t) hr
  have hτt : Tendsto τ l (𝓝 t) := tendsto_fst.comp hv.tendsto
  filter_upwards [hτt.eventually ((h.isSmoothFamily t).eventually_forall_isWithin (hJ t) (hσ t) hK
    hr), hk O hO hPO K hK _ (lt_min hr hr₁), hss.eventually (Metric.closedBall_mem_nhds s₀ hr),
    hyy O hO hPO r₂ hr₂] with a h3 h4 h5 h6 p hp
  refine hr' (p, (u a).toFun (ψ a p)) ⟨hp, huK _ _⟩ _ _ _ _ _ (h3 _ (huK _ _))
    (h1 _ _ ((h4 p hp).1.trans (min_le_right _ _)) _) (isWithin_mono (hσ t) (lt_min hr hr₁).le
      (min_le_left _ _) ((h4 p hp).2 _ (huK _ _))) ?_ (by simpa [Real.dist_eq] using h5)
  -- the coefficients of templates that vanish do not matter
  have h7 : ∑ j, (if R j ((u a).toFun (ψ a p)) = 0 then y₀ p j else y a (ψ a p) j) •
      R j ((u a).toFun (ψ a p)) = ∑ j, y a (ψ a p) j • R j ((u a).toFun (ψ a p)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h8
    · rw [h8, smul_zero, smul_zero]
    · rfl
  refine (congrArg (IsWithin (σ t) (J t) r _ · _) h7).mp
    (h2 (y₀ p) _ ((pi_norm_le_iff_of_nonneg hr₂.le).2 fun j => ?_) _)
  rw [Pi.sub_apply]
  split_ifs with h8
  · simpa using hr₂.le
  · exact (h6 p hp j).resolve_left h8

end Family.IsNear

end BareCurves
