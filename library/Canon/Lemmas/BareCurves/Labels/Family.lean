/-
Perturbations of almost complex structures that depend on bare maps through labels.
-/
import Canon.Lemmas.BareCurves.Chain.Move
import Canon.Lemmas.BareCurves.Labels

/-!
# Perturbations given by labels

## Main definition

* `BareCurves.Labels.family`: almost complex structures, moved by templates whose coefficients are
  labels.

## Main result

* `BareCurves.Labels.exists_forall_isWithin_movedField`: they are uniformly continuous in the
  labels.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type}
  [TopologicalSpace T] {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {L : Set X}
  {N m : ℕ} {R : Fin m → EndoField E X}

omit [T2Space X] in
/-- Moved structures are uniformly continuous in the labels. -/
theorem Labels.exists_forall_isWithin_movedField (D : Labels σ J L N (Fin m → ℝ))
    (hR : IsTemplate L R) {t : T} (hσ : (σ t).IsTamed (J t)) (hJ : IsAlmostComplexStructure (J t))
    (hJ₀ : IsAlmostComplexStructure (J₀ t)) {K : Set X} (hK : IsCompact K)
    (hJ₀' : ∀ ε > 0, ∀ᶠ s in 𝓝 t, ∀ x ∈ K, IsWithin (σ t) (J t) ε x (J₀ s x) (J₀ t x))
    (hD : ∀ t u k p x, IsUnit (1 + ∑ j, D.label t u k p j • structureAt (R j) x)) (u : BareMap L)
    {O : Set u.carrier} (hO : IsOpen O) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ᶠ s in 𝓝 t, ∀ (v : BareMap L) l q k, ∀ p ∉ O,
      ‖D.label s v l q - D.label t u k p‖ ≤ η → ∀ x ∈ K, IsWithin (σ t) (J t) ε x
        (movedField R (J₀ s) (D.label s v l q) x) (movedField R (J₀ t) (D.label t u k p) x) := by
  have h1 := eventually_all.2 fun k => eventually_forall_isWithin_conjugateStructure hJ hσ
    (A := fun _ => J₀ t) (B := fun p x => ∑ j, D.label t u k p j • R j x)
    (hO.isClosed_compl.isCompact.prod hK)
    (fun q _ => (hJ₀.contMDiff q.2).comp q contMDiffAt_snd) (fun q _ =>
      contMDiffAt_sum_smul (D.contMDiff t u k q.1) fun j => hR.isSmoothEndoAt j q.2)
    (fun q _ => hD t u k q.1 q.2) hε
  obtain ⟨δ, h1, hδ⟩ := (h1.and self_mem_nhdsWithin).exists
  obtain ⟨η, hη, h2⟩ := hR.exists_forall_isWithin_sum hJ hσ hδ
  exact ⟨η, hη, (hJ₀' δ hδ).mono fun s hs v l q k p hp h x hx => h1 k (p, x) ⟨hp, hx⟩ _ _
    (hD s v l q x) (hs x hx) (h2 _ _ h x)⟩

/-- **The perturbations given by labels**: the structures `J₀`, moved by templates whose
coefficients are the labels. -/
def Labels.family (D : Labels σ J L N (Fin m → ℝ)) (hN : 0 < N) (hR : IsTemplate L R)
    (hσ : ∀ t, (σ t).IsTamed (J t)) (hJ : ∀ t, IsAlmostComplexStructure (J t))
    (hJ₀ : ∀ t, IsAlmostComplexStructure (J₀ t))
    (hJ₀' : ∀ t, ∀ K, IsCompact K → ∀ ε > 0, ∀ᶠ s in 𝓝 t, ∀ x ∈ K,
      IsWithin (σ t) (J t) ε x (J₀ s x) (J₀ t x))
    (hD : ∀ t u k p x, IsUnit (1 + ∑ j, D.label t u k p j • structureAt (R j) x)) :
    Family σ J J₀ L where
  number := N
  number_pos := hN
  branch t u k p := movedField R (J₀ t) (D.label t u k p)
  comp_self t u k p x := conjugateStructure_mul_self (E := E) (hD t u k p x) ((hJ₀ t).comp_self x)
  contMDiff t u k q := contMDiffAt_conjugateStructure (A := fun _ => J₀ t) (D.contMDiff t u k q.1)
    (fun j => hR.isSmoothEndoAt j q.2) (((hJ₀ t).contMDiff q.2).comp q contMDiffAt_snd)
    (hD t u k q.1 q.2)
  exists_support := by
    obtain ⟨C, hC, hCL, hRC⟩ := hR.exists_support
    exact ⟨C, hC.isClosed, hCL, fun t u k p x hx => movedField_eq fun j => .inr (hRC j x hx)⟩
  continuity t u P O hO hPO K hK ε hε := by
    obtain ⟨η, hη, h⟩ := D.exists_forall_isWithin_movedField hR (hσ t) (hJ t) (hJ₀ t) hK
      (hJ₀' t K hK) hD u hO hε
    filter_upwards [D.continuity t u P O hO hPO η hη, tendsto_fst.eventually h] with q ⟨π, hπ⟩ hq
    exact ⟨π, fun k p hp => hq _ _ _ k p hp (hπ k p hp)⟩

end BareCurves
