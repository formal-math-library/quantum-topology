/-
Families of almost complex structures that give chosen forms along the sheets of a curve.
-/
import Canon.Lemmas.BareCurves.ConjugateStructures
import Canon.Lemmas.BareCurves.CurveCharts
import Canon.Lemmas.BareCurves.SheetFields
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicMaps

/-!
# Templates

Finitely many fields of endomorphisms, the templates, move an almost complex structure near a curve,
each on one sheet.  The changes of the equation of the curve are all combinations of given forms.

## Main results

* `BareCurves.exists_templates_forms`: templates for given forms along a holomorphic map.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {L : Set X} {u : BareMap L}
  {J : u.carrier → EndoField E X}

/-- **Templates for given forms.**  When the structure is moved by the fields `R j` on one sheet
each, the linearised equation of `u` gets the forms `h j` as new terms. -/
theorem exists_templates_forms (hL : IsClosed L) (hJ : ∀ p, IsAlmostComplexStructure (J p))
    (hu : u.IsHolomorphic J) {O : Set u.carrier}
    (hO : ∀ q ∈ O, q ∈ (𝓡∂ 2).interior u.carrier ∧
      Function.Injective (curveDeriv (E := E) u.toFun q) ∧ u.toFun q ∉ L)
    {W : u.carrier → Set X} (hW : ∀ q ∈ O, IsOpen (W q) ∧ u.toFun q ∈ W q ∧
      InjOn u.toFun (connectedComponentIn (u.toFun ⁻¹' W q) q)) {n : ℕ}
    {h : Fin n → u.carrier → EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hh : ∀ j, (ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞
        fun b : TangentBundle (𝓡∂ 2) u.carrier =>
          (⟨u.toFun b.1, h j b.1 b.2⟩ : TangentBundle 𝓘(ℝ, E) X)) ∧
      (∀ p b, h j p (turn b) = -structureAt (J p) (u.toFun p) (h j p b)) ∧ tsupport (h j) ⊆ O) :
    ∃ (N : ℕ) (q : Fin N → u.carrier) (R : Fin N → EndoField E X),
      (∀ j, q j ∈ O ∧ (∀ x, IsSmoothEndoAt (R j) x) ∧
        ∃ C, IsCompact C ∧ C ⊆ W (q j) \ L ∧ ∀ x ∉ C, R j x = 0) ∧
      ∀ l : Fin N → u.carrier → ℝ, (∀ j p, u.toFun p ∈ W (q j) →
        l j p = (connectedComponentIn (u.toFun ⁻¹' W (q j)) (q j)).indicator 1 p) →
      ∀ J' : P → u.carrier → EndoField E X, J' 0 = J → IsSheetFamily J' 0 u.toFun →
        let J₁ : P × (Fin N → ℝ) → u.carrier → EndoField E X := fun e p x =>
          let a : E →L[ℝ] E := 1 + ∑ j, (e.2 j * l j p) • structureAt (R j) x
          a * structureAt (J' e.1 p) x * Ring.inverse a
        IsSheetFamily J₁ 0 u.toFun ∧ J₁ 0 = J ∧ ∀ c : Fin n → ℝ, ∃ c' : Fin N → ℝ, ∀ ξ p b,
          sheetEquation J₁ 0 u.toFun (0, c') ξ p b =
            linearisedEquation (J p) u.toFun ξ p b + ∑ j, c j • h j p b := by
  obtain ⟨N, q, R, hR, hc'⟩ := exists_sheetFields hu.1 hL hO hW fun j => ⟨(hh j).1, (hh j).2.2⟩
  refine ⟨N, q, R, hR, fun l hl J' hJ'0 hJ's => ?_⟩
  intro J₁
  -- on one sheet the structures are conjugate by combinations of smooth fields
  let R' (p : u.carrier) (j : Fin N) : EndoField E X := fun x => l j p • R j x
  have hR' (p) (j) (x) : IsSmoothEndoAt (R' p j) x := ((hR j).2.1 x).smul contMDiffAt_const
  choose C hC hCW hRC using fun j => (hR j).2.2
  have hJ₁ (p : u.carrier) : (fun e => J₁ e p) = fun e x => conjugateStructure (E := E)
      (structureAt (J' e.1 p) x) (∑ j, e.2 j • structureAt (R' p j) x) := by
    funext e x
    show conjugateStructure (E := E) (structureAt (J' e.1 p) x)
      (∑ j, (e.2 j * l j p) • structureAt (R j) x) = _
    simp only [mul_smul]
    rfl
  have h0 : J₁ 0 = J := by
    funext p x
    refine (congrFun (congrFun (hJ₁ p) 0) x).trans ?_
    simp only [Prod.snd_zero, Pi.zero_apply, zero_smul, Finset.sum_const_zero, Prod.fst_zero, hJ'0]
    exact conjugateStructure_zero (E := E) _
  refine ⟨⟨fun p => ?_, fun p => ?_⟩, h0, fun c => ?_⟩
  · rw [hJ₁]
    exact isSmoothFamily_conjugateStructure (hJ's.1 p) (hR' p) (isCompact_iUnion hC)
      fun j x hx => by simp only [R', hRC j x fun h => hx (mem_iUnion.2 ⟨j, h⟩), smul_zero]
  · -- the sheets are open
    have hl' (j) : ∀ᶠ x : (P × (Fin N → ℝ)) × u.carrier × X in 𝓝 (0, p, u.toFun p),
        (x.1.2 j * l j x.2.1) • structureAt (R j) x.2.2 =
          (x.1.2 j * l j p) • structureAt (R j) x.2.2 := by
      by_cases hp : u.toFun p ∈ W (q j)
      · have : LocallyConnectedSpace u.carrier :=
          ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) _
        have hp' : connectedComponentIn (u.toFun ⁻¹' W (q j)) p ∈ 𝓝 p :=
          ((hW _ (hR j).1).1.preimage u.continuous_toFun).connectedComponentIn.mem_nhds
            (mem_connectedComponentIn hp)
        have hx : ∀ᶠ x : (P × (Fin N → ℝ)) × u.carrier × X in 𝓝 (0, p, u.toFun p),
            x.2.1 ∈ connectedComponentIn (u.toFun ⁻¹' W (q j)) p :=
          (continuous_fst.comp continuous_snd).continuousAt hp'
        filter_upwards [hx] with x hx
        have h1 := connectedComponentIn_eq hx
        have h2 : x.2.1 ∈ connectedComponentIn (u.toFun ⁻¹' W (q j)) (q j) ↔
            p ∈ connectedComponentIn (u.toFun ⁻¹' W (q j)) (q j) :=
          ⟨fun h => connectedComponentIn_eq h ▸ h1 ▸ mem_connectedComponentIn hp,
            fun h => connectedComponentIn_eq h ▸ hx⟩
        have h3 : x.2.1 ∈ u.toFun ⁻¹' W (q j) := connectedComponentIn_subset _ p hx
        congr 2
        rw [hl j p hp, hl j _ h3]
        exact indicator_eq_indicator h2 rfl
      · have hx : ∀ᶠ x : (P × (Fin N → ℝ)) × u.carrier × X in 𝓝 (0, p, u.toFun p),
            x.2.2 ∈ (C j)ᶜ :=
          (continuous_snd.comp continuous_snd).continuousAt
            ((hC j).isClosed.isOpen_compl.mem_nhds fun h => hp (hCW j h).1)
        filter_upwards [hx] with x hx
        have hx' : structureAt (R j) x.2.2 = 0 := hRC j _ hx
        rw [hx', smul_zero, smul_zero]
    have hg : Continuous fun x : (P × (Fin N → ℝ)) × u.carrier × X => (x.1.1, x.2.1, x.2.2) := by
      fun_prop
    filter_upwards [eventually_all.2 hl', (hg.tendsto (0, p, u.toFun p)).eventually (hJ's.2 p)]
      with x h1 h2
    have h2' : J' x.1.1 x.2.1 x.2.2 = J' x.1.1 p x.2.2 := h2
    simp only [J₁, structureAt] at h1 ⊢
    simp only [h1, h2']
    rfl
  · -- the derivative of the structures is a commutator
    obtain ⟨c', hc'⟩ := hc' fun j => -(1 / 2) * c j
    refine ⟨c', fun ξ p b => ?_⟩
    have h1 := fderiv_conjugateStructure (hJ's.1 p) (R := R' p) (u.toFun p) c'
      (curveDeriv u.toFun p (turn b))
    rw [sheetEquation, h0]
    refine congrArg (linearisedEquation (J p) u.toFun ξ p b + ·)
      ((congrArg (fun F : P × (Fin N → ℝ) → E => fderiv ℝ F 0 (0, c'))
        (funext fun e => ?_)).trans (h1.trans ?_))
    · exact congrArg (fun L : E →L[ℝ] E => L _) (congrFun (congrFun (hJ₁ p) e) (u.toFun p))
    have hB (b : EuclideanSpace ℝ (Fin 2)) : (∑ j, c' j • structureAt (R' p j) (u.toFun p))
        (curveDeriv u.toFun p b) = ∑ j, (-(1 / 2) * c j) • h j p b := by
      rw [← hc' l hl p b]
      simp only [mul_smul]
      rfl
    have hJJ (e : E) : structureAt (J p) (u.toFun p) (structureAt (J p) (u.toFun p) e) = -e :=
      congrArg (fun L : E →L[ℝ] E => L e) ((hJ p).comp_self (u.toFun p))
    rw [hJ'0, ← hu.curveDeriv_turn ((hJ p).comp_self _), hB, hB, turn_turn, map_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, (hh j).2.1, map_neg, map_neg, hJJ]
    module

end BareCurves
