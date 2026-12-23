/-
The cycle of the hat complex of a representative of the top generator.
-/
import Canon.FloerAnalysis.Naturality.TopGenerator
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelEquivalence

/-!
# Top cycles in the hat complex

The part of level `0` of a chain in the levels `i ≤ 0` is a chain map to the hat complex when
the sums of the counts are finite.  So a representative of the top generator gives a cycle of
the hat complex, and any two representatives give homologous cycles.  This is the cycle with
which the map of the two-handles of a subordinate triple is formed.

## Main definitions

* `FloerAnalysis.TwoHandle.topPart`: the part of level `0`.

## Main results

* `FloerAnalysis.TwoHandle.topPart_nonPositiveDifferential`: it is a chain map.
* `FloerAnalysis.TwoHandle.topPart_mem_ker`: the cycle.
* `FloerAnalysis.TwoHandle.topPart_sub_mem_range`: two representatives.
-/

noncomputable section

open scoped Manifold ContDiff
open HeegaardFloer Set

namespace FloerAnalysis.TwoHandle

/-- The part of level `0` of a chain in the levels `i ≤ 0`. -/
def topPart (G : Type*) : (G × ↥(Iic (0 : ℤ)) →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2) :=
  Finsupp.lcomapDomain (fun x => (x, ⟨0, le_refl (0 : ℤ)⟩)) fun _ _ h => congrArg Prod.fst h

/-- Its values. -/
theorem topPart_apply {G : Type*} (v : G × ↥(Iic (0 : ℤ)) →₀ ZMod 2) (x : G) :
    topPart G v x = v (x, ⟨0, le_refl (0 : ℤ)⟩) :=
  rfl

/-- The part of level `0` of a term of negative level. -/
theorem topPart_single_of_neg {G : Type*} (x : G) {i : ↥(Iic (0 : ℤ))} (h : (i : ℤ) < 0)
    (r : ZMod 2) : topPart G (Finsupp.single (x, i) r) = 0 :=
  Finsupp.ext fun _ => Finsupp.single_eq_of_ne fun e =>
    h.ne (congrArg (fun q => (q.2 : ℤ)) e).symm

/-- The part of level `0` of a term of level `0`. -/
theorem topPart_single_zero {G : Type*} (x : G) (h : (0 : ℤ) ∈ Iic (0 : ℤ)) (r : ZMod 2) :
    topPart G (Finsupp.single (x, ⟨0, h⟩) r) = r • Finsupp.single x 1 := by
  classical
  refine Finsupp.ext fun z => ?_
  rw [topPart_apply, Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [Prod.mk.injEq, and_true, smul_eq_mul, mul_ite, mul_one, mul_zero]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k : ℕ} [Subsingleton (Fin k)] {a b : Fin d → Set S} [Finite ↥(torus a ∩ torus b)]
  {w : Fin k → S} {i₀ : Fin k}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  (hfin : FlavourLevels.IsSummable (fun x y : ↥(torus a ∩ torus b) =>
    levelCount SymmetricProductSpace.mk a b (w i₀) J x.1 y.1) (Iic (0 : ℤ)))

include hfin in
/-- **The part of level `0` commutes with the differentials.** -/
theorem topPart_nonPositiveDifferential (v : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ZMod 2) :
    topPart ↥(torus a ∩ torus b) (nonPositiveDifferential a b (w i₀) J v) =
      hatFloerDifferential SymmetricProductSpace.mk a b w w J (topPart ↥(torus a ∩ torus b) v) := by
  induction v using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, map_zero]
    exact (map_zero (hatFloerDifferential SymmetricProductSpace.mk a b w w J)).symm
  | add u u' hu hu' =>
    rw [map_add, map_add, map_add, hu, hu']
    exact (map_add (hatFloerDifferential SymmetricProductSpace.mk a b w w J) _ _).symm
  | single p r =>
    obtain ⟨x, i, hi⟩ := p
    refine Finsupp.ext fun y => ?_
    rw [topPart_apply]
    refine (FlavourLevels.levelMap_single_apply hfin x ⟨i, hi⟩ r y ⟨0, le_refl (0 : ℤ)⟩).trans ?_
    rw [sub_zero]
    rcases (show i ≤ 0 from hi).lt_or_eq with h | rfl
    · have hx := topPart_single_of_neg (i := ⟨i, hi⟩) x h r
      refine (mul_eq_zero_of_right r (if_pos h)).trans (Eq.symm ?_)
      exact (congrArg (fun u => hatFloerDifferential SymmetricProductSpace.mk a b w w J u y)
        hx).trans ((congrArg (fun u => u y)
          (map_zero (hatFloerDifferential SymmetricProductSpace.mk a b w w J))).trans rfl)
    · have hx := topPart_single_zero x hi r
      refine Eq.symm ((congrArg (fun u =>
        hatFloerDifferential SymmetricProductSpace.mk a b w w J u y) hx).trans ?_)
      exact (congrArg (fun u => u y) (map_smul (hatFloerDifferential SymmetricProductSpace.mk a b w
        w J) r _)).trans (congrArg (r * ·) (MinusTriangle.levelCount_zero w i₀ J x y))

variable {θ θ' : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ZMod 2}

include hfin in
/-- **A representative of the top generator gives a cycle of the hat complex.** -/
theorem topPart_mem_ker (h : IsTopGenerator a b (w i₀) J θ) :
    topPart ↥(torus a ∩ torus b) θ ∈
      LinearMap.ker (hatFloerDifferential SymmetricProductSpace.mk a b w w J) := by
  obtain ⟨-, M, e, -, -, hcyc, -⟩ := h
  show hatFloerDifferential SymmetricProductSpace.mk a b w w J (topPart ↥(torus a ∩ torus b) θ) = 0
  refine (topPart_nonPositiveDifferential hfin θ).symm.trans ?_
  exact (congrArg (topPart ↥(torus a ∩ torus b)) hcyc).trans (map_zero _)

omit [Finite ↥(torus a ∩ torus b)] in
/-- The class of the top generator is one. -/
private theorem sub_mem_range_nonPositive {z : S}
    {θ θ' : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (h : IsTopGenerator a b z J θ) (h' : IsTopGenerator a b z J θ') :
    θ' - θ ∈ LinearMap.range (nonPositiveDifferential a b z J) := by
  obtain ⟨hone, M, e, hM, hθ, hdθ, hθne, htop, habove⟩ := h
  obtain ⟨-, M', e', hM', hθ', hdθ', hθ'ne, -, habove'⟩ := h'
  obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.2
    (show θ ≠ 0 from fun h => hθne (h ▸ zero_mem _))
  -- the lifts differ by a constant on torsion generators
  have shift : ∀ q, IsTorsionGenerator a b z q → M' q = M q + (M' p.1 - M p.1) := fun q hq => by
    obtain ⟨φ, μ, n, hμ, hn⟩ := hone q p.1 hq (hθ p hp).1
    linarith [hM q p.1 hq (hθ p hp).1 φ μ n hμ hn, hM' q p.1 hq (hθ p hp).1 φ μ n hμ hn]
  have hθ'M : IsHomogeneousTorsion a b z M (e' - (M' p.1 - M p.1)) θ' := fun q hq =>
    ⟨(hθ' q hq).1, by linarith [shift q.1 (hθ' q hq).1, (hθ' q hq).2]⟩
  have hθM' : IsHomogeneousTorsion a b z M' (e + (M' p.1 - M p.1)) θ := fun q hq =>
    ⟨(hθ q hq).1, by linarith [shift q.1 (hθ q hq).1, (hθ q hq).2]⟩
  rcases lt_trichotomy e (e' - (M' p.1 - M p.1)) with hlt | heq | hgt
  · exact absurd (habove _ θ' hlt hθ'M hdθ') hθ'ne
  · exact (htop θ' (heq ▸ hθ'M) hdθ').resolve_left hθ'ne
  · exact absurd (habove' _ θ (by linarith) hθM' hdθ) hθne

include hfin in
/-- **Two representatives give homologous cycles.** -/
theorem topPart_sub_mem_range (h : IsTopGenerator a b (w i₀) J θ)
    (h' : IsTopGenerator a b (w i₀) J θ') :
    topPart ↥(torus a ∩ torus b) θ' - topPart ↥(torus a ∩ torus b) θ ∈
      LinearMap.range (hatFloerDifferential SymmetricProductSpace.mk a b w w J) := by
  obtain ⟨η, hη⟩ := sub_mem_range_nonPositive h h'
  exact ⟨topPart ↥(torus a ∩ torus b) η, (topPart_nonPositiveDifferential hfin η).symm.trans
    ((congrArg (topPart ↥(torus a ∩ torus b)) hη).trans (map_sub _ _ _))⟩

end FloerAnalysis.TwoHandle

end
