/-
Excluded symbols over the projective plane with at most one cone point.
-/
import Canon.Bridge.Proofs.Manifold3.Incompressible
import Canon.Bridge.Proofs.Manifold3.SeifertProjective.Main
import Canon.Bridge.Proofs.Manifold3.SeifertThree.Blocks
import Canon.Lemmas.Manifold3.SeifertFibred.Transport
import Canon.Lemmas.Manifold3.SeifertIsotopy.BlocksFibration
import Canon.Lemmas.Surface.CrosscapAntipodal
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.RecognitionSphere
import Canon.Other.Proofs.Lemmas.Manifold.ProjectivePlane

/-!
# Recognition of the symbols over the projective plane with at most one pair

The bundle over the Möbius band in such a manifold has a second fibration, over a disc with two
cone points of order two. Either it extends over the remaining solid torus, and then the manifold
has a system of tubes with multiplicities `(2, 2, n)` over the sphere or is the 3-sphere, a lens
space or `S² × S¹`, or the manifold is the quotient of `S² × S¹` by `(y, v) ↦ (-y, v⁻¹)`.

## Main results

* `Manifold3.SeifertFibration.exists_prism_system_of_isSeifertManifold`
* `Manifold3.SeifertFibration.HasInvariants.prism_or_sphereCircle_quotient`
-/

open Set Topology
open scoped Manifold ContDiff

namespace Manifold3.SeifertFibration

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- A Seifert manifold over the sphere with slopes of denominators `n`, `2`, `2` has a system of
tubes with multiplicities `(2, 2, n)`, or is the 3-sphere, a lens space or `S² × S¹`. -/
theorem exists_prism_system_of_isSeifertManifold (o : Manifold.Orientation (𝓡 3) M)
    (hM : IsOrientableManifold M) {r₀ r₁ r₂ : ℚ} (h₁ : r₁.den = 2) (h₂ : r₂.den = 2)
    (h : IsSeifertManifold 0 0 [r₀, r₁, r₂] M) :
    (∃ (S : SeifertFibration M) (V : Fin 4 → S.FibredTube) (n : ℕ), 2 ≤ n ∧
      Surface.IsOfType (Quotient S.fibres) 0 0 0 ∧ S.IsTubeSystem V ∧
      (V 1).α = 2 ∧ (V 2).α = 2 ∧ (V 3).α = n) ∨
    (Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∨
      (∃ (p : ℕ) (q : ℤ), 2 ≤ p ∧ IsCoprime (p : ℤ) q ∧ Nonempty (M ≃ₜ LensSpace p q)) ∨
      Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)) := by
  let q : Fin 3 → ℚ := ![r₀, r₁, r₂]
  have hcop : ∀ i, IsCoprime (q i).num ((q i).den : ℤ) := fun i =>
    Int.isCoprime_iff_nat_coprime.2 (by simpa using (q i).reduced)
  choose u v huv using hcop
  obtain ⟨M₀, _, _, _, _, _, o₀, ⟨B⟩⟩ := KeyChain.exists_seifertBlocks (fun i => (q i).num)
    (fun i => ((q i).den : ℤ)) (fun i => -v i) u fun i => by linarith [huv i]
  have h0 : IsSeifertManifold 0 0 [r₀, r₁, r₂] M₀ := by
    have h := B.isSeifertManifold fun i => by exact_mod_cast (q i).pos
    simpa [Rat.num_div_den, q] using h
  obtain ⟨e⟩ := nonempty_homeomorph_of_isSeifertManifold_three h0 h
  obtain ⟨S, V, ⟨b⟩, hV0, hVα, hdisj, hreg⟩ := B.exists_seifertFibration_tubes
    (fun i => by exact_mod_cast (q i).pos) (hM.of_homeomorph e.symm)
  have hα : ∀ i : Fin 3, (V i.succ).α = (q i).den := fun i => by exact_mod_cast hVα i
  have hfib : ∀ x y, S.fibres x y ↔ (S.map e).fibres (e x) (e y) := fun x y => by
    show S.fibres x y ↔ S.fibres (e.symm (e x)) (e.symm (e y))
    simp
  obtain ⟨g⟩ := nonempty_homeomorph_quotient e hfib
  have hB : Surface.IsOfType (Quotient (S.map e).fibres) 0 0 0 :=
    Surface.isOfType_onePoint_complex.of_homeomorph (b.symm.trans g)
  rcases Nat.lt_or_ge r₀.den 2 with hn | hn
  · refine Or.inr ?_
    have h01 : (V 1).α = 1 := by
      have := r₀.pos
      have := hα 0
      simp only [q, Fin.succ_zero_eq_one, Matrix.cons_val_zero] at this
      omega
    let W : Fin 3 → S.FibredTube := ![V 0, V 2, V 3]
    have hW : S.IsTubeSystem W := by
      refine FurtherNotions.isTubeSystem_of_forall_regular (fun i k hik => ?_) hV0 (fun i => ?_)
        fun x hx => ?_
      · fin_cases i <;> fin_cases k <;> first | exact absurd rfl hik | exact hdisj (by decide)
      · fin_cases i
        · exact ((hα 1).trans h₁).ge
        · exact ((hα 2).trans h₂).ge
      · by_cases h1 : x ∈ (V 1).core
        · exact ⟨V 1, h1, h01⟩
        · refine hreg x fun i => ?_
          fin_cases i
          exacts [h1, hx 0, hx 1]
    exact (hW.map e hfib).sphere_or_lensSpace_or_product o le_rfl hB
  · have hV : S.IsTubeSystem V := FurtherNotions.isTubeSystem_of_forall_regular hdisj hV0 (fun i => by
      rw [hα]
      fin_cases i
      exacts [hn, h₁.ge, h₂.ge]) hreg
    exact Or.inl ⟨S.map e, _, r₀.den, hn, hB, (hV.map e hfib).comp_perm (finRotate 3),
      (hα 1).trans h₁, (hα 2).trans h₂, hα 0⟩

/-- A symbol over the projective plane with at most one pair gives a system of tubes over the
sphere with multiplicities `(2, 2, n)`, one of the manifolds over the sphere with two cone points,
or the quotient of `S² × S¹` by `(y, v) ↦ (-y, v⁻¹)`. -/
theorem HasInvariants.prism_or_sphereCircle_quotient {o : Manifold.Orientation (𝓡 3) M}
    {S : SeifertFibration M} {I : SeifertSymbol} (h : S.HasInvariants o I)
    (ho : I.orientableBase = false) (hg : I.genus = 1) (hc : Multiset.card I.pairs ≤ 1) :
    (∃ (S : SeifertFibration M) (V : Fin 4 → S.FibredTube) (n : ℕ), 2 ≤ n ∧
      Surface.IsOfType (Quotient S.fibres) 0 0 0 ∧ S.IsTubeSystem V ∧
      (V 1).α = 2 ∧ (V 2).α = 2 ∧ (V 3).α = n) ∨
    (Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∨
      (∃ (p : ℕ) (q : ℤ), 2 ≤ p ∧ IsCoprime (p : ℤ) q ∧ Nonempty (M ≃ₜ LensSpace p q)) ∨
      Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)) ∨
    ∃ π : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle → M, Continuous π ∧
      Function.Surjective π ∧ ∀ a b, π a = π b ↔ b = a ∨ b = (-a.1, a.2⁻¹) := by
  obtain ⟨hB, r, V, σ, β, hV, -, -, -, -, hpairs⟩ := h
  rw [ho, if_neg (by simp), hg] at hB
  have hr : r ≤ 1 := by simpa [hpairs] using hc
  obtain ⟨q, hq, hker⟩ := Canon.nonempty_homeomorph_realProjectivePlane_iff.1
    ⟨Homeomorph.refl Canon.RealProjectivePlane⟩
  have := Canon.RealProjectivePlane.t2Space
  have hP := Surface.isNonorientableOfGenus_one_of_antipodal hq hker
  have hle : S.regularPartᶜ.encard ≤ 1 := by
    refine (encard_le_encard (t := range fun i : Fin r => S.fibreMk (V i.succ).centre)
      fun b hb => ?_).trans ?_
    · simpa [hV.mem_regularPart_iff, eq_comm] using hb
    · rw [← image_univ]
      refine (encard_image_le _ _).trans ?_
      simpa using hr
  obtain ⟨p, k, φ, P, -, hpk, hφ, hPc, hflip, hPker, hcov, hmeet, hbd, hcore⟩ :=
    S.exists_band_and_tube o (hB.nonempty_homeomorph hP) hle
  rcases exists_isSeifertManifold_or_meridian hPc hflip hPker hφ hpk hcov hmeet hbd hcore with
    ⟨r₀, r₁, r₂, h₁, h₂, hS⟩ | ⟨ψ, hψ, hψr, hψmeet, hmer⟩
  · exact (exists_prism_system_of_isSeifertManifold o S.isOrientableManifold h₁ h₂ hS).imp_right
      Or.inl
  · exact Or.inr (Or.inr
      (exists_sphereCircle_quotient hPc hflip hPker hψ (by rwa [hψr]) hψmeet hmer))

end Manifold3.SeifertFibration
