/-
The square of the circle round a hole is symmetric on the paths of forks.
-/
import Canon.Bridge.Proofs.WRT.SO3Form.BandBend
import Canon.Bridge.Proofs.WRT.SO3Form.BunchSymmetry
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CircleStrand
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LongitudeTwist.Circle

/-!
# Symmetry of the circle round a hole

The operator of the circle round a hole adds an innermost strand to the petal of the hole, so its
square keeps the parity of the colours.  The band carries the two strands to two caps above it and
turns over to the band of the colours exchanged, so the matrix entries of the square between two
morphisms from no points are real and symmetric in them.

## Main results

* `Canon.BHMVPlanar.exists_mem_apply_eq_of_adds`: the symmetry for an operator adding longitudes;
* `Canon.BHMVPlanar.exists_mem_apply_eq_of_ring`: the symmetry for the circle of the standard
  surface.
-/

noncomputable section

open CategoryTheory Finset Function
open Canon.PlanarMatching (petalSize)
open Canon.StrandShift (rowOffset)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open StandardSurface (sqDist innerRadius plane)
open HandlebodyProfile (Surface)
open Canon.RegularFunction (incl)

variable {g m : ℕ} {A : ℂˣ} {δ : ℂ} {R : Subring ℂ}
  {Φr : ∀ n k : ℕ, (TLCat.of δ n ⟶ TLCat.of δ k) →ₗ[ℂ] (TLCat.of δ k ⟶ TLCat.of δ n)}
  {a a' : Fin g → ℕ} {f : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a)}
  {f' : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a')}
  {ψ ψ' : bhmvStateSpace ℂ A [g] →ₗ[ℂ] ℂ}

/-- **The square of an operator adding longitudes is symmetric.**  If two functionals are, on the
vectors of the rows of even petals up to `2 m`, the pairings through the band with two reflected
integral morphisms, then each at the image of the vector of the other morphism under the square
has one and the same value, which is in the subring. -/
theorem exists_mem_apply_eq_of_adds (hm : 1 ≤ m)
    (hδA : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hδ0 : δ ≠ 0) (hδR : δ ∈ R)
    (hinv : ∀ x ∈ R, x⁻¹ ∈ R)
    (hΦr : ∀ n k (D : PlanarMatching n k), Φr n k (TL.diagram δ D) = TL.diagram δ D.reflect)
    {k : Fin g} {T : Module.End ℂ (bhmvStateSpace ℂ A [g])}
    (hT : (longitudeKind (genera := [g]) 0
      (⟨k, by simp⟩ : Fin [g][((0 : Fin [g].length) : ℕ)])).Adds T)
    (ha : ∀ j, Even (a j) ∧ a j ≤ 2 * m - 2) (ha' : ∀ j, Even (a' j) ∧ a' j ≤ 2 * m - 2)
    (hf : f ∈ TL.integralHoms R δ 0 (petalSize a))
    (hf' : f' ∈ TL.integralHoms R δ 0 (petalSize a'))
    (hfix : f ≫ TL.petalIdem δ a = f) (hfix' : f' ≫ TL.petalIdem δ a' = f')
    (hψ : ∀ b : Fin g → ℕ, (∀ j, Even (b j) ∧ b j ≤ 2 * m) → ∀ u,
      ψ (Submodule.mkQ _ (petalVector A δ b u)) = TL.closureTrace (u ≫
        TL.petalBand δ b a' ≫ TL.petalIdem δ a' ≫ Φr _ _ f'))
    (hψ' : ∀ b : Fin g → ℕ, (∀ j, Even (b j) ∧ b j ≤ 2 * m) → ∀ u,
      ψ' (Submodule.mkQ _ (petalVector A δ b u)) = TL.closureTrace (u ≫
        TL.petalBand δ b a ≫ TL.petalIdem δ a ≫ Φr _ _ f)) :
    ∃ t ∈ R, ψ (T (T (Submodule.mkQ _ (petalVector A δ a f)))) = t ∧
      ψ' (T (T (Submodule.mkQ _ (petalVector A δ a' f')))) = t := by
  set S := TL.stableStrands δ
  have hδA' : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 := hδA.trans (by ring)
  have hδq : δ = -qInt (A ^ 2) 2 := hδA.trans (neg_qInt_sq_two A)
  obtain ⟨τ, hτ, hτmul, hτone, hτsh, hτcup, hτcap⟩ := TL.exists_stableReflect hΦr
  have hτD : ∀ i j (D : PlanarMatching i j),
      τ (TL.stableOf (TL.diagram δ D)) = TL.stableOf (TL.diagram δ D.reflect) := fun i j D => by
    rw [hτ, hΦr]
  -- the colours with two strands more at the hole
  set up : (Fin g → ℕ) → Fin g → ℕ := fun c => update c k (c k + 1)
  set two : (Fin g → ℕ) → Fin g → ℕ := fun c => up (up c)
  set C : (Fin g → ℕ) → TL.StableTangle δ := fun c =>
    S.sh (rowOffset (up c) k + up c k) S.cup * S.sh (rowOffset c k + c k) S.cup
  set B : (Fin g → ℕ) → (Fin g → ℕ) → TL.StableTangle δ := fun c d =>
    TL.stableOf (TL.petalBand δ c d)
  have hpush : ∀ c d, B (two c) d * C c = τ (C d) * B c (two d) := fun c d => by
    have h₁ := TL.stableOf_petalBand_mul_sh_cup (δ := δ) (up c) d k
    have h₂ := TL.stableOf_petalBand_mul_sh_cup (δ := δ) c (up d) k
    simp only [B, C, two]
    rw [← mul_assoc, h₁, mul_assoc, h₂, hτmul, StrandShift.antiMap_sh S hτsh,
      StrandShift.antiMap_sh S hτsh, hτcup]
    simp only [mul_assoc]
    rfl
  have hB : ∀ c d, τ (B c d) = B d c := TL.antiMap_petalBand hτD hτmul hτone hτsh
  -- the values
  let val : (Fin g → ℕ) → (Fin g → ℕ) → TL.StableTangle δ → TL.StableTangle δ →
      TL.StableTangle δ := fun c d u v => τ v * (B (two c) d * (C c * u))
  have hτΦ : ∀ {n : ℕ} (u : TLCat.of δ 0 ⟶ TLCat.of δ n),
      TL.stableOf (Φr 0 n u) = τ (TL.stableOf u) := fun u => (hτ _ _ u).symm
  have hττ : ∀ {n : ℕ} (u : TLCat.of δ 0 ⟶ TLCat.of δ n),
      τ (τ (TL.stableOf u)) = TL.stableOf u := fun u => by
    induction u using TL.hom_induction with
    | h0 => simp
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hsingle D e => simp only [map_smul, hτD, PlanarMatching.reflect_reflect]
  have hidem : ∀ {c : Fin g → ℕ} {u : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize c)},
      u ≫ TL.petalIdem δ c = u →
      τ (TL.stableOf u) * TL.stableOf (TL.petalIdem δ c) = τ (TL.stableOf u) := fun {c u} hu => by
    conv_rhs => rw [← hu, ← TL.stableOf_mul, hτmul, hτ _ _ (TL.petalIdem δ c),
      TL.stableOf_reflect_petalIdem hΦr hδq]
  have heven : ∀ {c : Fin g → ℕ}, (∀ j, Even (c j) ∧ c j ≤ 2 * m - 2) →
      ∀ j, Even (two c j) ∧ two c j ≤ 2 * m := fun {c} hc j => by
    have h := hc j
    simp only [two, up]
    rcases eq_or_ne j k with rfl | hj
    · simp only [update_self]
      exact ⟨by rw [Nat.even_add_one, Nat.even_add_one, not_not]; exact h.1, by omega⟩
    · simp only [update_of_ne hj]
      exact ⟨h.1, by omega⟩
  have hval : ∀ (c d : Fin g → ℕ) (u : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize c))
      (v : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize d)) (φ : bhmvStateSpace ℂ A [g] →ₗ[ℂ] ℂ),
      (∀ j, Even (c j) ∧ c j ≤ 2 * m - 2) → v ≫ TL.petalIdem δ d = v →
      (∀ b : Fin g → ℕ, (∀ j, Even (b j) ∧ b j ≤ 2 * m) → ∀ w,
        φ (Submodule.mkQ _ (petalVector A δ b w)) = TL.closureTrace (w ≫
          TL.petalBand δ b d ≫ TL.petalIdem δ d ≫ Φr _ _ v)) →
      φ (T (T (Submodule.mkQ _ (petalVector A δ c u)))) = TL.closureTrace
        (TL.stableClose hδ0 0 (val c d (TL.stableOf u) (TL.stableOf v))) :=
    fun c d u v φ hc hv hφ => by
    have hrow : Submodule.mkQ _ (petalVector A δ c u) = rowVector A hδ0 c (TL.stableOf u) := by
      simp [rowVector, TL.stableClose_stableOf]
    rw [hrow, apply_rowVector_of_adds hδA' hδ0 hT, apply_rowVector_of_adds hδA' hδ0 hT,
      rowVector, LinearMap.comp_apply, LinearMap.comp_apply, hφ _ (heven hc)]
    refine congrArg TL.closureTrace ?_
    rw [← TL.stableClose_stableOf_mul, ← TL.stableOf_mul, ← TL.stableOf_mul, hτΦ, hidem hv]
    simp only [val, B, C, two, up, mul_assoc]
    rfl
  have hsymm : τ (val a a' (TL.stableOf f) (TL.stableOf f')) =
      val a' a (TL.stableOf f') (TL.stableOf f) := by
    simp only [val]
    rw [← mul_assoc (B (two a) a'), hpush, mul_assoc, hτmul, hτmul, hτmul, hττ, hB, ← mul_assoc,
      mul_assoc (τ _)]
    rw [show τ (τ (C a')) = C a' by
      simp only [C, hτmul, StrandShift.antiMap_sh S hτsh, show τ S.cup = S.cap from hτcup,
        show τ S.cap = S.cup from hτcap]]
    simp only [mul_assoc]
  have hmem : val a a' (TL.stableOf f) (TL.stableOf f') ∈ TL.stableIntegralHoms R δ 0 0 := by
    simp only [val]
    have hΦint : Φr 0 _ f' ∈ TL.integralHoms R δ (petalSize a') 0 := by
      clear hψ hfix' hψ' hsymm
      induction hf' using TL.integralHoms_induction with
      | diag D => rw [hΦr]; exact TL.diagram_mem_integralHoms _
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c hc x _ hx => rw [map_smul]; exact TL.smul_mem_integralHoms hc hx
    have hcup : S.cup ∈ TL.stableIntegralHoms R δ 0 2 :=
      TL.stableOf_mem_stableIntegralHoms (TL.diagram_mem_integralHoms (PlanarMatching.nestedCup 1))
    have hC : ∀ c : Fin g → ℕ, S.sh (rowOffset c k + c k) S.cup ∈
        TL.stableIntegralHoms R δ (petalSize c) (petalSize (up c)) := fun c => by
      have h₁ := StrandShift.rowOffset_update_of_lt c k (c k + 1) (n := g) k.isLt
      have h₂ := StrandShift.petalSize_eq_rowOffset c
      have h₃ := StrandShift.petalSize_eq_rowOffset (up c)
      have h₄ := StrandShift.rowOffset_add_two_mul_le c k
      simp only [up] at h₃ ⊢
      exact TL.pad_mem_stableIntegralHoms (k := petalSize c - (rowOffset c k + c k)) (by omega)
        (by omega) (TL.sh_mem_stableIntegralHoms _ hcup)
    rw [← hτΦ]
    exact TL.mul_mem_stableIntegralHoms hδR (TL.stableOf_mem_stableIntegralHoms hΦint)
      (TL.mul_mem_stableIntegralHoms hδR
        (TL.stableOf_mem_stableIntegralHoms (TL.petalBand_mem_integralHoms hδR hinv _ _))
        (TL.mul_mem_stableIntegralHoms hδR
          (TL.mul_mem_stableIntegralHoms hδR (hC (up a)) (hC a))
          (TL.stableOf_mem_stableIntegralHoms hf)))
  refine ⟨_, TL.closureTrace_mem_of_mem_integralHoms hδR
    (TL.stableClose_mem_integralHoms hδ0 hmem), hval a a' f f' ψ ha hfix' hψ, ?_⟩
  rw [hval a' a f' f ψ' ha' hfix hψ', ← hsymm]
  obtain ⟨u, hu⟩ := TL.mem_stableHoms_of_mem_stableIntegralHoms hmem
  rw [← hu, hτ, TL.stableClose_stableOf, TL.stableClose_stableOf, TL.closureTrace_reflect_zero hΦr]

/-- **The square of the circle round a hole is symmetric.** -/
theorem exists_mem_apply_eq_of_ring (hm : 1 ≤ m)
    (hδA : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hδ0 : δ ≠ 0) (hδR : δ ∈ R)
    (hinv : ∀ x ∈ R, x⁻¹ ∈ R)
    (hΦr : ∀ n k (D : PlanarMatching n k), Φr n k (TL.diagram δ D) = TL.diagram δ D.reflect)
    {Φ : SkeinAlgebra (StandardCollar.orientation g) ℂ A →ₐ[ℂ]
      Module.End ℂ (bhmvStateSpace ℂ A [g])}
    (hΦ : ∀ L, IsTQFTOperator (StandardCollar.isBoundaryCollar g) L
      (Φ (SkeinAlgebra.mk _ ℂ A L)))
    {k : ℕ} (hk : k < g) {γ : SimpleClosedCurve (𝓡 2) (Surface g)}
    (hγ : γ.range = {p | 0 < incl p 2 ∧
      sqDist k (k + 1) (plane p) = innerRadius k (k + 1) ^ 2})
    (ha : ∀ j, Even (a j) ∧ a j ≤ 2 * m - 2) (ha' : ∀ j, Even (a' j) ∧ a' j ≤ 2 * m - 2)
    (hf : f ∈ TL.integralHoms R δ 0 (petalSize a))
    (hf' : f' ∈ TL.integralHoms R δ 0 (petalSize a'))
    (hfix : f ≫ TL.petalIdem δ a = f) (hfix' : f' ≫ TL.petalIdem δ a' = f')
    (hψ : ∀ b : Fin g → ℕ, (∀ j, Even (b j) ∧ b j ≤ 2 * m) → ∀ u,
      ψ (Submodule.mkQ _ (petalVector A δ b u)) = TL.closureTrace (u ≫
        TL.petalBand δ b a' ≫ TL.petalIdem δ a' ≫ Φr _ _ f'))
    (hψ' : ∀ b : Fin g → ℕ, (∀ j, Even (b j) ∧ b j ≤ 2 * m) → ∀ u,
      ψ' (Submodule.mkQ _ (petalVector A δ b u)) = TL.closureTrace (u ≫
        TL.petalBand δ b a ≫ TL.petalIdem δ a ≫ Φr _ _ f)) :
    ∃ t ∈ R, ψ (Φ (SkeinAlgebra.mk _ ℂ A γ.flatLift) (Φ (SkeinAlgebra.mk _ ℂ A γ.flatLift)
        (Submodule.mkQ _ (petalVector A δ a f)))) = t ∧
      ψ' (Φ (SkeinAlgebra.mk _ ℂ A γ.flatLift) (Φ (SkeinAlgebra.mk _ ℂ A γ.flatLift)
        (Submodule.mkQ _ (petalVector A δ a' f')))) = t :=
  exists_mem_apply_eq_of_adds (k := ⟨k, hk⟩) hm hδA hδ0 hδR hinv hΦr
    (adds_flatLift_circle hk hΦ hγ) ha ha' hf hf' hfix hfix' hψ hψ'

end Canon.BHMVPlanar

end
