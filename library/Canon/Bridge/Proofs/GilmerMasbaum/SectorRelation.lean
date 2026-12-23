/-
The relation of links with two lollipops and meridians round one hole.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.BoxRelation
import Canon.Bridge.Proofs.GilmerMasbaum.SectorChart

/-!
# Two lollipops and meridians round one hole

Let links agree outside coordinates round one hole, and let them consist there of a tangle from
the lines to the legs of the petals below, of the petals through the box over the hole with `i`
meridians, and of a tangle from the legs above to the lines.  Weighted by the coefficients of two
morphisms and of a polynomial, their classes sum to those of flat links of any combination of
matchings equal to the band of the petals between the two morphisms, times the value of the
polynomial.

## Main definitions

* `Canon.BHMVPlanar.sectorLinkSet`: the framed points of such a link in the coordinates.
* `Canon.BHMVPlanar.flatLinkSet`: those of a flat link.

## Main results

* `Canon.BHMVPlanar.sum_smul_mk_sector_eq`
-/

noncomputable section

open Set Function Module Bundle CategoryTheory
open Canon.PlanarMatching (petalSize)
open Canon.Skein (IsPlanarTangle IsPositiveEmbedding)
open Canon.Skein.Encircling (planarLift inBox loopedRow rootPoly)
open Canon.Skein.BoxAlgebra.TailEnds (stripTails)
open Canon.Skein.LineKink (Space framed)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The positions of lines in the strip round the hole. -/
def stripRow {m : ℕ} (x : Fin m → ℝ) (r : Fin m) : ℝ := (x r - 3) / 2

variable (I) in
/-- The framed points in the coordinates of two tangles, the petals through the box and meridians
at the levels `τ`. -/
def sectorLinkSet (Φ : Space → M) {a b : Fin 1 → ℕ}
    (B : ∀ j, PetalBox (netHeight 1) (petalCentre j) (a j) (b j)) {m n : ℕ} (x : Fin m → ℝ)
    (x' : Fin n → ℝ) (T₁ T₂ : Set (ℝ × ℝ)) (τ : Finset ℝ) : Set (TangentBundle I M) :=
  framed I (Φ ∘ slabMap sectorMap) ''
      planarLift (sectorSet B T₁ T₂ ∪ stripTails (stripRow x) (stripRow x')) ∪
    framed I (Φ ∘ slabMap (B 0).chart) '' inBox (loopedRow (B 0).row τ)

variable (I) in
/-- The framed points in the coordinates of a flat set with the tails of the lines. -/
def flatLinkSet (Φ : Space → M) {m n : ℕ} (x : Fin m → ℝ) (x' : Fin n → ℝ) (W : Set (ℝ × ℝ)) :
    Set (TangentBundle I M) :=
  framed I (Φ ∘ slabMap sectorMap) '' planarLift (W ∪ stripTails (stripRow x) (stripRow x'))

variable [T2Space M] {K : Type*} [Field K] {A : Kˣ} {δ : K} {o : ManifoldOrientation I M}
  {Φ : Space → M} (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0)
  (hE : finrank ℝ E = 3) (hΦ : IsPositiveEmbedding o Φ)
include hδA hδ hE hΦ

/-- **Two lollipops round one hole.** The classes of the links with two tangles, petals and
meridians, weighted by two morphisms and a polynomial, give the classes of the flat links of the
band between the morphisms, times the value of the polynomial. -/
theorem sum_smul_mk_sector_eq {a b : Fin 1 → ℕ}
    (B : ∀ j, PetalBox (netHeight 1) (petalCentre j) (a j) (b j)) {q : Polynomial K}
    (hq : rootPoly A (a 0 + b 0) ∣ q) (hdet : IsUnit (TL.gramMatrix δ (a 0 + b 0)).det)
    {m n : ℕ} {x : Fin m → ℝ} {x' : Fin n → ℝ} (hx : ∀ r, |x r - 3| < 2)
    (hx' : ∀ r, |x' r - 3| < 2) (hxi : Injective x) (hxi' : Injective x')
    (cP : PlanarMatching m (petalSize a) → K) (cR : PlanarMatching (petalSize b) n → K)
    {T₁ : PlanarMatching m (petalSize a) → Set (ℝ × ℝ)}
    {T₂ : PlanarMatching (petalSize b) n → Set (ℝ × ℝ)}
    {k₁ : PlanarMatching m (petalSize a) → ℕ} {k₂ : PlanarMatching (petalSize b) n → ℕ}
    (hT₁ : ∀ P, IsPlanarTangle x (petalRow a) (-2) (-(4 / 5)) (T₁ P) P (k₁ P))
    (hT₁' : ∀ P, ∀ w ∈ T₁ P, |w.1 - 3| < 2)
    (hT₂ : ∀ R, IsPlanarTangle (petalRow b) x' (netHeight 1 + 4 / 5) 9 (T₂ R) R (k₂ R))
    (hT₂' : ∀ R, ∀ w ∈ T₂ R, |w.1 - 3| < 2)
    {τ : ℕ → Finset ℝ} (hτ : ∀ i ≤ q.natDegree, (τ i).card = i ∧ ∀ t ∈ τ i, |t| < 3 / 4)
    {O : Set (TangentBundle I M)} (hO : Disjoint (TotalSpace.proj '' O) (range Φ))
    {L : PlanarMatching m (petalSize a) → PlanarMatching (petalSize b) n → ℕ → FramedLink I M}
    (hL : ∀ P R, ∀ i ≤ q.natDegree,
      (L P R i).support = O ∪ sectorLinkSet I Φ B x x' (T₁ P) (T₂ R) (τ i))
    {ν : Type*} (U : Finset ν) (cV : ν → K) {D : ν → PlanarMatching m n} {k : ν → ℕ}
    {W : ν → Set (ℝ × ℝ)}
    (hW : ∀ v ∈ U, IsPlanarTangle (stripRow x) (stripRow x') (-1) 1 (W v) (D v) (k v))
    (hW' : ∀ v ∈ U, ∀ z ∈ W v, |z.1| < 1)
    {V : ν → FramedLink I M} (hV : ∀ v ∈ U, (V v).support = O ∪ flatLinkSet I Φ x x' (W v))
    (hTL : ∑ P, ∑ R, (cP P * cR R) • (TL.diagram δ P ≫ TL.petalBand δ a b ≫ TL.diagram δ R) =
      ∑ v ∈ U, cV v • TL.diagram δ (D v)) :
    ∑ P, ∑ R, ∑ i ∈ Finset.range (q.natDegree + 1),
        (cP P * (δ ^ k₁ P)⁻¹ * (cR R * (δ ^ k₂ R)⁻¹ * q.coeff i)) •
          SkeinModule.mk o K A (L P R i) =
      q.eval δ • ∑ v ∈ U, (cV v * (δ ^ k v)⁻¹) • SkeinModule.mk o K A (V v) := by
  obtain ⟨hφ, hψ⟩ := isPositiveEmbedding_sector B hΦ
  have hrow : ∀ {l : ℕ} {y : Fin l → ℝ}, (∀ r, |y r - 3| < 2) → ∀ r, |stripRow y r| < 1 :=
    fun {l y} h r => by
      rw [stripRow, abs_div, div_lt_one (by norm_num)]
      simpa using h r
  have hinj : ∀ {l : ℕ} {y : Fin l → ℝ}, Injective y → Injective (stripRow y) :=
    fun {l y} h r r' e => h (by simp only [stripRow] at e; linarith)
  have h := Skein.BoxAlgebra.sum_coeff_smul_mk_eq_of_box hδA hδ hE hφ hψ
    (isSubChart_sectorBox B) (hrow hx) (hrow hx') (hinj hxi) (hinj hxi') (B 0).strictMono_row
    (B 0).abs_row_lt hq hdet (Finset.univ : Finset (_ × _)) U (fun j => cP j.1 * cR j.2)
    (S := fun j => sectorSet B (T₁ j.1) (T₂ j.2)) (fun j => k₁ j.1 + k₂ j.2)
    (fun j => sectorMatching j.1 j.2) (fun j => sectorLoops j.1 j.2)
    (fun j _ => abs_fst_sectorSet_lt B (hT₁' _) (hT₂' _))
    (fun u hu _ => abs_sectorBox_fst_lt B hu.le) (fun j _ r => sectorBox_end_mem B r)
    (fun j _ u hu₁ hu₂ => ?_) (fun j _ T => isPlanarTangle_sectorSet B (hT₁ _) (hT₂ _) T)
    (O := O) (hO.mono_right (range_comp_subset_range _ _)) hτ (L := fun j => L j.1 j.2)
    (fun j _ i hi => by rw [union_assoc]; exact hL j.1 j.2 i hi)
    (fun v => q.eval δ * cV v) hW hW' hV ?_
  · rw [Finset.smul_sum]
    refine Eq.trans ?_ (h.trans (Finset.sum_congr rfl fun v _ => by rw [smul_smul, mul_assoc]))
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun R _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, pow_add, mul_inv]
    congr 1
    ring
  · obtain ⟨h₁, h₂⟩ := sectorBox_notMem B (hT₁ j.1) (hT₂ j.2) hu₁ hu₂
    rintro (hm | hm)
    · exact h₁ hm
    · obtain ⟨h₃, h₄⟩ := abs_lt.1 h₂
      rcases hm with hm | hm <;> linarith [hm.1]
  · rw [Fintype.sum_prod_type]
    simp only [sum_smul_sectorMatching, smul_comm (_ * _) (q.eval δ), ← Finset.smul_sum, hTL]
    simp only [Finset.smul_sum, smul_smul]

end Canon.BHMVPlanar

end
