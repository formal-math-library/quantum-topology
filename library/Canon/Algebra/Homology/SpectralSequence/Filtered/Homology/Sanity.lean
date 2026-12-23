import Canon.Algebra.Homology.SpectralSequence.Filtered.Homology
import Canon.Algebra.Homology.SpectralSequence.Filtered.Basic.Sanity
import Canon.Algebra.Homology.SpectralSequence.Filtered.Widening.ExampleWedgeRP2Circle
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Tests for the filtration on the homology of a filtered chain complex

`F_pH_n(A)` is shown to consist of the classes of the cycles of `A` lying in `(F_pA)_n`, to
increase with `p`, to be everything where `(F_pA)_n = A_n` and zero where `(F_pA)_n = 0`, and to
be preserved by filtered chain maps. Examples: the filtration by degree and the one-step
filtration of any chain complex over any ring, a complex of abelian groups whose second homology
is nonzero, and the cellular chains of `ℝP² ∨ S¹` filtered by the subcomplex `ℝP¹`, where
`0 = F_{-1}H_1 ⊊ F_0H_1 ⊊ F_1H_1 = H_1`.
-/

namespace ChainComplex.Filtration.HomologySanity

universe v u

open CategoryTheory ChainComplex.Filtration.Sanity

section General

variable {R : Type u} [Ring R] {A : ChainComplex (ModuleCat.{v} R) ℤ} (F : A.Filtration)

/-- The inclusion `F_pA → A` carries the chain under a cycle of `F_pA` to the chain under its
image. -/
theorem iCycles_cyclesMap_ι (p n : ℤ) (c : (F.subcomplex p).cycles n) :
    (A.iCycles n).hom ((HomologicalComplex.cyclesMap (F.ι p) n).hom c) =
      ((F.ι p).f n).hom (((F.subcomplex p).iCycles n).hom c) :=
  congrArg (fun φ => ModuleCat.Hom.hom φ c) (HomologicalComplex.cyclesMap_i (F.ι p) n)

/-- A chain of degree `n` that `d` kills is the chain under a cycle. -/
theorem exists_iCycles_eq (n : ℤ) (x : A.X n) (hx : (A.d n (n - 1)).hom x = 0) :
    ∃ z : A.cycles n, (A.iCycles n).hom z = x := by
  have key : ∀ j, (ComplexShape.down ℤ).next n = j → (A.d n j).hom x = 0 := by
    intro j hj
    rw [← hj, ChainComplex.next]
    exact hx
  have hker : x ∈ LinearMap.ker (A.sc n).g.hom := key _ rfl
  exact ⟨(A.sc n).moduleCatCyclesIso.inv.hom ⟨x, hker⟩,
    congrArg (fun φ => ModuleCat.Hom.hom φ (⟨x, hker⟩ : LinearMap.ker (A.sc n).g.hom))
      (A.sc n).moduleCatCyclesIso_inv_iCycles⟩

/-- A cycle of `A` whose chain lies in `(F_pA)_n` comes from a cycle of the subcomplex `F_pA`. -/
theorem exists_cyclesMap_ι_eq (p n : ℤ) (z : A.cycles n)
    (hz : (A.iCycles n).hom z ∈ F.piece p n) :
    ∃ c : (F.subcomplex p).cycles n, (HomologicalComplex.cyclesMap (F.ι p) n).hom c = z := by
  obtain ⟨c, hc⟩ := exists_iCycles_eq (A := F.subcomplex p) n ⟨(A.iCycles n).hom z, hz⟩
    (Subtype.ext (congrArg (fun φ => ModuleCat.Hom.hom φ z) (A.iCycles_d n (n - 1))))
  refine ⟨c, (ModuleCat.mono_iff_injective (A.iCycles n)).1 inferInstance
    ((iCycles_cyclesMap_ι F p n c).trans ?_)⟩
  rw [hc]
  rfl

/-- `F_pH_n(A)` consists of the homology classes of the cycles of `A` that lie in `(F_pA)_n`. -/
theorem mem_homologyFiltration_iff (p n : ℤ) (x : A.homology n) :
    x ∈ F.homologyFiltration.piece p n ↔
      ∃ z : A.cycles n, (A.iCycles n).hom z ∈ F.piece p n ∧ (A.homologyπ n).hom z = x := by
  constructor
  · rintro ⟨h, rfl⟩
    obtain ⟨c, rfl⟩ :=
      (ModuleCat.epi_iff_surjective ((F.subcomplex p).homologyπ n)).1 inferInstance h
    refine ⟨(HomologicalComplex.cyclesMap (F.ι p) n).hom c, ?_, ?_⟩
    · rw [iCycles_cyclesMap_ι]
      exact (((F.subcomplex p).iCycles n).hom c : F.piece p n).2
    · exact (congrArg (fun φ => ModuleCat.Hom.hom φ c)
        (HomologicalComplex.homologyπ_naturality (F.ι p) n)).symm
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨c, rfl⟩ := exists_cyclesMap_ι_eq F p n z hz
    exact ⟨((F.subcomplex p).homologyπ n).hom c, congrArg (fun φ => ModuleCat.Hom.hom φ c)
      (HomologicalComplex.homologyπ_naturality (F.ι p) n)⟩

/-- The source's inclusions: `F_{p-1}H_n(A) ⊆ F_pH_n(A)`. -/
theorem homologyFiltration_pred_le (p n : ℤ) :
    F.homologyFiltration.piece (p - 1) n ≤ F.homologyFiltration.piece p n :=
  F.homologyFiltration.mono (by omega) n

/-- Where `(F_pA)_n = A_n`, the piece `F_pH_n(A)` is all of `H_n(A)`. -/
theorem homologyFiltration_eq_top (p n : ℤ) (h : F.piece p n = ⊤) :
    F.homologyFiltration.piece p n = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ n)).1 inferInstance x
  exact (mem_homologyFiltration_iff F p n _).2 ⟨z, h ▸ Submodule.mem_top, rfl⟩

/-- Where `(F_pA)_n = 0`, the piece `F_pH_n(A)` is zero. -/
theorem homologyFiltration_eq_bot (p n : ℤ) (h : F.piece p n = ⊥) :
    F.homologyFiltration.piece p n = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨z, hz, rfl⟩ := (mem_homologyFiltration_iff F p n x).1 hx
  rw [h, Submodule.mem_bot] at hz
  rw [(ModuleCat.mono_iff_injective (A.iCycles n)).1 inferInstance (hz.trans (map_zero _).symm),
    map_zero]
  exact zero_mem _

/-- A chain map that carries `F_pA` into `G_pB` for every `p` carries `F_pH_n(A)` into
`G_pH_n(B)`. -/
theorem map_homologyFiltration_le {B : ChainComplex (ModuleCat.{v} R) ℤ} (G : B.Filtration)
    (f : A ⟶ B) (hf : ∀ p n, ∀ x ∈ F.piece p n, (f.f n).hom x ∈ G.piece p n) (p n : ℤ) :
    (F.homologyFiltration.piece p n).map (HomologicalComplex.homologyMap f n).hom ≤
      G.homologyFiltration.piece p n := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, hz, rfl⟩ := (mem_homologyFiltration_iff F p n x).1 hx
  refine (mem_homologyFiltration_iff G p n _).2
    ⟨(HomologicalComplex.cyclesMap f n).hom z, ?_, ?_⟩
  · have h : (B.iCycles n).hom ((HomologicalComplex.cyclesMap f n).hom z) =
        (f.f n).hom ((A.iCycles n).hom z) :=
      congrArg (fun φ => ModuleCat.Hom.hom φ z) (HomologicalComplex.cyclesMap_i f n)
    rw [h]
    exact hf p n _ hz
  · exact (congrArg (fun φ => ModuleCat.Hom.hom φ z)
      (HomologicalComplex.homologyπ_naturality f n)).symm

end General

section Examples

variable {R : Type u} [Ring R] (A : ChainComplex (ModuleCat.{v} R) ℤ)

/-- For the filtration by degree, `F_pH_n(A) = H_n(A)` for `n ≤ p`; in particular the top piece
`F_pH_p(A)` is everything. -/
theorem byDegree_homologyFiltration_of_le {p n : ℤ} (h : n ≤ p) :
    (byDegree A).homologyFiltration.piece p n = ⊤ :=
  homologyFiltration_eq_top _ p n (byDegree_piece_of_le A h)

/-- For the filtration by degree, `F_pH_n(A) = 0` for `n > p`. -/
theorem byDegree_homologyFiltration_of_lt {p n : ℤ} (h : p < n) :
    (byDegree A).homologyFiltration.piece p n = ⊥ :=
  homologyFiltration_eq_bot _ p n (byDegree_piece_of_lt A h)

/-- For the one-step filtration, `F_pH_*(A) = H_*(A)` for `p ≥ 0`. -/
theorem oneStep_homologyFiltration_of_nonneg {p : ℤ} (h : 0 ≤ p) (n : ℤ) :
    (oneStep A).homologyFiltration.piece p n = ⊤ :=
  homologyFiltration_eq_top _ p n (oneStep_piece_of_nonneg A h n)

/-- For the one-step filtration, `F_pH_*(A) = 0` for `p < 0`. -/
theorem oneStep_homologyFiltration_of_neg {p : ℤ} (h : p < 0) (n : ℤ) :
    (oneStep A).homologyFiltration.piece p n = ⊥ :=
  homologyFiltration_eq_bot _ p n (oneStep_piece_of_neg A h n)

/-- The notion is used over a noncommutative ring: for a complex of modules over the ring of
`2 × 2` integer matrices, filtered by degree, the top piece `F_pH_p` is everything and
`F_{p-1}H_p` is zero. -/
theorem byDegree_homologyFiltration_matrix
    (B : ChainComplex (ModuleCat.{0} (Matrix (Fin 2) (Fin 2) ℤ)) ℤ) (p : ℤ) :
    (byDegree B).homologyFiltration.piece p p = ⊤ ∧
      (byDegree B).homologyFiltration.piece (p - 1) p = ⊥ :=
  ⟨byDegree_homologyFiltration_of_le B le_rfl, byDegree_homologyFiltration_of_lt B (by omega)⟩

/-- The differential of `twoComplex` out of degree `2` vanishes. -/
theorem twoComplex_d_two (j : ℤ) : twoComplex.d 2 j = 0 := by
  show (if (2 : ℤ) = 1 ∧ j = 0 then ModuleCat.ofHom (2 • LinearMap.id) else 0 :
    ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) = 0
  exact if_neg fun h => by omega

/-- The differential of `twoComplex` into degree `2` vanishes. -/
theorem twoComplex_d_to_two (i : ℤ) : twoComplex.d i 2 = 0 := by
  show (if i = 1 ∧ (2 : ℤ) = 0 then ModuleCat.ofHom (2 • LinearMap.id) else 0 :
    ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) = 0
  exact if_neg fun h => by omega

/-- `H_2` of `twoComplex` is not zero: the differentials into and out of degree `2` vanish, so
`H_2 ≅ ℤ`. -/
theorem twoComplex_homology_two_nontrivial : Nontrivial (twoComplex.homology 2) :=
  (((twoComplex.isoHomologyπ 3 2 (by simp) (twoComplex_d_to_two 3)).symm ≪≫
    twoComplex.iCyclesIso 2 1 (by simp) (twoComplex_d_two 1)).toLinearEquiv.trans
      (coord 2)).toEquiv.nontrivial

/-- In `twoComplex` filtered by degree, the filtration of `H_2` jumps at `p = 2`:
`F_1H_2 = 0 ≠ H_2 = F_2H_2`. -/
theorem twoComplex_byDegree_homologyFiltration_jump :
    (byDegree twoComplex).homologyFiltration.piece 1 2 = ⊥ ∧
      (byDegree twoComplex).homologyFiltration.piece 2 2 = ⊤ ∧
      (byDegree twoComplex).homologyFiltration.piece 1 2 ≠
        (byDegree twoComplex).homologyFiltration.piece 2 2 := by
  have h1 := byDegree_homologyFiltration_of_lt twoComplex (by omega : (1 : ℤ) < 2)
  have h2 := byDegree_homologyFiltration_of_le twoComplex (le_refl (2 : ℤ))
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  have := twoComplex_homology_two_nontrivial
  exact bot_ne_top

/-- In `twoComplex` with the one-step filtration, the filtration of `H_2` jumps at `p = 0`:
`F_{-1}H_2 = 0 ≠ H_2 = F_0H_2`. -/
theorem twoComplex_oneStep_homologyFiltration_jump :
    (oneStep twoComplex).homologyFiltration.piece (-1) 2 = ⊥ ∧
      (oneStep twoComplex).homologyFiltration.piece 0 2 = ⊤ ∧
      (oneStep twoComplex).homologyFiltration.piece (-1) 2 ≠
        (oneStep twoComplex).homologyFiltration.piece 0 2 := by
  have h1 := oneStep_homologyFiltration_of_neg twoComplex (by omega : (-1 : ℤ) < 0) 2
  have h2 := oneStep_homologyFiltration_of_nonneg twoComplex (le_refl (0 : ℤ)) 2
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  have := twoComplex_homology_two_nontrivial
  exact bot_ne_top

end Examples

section Wedge

open FilteredHomologyExample

/-- The filtration of the chains of `X = ℝP² ∨ S¹` vanishes in negative filtration degrees. -/
theorem filt_piece_of_neg {p : ℤ} (h : p < 0) (n : ℤ) : filt.piece p n = ⊥ := by
  show (if p < 0 then ⊥ else if p = 0 then rp1Chains n else ⊤ : Submodule ℤ (chains.X n)) = ⊥
  exact if_pos h

/-- The filtration of the chains of `X = ℝP² ∨ S¹` is everything in positive filtration
degrees. -/
theorem filt_piece_of_pos {p : ℤ} (h : 0 < p) (n : ℤ) : filt.piece p n = ⊤ := by
  show (if p < 0 then ⊥ else if p = 0 then rp1Chains n else ⊤ : Submodule ℤ (chains.X n)) = ⊤
  rw [if_neg (by omega), if_neg (by omega)]

/-- For `X = ℝP² ∨ S¹` filtered by `∅ ⊆ ℝP¹ ⊆ X`, the filtration of `H_1(X) = ℤ/2 ⊕ ℤ` has
three distinct steps: `F_{-1}H_1 = 0`, the image `F_0H_1` of `H_1(ℝP¹)` is neither zero nor
everything, and `F_1H_1 = H_1(X)`. -/
theorem wedge_homologyFiltration_one :
    filt.homologyFiltration.piece (-1) 1 = ⊥ ∧
      filt.homologyFiltration.piece 0 1 ≠ ⊥ ∧ filt.homologyFiltration.piece 0 1 ≠ ⊤ ∧
      filt.homologyFiltration.piece 1 1 = ⊤ :=
  ⟨homologyFiltration_eq_bot filt (-1) 1 (filt_piece_of_neg (by omega) 1),
    homologyFiltration_piece_proper.1, homologyFiltration_piece_proper.2,
    homologyFiltration_eq_top filt 1 1 (filt_piece_of_pos (by omega) 1)⟩

/-- `F_pH_n(A)` is the image of `H_n(F_pA)` and not `H_n(F_pA)` itself: for `X = ℝP² ∨ S¹` the
map `H_1(ℝP¹) → H_1(X)` is not injective, the class of `2a` dying in `H_1(X)`. -/
theorem wedge_homologyMap_ι_not_injective :
    ¬ Function.Injective (HomologicalComplex.homologyMap (filt.ι 0) 1).hom :=
  homologyMap_ι_not_injective

end Wedge

end ChainComplex.Filtration.HomologySanity
