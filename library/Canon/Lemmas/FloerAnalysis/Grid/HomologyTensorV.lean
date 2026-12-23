/-
Tilde grid homology of a knot as hat knot Floer homology tensored with a power of `V`.
-/
import Canon.Lemmas.FloerAnalysis.ALG.VHomology
import Canon.Lemmas.FloerAnalysis.Grid.GradingExists
import Canon.Lemmas.FloerAnalysis.Grid.GradingUnique
import Canon.Lemmas.FloerAnalysis.Grid.TildeHomology

/-!
# Tilde grid homology and hat knot Floer homology

Let a doubly pointed diagram of a knot have a copy of its hat complex whose tensor product with
the `m`-th power of `V` is, up to shifts, the tilde complex of the transpose of a presentation `G`
with `m + 1` columns, as `FloerAnalysis.Grid.exists_gridComparison` gives.  For every pair of normalised gradings `M`, `A` of its link complex the shifts are then
undone, so that in every bidegree the tilde grid homology of `G` is the bigraded tensor product
of the hat knot Floer homology with that power of `V` (Manolescu, Ozsváth and Sarkar,
Theorem 1.1).

The theorems that this rests on are hypotheses, as in `FloerAnalysis.Grid.GradingExists`.

## Main results

* `FloerAnalysis.Grid.eq_zero_of_top_class`: a top class in degree zero pins the Maslov shift.
* `FloerAnalysis.Grid.equivalent_tildeComplex_transpose`: transposing keeps the tilde complex.
* `FloerAnalysis.Grid.nonempty_gridHomology_equiv_hatLinkHomology_tensor`: the isomorphism.
-/

open Set HeegaardFloer GridConcordance
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Grid

/-- **A top class in degree zero pins the degree of the quotient class.**  If the quotient by `U`
has its homology in degree `c` alone, with a class there, and the homology of `δ` has its top
class in degree zero, then `c = 0`. -/
theorem eq_zero_of_top_class {G : Type*} [Finite G] {M : G → ℤ}
    {δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G →₀ MvPolynomial (Fin 1) (ZMod 2))}
    {dhat : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {p : G → Prop} [DecidablePred p]
    (hsq : ∀ v, δ (δ v) = (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) • v.filter p)
    (hdeg : ∀ x, δ (Finsupp.single x 1) ∈ maslovPiece M (M x - 1))
    (hD : ∀ v, constantTerms (δ v) = dhat (constantTerms v)) {c : ℤ}
    (hbound : ∀ d : ℤ, d ≠ c → ∀ b ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = d},
      dhat b = 0 → ∃ a ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = d + 1}, dhat a = b)
    {b : G →₀ ZMod 2} (hb : b ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = c})
    (hdb : dhat b = 0) (hnb : b ∉ LinearMap.range dhat)
    (htop : ∃ v ∈ maslovPiece M 0, δ v = 0 ∧ v ∉ LinearMap.range δ)
    (hle : ∀ e : ℤ, 0 < e → ∀ v ∈ maslovPiece M e, δ v = 0 → v ∈ LinearMap.range δ) : c = 0 := by
  set M' : G → ℤ := fun x => M x - c with hM'
  have hset : ∀ e, {x | M' x = e} = {x | M x = e + c} := fun e =>
    Set.ext fun x => sub_eq_iff_eq_add
  have hpiece : ∀ (e : ℤ) (v : G →₀ MvPolynomial (Fin 1) (ZMod 2)),
      v ∈ maslovPiece M' e ↔ v ∈ maslovPiece M (e + c) := fun e v => by
    rw [mem_maslovPiece_one_iff, mem_maslovPiece_one_iff]
    refine forall_congr' fun x => forall₂_congr fun m _ => ?_
    simp only [hM']
    omega
  have hdeg' : ∀ x, δ (Finsupp.single x 1) ∈ maslovPiece M' (M' x - 1) := fun x => by
    rw [hpiece, show M' x - 1 + c = M x - 1 by simp only [hM']; ring]
    exact hdeg x
  have hpos : ∀ d : ℤ, 0 < d → ∀ b ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M' x = d},
      dhat b = 0 → ∃ a ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M' x = d + 1}, dhat a = b :=
    fun d hd b hb hdb => by
      rw [hset] at hb ⊢
      rw [show d + 1 + c = d + c + 1 by ring]
      exact hbound (d + c) (by omega) b hb hdb
  rcases lt_trichotomy c 0 with hc | hc | hc
  · obtain ⟨v, hv, hdv, hnv⟩ := htop
    have hv' : v ∈ maslovPiece M' (-c) := (hpiece _ _).2 (by rwa [neg_add_cancel])
    obtain ⟨a, -, ha⟩ := exists_preimage_of_pos hsq hdeg' hD hpos (neg_pos.2 hc) hv' hdv
    exact absurd ⟨a, ha⟩ hnv
  · exact hc
  · obtain ⟨v, hv, hdv, hnv⟩ := exists_top_class hsq hdeg' hD hpos
      (b := b) (by rwa [hset, zero_add]) hdb hnb
    exact absurd (hle c hc v (by simpa using (hpiece 0 v).1 hv) hdv) hnv

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Transposing a presentation of a knot keeps the tilde complex up to equivalence. -/
theorem equivalent_tildeComplex_transpose {m : ℕ} {G : _root_.Grid.Diagram (m + 1)}
    (hG : G.Presents K) : (tildeComplex G).Equivalent (tildeComplex G.transpose) := by
  obtain ⟨C₀, h₀⟩ := exists_isHatKnotComplex hG
  exact (tildeComplex_equivalent_tensor_wPower (i := 0) hG.comp_eq (h₀.2 _ G hG 0)).trans
    (tildeComplex_equivalent_tensor_wPower (i := 0) (presents_transpose hG).comp_eq
      (h₀.reverse.2 _ G.transpose (presents_transpose hG) 0)).symm

/-- Tilde grid homology from a complex whose levels and degrees are the gradings: it is the
bigraded tensor product of the homology of the entries of one level with the power of `V`. -/
theorem nonempty_gridHomology_equiv_tensor_of_equivalent {m : ℕ}
    {G : _root_.Grid.Diagram (m + 1)} (hG : ∀ i j, G.comp i = G.comp j)
    {C : GridConcordance.FilteredComplex} {Γ : Type} (e : C.Generator ≃ Γ)
    {δ : (Γ →₀ ZMod 2) →ₗ[ZMod 2] (Γ →₀ ZMod 2)} {M : Γ → ℤ} {A : Γ → Fin 1 → ℚ} {ν : ℤ}
    (hM : ∀ x, M (e x) = C.maslov x) (hA : ∀ x, A (e x) 0 = (C.level x : ℚ) + ν)
    (hδ : ∀ x y, δ (Finsupp.single (e x) 1) (e y) =
      if C.level x = C.level y then C.d (Finsupp.single x 1) y else 0)
    (hequiv : (tildeComplex G).Equivalent (shiftComplex (C.tensor (wPower m)) 0 ν))
    (d : ℤ) (t : ℚ) :
    Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d (fun _ => t) ≃ₗ[ZMod 2]
      GradedModule.GradedTensor (ZMod 2)
        (fun p : ℤ × (Fin 1 → ℚ) => bigradedHomology δ M A p.1 p.2)
        (fun p : ℤ × (Fin 1 → ℚ) => HeegaardFloer.vSpacePower (fun _ : Fin 1 => m) p.1 p.2)
        (d, fun _ => t)) := by
  classical
  have : Nonempty G.Component := ⟨G.comp 0⟩
  let deg : Finset (Σ _ : Fin 1, Fin m) → ℤ × (Fin 1 → ℚ) :=
    fun T => (-(T.card : ℤ), fun _ => -(T.card : ℚ))
  have hdeg : ∀ (p : ℤ × (Fin 1 → ℚ)) (T : Finset (Σ _ : Fin 1, Fin m)),
      (-(T.card : ℤ) = p.1 ∧ -(∑ x ∈ T, Pi.single x.1 (1 : ℚ)) = p.2) ↔ deg T = p := by
    intro p T
    have hsum : (∑ x ∈ T, Pi.single x.1 (1 : ℚ)) = fun _ => (T.card : ℚ) := funext fun i => by
      rw [Finset.sum_apply, Finset.sum_congr rfl fun x _ => by
        rw [Fin.fin_one_eq_zero x.1, Fin.fin_one_eq_zero i, Pi.single_eq_same],
        Finset.sum_const, nsmul_one]
    rw [hsum, Prod.ext_iff]
    exact Iff.rfl
  obtain ⟨φT⟩ := nonempty_gradedTensor_finsupp_equiv (R := ZMod 2) deg hdeg
    (fun p : ℤ × (Fin 1 → ℚ) => bigradedHomology δ M A p.1 p.2) (d, fun _ => t)
  suffices h : Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d (fun _ => t) ≃ₗ[ZMod 2]
      ((T : Finset (Σ _ : Fin 1, Fin m)) →
        bigradedHomology δ M A (((d, fun _ => t) : ℤ × (Fin 1 → ℚ)) - deg T).1
          (((d, fun _ => t) : ℤ × (Fin 1 → ℚ)) - deg T).2)) from
    h.elim fun ψ => ⟨ψ.trans φT.symm⟩
  by_cases ht : ∃ a : ℤ, (a : ℚ) = t
  · obtain ⟨a, rfl⟩ := ht
    obtain ⟨φ₀⟩ := nonempty_gradedPieceHomology_tildeComplex_equiv_gridHomology hG d a
    obtain ⟨φ₁⟩ := nonempty_gradedPieceHomology_equiv_of_homotopyEquivalent
      (d_mem_grading (tildeComplex G)) (d_mem_grading _) hequiv d a
    obtain ⟨φ₂⟩ := nonempty_gradedPieceHomology_shiftComplex_equiv (C.tensor (wPower m)) 0 ν d a
    obtain ⟨φ₃⟩ := FloerAnalysis.nonempty_gradedPieceHomology_tensor_equiv (C := C)
      (V := wPower m) rfl (d - 0) (a - ν)
    have hb : ∀ b : Fin m → Bool, Nonempty
        (GradedPieceHomology C.grading C.filtration C.d (d - 0 - (wPower m).maslov b)
            (a - ν - (wPower m).level b) ≃ₗ[ZMod 2]
          bigradedHomology δ M A
            (((d, fun _ => (a : ℚ)) : ℤ × (Fin 1 → ℚ)) - deg (lowerFactors m b)).1
            (((d, fun _ => (a : ℚ)) : ℤ × (Fin 1 → ℚ)) - deg (lowerFactors m b)).2) := fun b => by
      obtain ⟨ψ⟩ := nonempty_gradedPieceHomology_equiv_bigradedHomology C e hM hA hδ
        (d + lowCount b) (a - ν + lowCount b)
      have h1 : (((d, fun _ => (a : ℚ)) : ℤ × (Fin 1 → ℚ)) - deg (lowerFactors m b)) =
          (d + (lowCount b : ℤ), fun _ => ((a - ν + lowCount b : ℤ) : ℚ) + ν) := by
        refine Prod.ext ?_ (funext fun _ => ?_)
        · change d - -((lowerFactors m b).card : ℤ) = _
          rw [card_lowerFactors, sub_neg_eq_add]
        · change (a : ℚ) - -((lowerFactors m b).card : ℚ) = _
          rw [card_lowerFactors]
          push_cast
          ring
      rw [h1]
      change Nonempty (GradedPieceHomology C.grading C.filtration C.d
        (d - 0 - -(lowCount b : ℤ)) (a - ν - -(lowCount b : ℤ)) ≃ₗ[ZMod 2] _)
      rw [sub_zero, sub_neg_eq_add, sub_neg_eq_add]
      exact ⟨ψ⟩
    exact ⟨(((φ₀.symm.trans φ₁).trans φ₂).trans φ₃).trans
      ((LinearEquiv.piCongrRight fun b => (hb b).some).trans
        (LinearEquiv.piCongrLeft (ZMod 2) (fun T : Finset (Σ _ : Fin 1, Fin m) =>
          bigradedHomology δ M A (((d, fun _ => (a : ℚ)) : ℤ × (Fin 1 → ℚ)) - deg T).1
            (((d, fun _ => (a : ℚ)) : ℤ × (Fin 1 → ℚ)) - deg T).2) (lowerFactors m)))⟩
  · push Not at ht
    have : Subsingleton (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d (fun _ => t)) :=
      subsingleton_gridHomology_univ hG d fun a h => ht a (congrFun h (G.comp 0)).symm
    have : ∀ T : Finset (Σ _ : Fin 1, Fin m), Subsingleton (bigradedHomology δ M A
        (((d, fun _ => t) : ℤ × (Fin 1 → ℚ)) - deg T).1
        (((d, fun _ => t) : ℤ × (Fin 1 → ℚ)) - deg T).2) := fun T =>
      subsingleton_bigradedHomology C e hA (fun s hs => by
        change t - -(T.card : ℚ) = (s : ℚ) + ν at hs
        exact ht (s + ν - T.card) (by push_cast; linarith)) _
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

variable {D : PointedDiagram} [Subsingleton (Fin D.k)] (i₀ : Fin D.k)
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}

/-- **Tilde grid homology is hat knot Floer homology tensored with `V^{⊗ m}`**, in every
bidegree and for all normalised gradings of the link complex. -/
theorem nonempty_gridHomology_equiv_hatLinkHomology_tensor {m : ℕ}
    {G : _root_.Grid.Diagram (m + 1)} (hG : G.Presents K) {p : D.Surface}
    {C : GridConcordance.FilteredComplex} (hC : IsHatComplex D J {p} C)
    (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hdeg : ∀ d : ℤ, d ≠ 0 → ∀ c ∈ C.grading d, C.d c = 0 → c ∈ LinearMap.range C.d) {μ κ : ℤ}
    (hequiv : (tildeComplex G.transpose).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ))
    (hconn : ∀ x y : D.Generator,
      ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) (c : ℤ),
        ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ c)
    (hsq : ∀ x : D.Generator, ∃ a : ZMod 2,
      minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) J
        (minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) J
          (Finsupp.single x 1)) =
        Finsupp.single x (MvPolynomial.C a * MvPolynomial.X 0))
    {M : D.Generator → ℤ} {A : D.Generator → Fin 1 → ℚ}
    (hMA : IsGrading (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀)
      (fun _ : Fin 1 => p) J id M A)
    (start : Fin 1 → Fin (m + 1)) (d : ℤ) (s : G.Component → ℚ) :
    Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d s ≃ₗ[ZMod 2]
      GradedModule.GradedTensor (ZMod 2)
        (fun q : ℤ × (Fin 1 → ℚ) => hatLinkHomology (range ∘ D.lower) (range ∘ D.upper)
          (fun _ : Fin 1 => D.w i₀) (fun _ : Fin 1 => p) J hMA q.1 q.2)
        (fun q : ℤ × (Fin 1 → ℚ) =>
          HeegaardFloer.vSpacePower (fun _ : Fin 1 => m + 1 - 1) q.1 q.2)
        (d, fun i => s (G.comp (start i)))) := by
  classical
  replace hequiv := (equivalent_tildeComplex_transpose hG).trans hequiv
  have hMA' := hMA
  obtain ⟨hMrel, hArel, htop, hle, hsym⟩ := hMA'
  obtain ⟨e, hm, hl, hd⟩ := hC
  have : Finite C.Generator := C.finite_generator
  have : Finite ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) := Finite.of_equiv _ e
  -- the degrees of the copy are the Maslov grading less a constant
  obtain ⟨c, hMc⟩ : ∃ c, ∀ x, M (e x) = C.maslov x + c := by
    rcases isEmpty_or_nonempty C.Generator with h | ⟨⟨x₀⟩⟩
    · exact ⟨0, fun x => isEmptyElim x⟩
    refine ⟨M (e x₀) - C.maslov x₀, fun x => ?_⟩
    obtain ⟨k, hk⟩ := exists_hasDegreeDifference hconn (e x) (e x₀)
    have := hm x x₀ k hk
    have := maslov_sub_eq i₀ hMrel hk
    omega
  -- the levels are the Alexander grading less a constant
  obtain ⟨L, r₁, hL, hAL⟩ := exists_isLevel_add_const i₀ hconn hp hArel
  obtain ⟨r₂, hlev⟩ : ∃ r₂ : ℤ, ∀ x, L (e x) = C.level x + r₂ := by
    rcases isEmpty_or_nonempty C.Generator with h | ⟨⟨x₀⟩⟩
    · exact ⟨0, fun x => isEmptyElim x⟩
    refine ⟨L (e x₀) - C.level x₀, fun x => ?_⟩
    have := hL.sub_eq_sub hl (exists_class_multiplicities hconn
      (fun q hq => Finset.mem_singleton.1 hq ▸ hp) (e x) (e x₀))
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
    omega
  set C₁ : GridConcordance.FilteredComplex := shiftComplex C c 0 with hC₁
  have hM₁ : ∀ x : C.Generator, M (e x) = C₁.maslov x := hMc
  have hA₁ : ∀ x : C.Generator, A (e x) 0 = (C₁.level x : ℚ) + ((r₂ : ℚ) + r₁) := fun x => by
    change A (e x) 0 = ((C.level x + 0 : ℤ) : ℚ) + ((r₂ : ℚ) + r₁)
    rw [hAL, hlev]
    push_cast
    ring
  have hentry : ∀ x y, D.hatDifferential J (Finsupp.single (e x) 1) (e y) =
      C.d (Finsupp.single x 1) y := fun x y => (hd x y).symm
  have hδ : ∀ x y : C.Generator, hatFloerDifferential SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) (fun _ : Fin 1 => p) J
        (Finsupp.single (e x) 1) (e y) =
      if C₁.level x = C₁.level y then C₁.d (Finsupp.single x 1) y else 0 := fun x y => by
    refine (hatFloerDifferential_wz_apply hArel hp (e x) (e y)).trans ?_
    refine if_congr ?_ ((DFunLike.congr_fun (LinearMap.congr_fun
      (hatDifferential_eq_one i₀).symm _) _).trans (hentry x y)) rfl
    rw [hA₁, hA₁, add_left_inj, Int.cast_inj]
  have heq₁ : (tildeComplex G).Equivalent (shiftComplex (C₁.tensor (wPower m)) (μ - c) κ) := by
    refine hequiv.trans (GridConcordance.FilteredComplex.Equivalent.symm ?_)
    refine ((GridConcordance.equivalent_shiftComplex
      (shiftComplex_tensor_equivalent C m c 0).symm (μ - c) κ).trans
        (shiftComplex_shiftComplex_equivalent _ _ _ _ _)).trans ?_
    rw [add_sub_cancel, zero_add]
    exact GridConcordance.FilteredComplex.Equivalent.refl _
  obtain ⟨C₀, h₀⟩ := exists_isHatKnotComplex hG
  have e₀ := equivalent_shiftComplex_of_tildeComplex hG h₀ hequiv
  obtain rfl := eq_zero_of_isHatKnotComplex_shift h₀ hdeg e₀
  -- the top class pins the Maslov shift
  obtain rfl : c = 0 := by
    obtain ⟨v, hv, hdv, hnv⟩ := exists_cycle_of_equivalent_shiftComplex h₀ e₀
    obtain ⟨P, _, hP⟩ := exists_sq_eq_of_single (G := D.Generator) hsq
    have hconst : ∀ v, constantTerms (minusDifferential (range ∘ D.lower) (range ∘ D.upper)
        (fun _ : Fin 1 => D.w i₀) J v) = D.hatDifferential J (constantTerms v) := fun v => by
      rw [← constantPart_constantTerms, constantPart_minusDifferential_eq hMrel]
      exact LinearMap.congr_fun (hatDifferential_eq_one i₀).symm _
    refine eq_zero_of_top_class (G := D.Generator) (p := P) (dhat := D.hatDifferential J) hP
      (minusDifferential_single_mem hMrel) hconst
      (fun k hk b hb hdb => exists_preimage_mem_supported hentry hMc hdeg hk hb hdb)
      (by simpa using domLCongr_mem_supported hMc hv)
      ((map_domLCongr hentry v).trans (by rw [hdv, map_zero]))
      (domLCongr_notMem_range hentry hnv) htop hle
  rw [sub_zero] at heq₁
  obtain ⟨hr, -⟩ := eq_offset_and_isHatTau_iff_of_symmetric C₁ (e : C₁.Generator ≃ D.Generator)
    hM₁ hA₁ hδ hG heq₁ hsym 0
  have hA₂ : ∀ x : C.Generator, A (e x) 0 = (C₁.level x : ℚ) + κ := fun x => hr ▸ hA₁ x
  have hs : s = fun _ => s (G.comp (start 0)) := funext fun k => by
    induction k using Quotient.inductionOn with
    | _ i => exact congrArg s (hG.comp_eq i (start 0))
  have hi : (fun i : Fin 1 => s (G.comp (start i))) = fun _ => s (G.comp (start 0)) :=
    funext fun i => by rw [Subsingleton.elim i 0]
  rw [hi, hs]
  exact nonempty_gridHomology_equiv_tensor_of_equivalent (C := C₁) hG.comp_eq
    (e : C₁.Generator ≃ D.Generator) hM₁ hA₂ hδ heq₁ d _

end FloerAnalysis.Grid
