import Canon.Lemmas.RingTheory.MvPolynomial.TranslateCoeff
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Functions on a torsor under tuples of functions

Let `π : V ⟶ B` be an affine space over each member `W l` of a finite affine cover, through
coordinates `t l` which differ by translations `u l m`.  The two top degrees of a function on `V`
are independent of the chart up to the translations: either the function comes from `B`, or some
combination `∑ c i * u l m i` with constants not all zero is a coboundary.

## Main results

* `AlgebraicGeometry.RepresentableLocal.exists_eq_appTop_or_exists_coboundary`
-/

universe u

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.RepresentableLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {V B : Scheme.{u}} (π : V ⟶ B)

/-- A function on an open restricted in two steps. -/
theorem presheaf_map_map {X : Scheme.{u}} {U U' U'' : X.Opens} (h : U' ≤ U) (h' : U'' ≤ U')
    (r : Γ(X, U)) :
    X.presheaf.map (homOfLE h').op (X.presheaf.map (homOfLE h).op r) =
      X.presheaf.map (homOfLE (h'.trans h)).op r :=
  (ConcreteCategory.congr_hom (X.presheaf.map_comp (homOfLE h).op (homOfLE h').op) r).symm

/-- Pullback of functions commutes with restriction. -/
theorem app_presheaf_map {U U' : B.Opens} (h : U' ≤ U) (r : Γ(B, U)) :
    π.app U' (B.presheaf.map (homOfLE h).op r) =
      V.presheaf.map (homOfLE (π.preimage_mono h)).op (π.app U r) :=
  (ConcreteCategory.congr_hom (π.naturality (homOfLE h).op) r)

variable {ι : Type u} [Finite ι] {n : ℕ} (W : ι → B.Opens) (t : ∀ l, Fin n → Γ(V, π ⁻¹ᵁ W l))
  (u : ∀ l m, Fin n → Γ(B, W l ⊓ W m))

/-- A chart, restricted to an open inside it, as a map from polynomials. -/
def chartHom (l : ι) {O : B.Opens} (h : O ≤ W l) :
    MvPolynomial (Fin n) Γ(B, O) →+* Γ(V, π ⁻¹ᵁ O) :=
  MvPolynomial.eval₂Hom (π.app O).hom fun i =>
    V.presheaf.map (homOfLE (π.preimage_mono h)).op (t l i)

omit [Finite ι] in
/-- Restriction commutes with the charts. -/
theorem chartHom_map (l : ι) {O O' : B.Opens} (h : O ≤ W l) (h' : O' ≤ O)
    (p : MvPolynomial (Fin n) Γ(B, O)) :
    chartHom π W t l (h'.trans h) (p.map (B.presheaf.map (homOfLE h').op).hom) =
      V.presheaf.map (homOfLE (π.preimage_mono h')).op (chartHom π W t l h p) := by
  refine RingHom.congr_fun (f := (chartHom π W t l (h'.trans h)).comp (MvPolynomial.map _))
    (g := (V.presheaf.map (homOfLE (π.preimage_mono h')).op).hom.comp (chartHom π W t l h))
    (MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_) p
  · simp only [chartHom, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C]
    exact app_presheaf_map π h' r
  · simp only [chartHom, RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
    exact (presheaf_map_map (π.preimage_mono h) (π.preimage_mono h') (t l i)).symm

variable [B.IsSeparated]

/-- **Functions on a torsor.**  A function comes from the base, unless some constant combination
of the translations between the charts is a coboundary. -/
theorem exists_eq_appTop_or_exists_coboundary (hW : ∀ l, IsAffineOpen (W l)) (hcov : ⨆ l, W l = ⊤)
    (hcoord : ∀ l (O : B.Opens) (h : O ≤ W l), IsAffineOpen O →
      Function.Bijective (chartHom π W t l h))
    (hu : ∀ l m i, V.presheaf.map (homOfLE (π.preimage_mono inf_le_right)).op (t m i) =
      V.presheaf.map (homOfLE (π.preimage_mono inf_le_left)).op (t l i) +
        π.app (W l ⊓ W m) (u l m i))
    (hchar : ∀ m : ℕ, m ≠ 0 → IsUnit (m : Γ(B, ⊤))) (f : Γ(V, ⊤)) :
    (∃ g : Γ(B, ⊤), f = π.appTop g) ∨
      ∃ (c : Fin n → Γ(B, ⊤)) (b : ∀ l, Γ(B, W l)), c ≠ 0 ∧ ∀ l m,
        B.presheaf.map (homOfLE (inf_le_left : W l ⊓ W m ≤ W l)).op (b l) =
          B.presheaf.map (homOfLE (inf_le_right : W l ⊓ W m ≤ W m)).op (b m) +
            ∑ i, B.presheaf.map (homOfLE (le_top : W l ⊓ W m ≤ ⊤)).op (c i) * u l m i := by
  classical
  have := Fintype.ofFinite ι
  have hmap : ∀ {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R')
      (q : MvPolynomial (Fin n) R), (q.map φ).totalDegree ≤ q.totalDegree := fun φ q =>
    Finset.sup_mono (MvPolynomial.support_map_subset φ q)
  choose p hp using fun l => (hcoord l (W l) le_rfl (hW l)).2
    (V.presheaf.map (homOfLE (le_top : π ⁻¹ᵁ W l ≤ ⊤)).op f)
  let d := Finset.univ.sup fun l => (p l).totalDegree
  have hd : ∀ l, (p l).totalDegree ≤ d := fun l =>
    Finset.le_sup (f := fun l => (p l).totalDegree) (Finset.mem_univ l)
  -- on an overlap one polynomial is the translate of the other
  let resL := fun l m => (B.presheaf.map (homOfLE (inf_le_left : W l ⊓ W m ≤ W l)).op).hom
  let resR := fun l m => (B.presheaf.map (homOfLE (inf_le_right : W l ⊓ W m ≤ W m)).op).hom
  have key : ∀ l m, (p l).map (resL l m) =
      MvPolynomial.translateHom (u l m) ((p m).map (resR l m)) := fun l m => by
    refine (hcoord l _ inf_le_left ((hW l).inf (hW m))).1 ?_
    rw [chartHom_map π W t l le_rfl inf_le_left, hp]
    refine Eq.trans ?_ ((RingHom.congr_fun (f := chartHom π W t m inf_le_right)
      (g := (chartHom π W t l inf_le_left).comp (MvPolynomial.translateHom (u l m)).toRingHom)
      (MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_) ((p m).map (resR l m))))
    · rw [chartHom_map π W t m le_rfl inf_le_right, hp, presheaf_map_map, presheaf_map_map]
    · simp [chartHom, MvPolynomial.translateHom]
    · simp [chartHom, MvPolynomial.translateHom, hu l m i]
  have hcompat : ∀ α : Fin n →₀ ℕ, α.degree = d → ∀ l m,
      resL l m ((p l).coeff α) = resR l m ((p m).coeff α) := fun α hα l m => by
    rw [← MvPolynomial.coeff_map, key]
    exact (MvPolynomial.coeff_translate_of_degree_eq (u l m)
      ((hmap (resR l m) (p m)).trans (hd m)) hα).trans (MvPolynomial.coeff_map _ _ _)
  have hglue : ∀ α : Fin n →₀ ℕ, α.degree = d →
      ∃ C : Γ(B, ⊤), ∀ l, B.presheaf.map (homOfLE le_top).op C = (p l).coeff α := fun α hα => by
    obtain ⟨C, hC, -⟩ := B.sheaf.existsUnique_gluing' W ⊤ (fun l => homOfLE le_top) hcov.ge
      (fun l => (p l).coeff α) fun l m => hcompat α hα l m
    exact ⟨C, hC⟩
  by_cases hd0 : d = 0
  · left
    obtain ⟨C, hC⟩ := hglue 0 (by rw [map_zero, hd0])
    refine ⟨C, TopCat.Sheaf.eq_of_locally_eq' V.sheaf (fun l => π ⁻¹ᵁ W l) ⊤
      (fun l => homOfLE le_top) ?_ _ _ fun l => ?_⟩
    · rw [← Scheme.Hom.preimage_iSup, hcov]
      rfl
    · refine (hp l).symm.trans ?_
      rw [(MvPolynomial.totalDegree_eq_zero_iff_eq_C (p := p l)).1
        (Nat.le_zero.1 (hd0 ▸ hd l)), ← hC l, chartHom, MvPolynomial.eval₂Hom_C]
      exact app_presheaf_map π le_top C
  · right
    obtain ⟨D, hD⟩ := Nat.exists_eq_succ_of_ne_zero hd0
    obtain ⟨l₀, β, hβ, hβ0⟩ : ∃ l β, β.degree = d ∧ (p l).coeff β ≠ 0 := by
      have hne : (Finset.univ : Finset ι).Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => by
        simp [d, h] at hd0
      obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup Finset.univ hne fun l => (p l).totalDegree
      have hs : (p l).support.Nonempty := MvPolynomial.support_nonempty.2 fun h => by
        simp [d, hl, h] at hd0
      obtain ⟨β, hβ, hβ'⟩ := Finset.exists_mem_eq_sup _ hs fun s => s.sum fun _ e => e
      exact ⟨l, β, hβ'.symm.trans hl.symm, MvPolynomial.mem_support_iff.1 hβ⟩
    obtain ⟨i₀, hi₀⟩ : β.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h => by
      simp [h, hD] at hβ
    obtain ⟨α, rfl⟩ : ∃ α, β = α + Finsupp.single i₀ 1 :=
      ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2
        (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi₀)))).symm⟩
    have hα : ∀ i, (α + Finsupp.single i 1).degree = d := fun i => by
      rw [map_add, Finsupp.degree_single] at hβ ⊢
      exact hβ
    choose C hC using fun i => hglue (α + Finsupp.single i 1) (hα i)
    refine ⟨fun i => ((α i + 1 : ℕ) : Γ(B, ⊤)) * C i, fun l => (p l).coeff α, fun h => hβ0 ?_,
      fun l m => ?_⟩
    · have h' := congrFun h i₀
      rw [Pi.zero_apply, (hchar _ (Nat.succ_ne_zero (α i₀))).mul_right_eq_zero] at h'
      rw [← hC i₀ l₀, h', map_zero]
    · change resL l m _ = resR l m _ + _
      have hα₁ : α.degree + 1 = d := by
        rw [map_add, Finsupp.degree_single] at hβ
        exact hβ
      rw [← MvPolynomial.coeff_map, key]
      refine (MvPolynomial.coeff_translate_of_degree_succ_eq (u l m)
        ((hmap (resR l m) (p m)).trans (hd m)) hα₁).trans ?_
      simp only [MvPolynomial.coeff_map, ← hC _ m, map_mul, map_natCast, resR, presheaf_map_map]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring

end AlgebraicGeometry.RepresentableLocal
