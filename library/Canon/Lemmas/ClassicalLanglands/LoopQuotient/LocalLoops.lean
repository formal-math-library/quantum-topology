/-
A lattice that comes locally from polynomial loops comes from one.
-/
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.LatticeFunctor
import Canon.Lemmas.ClassicalLanglands.LoopQuotient.OpenCell
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Polar

/-!
# Gluing lattices of polynomial loops

Admissible lattices are determined on an open cover, and polynomial loops over two open sets with
one lattice over the overlap can be glued after multiplication by polynomial arcs.  So the functions
`f` such that a lattice comes from a polynomial loop wherever `f` is invertible form an ideal.

## Main results

* `HopfAlgebra.PolynomialLoop.exists_loopLattice_of_square`: two open sets.
* `HopfAlgebra.PolynomialLoop.exists_loopLattice_of_isMaximal`: a lattice that comes from a
  polynomial loop near every closed point comes from one.
-/

noncomputable section

open Matrix PowerSeries LaurentSeries WithConv LaurentPolynomial

universe u

namespace HopfAlgebra.PolynomialLoop

section Separated

variable {k R R₁ R₂ R₁₂ : Type*} [Field k] [CommRing R] [Algebra k R] [CommRing R₁] [Algebra k R₁]
  [CommRing R₂] [Algebra k R₂] [CommRing R₁₂] [Algebra k R₁₂] {α₁ : R →ₐ[k] R₁} {α₂ : R →ₐ[k] R₂}
  {β₁ : R₁ →ₐ[k] R₁₂} {β₂ : R₂ →ₐ[k] R₁₂} {f h : R} (hs : IsPatchingSquare α₁ α₂ β₁ β₂ f h)
  {n : ℕ}
include hs

/-- A lattice contains another one if it does so on both open sets. -/
theorem IsPatchingSquare.lattice_le {Λ Λ' : Submodule R⟦X⟧ (Fin n → R⸨X⸩)} (hΛ' : IsFrameLattice Λ')
    (h₁ : mapLattice R₁⟦X⟧ (mapCoeffAlgHom α₁) Λ ≤ mapLattice R₁⟦X⟧ (mapCoeffAlgHom α₁) Λ')
    (h₂ : mapLattice R₂⟦X⟧ (mapCoeffAlgHom α₂) Λ ≤ mapLattice R₂⟦X⟧ (mapCoeffAlgHom α₂) Λ') :
    Λ ≤ Λ' := fun w hw => by
  obtain ⟨m, v, ξ, hv, hξ, hres⟩ := hΛ'
  have hexp : w = ∑ a, (ξ a ⬝ᵥ w) • v a := by
    conv_lhs => rw [← Matrix.one_mulVec w, ← hres, Matrix.sum_mulVec]
    simp [Matrix.vecMulVec_mulVec]
  rw [hexp]
  refine sum_mem fun a _ => ?_
  obtain ⟨s, hs'⟩ : ξ a ⬝ᵥ w ∈ (algebraMap R⟦X⟧ R⸨X⸩).range := by
    refine mem_range_algebraMap_iff.2 fun d hd => hs.eq_zero ?_ ?_
    · rw [← mem_range_algebraMap_iff.1 (comp_mem_dualFrame (mapCoeffAlgHom_mem_range α₁) (hξ a) _
        (h₁ (comp_mem_mapLattice _ hw))) d hd, ← coeff_mapCoeffAlgHom]
      simp [dotProduct]
    · rw [← mem_range_algebraMap_iff.1 (comp_mem_dualFrame (mapCoeffAlgHom_mem_range α₂) (hξ a) _
        (h₂ (comp_mem_mapLattice _ hw))) d hd, ← coeff_mapCoeffAlgHom]
      simp [dotProduct]
  rw [← hs', algebraMap_smul]
  exact Λ'.smul_mem s (hv a)

end Separated

section Range

variable {k B : Type*} [CommRing k] [CommRing B] [Algebra k B]

/-- A Laurent polynomial is a polynomial exactly if it is a power series. -/
theorem mem_range_laurentPolynomialHom_iff {y : B[T;T⁻¹]} :
    y ∈ (laurentPolynomialHom k B).range ↔
      laurentSeriesHom k B y ∈ (algebraMap B⟦X⟧ B⸨X⸩).range := by
  rw [mem_range_algebraMap_iff]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨q, rfl⟩ d hd
    have h := coeff_polarHom k q (-d)
    rw [if_neg (by omega), coeff_laurentSeriesHom] at h
    rw [coeff_laurentSeriesHom, ← h]
    exact ((LaurentPolynomial.invert_apply _ _).trans (congrArg _ (neg_neg d))).symm
  · obtain ⟨q, hq⟩ := exists_polarHom_eq k (r := laurentSeriesHom k B (LaurentPolynomial.invert y))
      fun d hd => by
        rw [coeff_laurentSeriesHom, LaurentPolynomial.invert_apply, ← coeff_laurentSeriesHom k]
        exact h _ (by omega)
    exact ⟨q, (LaurentPolynomial.invert (R := B)).injective (laurentSeriesHom_injective k hq)⟩

end Range

section Loop

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ} {c : Fin n → Fin n → H}
  (hc : FDComod.IsComatrix (k := k) c)
  (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
include hc

/-- The lattice of a polynomial loop is natural. -/
theorem mapLattice_loopLattice {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B']
    [Algebra k B'] (φ : B →ₐ[k] B') (p : Points k H B[T;T⁻¹]) :
    mapLattice B'⟦X⟧ (mapCoeffAlgHom φ) (loopLattice c p) =
      loopLattice c (pointsMap k H (AddMonoidAlgebra.mapAlgHom ℤ φ) p) := by
  rw [loopLattice, mapLattice_pointLattice hc (mapCoeffAlgHom φ) (mapCoeffAlgHom_mem_range φ)]
  exact congrArg (pointLattice B'⟦X⟧ c) (AlgHom.ext fun x =>
    (laurentSeriesHom_mapAlgHom k φ (p.val.ofConv x)).symm)

include hgen

/-- Two polynomial loops have one lattice exactly if they differ by a point over the polynomials. -/
theorem loopLattice_eq_iff {B : Type u} [CommRing B] [Algebra k B] {p p' : Points k H B[T;T⁻¹]} :
    loopLattice c p = loopLattice c p' ↔
      ∃ q : Points k H (Polynomial B), p * pointsMap k H (laurentPolynomialHom k B) q = p' := by
  have h : loopLattice c p = loopLattice c p' ↔ ∀ x,
      laurentSeriesHom k B ((p⁻¹ * p').val.ofConv x) ∈ (algebraMap B⟦X⟧ B⸨X⸩).range := by
    rw [loopLattice, loopLattice, pointLattice_eq_iff hc hgen, ← ofConv_val_inv hc hgen, ← map_inv]
    have h' := map_mul (pointsMap k H (laurentSeriesHom k B)) p⁻¹ p'
    refine forall_congr' fun x => ?_
    exact iff_of_eq (congrArg (· ∈ (algebraMap B⟦X⟧ B⸨X⸩).range)
      (congrArg (fun g : Points k H B⸨X⸩ => g.val.ofConv x) h').symm)
  refine h.trans ⟨fun h => ?_, ?_⟩
  · obtain ⟨q, hq⟩ := CellDatum.exists_pointsMap_eq (φ := laurentPolynomialHom k B)
      Polynomial.toLaurent_injective (p⁻¹ * p') fun x => mem_range_laurentPolynomialHom_iff.2 (h x)
    exact ⟨q, by rw [hq, mul_inv_cancel_left]⟩
  · rintro ⟨q, rfl⟩ x
    rw [inv_mul_cancel_left]
    exact mem_range_laurentPolynomialHom_iff.1 ⟨q.val.ofConv x, rfl⟩

/-- **Gluing lattices of polynomial loops**: a lattice that comes from polynomial loops on both open
sets comes from one. -/
theorem exists_loopLattice_of_square [Algebra.FinitePresentation k H] {R R₁ R₂ R₁₂ : Type u}
    [CommRing R] [Algebra k R] [CommRing R₁] [Algebra k R₁] [CommRing R₂] [Algebra k R₂]
    [CommRing R₁₂] [Algebra k R₁₂] {α₁ : R →ₐ[k] R₁} {α₂ : R →ₐ[k] R₂} {β₁ : R₁ →ₐ[k] R₁₂}
    {β₂ : R₂ →ₐ[k] R₁₂} {f h : R} (hs : IsPatchingSquare α₁ α₂ β₁ β₂ f h)
    {Λ : Submodule R⟦X⟧ (Fin n → R⸨X⸩)} (hΛ : IsFrameLattice Λ)
    (h₁ : ∃ p : Points k H R₁[T;T⁻¹], mapLattice R₁⟦X⟧ (mapCoeffAlgHom α₁) Λ = loopLattice c p)
    (h₂ : ∃ p : Points k H R₂[T;T⁻¹], mapLattice R₂⟦X⟧ (mapCoeffAlgHom α₂) Λ = loopLattice c p) :
    ∃ p : Points k H R[T;T⁻¹], Λ = loopLattice c p := by
  obtain ⟨p₁, h₁⟩ := h₁
  obtain ⟨p₂, h₂⟩ := h₂
  have h₁₂ : β₁.comp α₁ = β₂.comp α₂ := AlgHom.ext hs.comm
  obtain ⟨q, hq⟩ := (loopLattice_eq_iff hc hgen).1
    (show loopLattice c (pointsMap k H (AddMonoidAlgebra.mapAlgHom ℤ β₁) p₁) =
      loopLattice c (pointsMap k H (AddMonoidAlgebra.mapAlgHom ℤ β₂) p₂) by
    rw [← mapLattice_loopLattice hc, ← mapLattice_loopLattice hc, ← h₁, ← h₂,
      mapLattice_mapLattice _ (mapCoeffAlgHom_mem_range β₁),
      mapLattice_mapLattice _ (mapCoeffAlgHom_mem_range β₂), ← mapCoeffAlgHom_comp,
      ← mapCoeffAlgHom_comp, h₁₂])
  obtain ⟨p, q₁, q₂, hp₁, hp₂⟩ := hs.exists_laurentPoint p₁ p₂ q hq
  have e₁ : mapLattice R₁⟦X⟧ (mapCoeffAlgHom α₁) Λ =
      mapLattice R₁⟦X⟧ (mapCoeffAlgHom α₁) (loopLattice c p) := by
    rw [mapLattice_loopLattice hc, h₁, hp₁]
    exact (loopLattice_eq_iff hc hgen).2 ⟨q₁, rfl⟩
  have e₂ : mapLattice R₂⟦X⟧ (mapCoeffAlgHom α₂) Λ =
      mapLattice R₂⟦X⟧ (mapCoeffAlgHom α₂) (loopLattice c p) := by
    rw [mapLattice_loopLattice hc, h₂, hp₂]
    exact (loopLattice_eq_iff hc hgen).2 ⟨q₂, rfl⟩
  exact ⟨p, le_antisymm (hs.lattice_le (isFrameLattice_pointLattice hc _) e₁.le e₂.le)
    (hs.lattice_le hΛ e₁.ge e₂.ge)⟩

/-- A lattice that comes from a polynomial loop near every closed point comes from one. -/
theorem exists_loopLattice_of_isMaximal [Algebra.FinitePresentation k H] {R : Type u} [CommRing R]
    [Algebra k R] {Λ : Submodule R⟦X⟧ (Fin n → R⸨X⸩)} (hΛ : IsFrameLattice Λ)
    (hloc : ∀ m : Ideal R, m.IsMaximal → ∃ f ∉ m, ∀ (B : Type u) [CommRing B] [Algebra k B]
      (φ : R →ₐ[k] B), IsUnit (φ f) →
        ∃ p : Points k H B[T;T⁻¹], mapLattice B⟦X⟧ (mapCoeffAlgHom φ) Λ = loopLattice c p) :
    ∃ p : Points k H R[T;T⁻¹], Λ = loopLattice c p := by
  let I : Ideal R :=
    { carrier := {f | ∀ (B : Type u) [CommRing B] [Algebra k B] (φ : R →ₐ[k] B), IsUnit (φ f) →
        ∃ p : Points k H B[T;T⁻¹], mapLattice B⟦X⟧ (mapCoeffAlgHom φ) Λ = loopLattice c p}
      zero_mem' := fun B _ _ φ h => by
        rw [map_zero, isUnit_zero_iff] at h
        have : Subsingleton B := subsingleton_of_zero_eq_one h
        have : Subsingleton B⟦X⟧ := Module.subsingleton B _
        exact ⟨1, Subsingleton.elim _ _⟩
      add_mem' := fun {f h} hf hh B _ _ φ hu => by
        obtain ⟨u, hu⟩ := hu
        have hfh : IsCoprime (φ f) (φ h) := ⟨(u⁻¹ : Bˣ), (u⁻¹ : Bˣ), by
          rw [← mul_add, ← map_add, ← hu, Units.inv_mul]⟩
        obtain ⟨R₁, R₂, R₁₂, _, _, _, _, _, _, α₁, α₂, β₁, β₂, hs⟩ := exists_isPatchingSquare k hfh
        refine exists_loopLattice_of_square hc hgen hs
          (isFrameLattice_mapLattice (mapCoeffAlgHom_mem_range φ) hΛ) ?_ ?_
        · rw [mapLattice_mapLattice _ (mapCoeffAlgHom_mem_range α₁), ← mapCoeffAlgHom_comp]
          exact hf R₁ (α₁.comp φ) hs.isUnit₁
        · rw [mapLattice_mapLattice _ (mapCoeffAlgHom_mem_range α₂), ← mapCoeffAlgHom_comp]
          exact hh R₂ (α₂.comp φ) hs.isUnit₂
      smul_mem' := fun r f hf B _ _ φ hu => hf B φ (by
        rw [smul_eq_mul, map_mul] at hu
        exact isUnit_of_mul_isUnit_right hu) }
  have hI : (1 : R) ∈ I := by
    by_contra h
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I fun e => h (e ▸ Submodule.mem_top)
    obtain ⟨f, hf, hf'⟩ := hloc m hm
    exact hf (hIm hf')
  obtain ⟨p, hp⟩ := hI R (AlgHom.id k R) (by rw [map_one]; exact isUnit_one)
  rw [mapCoeffAlgHom_id, mapLattice_id] at hp
  exact ⟨p, hp⟩

end Loop

end HopfAlgebra.PolynomialLoop

end
