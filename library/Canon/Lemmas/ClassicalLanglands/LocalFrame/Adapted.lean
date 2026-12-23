import Canon.Lemmas.ClassicalLanglands.LocalFrame.Coordinates
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Smooth.Field
import Mathlib.FieldTheory.Perfect

/-!
# Coordinates adapted to a closed subvariety

Near a prime `p` of a smooth algebra over a field of characteristic zero there are coordinates the
last of which generate `p`: the smooth locus of a subvariety is, locally, a coordinate subspace,
and the remaining coordinates are coordinates on it.

## Main results

* `DerivedGeometry.CoordinateSystem.quotient`: coordinates of a coordinate subspace.
* `DerivedGeometry.CoordinateSystem.exists_adapted`: adapted coordinates near a prime.
* `DerivedGeometry.CoordinateSystem.exists_adapted_of_span_eq`: adapted coordinates for an ideal
  generated near a prime by functions with independent gradients.
* `DerivedGeometry.CoordinateSystem.exists_adapted_extending`: they can extend given such
  functions.
-/

noncomputable section

universe u

open KaehlerDifferential

open scoped TensorProduct

namespace DerivedGeometry.CoordinateSystem

section Quotient

variable {k B ι κ : Type*} [CommRing k] [CommRing B] [Algebra k B]
  (c : CoordinateSystem k B (ι ⊕ κ))

/-- The ideal of a coordinate subspace. -/
def subspaceIdeal : Ideal B :=
  Ideal.span (Set.range fun j => c.coord (.inr j))

theorem deriv_inl_mem_subspaceIdeal (i : ι) {x : B} (hx : x ∈ c.subspaceIdeal) :
    c.deriv (.inl i) x ∈ c.subspaceIdeal := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    simp
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul a x hx' hx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hx')

/-- A coordinate derivation along a coordinate subspace, on its functions. -/
def quotientDeriv (i : ι) : Derivation k (B ⧸ c.subspaceIdeal) (B ⧸ c.subspaceIdeal) :=
  Derivation.liftOfRightInverse (f := Ideal.Quotient.mkₐ k c.subspaceIdeal)
    (Function.rightInverse_surjInv (Ideal.Quotient.mkₐ_surjective k c.subspaceIdeal))
    (d := c.deriv (.inl i)) fun x hx => by
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
      exact c.deriv_inl_mem_subspaceIdeal i hx

theorem quotientDeriv_mk (i : ι) (x : B) :
    c.quotientDeriv i (Ideal.Quotient.mk c.subspaceIdeal x) =
      Ideal.Quotient.mk c.subspaceIdeal (c.deriv (.inl i) x) :=
  Derivation.liftOfRightInverse_apply _ _ x

/-- The first coordinates are coordinates of the subspace cut out by the others. -/
def quotient [Fintype ι] : CoordinateSystem k (B ⧸ c.subspaceIdeal) ι where
  coord i := Ideal.Quotient.mk _ (c.coord (.inl i))
  basis := Module.Basis.mk
    (v := fun i => D k (B ⧸ c.subspaceIdeal) (Ideal.Quotient.mk _ (c.coord (.inl i))))
    (by
      classical
      refine Fintype.linearIndependent_iff.2 fun a ha i => ?_
      have := congrArg (c.quotientDeriv i).liftKaehlerDifferential ha
      simpa [quotientDeriv_mk, apply_ite (Ideal.Quotient.mk c.subspaceIdeal), Sum.inl.injEq]
        using this)
    (by
      refine (span_range_derivation k (B ⧸ c.subspaceIdeal)).ge.trans (Submodule.span_le.2 ?_)
      rintro _ ⟨q, rfl⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hb := congrArg (map k k B (B ⧸ c.subspaceIdeal))
        (c.basis.linearCombination_repr (D k B b))
      rw [Finsupp.linearCombination_apply, map_finsuppSum, map_D] at hb
      rw [SetLike.mem_coe, show Ideal.Quotient.mk c.subspaceIdeal b =
        algebraMap B (B ⧸ c.subspaceIdeal) b from rfl, ← hb]
      refine Submodule.finsuppSum_mem _ _ _ _ fun j _ => ?_
      rw [map_smul, c.basis_apply, map_D, ← algebraMap_smul (B ⧸ c.subspaceIdeal)]
      refine Submodule.smul_mem _ _ ?_
      rcases j with i | l
      · exact Submodule.subset_span ⟨i, rfl⟩
      · rw [show algebraMap B (B ⧸ c.subspaceIdeal) (c.coord (.inr l)) = 0 from
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨l, rfl⟩), map_zero]
        exact zero_mem _)
  basis_apply i := Module.Basis.mk_apply ..

@[simp]
theorem quotient_coord [Fintype ι] (i : ι) :
    c.quotient.coord i = Ideal.Quotient.mk _ (c.coord (.inl i)) :=
  rfl

end Quotient

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
  {n : ℕ} (c : CoordinateSystem k A (Fin n))

/-- The gradient of a function at a prime. -/
def gradient (p : Ideal A) [p.IsPrime] (x : A) (i : Fin n) : p.ResidueField :=
  algebraMap A p.ResidueField (c.deriv i x)

/-- Functions of a prime whose gradients at the prime span those of all its functions generate the
prime in its local ring. -/
theorem span_eq_maximalIdeal (p : Ideal A) [p.IsPrime] {d : ℕ} (f : Fin d → A)
    (hf : ∀ l, f l ∈ p)
    (hspan : ∀ x ∈ p, c.gradient p x ∈
      Submodule.span p.ResidueField (Set.range fun l => c.gradient p (f l))) :
    Ideal.span (Set.range fun l => algebraMap A (Localization.AtPrime p) (f l)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
  classical
  let L := Localization.AtPrime p
  let K := p.ResidueField
  let m := IsLocalRing.maximalIdeal L
  have hfm : ∀ l, algebraMap A L (f l) ∈ m := fun l =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff L p _).2 (hf l)
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing L := IsLocalization.isNoetherianRing p.primeCompl L inferInstance
  have : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k A K
  have : Algebra.FormallySmooth A L := Algebra.FormallySmooth.of_isLocalization p.primeCompl
  have : Algebra.FormallySmooth k L := Algebra.FormallySmooth.comp k A L
  have : Algebra.FormallySmooth k K := inferInstance
  have hres : Function.Surjective (algebraMap L K) := Ideal.Quotient.mk_surjective
  obtain ⟨σ, hσ⟩ := (Algebra.FormallySmooth.iff_split_injection (R := k) hres).1 this
  refine le_antisymm (Ideal.span_le.2 ?_) ?_
  · rintro _ ⟨l, rfl⟩
    exact hfm l
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian m)
    (IsLocalRing.maximalIdeal_le_jacobson ⊥) ?_
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
  intro x hx
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hspan x hx)
  choose a ha using fun l => hres (α l)
  let y : L := algebraMap A L x - ∑ l, a l * algebraMap A L (f l)
  have hy : y ∈ RingHom.ker (algebraMap L K) := by
    refine IsLocalRing.residue_eq_zero_iff y |>.2 ?_
    exact sub_mem ((IsLocalization.AtPrime.to_map_mem_maximal_iff L p _).2 hx)
      (Submodule.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hfm l))
  have hzero :
      kerCotangentToTensor k L K ((RingHom.ker (algebraMap L K)).toCotangent ⟨y, hy⟩) = 0 := by
    rw [kerCotangentToTensor_toCotangent]
    refine ((c.localization p.primeCompl L).basis.baseChange K).repr.injective
      (Finsupp.ext fun i => ?_)
    rw [Module.Basis.baseChange_repr_tmul, map_zero, Finsupp.zero_apply, ← deriv_apply]
    have hi := congrFun hα i
    simp only [Finset.sum_apply, Pi.smul_apply, gradient, smul_eq_mul] at hi
    have hm0 : ∀ l, algebraMap L K (algebraMap A L (f l)) = 0 := fun l =>
      (IsLocalRing.residue_eq_zero_iff _).2 (hfm l)
    simp only [smul_eq_mul, mul_one, Algebra.smul_def, y, map_sub, map_sum, Derivation.leibniz,
      deriv_localization, map_add, map_mul, hm0, ha, ← IsScalarTower.algebraMap_apply A L K,
      zero_mul, add_zero]
    exact sub_eq_zero.2 hi.symm
  have hy2 : y ∈ m ^ 2 := by
    have h0 := congrArg σ hzero
    rw [map_zero, show σ (kerCotangentToTensor k L K _) = _ from LinearMap.congr_fun hσ _,
      LinearMap.id_apply, Ideal.toCotangent_eq_zero] at h0
    change y ∈ IsLocalRing.maximalIdeal L ^ 2
    rw [← IsLocalRing.ker_residue]
    exact h0
  rw [Ideal.mem_comap, show algebraMap A L x = (∑ l, a l * algebraMap A L (f l)) + y by simp [y]]
  refine Submodule.add_mem_sup (Submodule.sum_mem _ fun l _ =>
    Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, rfl⟩)) ?_
  rw [smul_eq_mul, Localization.AtPrime.map_eq_maximalIdeal, ← pow_two]
  exact hy2

omit [CharZero k] in
include c in
/-- Near a prime `q` above an ideal `I` such that functions of `I` whose gradients at `q` span
those of all its functions generate `I` at `q`, there are coordinates the last of which generate
`I` and include given functions of `I` with gradients independent at `q`. -/
theorem exists_adapted_extending (q I : Ideal A) [q.IsPrime] {p : ℕ} (f₀ : Fin p → A)
    (hf₀ : ∀ s, f₀ s ∈ I)
    (hf₀li : LinearIndependent q.ResidueField fun s => c.gradient q (f₀ s))
    (hgen : ∀ {d : ℕ} (f : Fin d → A), (∀ l, f l ∈ I) →
      (∀ x ∈ I, c.gradient q x ∈
        Submodule.span q.ResidueField (Set.range fun l => c.gradient q (f l))) →
      I.map (algebraMap A (Localization.AtPrime q)) ≤
        Ideal.span (Set.range fun l => algebraMap A (Localization.AtPrime q) (f l))) :
    ∃ (g : A) (r d : ℕ) (h : Fin r ⊕ Fin d → A),
      g ∉ q ∧ r + d = n ∧ (∀ j, h (.inr j) ∈ I) ∧ (∀ s, ∃ j, h (.inr j) = f₀ s) ∧
      ∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
        [IsLocalization.Away g B], ∃ c' : CoordinateSystem k B (Fin r ⊕ Fin d),
          (∀ i, c'.coord i = algebraMap A B (h i)) ∧
            c'.subspaceIdeal = I.map (algebraMap A B) := by
  classical
  let K := q.ResidueField
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨b, hb, hb₀, hbspan', hbli'⟩ := exists_linearIndepOn_id_extension hf₀li.linearIndepOn_id
    (t := Set.range fun x : I => c.gradient q x)
    (Set.range_subset_iff.2 fun s => ⟨⟨f₀ s, hf₀ s⟩, rfl⟩)
  have hbspan := (Submodule.span_eq_of_le _ hbspan' (Submodule.span_mono hb)).symm
  have hbli : LinearIndependent K ((↑) : b → Fin n → K) := hbli'
  have : Finite b := hbli.finite
  have := Fintype.ofFinite b
  let eb := (Fintype.equivFin b).symm
  choose f₁ hf₁ using fun l => hb (eb l).2
  let f : Fin (Fintype.card b) → I := fun l =>
    if h : ∃ s, c.gradient q (f₀ s) = eb l then ⟨f₀ h.choose, hf₀ _⟩ else f₁ l
  have hf : ∀ l, c.gradient q (f l) = eb l := fun l => by
    simp only [f]
    split_ifs with h
    · exact h.choose_spec
    · exact hf₁ l
  let v : Fin (Fintype.card b) → Fin n → K := fun l => c.gradient q (f l)
  have hvb : ∀ l, v l = eb l := hf
  have hvr : Set.range v = b := by
    ext w
    exact ⟨fun ⟨l, hl⟩ => hl ▸ hvb l ▸ (eb l).2,
      fun hw => ⟨eb.symm ⟨w, hw⟩, by rw [hvb, Equiv.apply_symm_apply]⟩⟩
  have hspan : ∀ x ∈ I, c.gradient q x ∈ Submodule.span K (Set.range v) := fun x hx => by
    rw [hvr, hbspan]
    exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  have hvli : LinearIndependent K v :=
    linearIndependent_equiv' eb (funext fun l => (hvb l).symm) |>.2 hbli
  let W := Submodule.span K (Set.range v)
  obtain ⟨κ, a, ha, haspan, hali⟩ :=
    exists_linearIndependent' K fun i : Fin n => W.mkQ (Pi.single i 1)
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  let ek := (Fintype.equivFin κ).symm
  let h : Fin (Fintype.card κ) ⊕ Fin (Fintype.card b) → A :=
    Sum.elim (fun i => c.coord (a (ek i))) fun l => f l
  have hgrad : ∀ i, c.gradient q (c.coord i) = Pi.single i 1 := fun i => funext fun j => by
    simp [gradient, Pi.single_apply]
  let w := fun s => c.gradient q (h s)
  have hwli : LinearIndependent K w := by
    have hq : LinearIndependent K (W.mkQ ∘ fun i => w (Sum.inl i)) := by
      simpa [Function.comp_def, w, h, hgrad] using hali.comp ek ek.injective
    refine linearIndependent_sum.2 ⟨hq.of_comp _, hvli, ?_⟩
    simpa [W, Submodule.ker_mkQ] using! Submodule.range_ker_disjoint hq
  have hwspan : ⊤ ≤ Submodule.span K (Set.range w) := by
    rw [← (Pi.basisFun K (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hi : W.mkQ (Pi.single i 1) ∈
        Submodule.map W.mkQ (Submodule.span K (Set.range w)) := by
      have := haspan.ge (Submodule.subset_span ⟨i, rfl⟩)
      rw [Submodule.map_span, ← Set.range_comp]
      refine Submodule.span_mono ?_ this
      rintro _ ⟨j, rfl⟩
      exact ⟨.inl (ek.symm j), by simp [w, h, hgrad]⟩
    obtain ⟨y, hy, hyi⟩ := hi
    have hW : W ≤ Submodule.span K (Set.range w) :=
      Submodule.span_mono (Set.range_subset_iff.2 fun l => ⟨.inr l, rfl⟩)
    have := add_mem (hW ((Submodule.Quotient.eq W).1 hyi.symm)) hy
    simpa using this
  let bw := Module.Basis.mk hwli hwspan
  let e : Fin n ≃ Fin (Fintype.card κ) ⊕ Fin (Fintype.card b) :=
    (Pi.basisFun K (Fin n)).indexEquiv bw
  let N : Matrix (Fin (Fintype.card κ) ⊕ Fin (Fintype.card b))
      (Fin (Fintype.card κ) ⊕ Fin (Fintype.card b)) A :=
    Matrix.of fun i j => c.deriv (e.symm i) (h j)
  have hN : N.det ∉ q := fun hmem => by
    have h0 : (N.map (algebraMap A K)).det = 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det,
        Ideal.algebraMap_residueField_eq_zero]
      exact hmem
    have h1 := ((Pi.basisFun K (Fin n)).reindex e).det_ne_zero
    have h2 : N.map (algebraMap A K) = ((Pi.basisFun K (Fin n)).reindex e).toMatrix bw := by
      ext i j
      simp [N, bw, w, gradient, Module.Basis.toMatrix_apply]
      rfl
    rw [h2, ← Module.Basis.det_apply] at h0
    exact (((Pi.basisFun K (Fin n)).reindex e).isUnit_det bw).ne_zero h0
  -- generation on a basic open
  have hfp : ∀ l, (f l : A) ∈ I := fun l => (f l).2
  have hmax := hgen (fun l => (f l : A)) hfp hspan
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian I
  have hden : ∀ x ∈ S, ∃ s ∉ q, s * x ∈ Ideal.span (Set.range fun l => (f l : A)) := by
    intro x hx
    have hxp : x ∈ I := hS ▸ Submodule.subset_span hx
    have hxm : algebraMap A (Localization.AtPrime q) x ∈
        (Ideal.span (Set.range fun l => (f l : A))).map (algebraMap A _) := by
      rw [Ideal.map_span, ← Set.range_comp]
      exact hmax (Ideal.mem_map_of_mem _ hxp)
    obtain ⟨s, hs, hsx⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl _ _ _).1 hxm
    exact ⟨s, hs, hsx⟩
  choose s hs hsx using hden
  refine ⟨N.det * ∏ x : S, s x.1 x.2, Fintype.card κ, Fintype.card b, h, fun hmem => ?_, ?_,
    hfp, fun s => ⟨eb.symm ⟨_, hb₀ ⟨s, rfl⟩⟩, ?_⟩, fun B _ _ _ _ _ => ?_⟩
  · rcases (‹q.IsPrime›).mem_or_mem hmem with h' | h'
    · exact hN h'
    · obtain ⟨x, -, hx⟩ := (‹q.IsPrime›).prod_mem_iff.1 h'
      exact hs _ _ hx
  · simpa using (Fintype.card_congr e).symm
  · have h₁ : ∃ s', c.gradient q (f₀ s') = eb (eb.symm ⟨_, hb₀ ⟨s, rfl⟩⟩) :=
      ⟨s, by rw [Equiv.apply_symm_apply]⟩
    change ((f _ : I) : A) = f₀ s
    simp only [f, dif_pos h₁]
    refine congrArg f₀ (hf₀li.injective ?_)
    exact h₁.choose_spec.trans (congrArg Subtype.val (Equiv.apply_symm_apply eb _))
  have hunit : IsUnit (algebraMap A B (N.det * ∏ x : S, s x.1 x.2)) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul, IsUnit.mul_iff] at hunit
  let b₀ := ((c.localization (Submonoid.powers (N.det * ∏ x : S, s x.1 x.2)) B).basis).reindex e
  let u := fun j => D k B (algebraMap A B (h j))
  have hdet : IsUnit (b₀.det u) := by
    have h2 : b₀.toMatrix u = N.map (algebraMap A B) := by
      ext i j
      simp [b₀, u, N, Module.Basis.toMatrix_apply, ← deriv_apply, deriv_localization]
    rw [Module.Basis.det_apply, h2, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hunit.1
  obtain ⟨huli, huspan⟩ := b₀.is_basis_iff_det.2 hdet
  refine ⟨⟨fun j => algebraMap A B (h j), Module.Basis.mk huli huspan.ge,
    fun j => Module.Basis.mk_apply huli huspan.ge j⟩, fun j => rfl, ?_⟩
  rw [subspaceIdeal]
  refine le_antisymm (Ideal.span_le.2 ?_) ?_
  · rintro _ ⟨l, rfl⟩
    exact Ideal.mem_map_of_mem _ (hfp l)
  refine (Ideal.map_mono hS.ge).trans ?_
  rw [← Ideal.span, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨x, hx, rfl⟩
  have hsu : IsUnit (algebraMap A B (s x hx)) := by
    refine isUnit_of_dvd_unit ?_ hunit.2
    exact map_dvd _ (Finset.dvd_prod_of_mem (fun y : S => s y.1 y.2) (Finset.mem_univ ⟨x, hx⟩))
  rw [SetLike.mem_coe, ← Ideal.unit_mul_mem_iff_mem _ hsu, ← map_mul]
  have hm := Ideal.mem_map_of_mem (algebraMap A B) (hsx x hx)
  rw [Ideal.map_span, ← Set.range_comp] at hm
  exact hm

omit [CharZero k] in
include c in
/-- Near a prime `q` above an ideal `I` such that functions of `I` whose gradients at `q` span
those of all its functions generate `I` at `q`, there are coordinates the last of which generate
`I`. -/
theorem exists_adapted_of_span_eq (q I : Ideal A) [q.IsPrime]
    (hgen : ∀ {d : ℕ} (f : Fin d → A), (∀ l, f l ∈ I) →
      (∀ x ∈ I, c.gradient q x ∈
        Submodule.span q.ResidueField (Set.range fun l => c.gradient q (f l))) →
      I.map (algebraMap A (Localization.AtPrime q)) ≤
        Ideal.span (Set.range fun l => algebraMap A (Localization.AtPrime q) (f l))) :
    ∃ (g : A) (r d : ℕ) (h : Fin r ⊕ Fin d → A),
      g ∉ q ∧ r + d = n ∧ (∀ j, h (.inr j) ∈ I) ∧
      ∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
        [IsLocalization.Away g B], ∃ c' : CoordinateSystem k B (Fin r ⊕ Fin d),
          (∀ i, c'.coord i = algebraMap A B (h i)) ∧
            c'.subspaceIdeal = I.map (algebraMap A B) := by
  obtain ⟨g, r, d, h, hg, hn, hI, -, H⟩ :=
    c.exists_adapted_extending q I Fin.elim0 (fun s => s.elim0) linearIndependent_empty_type hgen
  exact ⟨g, r, d, h, hg, hn, hI, H⟩

include c in
/-- **Adapted coordinates.** Near a prime of a smooth algebra with coordinates there are
coordinates the last of which generate the prime. -/
theorem exists_adapted (p : Ideal A) [p.IsPrime] :
    ∃ (g : A) (r d : ℕ) (h : Fin r ⊕ Fin d → A),
      g ∉ p ∧ r + d = n ∧ (∀ j, h (.inr j) ∈ p) ∧
      ∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
        [IsLocalization.Away g B], ∃ c' : CoordinateSystem k B (Fin r ⊕ Fin d),
          (∀ i, c'.coord i = algebraMap A B (h i)) ∧
            c'.subspaceIdeal = p.map (algebraMap A B) :=
  c.exists_adapted_of_span_eq p p fun f hf hspan => by
    rw [c.span_eq_maximalIdeal p f hf hspan, Localization.AtPrime.map_eq_maximalIdeal]

end DerivedGeometry.CoordinateSystem
