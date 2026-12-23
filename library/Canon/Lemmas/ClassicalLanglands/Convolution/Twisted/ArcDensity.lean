/-
The arcs over the ground field are schematically dense in the arc group.
-/
import Canon.ClassicalLanglands.ClosedSubfunctor
import Canon.ClassicalLanglands.JetScheme
import Canon.ClassicalLanglands.LoopQuotient
import Canon.Lemmas.Hopf.SmoothReduced
import Canon.Lemmas.RingTheory.TensorPoints
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

/-!
# Schematic density of the arcs over the ground field

Let `G = Spec H` be smooth over an algebraically closed field `k`.  Its scheme of jets of any
positive order is of finite type and formally smooth, hence reduced, and each of its `k`-points
extends to an arc.  As the coordinate algebra of the arc group is the union of the jet algebras,
an element of it that vanishes at all arcs over `k` is zero, and this stays true after tensoring
with any algebra.  So a closed subfunctor of `Spec R × L⁺G` with all constant arcs is everything.

## Main results

* `AlgebraicGeometry.JetAlgebra.exists_lift`: jets lift along square-zero extensions and to higher
  order.
* `AlgebraicGeometry.ArcCoordinateRing.eq_zero_of_forall_arc`: the arcs over `k` separate the
  coordinate algebra of the arc group.
* `AlgebraicGeometry.eq_top_of_forall_constantArc_mem`: the arcs over `k` are schematically dense
  in `L⁺G` relative to any algebra.
* `AlgebraicGeometry.mem_of_forall_groundArc`: the absolute form.
-/

noncomputable section

universe u

open CategoryTheory MvPolynomial TensorProduct Opposite

namespace AlgebraicGeometry

variable {k H : Type u} [CommRing k] [CommRing H] [Algebra k H]

namespace JetAlgebra

variable {m : ℕ} {C : Type u} [CommRing C] [Algebra k C]

/-- Two points of the scheme of jets with the same coordinates are equal. -/
theorem algHom_ext {φ φ' : JetAlgebra k H m →ₐ[k] C}
    (h : ∀ a, ∀ n < m, φ (coordinate a n) = φ' (coordinate a n)) : φ = φ' := by
  refine Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun p ↦ ?_)
  have e : Ideal.Quotient.mkₐ k (Ideal.span (jetRelations k H m)) (X p) =
      coordinate p.1 p.2.1 := by
    rw [coordinate, jetSymbol, dif_pos p.2.2]
    rfl
  simp only [AlgHom.comp_apply, e]
  exact h _ _ p.2.2

/-- The ring `C⟦t⟧/(tᵐ)`. -/
private abbrev Trunc (m : ℕ) (C : Type u) [CommRing C] : Type u :=
  PowerSeries C ⧸ Ideal.span {(PowerSeries.X : PowerSeries C) ^ m}

/-- Equality modulo `tᵐ` is equality of the coefficients below `m`. -/
private theorem trunc_eq_iff {f g : PowerSeries C} :
    (Ideal.Quotient.mk _ f : Trunc m C) = Ideal.Quotient.mk _ g ↔
      ∀ n < m, PowerSeries.coeff n f = PowerSeries.coeff n g := by
  simp [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff, sub_eq_zero]

/-- A jet gives a point of `H` in truncated series. -/
private theorem exists_toTrunc (φ : JetAlgebra k H m →ₐ[k] C) :
    ∃ ψ : H →ₐ[k] Trunc m C, ∀ a, ψ a =
      Ideal.Quotient.mk _ (PowerSeries.mk fun n ↦ φ (coordinate a n)) := by
  refine ⟨AlgHom.ofLinearMap
    { toFun := fun a ↦ Ideal.Quotient.mk _ (PowerSeries.mk fun n ↦ φ (coordinate a n))
      map_add' := fun a b ↦ by
        rw [← map_add, trunc_eq_iff]
        exact fun n _ ↦ by simp [coordinate_add]
      map_smul' := fun c a ↦ by
        rw [RingHom.id_apply, ← Ideal.Quotient.mkₐ_eq_mk k, ← map_smul, Ideal.Quotient.mkₐ_eq_mk,
          trunc_eq_iff]
        exact fun n _ ↦ by simp [coordinate_smul] } ?_ ?_, fun _ ↦ rfl⟩
  · refine Eq.trans ?_ (map_one (Ideal.Quotient.mk _))
    exact trunc_eq_iff.2 fun n hn ↦ by simp [coordinate_one hn, PowerSeries.coeff_one, apply_ite φ]
  · intro a b
    refine Eq.trans ?_ (map_mul (Ideal.Quotient.mk _) _ _)
    exact trunc_eq_iff.2 fun n hn ↦ by simp [coordinate_mul a b hn, PowerSeries.coeff_mul]

/-- A map to series that is a point of `H` modulo `tᵐ` gives a jet. -/
theorem exists_of_truncated (Ψ : H → PowerSeries C)
    (hadd : ∀ a b, ∀ n < m, PowerSeries.coeff n (Ψ (a + b)) =
      PowerSeries.coeff n (Ψ a) + PowerSeries.coeff n (Ψ b))
    (hsmul : ∀ (c : k) (a : H), ∀ n < m, PowerSeries.coeff n (Ψ (c • a)) =
      c • PowerSeries.coeff n (Ψ a))
    (hone : ∀ n < m, PowerSeries.coeff n (Ψ 1) = PowerSeries.coeff n 1)
    (hmul : ∀ a b, ∀ n < m, PowerSeries.coeff n (Ψ (a * b)) =
      PowerSeries.coeff n (Ψ a * Ψ b)) :
    ∃ φ : JetAlgebra k H m →ₐ[k] C,
      ∀ a, ∀ n < m, φ (coordinate a n) = PowerSeries.coeff n (Ψ a) := by
  let e := MvPolynomial.aeval (R := k) fun p : H × Fin m ↦ PowerSeries.coeff p.2.1 (Ψ p.1)
  have hs : ∀ a, ∀ n < m, e (jetSymbol k H m a n) = PowerSeries.coeff n (Ψ a) := fun a n hn ↦ by
    rw [jetSymbol, dif_pos hn, aeval_X]
  refine ⟨Ideal.Quotient.liftₐ _ e ?_, fun a n hn ↦ hs a n hn⟩
  intro p hp
  change p ∈ RingHom.ker e
  refine Ideal.span_le.2 ?_ hp
  rintro _ ⟨n, hn, h⟩
  rw [SetLike.mem_coe, RingHom.mem_ker]
  rcases h with ⟨a, b, rfl⟩ | ⟨c, a, rfl⟩ | rfl | ⟨a, b, rfl⟩
  · rw [map_sub, map_add, hs _ _ hn, hs _ _ hn, hs _ _ hn, hadd a b n hn, sub_self]
  · rw [map_sub, map_mul, hs _ _ hn, hs _ _ hn, hsmul c a n hn, aeval_C, Algebra.smul_def,
      sub_self]
  · rw [map_sub, hs _ _ hn, hone n hn, PowerSeries.coeff_one]
    split <;> simp
  · rw [map_sub, map_sum, hs _ _ hn, hmul a b n hn, PowerSeries.coeff_mul, sub_eq_zero]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    rw [map_mul, hs _ _ (by omega), hs _ _ (by omega)]

/-- A point of `H` in truncated series gives a jet. -/
private theorem exists_ofTrunc (ψ : H →ₐ[k] Trunc m C) :
    ∃ φ : JetAlgebra k H m →ₐ[k] C, ∀ a, ∀ n < m, ∀ f : PowerSeries C,
      Ideal.Quotient.mk _ f = ψ a → φ (coordinate a n) = PowerSeries.coeff n f := by
  choose Ψ hΨ using fun a ↦ Ideal.Quotient.mk_surjective (ψ a)
  obtain ⟨φ, hφ⟩ := exists_of_truncated (k := k) (m := m) Ψ
    (fun a b n hn ↦ by
      rw [← map_add]
      exact trunc_eq_iff.1 (by rw [map_add, hΨ, hΨ, hΨ, map_add]) n hn)
    (fun c a n hn ↦ by
      rw [← LinearMap.map_smul_of_tower]
      refine trunc_eq_iff.1 ?_ n hn
      rw [hΨ, map_smul, ← hΨ a]
      exact (map_smul (Ideal.Quotient.mkₐ k (Ideal.span {(PowerSeries.X : PowerSeries C) ^ m}))
        c (Ψ a)).symm)
    (fun n hn ↦ trunc_eq_iff.1 (by rw [hΨ, map_one, map_one]) n hn)
    (fun a b n hn ↦ trunc_eq_iff.1 (by rw [hΨ, map_mul, map_mul, hΨ, hΨ]) n hn)
  exact ⟨φ, fun a n hn f hf ↦ (hφ a n hn).trans (trunc_eq_iff.1 ((hΨ a).trans hf.symm) n hn)⟩

/-- Jets of a formally smooth algebra lift along square-zero extensions of the coefficients and
to higher positive order. -/
theorem exists_lift [Algebra.FormallySmooth k H] {B : Type u} [CommRing B] [Algebra k B]
    {m' : ℕ} (hm : 0 < m) (hmm : m ≤ m') (π : B →ₐ[k] C) (hπ : Function.Surjective π)
    (hsq : RingHom.ker π ^ 2 = ⊥) (φ : JetAlgebra k H m →ₐ[k] C) :
    ∃ φ' : JetAlgebra k H m' →ₐ[k] B,
      ∀ a, ∀ n < m, π (φ' (coordinate a n)) = φ (coordinate a n) := by
  obtain ⟨ψ, hψ⟩ := exists_toTrunc φ
  let IB : Ideal (PowerSeries B) := Ideal.span {(PowerSeries.X : PowerSeries B) ^ m'}
  let IC : Ideal (PowerSeries C) := Ideal.span {(PowerSeries.X : PowerSeries C) ^ m}
  let P : PowerSeries B →ₐ[k] Trunc m C :=
    (Ideal.Quotient.mkₐ k IC).comp (PowerSeries.mapAlgHom π)
  have hP : ∀ f, P f = Ideal.Quotient.mk IC (f.map π) := fun f ↦ by
    change Ideal.Quotient.mk IC (PowerSeries.mapAlgHom π f) = _
    rw [PowerSeries.mapAlgHom_apply]
  let ρ : Trunc m' B →ₐ[k] Trunc m C := Ideal.Quotient.liftₐ IB P (by
    intro f hf
    rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hf
    rw [hP, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [PowerSeries.coeff_map, hf n (hn.trans_le hmm), map_zero])
  have hρ : ∀ f, ρ (Ideal.Quotient.mk IB f) = Ideal.Quotient.mk IC (f.map π) := hP
  have hρs : Function.Surjective ρ := fun y ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨g, hg⟩ := PowerSeries.map_surjective (π : B →+* C) hπ f
    exact ⟨Ideal.Quotient.mk IB g, (hρ g).trans (congrArg _ hg)⟩
  have hnil : IsNilpotent (RingHom.ker ρ) := by
    -- modulo `tᵐ` the kernel squares to zero, and `tᵐ` is nilpotent
    refine ⟨2 * m', ?_⟩
    have h2 : RingHom.ker ρ ^ 2 ≤ Ideal.span {Ideal.Quotient.mk IB (PowerSeries.X ^ m)} := by
      rw [pow_two, Ideal.mul_le]
      intro x hx y hy
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [RingHom.mem_ker, hρ, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
        PowerSeries.X_pow_dvd_iff] at hx hy
      obtain ⟨q, hq⟩ : (PowerSeries.X : PowerSeries B) ^ m ∣ f * g := by
        rw [PowerSeries.X_pow_dvd_iff]
        intro n hn
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have h₁ := hx p.1 (by omega)
        have h₂ := hy p.2 (by omega)
        rw [PowerSeries.coeff_map] at h₁ h₂
        have := Ideal.mul_mem_mul (RingHom.mem_ker.2 h₁) (RingHom.mem_ker.2 h₂)
        rw [← pow_two] at this
        rwa [show RingHom.ker (π : B →+* C) ^ 2 = ⊥ from hsq, Ideal.mem_bot] at this
      rw [← map_mul, hq, map_mul]
      exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
    have h0 : (Ideal.Quotient.mk IB (PowerSeries.X ^ m)) ^ m' = 0 := by
      rw [← map_pow, ← pow_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact pow_dvd_pow _ (Nat.le_mul_of_pos_left m' hm)
    refine le_bot_iff.1 (((pow_mul (RingHom.ker ρ) 2 m').le.trans
      (Ideal.pow_right_mono h2 m')).trans (le_of_eq ?_))
    rw [Ideal.span_singleton_pow, h0, Ideal.span_singleton_eq_bot.2 rfl]
  obtain ⟨φ', hφ'⟩ := exists_ofTrunc (Algebra.FormallySmooth.liftOfSurjective ψ ρ hρs hnil)
  refine ⟨φ', fun a n hn ↦ ?_⟩
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective
    (Algebra.FormallySmooth.liftOfSurjective ψ ρ hρs hnil a)
  rw [hφ' a n (hn.trans_le hmm) f hf]
  have h := Algebra.FormallySmooth.liftOfSurjective_apply ψ ρ hρs hnil a
  rw [← hf, hψ] at h
  have h' := trunc_eq_iff.1 ((hρ f).symm.trans h) n hn
  rwa [PowerSeries.coeff_map, PowerSeries.coeff_mk] at h'

/-- The jets of positive order of a formally smooth algebra are formally smooth. -/
theorem formallySmooth [Algebra.FormallySmooth k H] (hm : 0 < m) :
    Algebra.FormallySmooth k (JetAlgebra k H m) := by
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  intro B _ _ I hI φ
  obtain ⟨φ', hφ'⟩ := exists_lift (H := H) hm le_rfl (Ideal.Quotient.mkₐ k I)
    (Ideal.Quotient.mkₐ_surjective k I) (by
      rw [show RingHom.ker (Ideal.Quotient.mkₐ k I) = I from Ideal.mk_ker]
      exact hI) φ
  exact ⟨φ', algHom_ext hφ'⟩

/-- The jets of an algebra of finite type are of finite type. -/
theorem finiteType [Algebra.FiniteType k H] : Algebra.FiniteType k (JetAlgebra k H m) := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := H)
  refine ⟨⟨(s ×ˢ Finset.range m).image fun p ↦ coordinate p.1 p.2, ?_⟩⟩
  set S := Algebra.adjoin k (((s ×ˢ Finset.range m).image
    fun p ↦ (coordinate p.1 p.2 : JetAlgebra k H m) : Finset _) : Set (JetAlgebra k H m))
  let T : Subalgebra k H :=
    { carrier := {a | ∀ n < m, coordinate a n ∈ S}
      mul_mem' := fun {a b} ha hb n hn ↦ by
        rw [coordinate_mul a b hn]
        refine sum_mem fun q hq ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
        exact mul_mem (ha _ (by omega)) (hb _ (by omega))
      add_mem' := fun {a b} ha hb n hn ↦ by
        rw [coordinate_add]
        exact add_mem (ha n hn) (hb n hn)
      algebraMap_mem' := fun c n hn ↦ by
        rw [Algebra.algebraMap_eq_smul_one, coordinate_smul, coordinate_one hn]
        refine S.smul_mem ?_ c
        split <;> simp }
  have hT : T = ⊤ := top_le_iff.1 (hs ▸ Algebra.adjoin_le fun a ha n hn ↦
    Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image.2
      ⟨(a, n), Finset.mem_product.2 ⟨ha, Finset.mem_range.2 hn⟩, rfl⟩)))
  refine top_le_iff.1 fun x _ ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C c => exact S.algebraMap_mem c
  | add p q hp hq => rw [map_add]; exact add_mem (hp trivial) (hq trivial)
  | mul_X p i hp =>
    rw [map_mul]
    refine mul_mem (hp trivial) ?_
    have : i.1 ∈ T := hT ▸ Algebra.mem_top
    have h := this i.2.1 i.2.2
    rwa [coordinate, jetSymbol, dif_pos i.2.2] at h

end JetAlgebra

variable (k H) in
/-- The relations of the arc group: those of all the jet algebras. -/
def arcRelations : Set (MvPolynomial (H × ℕ) k) :=
  ⋃ m, rename (Prod.map id Fin.val) '' jetRelations k H m

variable (k H) in
/-- The coordinate algebra of the functor `R ↦ Spec H (R⟦t⟧)`, the union of the jet algebras. -/
abbrev ArcCoordinateRing : Type u :=
  MvPolynomial (H × ℕ) k ⧸ Ideal.span (arcRelations k H)

namespace ArcCoordinateRing

variable (k H) in
/-- The map to the arc algebra from the algebra of jets of order `m`. -/
def ofJet (m : ℕ) : JetAlgebra k H m →ₐ[k] ArcCoordinateRing k H :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ k _).comp (rename (Prod.map id Fin.val))) (by
    intro p hp
    change Ideal.Quotient.mk (Ideal.span (arcRelations k H)) _ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.span_mono (fun q hq ↦ Set.mem_iUnion.2 ⟨m, hq⟩) ?_
    rw [← Ideal.map_span]
    exact Ideal.mem_map_of_mem _ hp)

/-- The coefficient of `tⁿ` at `a` of the universal arc. -/
def coordinate (a : H) (n : ℕ) : ArcCoordinateRing k H :=
  Ideal.Quotient.mk _ (X (a, n))

/-- The map from jets respects the coordinates. -/
theorem ofJet_coordinate (a : H) {m n : ℕ} (hn : n < m) :
    ofJet k H m (JetAlgebra.coordinate a n) = coordinate a n := by
  rw [JetAlgebra.coordinate, jetSymbol, dif_pos hn]
  change Ideal.Quotient.mk (Ideal.span (arcRelations k H))
    (rename (Prod.map id Fin.val) (X (a, ⟨n, hn⟩))) = _
  rw [rename_X]
  rfl

variable (k H) in
/-- The universal arc. -/
def universalArc : H →ₐ[k] PowerSeries (ArcCoordinateRing k H) :=
  AlgHom.ofLinearMap
    { toFun := fun a ↦ PowerSeries.mk (coordinate a)
      map_add' := fun a b ↦ PowerSeries.ext fun n ↦ by
        simp [← ofJet_coordinate _ n.lt_succ_self, JetAlgebra.coordinate_add]
      map_smul' := fun c a ↦ PowerSeries.ext fun n ↦ by
        simp [← ofJet_coordinate _ n.lt_succ_self, JetAlgebra.coordinate_smul] }
    (PowerSeries.ext fun n ↦ by
      simp [← ofJet_coordinate _ n.lt_succ_self, JetAlgebra.coordinate_one n.lt_succ_self,
        PowerSeries.coeff_one, apply_ite (ofJet k H (n + 1))])
    (fun a b ↦ PowerSeries.ext fun n ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
      rw [← ofJet_coordinate _ n.lt_succ_self, JetAlgebra.coordinate_mul a b n.lt_succ_self,
        map_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      rw [map_mul, ofJet_coordinate _ (by omega), ofJet_coordinate _ (by omega)])

/-- The coefficients of the universal arc are the coordinates. -/
theorem coeff_universalArc (a : H) (n : ℕ) :
    PowerSeries.coeff n (universalArc k H a) = coordinate a n :=
  PowerSeries.coeff_mk n (coordinate a)

variable {C : Type u} [CommRing C] [Algebra k C]

/-- Every arc is pulled back from the universal one. -/
theorem exists_mapAlgHom_universalArc (g : H →ₐ[k] PowerSeries C) :
    ∃ φ : ArcCoordinateRing k H →ₐ[k] C, (PowerSeries.mapAlgHom φ).comp (universalArc k H) = g := by
  let e := MvPolynomial.aeval (R := k) fun p : H × ℕ ↦ PowerSeries.coeff p.2 (g p.1)
  have he : ∀ p ∈ Ideal.span (arcRelations k H), e p = 0 := by
    intro p hp
    change p ∈ RingHom.ker e
    refine Ideal.span_le.2 (Set.iUnion_subset fun m ↦ ?_) hp
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨φ, hφ⟩ := JetAlgebra.exists_of_truncated (k := k) (m := m) g
      (fun a b n _ ↦ by rw [map_add, map_add]) (fun c a n _ ↦ by
        rw [map_smul, LinearMap.map_smul_of_tower])
      (fun n _ ↦ by rw [map_one]) (fun a b n _ ↦ by rw [map_mul])
    have h : e.comp (rename (Prod.map id Fin.val)) = φ.comp (Ideal.Quotient.mkₐ k _) :=
      MvPolynomial.algHom_ext fun i ↦ by
        have := hφ i.1 i.2.1 i.2.2
        rw [JetAlgebra.coordinate, jetSymbol, dif_pos i.2.2] at this
        rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, aeval_X]
        exact this.symm
    rw [SetLike.mem_coe, RingHom.mem_ker, ← AlgHom.comp_apply, h, AlgHom.comp_apply]
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hq),
      map_zero]
  refine ⟨Ideal.Quotient.liftₐ _ e he, AlgHom.ext fun a ↦ PowerSeries.ext fun n ↦ ?_⟩
  rw [AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map, coeff_universalArc]
  exact MvPolynomial.aeval_X _ (a, n)

/-- Every element of the arc algebra comes from jets of some positive order. -/
theorem exists_ofJet_eq (x : ArcCoordinateRing k H) : ∃ m, 0 < m ∧ ∃ y, ofJet k H m y = x := by
  classical
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨m, hm⟩ : ∃ m, ∀ i ∈ p.vars, i.2 < m :=
    ⟨p.vars.sup (fun i ↦ i.2) + 1, fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := (·.2)) hi)⟩
  obtain ⟨q, rfl⟩ := exists_rename_eq_of_vars_subset_range p
    (Prod.map id Fin.val : H × Fin (m + 1) → H × ℕ)
    (Function.Injective.prodMap Function.injective_id Fin.val_injective)
    (fun i hi ↦ ⟨(i.1, ⟨i.2, (hm i hi).trans (Nat.lt_succ_self m)⟩), rfl⟩)
  exact ⟨m + 1, m.succ_pos, Ideal.Quotient.mk _ q, rfl⟩

/-- A jet over a field of positive order extends to an arc. -/
theorem exists_comp_ofJet {k H : Type u} [Field k] [CommRing H] [Algebra k H]
    [Algebra.FormallySmooth k H] {m : ℕ} (hm : 0 < m) (φ : JetAlgebra k H m →ₐ[k] k) :
    ∃ ψ : ArcCoordinateRing k H →ₐ[k] k, ψ.comp (ofJet k H m) = φ := by
  choose next hnext using fun (j : ℕ) (θ : JetAlgebra k H (m + j) →ₐ[k] k) ↦
    JetAlgebra.exists_lift (H := H) (Nat.add_pos_left hm j) (Nat.le_succ (m + j)) (AlgHom.id k k)
      Function.surjective_id
      (le_bot_iff.1 ((Ideal.pow_le_self two_ne_zero).trans fun x hx ↦ hx)) θ
  let seq : ∀ j, JetAlgebra k H (m + j) →ₐ[k] k := fun j ↦ Nat.rec φ next j
  have compat : ∀ i j, ∀ a, ∀ n < m + i,
      seq (i + j) (JetAlgebra.coordinate a n) = seq i (JetAlgebra.coordinate a n) := by
    intro i j a n hn
    induction j with
    | zero => rfl
    | succ j ih => exact (hnext (i + j) (seq (i + j)) a n (by omega)).trans ih
  let c : H → ℕ → k := fun a n ↦ seq n (JetAlgebra.coordinate a n)
  have hc : ∀ a i n, n < m + i → seq i (JetAlgebra.coordinate a n) = c a n := by
    intro a i n hn
    rcases le_total i n with h | h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (compat i j a _ hn).symm
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      exact compat n j a n (Nat.lt_add_of_pos_left hm)
  have hseq : ∀ a n, c a n = seq n (JetAlgebra.coordinate a n) := fun _ _ ↦ rfl
  let g : H →ₐ[k] PowerSeries k := AlgHom.ofLinearMap
    { toFun := fun a ↦ PowerSeries.mk (c a)
      map_add' := fun a b ↦ PowerSeries.ext fun n ↦ by simp [c, JetAlgebra.coordinate_add]
      map_smul' := fun s a ↦ PowerSeries.ext fun n ↦ by simp [c, JetAlgebra.coordinate_smul] }
    (PowerSeries.ext fun n ↦ by
      simp [c, JetAlgebra.coordinate_one (show n < m + n by omega), PowerSeries.coeff_one,
        apply_ite (seq n)])
    (fun a b ↦ PowerSeries.ext fun n ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
      rw [hseq, JetAlgebra.coordinate_mul a b (show n < m + n by omega), map_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      rw [map_mul, hc _ n _ (by omega), hc _ n _ (by omega)])
  obtain ⟨ψ, hψ⟩ := exists_mapAlgHom_universalArc g
  refine ⟨ψ, JetAlgebra.algHom_ext fun a n hn ↦ ?_⟩
  have := congrArg (PowerSeries.coeff n) (AlgHom.congr_fun hψ a)
  rw [AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map,
    coeff_universalArc] at this
  rw [AlgHom.comp_apply, ofJet_coordinate _ hn]
  exact this.trans ((PowerSeries.coeff_mk _ _).trans (hc a 0 n hn).symm)

/-- For a smooth algebra over an algebraically closed field the arcs over the field separate the
arc algebra. -/
theorem eq_zero_of_forall_arc {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [Algebra k H]
    [Algebra.Smooth k H] {x : ArcCoordinateRing k H}
    (h : ∀ ψ : ArcCoordinateRing k H →ₐ[k] k, ψ x = 0) :
    x = 0 := by
  obtain ⟨m, hm, y, rfl⟩ := exists_ofJet_eq x
  have := JetAlgebra.finiteType (k := k) (H := H) (m := m)
  have := JetAlgebra.formallySmooth (k := k) (H := H) hm
  have : Algebra.Smooth k (JetAlgebra k H m) :=
    ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩
  rw [HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth (K := k) (c := y) fun φ ↦ ?_, map_zero]
  obtain ⟨ψ, rfl⟩ := exists_comp_ofJet hm φ
  exact h _

end ArcCoordinateRing

/-- The arcs over an algebraically closed field are schematically dense in the arc group of a
smooth affine group, relative to any algebra `R`: a closed subfunctor of `Spec R × L⁺G` containing
the constant arcs over `R` is everything. -/
theorem eq_top_of_forall_constantArc_mem {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [Algebra.Smooth k H] {R : CommAlgCat.{u} k}
    {W : Subfunctor (FunctorToTypes.prod (coyoneda.obj (op R))
      (arcGroupFunctor k H ⋙ forget GrpCat))}
    (hW : IsClosedSubfunctor W)
    (h : ∀ g : ArcGroup k H k,
      (𝟙 R, (arcGroupFunctor k H).map (CommAlgCat.ofHom (Algebra.ofId k R)) g) ∈ W.obj R) :
    W = ⊤ := by
  let T₀ : CommAlgCat.{u} k := CommAlgCat.of k (R ⊗[k] ArcCoordinateRing k H)
  let g₀ : ArcGroup k H T₀ := HopfAlgebra.Points.ofAlgHom k H
    ((PowerSeries.mapAlgHom Algebra.TensorProduct.includeRight).comp
      (ArcCoordinateRing.universalArc k H))
  let x₀ : (FunctorToTypes.prod (coyoneda.obj (op R))
      (arcGroupFunctor k H ⋙ forget GrpCat)).obj T₀ :=
    (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft, g₀)
  obtain ⟨I, hI⟩ := hW T₀ x₀
  -- every point comes from the universal one
  have huniv : ∀ (S : CommAlgCat.{u} k) (ψ : R ⟶ S) (g : ArcGroup k H S),
      ∀ θ : ArcCoordinateRing k H →ₐ[k] S,
      (PowerSeries.mapAlgHom θ).comp (ArcCoordinateRing.universalArc k H) = g.val.ofConv →
      (FunctorToTypes.prod (coyoneda.obj (op R)) (arcGroupFunctor k H ⋙ forget GrpCat)).map
        (CommAlgCat.ofHom (Algebra.TensorProduct.lift (ψ.hom : R →ₐ[k] S) θ
          fun a b ↦ Commute.all ((ψ.hom : R →ₐ[k] S) a) (θ b)) :
          T₀ ⟶ S) x₀ = (ψ, g) := by
    intro S ψ g θ hθ
    refine Prod.ext ?_ ?_
    · exact CommAlgCat.hom_ext (Algebra.TensorProduct.lift_comp_includeLeft (ψ.hom : R →ₐ[k] S) θ
        fun a b ↦ Commute.all ((ψ.hom : R →ₐ[k] S) a) (θ b))
    · refine Units.ext (WithConv.ofConv_injective ?_)
      rw [← hθ]
      refine AlgHom.ext fun a ↦ PowerSeries.ext fun n ↦ ?_
      change PowerSeries.coeff n (PowerSeries.mapAlgHom (Algebra.TensorProduct.lift
        (ψ.hom : R →ₐ[k] S) θ fun a b ↦ Commute.all ((ψ.hom : R →ₐ[k] S) a) (θ b))
        (PowerSeries.mapAlgHom Algebra.TensorProduct.includeRight
          (ArcCoordinateRing.universalArc k H a))) = _
      simp [PowerSeries.mapAlgHom_apply]
  have hI0 : ∀ x ∈ I, x = 0 := by
    intro x hx
    refine Algebra.TensorProduct.eq_zero_of_forall_lift_eq_zero
      (fun a ↦ ArcCoordinateRing.eq_zero_of_forall_arc) fun ψ ↦ ?_
    let g : ArcGroup k H k :=
      HopfAlgebra.Points.ofAlgHom k H ((PowerSeries.mapAlgHom ψ).comp
        (ArcCoordinateRing.universalArc k H))
    refine (hI R (CommAlgCat.ofHom (Algebra.TensorProduct.lift (AlgHom.id k R)
      ((Algebra.ofId k R).comp ψ) fun _ _ ↦ Commute.all _ _))).1 ?_ x hx
    rw [huniv R (𝟙 R) ((arcGroupFunctor k H).map (CommAlgCat.ofHom (Algebra.ofId k R)) g)]
    · exact h g
    · refine AlgHom.ext fun a ↦ PowerSeries.ext fun n ↦ ?_
      change _ = PowerSeries.coeff n (PowerSeries.mapAlgHom (Algebra.ofId k R)
        (PowerSeries.mapAlgHom ψ (ArcCoordinateRing.universalArc k H a)))
      simp [PowerSeries.mapAlgHom_apply]
  refine top_le_iff.1 fun S p _ ↦ ?_
  obtain ⟨θ, hθ⟩ := ArcCoordinateRing.exists_mapAlgHom_universalArc
    (p.2 : ArcGroup k H S).val.ofConv
  have hp := huniv S p.1 p.2 θ hθ
  exact (congrArg (· ∈ W.obj S) hp).mp ((hI S _).2 fun a ha ↦ by rw [hI0 a ha, map_zero])

/-- A closed subfunctor of the arc group of a smooth affine group over an algebraically closed
field with all arcs over the field contains every arc. -/
theorem mem_of_forall_groundArc {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [Algebra.Smooth k H] {W : Subfunctor (arcGroupFunctor k H ⋙ forget GrpCat)}
    (hW : IsClosedSubfunctor W) (h : ∀ g : ArcGroup k H k, g ∈ W.obj (CommAlgCat.of k k))
    (R : CommAlgCat.{u} k) (g : ArcGroup k H R) : g ∈ W.obj R := by
  let F := FunctorToTypes.prod (coyoneda.obj (op (CommAlgCat.of k k)))
    (arcGroupFunctor k H ⋙ forget GrpCat)
  let W' : Subfunctor F :=
    { obj := fun T => {p | p.2 ∈ W.obj T}
      map := fun φ _ hp => W.map φ hp }
  have hW' : IsClosedSubfunctor W' := fun T p => hW T p.2
  have htop : W' = ⊤ := eq_top_of_forall_constantArc_mem hW' fun x => W.map _ (h x)
  have : ((CommAlgCat.ofHom (Algebra.ofId k R), g) : F.obj R) ∈ W'.obj R := by
    rw [htop]
    trivial
  exact this

end AlgebraicGeometry
