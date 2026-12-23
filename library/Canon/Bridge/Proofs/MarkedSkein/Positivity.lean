/-
Positivity of the bracelets from the smooth theory.
-/
import Canon.Bridge.Proofs.MarkedSkein.Bracelets
import Canon.Bridge.Proofs.MarkedSkein.ClassicalHom
import Canon.Lemmas.MarkedSurface.GeneralPosition.Families
import Canon.Other.Proofs.Skein.Marked.PositiveBasis.Proofs

/-!
# Positivity of the bracelets

Two families of curves in general position are smooth for a smooth structure on the surface. In
that structure the bracelets are a positive basis, and the map of skein algebras sends bracelets
to sums of bracelets, so a product of two bracelets is a sum of bracelets.

## Main results

* `Canon.MarkedSurface.exists_nonneg_combination`;
* `Canon.MarkedSurface.bracelet_mul_bracelet_mem_closure_of_model`: the product, given a smooth
  model of every such configuration and ambient isotopy of isotopic smooth diagrams.
-/

noncomputable section

open Set

namespace Canon.MarkedSurface

/-- A product of members of a positive basis is a sum of members. -/
lemma mul_mem_closure_range {κ A : Type*} [CommRing A] {b : Module.Basis κ ℤ A}
    (hb : IsPositiveBasis b) {x y : A} (hx : x ∈ AddSubmonoid.closure (range b))
    (hy : y ∈ AddSubmonoid.closure (range b)) : x * y ∈ AddSubmonoid.closure (range b) := by
  induction hx using AddSubmonoid.closure_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add u v _ _ hu hv => rw [add_mul]; exact add_mem hu hv
  | mem u hu =>
    induction hy using AddSubmonoid.closure_induction with
    | zero => rw [mul_zero]; exact zero_mem _
    | add v w _ _ hv hw => rw [mul_add]; exact add_mem hv hw
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hu
      obtain ⟨j, rfl⟩ := hv
      rw [← b.linearCombination_repr (b i * b j), Finsupp.linearCombination_apply]
      refine AddSubmonoid.sum_mem _ fun k _ => ?_
      show (b.repr (b i * b j) k) • b k ∈ _
      rw [← Int.toNat_of_nonneg (hb i j k), natCast_zsmul]
      exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (mem_range_self k)) _

/-- A sum of members of a family is a combination with nonnegative coefficients. -/
lemma exists_nonneg_combination {A : Type*} [CommRing A] {B : Set A} {x : A}
    (hx : x ∈ AddSubmonoid.closure B) :
    ∃ m : ↥B →₀ ℤ, (∀ k, 0 ≤ m k) ∧ x = m.sum fun k c => c • (k : A) := by
  classical
  induction hx using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, fun _ => le_rfl, by simp⟩
  | mem u hu =>
    exact ⟨Finsupp.single ⟨u, hu⟩ 1, fun k => by rw [Finsupp.single_apply]; split_ifs <;> norm_num,
      by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨m, hm, rfl⟩ := hu
    obtain ⟨m', hm', rfl⟩ := hv
    exact ⟨m + m', fun k => by simpa using add_nonneg (hm k) (hm' k),
      (Finsupp.sum_add_index' (h := fun (k : ↥B) (c : ℤ) => c • (k : A))
        (fun k => zero_smul ℤ (k : A))
        fun k c c' => add_smul c c' (k : A)).symm⟩

/-- The product of two bracelets is a sum of bracelets. -/
theorem bracelet_mul_bracelet_mem_closure_of_model {S : Type*} [TopologicalSpace S] [T2Space S]
    {M : Set S} (hMfin : M.Finite)
    (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1)
    (hmodel : ∀ {n : ℕ} (C : Fin n → Set S),
      (∀ i, _root_.MarkedSurface.IsIrreducible M (C i) ∧ IsConnected (C i \ M)) →
      (Pairwise fun i j => _root_.MarkedSurface.Transverse M (C i) (C j)) →
      _root_.MarkedSurface.IsCurveDiagram M (⋃ i, C i) →
      ∃ (T : MarkedSurface) (h : T.carrier ≃ₜ S), h '' (T.marked : Set T.carrier) = M ∧
        ∀ i, ∃ D : CurveDiagram T, D.numCurves = 1 ∧ D.IsCrossingless ∧ h '' D.image = C i)
    (hiso : ∀ (T : MarkedSurface) (D D' : CurveDiagram T), D.IsIsotopic D' →
      _root_.MarkedSurface.AmbientIsotopic (T.marked : Set T.carrier) D.image D'.image)
    {μ ν : Set S →₀ ℕ} (hμ : _root_.MarkedSurface.IsIntegerLamination M μ)
    (hν : _root_.MarkedSurface.IsIntegerLamination M ν) :
    _root_.MarkedSurface.bracelet M μ * _root_.MarkedSurface.bracelet M ν ∈
      AddSubmonoid.closure (_root_.MarkedSurface.bracelet M ''
        {ρ | _root_.MarkedSurface.IsIntegerLamination M ρ}) := by
  classical
  obtain ⟨g, hg, hgiso, hdiag, htr⟩ := _root_.MarkedSurface.exists_transverse_families hMfin
    (A := fun C : μ.support => (C : Set S)) (B := fun C : ν.support => (C : Set S))
    (fun C => (hμ.1 C C.2).1.1) (fun C => (hν.1 C C.2).1.1)
    (fun C C' hne => (hμ.2 C C.2 C' C'.2 fun e => hne (Subtype.ext e)).1)
    (fun C C' hne => (hν.2 C C.2 C' C'.2 fun e => hne (Subtype.ext e)).1)
  let F : μ.support ⊕ ν.support → Set S :=
    Sum.elim (fun C => (C : Set S)) fun C => g '' (C : Set S)
  have hF : ∀ a, _root_.MarkedSurface.IsIrreducible M (F a) ∧ IsConnected (F a \ M)
    | .inl C => hμ.1 C C.2
    | .inr C => by
      refine ⟨hg ▸ (hν.1 C C.2).1.image g, ?_⟩
      show IsConnected (g '' (C : Set S) \ M)
      rw [← hg, ← image_sdiff g.injective]
      exact (hν.1 C C.2).2.image g g.continuous.continuousOn
  have hFt : Pairwise fun a b => _root_.MarkedSurface.Transverse M (F a) (F b) := by
    rintro (C | C) (C' | C') hne
    · exact _root_.MarkedSurface.transverse_of_inter_subset hMfin
        (hμ.2 C C.2 C' C'.2 fun e => hne (congrArg _ (Subtype.ext e))).1
    · exact (htr C C').1
    · exact (htr C' C).2
    · refine _root_.MarkedSurface.transverse_of_inter_subset hMfin ?_
      show g '' (C : Set S) ∩ g '' (C' : Set S) ⊆ M
      rw [← image_inter g.injective, ← hg]
      exact image_mono (hν.2 C C.2 C' C'.2 fun e => hne (congrArg _ (Subtype.ext e))).1
  obtain ⟨n, ⟨q⟩⟩ := Finite.exists_equiv_fin (μ.support ⊕ ν.support)
  obtain ⟨T, h, hM, hcurve⟩ := hmodel (fun i => F (q.symm i)) (fun i => hF _)
    (fun i j hij => hFt (q.symm.injective.ne hij))
    (by rw [q.symm.surjective.iUnion_comp F, Set.iUnion_sum]; exact hdiag)
  obtain ⟨Φ, hΦ⟩ := exists_classicalHom T (hiso T) h hM
  have hT : ¬ T.HasOncePuncturedSphereComponent := by
    rintro ⟨x, ⟨e⟩, hx⟩
    have himg : h '' connectedComponent x = connectedComponent (h x) :=
      by rw [← connectedComponentIn_univ, h.image_connectedComponentIn (mem_univ x), image_univ,
        h.surjective.range_eq, connectedComponentIn_univ]
    refine hS (h x) ⟨((h.image _).trans (Homeomorph.setCongr himg)).symm.trans e⟩ ?_
    rw [← himg, ← hM, ← image_inter h.injective, ncard_image_of_injective _ h.injective]
    exact hx
  obtain ⟨⟨b, hb, hpos⟩, -⟩ := bracelets_positive_natural_proved T hT
  have hval : ∀ a, ∀ w : ℕ, 0 < w → ∃ x ∈ AddSubmonoid.closure (range b),
      Φ x = _root_.MarkedSurface.braceletFactor M (F a) w := fun a w hw => by
    obtain ⟨D, hn, hD, hC⟩ := hcurve (q a)
    rw [q.symm_apply_apply] at hC
    obtain ⟨l, hl⟩ := exists_map_bracelet_eq_braceletFactor hM hΦ hn hD hC (hF a).1 hw
    exact ⟨_, AddSubmonoid.subset_closure ⟨_, hb l⟩, hl⟩
  have hone : (1 : ClassicalSkeinAlgebra T) ∈ AddSubmonoid.closure (range b) := by
    refine AddSubmonoid.subset_closure ⟨Quot.mk _
      { toCurveDiagram := CurveDiagram.empty T
        isIrreducible := ⟨fun i => i.elim0, fun i => i.elim0⟩
        weight := fun i => i.elim0
        weight_pos := fun i => i.elim0
        not_isotopic := fun i => i.elim0 }, ?_⟩
    rw [hb]
    rw [IntegerLamination.bracelet, IntegerLamination.classicalProduct]
    exact Finset.prod_eq_one fun i _ => Fin.elim0 i
  have hprod : ∀ t : Finset (μ.support ⊕ ν.support), ∀ w : μ.support ⊕ ν.support → ℕ,
      (∀ a, 0 < w a) → ∃ x ∈ AddSubmonoid.closure (range b),
        Φ x = ∏ a ∈ t, _root_.MarkedSurface.braceletFactor M (F a) (w a) := by
    intro t w hw
    induction t using Finset.induction_on with
    | empty => exact ⟨1, hone, by rw [map_one, Finset.prod_empty]⟩
    | insert a t hat ih =>
      obtain ⟨x, hx, hxe⟩ := ih
      obtain ⟨y, hy, hye⟩ := hval a (w a) (hw a)
      exact ⟨y * x, mul_mem_closure_range hpos hy hx,
        by rw [map_mul, hxe, hye, Finset.prod_insert hat]⟩
  obtain ⟨x, hx, hxe⟩ := hprod Finset.univ (Sum.elim (fun C => μ C) fun C => ν C)
    (by
      rintro (C | C)
      · exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 C.2)
      · exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 C.2))
  have hsum : ∀ z ∈ AddSubmonoid.closure (range b),
      Φ z ∈ AddSubmonoid.closure (_root_.MarkedSurface.bracelet M ''
        {ρ | _root_.MarkedSurface.IsIntegerLamination M ρ}) := fun z hz => by
    induction hz using AddSubmonoid.closure_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | mem u hu =>
      obtain ⟨l, rfl⟩ := hu
      induction l using Quot.ind with
      | mk l => rw [hb]; exact map_bracelet_mem_closure hM hΦ l
  have hνfac : ∀ C : ν.support, _root_.MarkedSurface.braceletFactor M (g '' (C : Set S)) (ν C) =
      _root_.MarkedSurface.braceletFactor M C (ν C) := fun C =>
    (_root_.MarkedSurface.braceletFactor_eq_of_ambientIsotopic (hν.1 C C.2).1.1 (hF (.inr C)).1.1
      (hgiso C) _).symm
  have := hsum x hx
  rw [hxe, Fintype.prod_sum_type] at this
  simp only [F, Sum.elim_inl, Sum.elim_inr, hνfac] at this
  rw [Finset.univ_eq_attach, Finset.univ_eq_attach,
    Finset.prod_attach μ.support fun C => _root_.MarkedSurface.braceletFactor M C (μ C),
    Finset.prod_attach ν.support fun C => _root_.MarkedSurface.braceletFactor M C (ν C)] at this
  exact this

end Canon.MarkedSurface
