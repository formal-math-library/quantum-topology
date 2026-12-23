import Canon.Lemmas.DerivedGeometry.QuasiSmooth.CellGenerators
import Canon.Lemmas.DerivedGeometry.SingularSupport.FieldModel
import Canon.Lemmas.DerivedGeometry.SingularSupport.ResidueExactness

/-!
# Cell extensions over a closed point

Killing generators of a maximal ideal of `H₀` by cells of degree one gives an algebra whose `H₀`
is the residue field; cells of higher degree do not change it.  When moreover the linear complex
is acyclic the map to the residue field has acyclic kernel.

* `DerivedGeometry.CellExtension.surjective_mapZeroHomology_incl`: cells of positive degree;
* `DerivedGeometry.CellExtension.exists_residueQuotientEquiv`: killing an ideal;
* `DerivedGeometry.exists_primitive_of_map_field`: the acyclic kernel.
-/

universe u

open CategoryTheory CommDGAlgCat DirectSum

namespace DerivedGeometry

attribute [local instance] CellExtension.order FreeGenerators.order

variable {k : Type u}

namespace CellExtension

variable [CommRing k] [Algebra ℚ k] {B : CommDGAlgCat.{u} k} (E : CellExtension B)
  (hB : ∀ e : ℤ, e < 0 → ∀ a ∈ B.obj.deg e, a = 0) (hpos : ∀ i, 1 ≤ E.degree i)

include hB hpos in
/-- Above a connective algebra cells of positive degree add nothing in degree zero. -/
theorem exists_incl_eq {a : E.total.obj.carrier} (ha : a ∈ E.total.obj.deg 0) :
    ∃ b ∈ B.obj.deg 0, E.incl.hom.toAlgHom b = a := by
  let e₀ : FreeExtension.Exponent E.degree := ⟨0, FreeExtension.isAllowed_zero⟩
  have hc : ∀ e, e ≠ e₀ → FreeExtension.coeff (B := B) e (a : FreeExtension B E.degree) = 0 :=
    fun e he => by
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 (fun h : e.1 = 0 => he (Subtype.ext h))
    have hw : 1 ≤ FreeExtension.weight E.degree e.1 := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => e.1 j * E.degree j)
        (fun _ _ => Nat.zero_le _) hi)
      exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Finsupp.mem_support_iff.1 hi)
        (Nat.one_le_iff_ne_zero.1 (hpos i)))
    exact hB (0 - (FreeExtension.weight E.degree e.1 : ℤ)) (by omega) _
      (FreeExtension.mem_deg.1 ha e)
  refine ⟨FreeExtension.coeff (B := B) e₀ (a : FreeExtension B E.degree), ?_, ?_⟩
  · have := FreeExtension.mem_deg.1 ha e₀
    rwa [FreeExtension.weight_zero, Nat.cast_zero, sub_zero] at this
  · refine Finsupp.ext (α := FreeExtension.Exponent E.degree) fun e => ?_
    change FreeExtension.coeff e (FreeExtension.monomial B E.degree 0 _) =
      FreeExtension.coeff e (a : FreeExtension B E.degree)
    by_cases he : e = e₀
    · subst he
      exact FreeExtension.coeff_monomial_self e₀ _
    · rw [hc e he, FreeExtension.coeff_monomial_of_ne fun h => he (Subtype.ext h.symm)]

include hB hpos in
theorem surjective_mapZeroHomology_incl :
    Function.Surjective (mapZeroHomology E.incl) := fun h => by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (I := E.total.zeroBoundaries) h
  obtain ⟨b, hb, hbz⟩ := exists_incl_eq E hB hpos z.2.1
  refine ⟨B.toZeroHomology ⟨b, hb, hB (0 - 1) (by norm_num) _ (B.obj.d_mem hb)⟩, ?_⟩
  exact congrArg E.total.toZeroHomology (Subtype.ext hbz)

/-- The map out of an extension vanishing on the cells. -/
theorem exists_lift_zero {S : CommDGAlgCat.{u} k} (f : B ⟶ S) (e : E.Index → B.obj.carrier)
    (hval : ∀ i, E.val i = FreeExtension.monomial B E.degree 0 (e i))
    (he : ∀ i, f.hom.toAlgHom (e i) = 0) :
    ∃ ψ : E.total ⟶ S, E.incl ≫ ψ = f ∧ ∀ i, ψ.hom.toAlgHom (E.gen i) = 0 :=
  ⟨lift f (y := fun _ => 0) (fun _ => zero_mem _) fun i => by
      rw [map_zero, hval, extend_coeff, he],
    incl_lift f _ _, fun i => lift_gen f _ _ i⟩

end CellExtension

section Quotient

variable [CommRing k] [Algebra ℚ k] {B : CommDGAlgCat.{u} k} (E : CellExtension B)
  (hB : ∀ e : ℤ, e < 0 → ∀ a ∈ B.obj.deg e, a = 0) (hpos : ∀ i, 1 ≤ E.degree i)
  (g : E.Index → B.zeroCycles)
  (hval : ∀ i, E.val i = FreeExtension.monomial B E.degree 0 (g i).1)
  {m : Ideal B.zeroHomology} (hgm : ∀ i, B.toZeroHomology (g i) ∈ m)

include hval hgm in
/-- Cells along functions in an ideal map to the quotient by it. -/
theorem CellExtension.exists_residue_factor :
    ∃ ψ : E.total ⟶ ofAlgebra k (B.zeroHomology ⧸ m),
      E.incl ≫ ψ = SemifreeModule.residueMap hB m :=
  (E.exists_lift_zero (SemifreeModule.residueMap hB m) (fun i => (g i).1) hval fun i => by
    change Ideal.Quotient.mk m (B.toZeroHomology (zeroPartHom hB (g i).1)) = 0
    rw [zeroPartHom_cycle]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hgm i)).imp fun _ h => h.1

include hB hpos hval hgm in
/-- When the cells have degree one and the functions generate the ideal, the `H₀` of the
extension is the quotient. -/
theorem CellExtension.exists_residueQuotientEquiv (hone : ∀ i, E.degree i = 1)
    (hspan : m ≤ Ideal.span (Set.range fun i => B.toZeroHomology (g i))) :
    ∃ q : (B.zeroHomology ⧸ m) ≃ₐ[k] E.total.zeroHomology,
      ∀ h, q (Ideal.Quotient.mk m h) = mapZeroHomology E.incl h := by
  let f := mapZeroHomology E.incl
  have hker : RingHom.ker f = m := by
    refine le_antisymm (fun h hh => ?_) (hspan.trans (Ideal.span_le.2 ?_))
    · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (I := B.zeroBoundaries) h
      obtain ⟨q, hq, hdq⟩ :=
        (Ideal.Quotient.eq_zero_iff_mem (I := E.total.zeroBoundaries)).1 (RingHom.mem_ker.1 hh)
      obtain ⟨ψ, hψ⟩ := E.exists_residue_factor hB g hval hgm
      have h0 : (SemifreeModule.residueMap hB m).hom.toAlgHom z.1 = 0 := by
        rw [← hψ]
        change ψ.hom.toAlgHom (E.incl.hom.toAlgHom z.1) = 0
        rw [show E.incl.hom.toAlgHom z.1 = E.total.obj.d q from hdq.symm, ψ.hom.map_d]
        rfl
      change Ideal.Quotient.mk m (B.toZeroHomology (zeroPartHom hB z.1)) = 0 at h0
      rw [zeroPartHom_cycle] at h0
      exact Ideal.Quotient.eq_zero_iff_mem.1 h0
    · rintro _ ⟨i, rfl⟩
      refine RingHom.mem_ker.2 ((Ideal.Quotient.eq_zero_iff_mem (I := E.total.zeroBoundaries)).2
        ⟨E.gen i, ?_, ?_⟩)
      · simpa [hone i] using E.gen_mem i
      · rw [E.d_gen, hval]
        rfl
  refine ⟨(Ideal.quotientEquivAlgOfEq k hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (E.surjective_mapZeroHomology_incl hB hpos)),
    fun h => rfl⟩

end Quotient

/-- A map from an algebra whose `H₀` is a finite field extension, with acyclic linear complex, to
a nontrivial algebra in degree zero has acyclic kernel. -/
theorem exists_primitive_of_map_field [Field k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k}
    (G : FreeGenerators A) (hF : IsField A.zeroHomology) [Module.Finite k A.zeroHomology]
    (hlin : ∀ (n : ℕ) (x : G.LinearModule), (∀ i, G.degree i ≠ n → x i = 0) → G.linearD x = 0 →
      ∃ y : G.LinearModule, (∀ i, G.degree i ≠ n + 1 → y i = 0) ∧ G.linearD y = x)
    {K : Type u} [CommRing K] [Nontrivial K] [Algebra k K] (ψ : A ⟶ ofAlgebra k K) (m : ℤ)
    (a : A.obj.carrier) (ha : a ∈ A.obj.deg (m - 1)) (hψ : ψ.hom.toAlgHom a = 0)
    (hd : A.obj.d a = 0) :
    ∃ c ∈ A.obj.deg m, ψ.hom.toAlgHom c = 0 ∧ A.obj.d c = a := by
  have hzero : ∀ (j : ℤ), j ≠ 0 → ∀ c ∈ A.obj.deg j, ψ.hom.toAlgHom c = 0 := fun j hj c hc =>
    eq_zero_of_mem_degreeZeroDeg hj (ψ.hom.map_mem hc)
  rcases lt_trichotomy (m - 1) 0 with hm | hm | hm
  · exact ⟨0, zero_mem _, map_zero _, by rw [map_zero, G.eq_zero_of_neg hm ha]⟩
  · let _ : Field A.zeroHomology := hF.toField
    let f : A.zeroHomology →ₐ[k] K := Ideal.Quotient.liftₐ A.zeroBoundaries
      (ψ.hom.toAlgHom.comp A.zeroCycles.val) fun z hz => by
        obtain ⟨y, -, hy⟩ := hz
        change ψ.hom.toAlgHom z.1 = 0
        rw [← hy, ψ.hom.map_d]
        rfl
    have h0 : A.toZeroHomology ⟨a, hm ▸ ha, hd⟩ = 0 :=
      f.toRingHom.injective (show f (A.toZeroHomology ⟨a, hm ▸ ha, hd⟩) = f 0 by
        rw [map_zero]; exact hψ)
    obtain ⟨c, hc, hdc⟩ := (Ideal.Quotient.eq_zero_iff_mem (I := A.zeroBoundaries)).1 h0
    rw [show m = 1 by omega]
    exact ⟨c, hc, hzero 1 one_ne_zero c hc, hdc⟩
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hm.le
    rw [hn] at ha
    obtain ⟨c, hc, hdc⟩ := exists_d_eq_of_isField_zeroHomology G hF hlin (n := n) (by omega) ha hd
    rw [show (n : ℤ) + 1 = m by omega] at hc
    exact ⟨c, hc, hzero m (by omega) c hc, hdc⟩

end DerivedGeometry
