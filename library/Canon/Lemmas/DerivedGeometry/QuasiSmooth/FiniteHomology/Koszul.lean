import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Connectivity
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.FiniteHomology
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Koszul.Algebra

/-!
# The homology of the algebra of finitely many equations

Over a Noetherian ground ring the part of each degree of the semifree algebra of finitely many
equations is a finitely generated module over the polynomials, spanned by the products of the
bounding generators. So its homology is finitely generated over `H₀`, and so is that of an algebra
receiving a map with acyclic linear fibre from it.

* `DerivedGeometry.Koszul.finite_homologyModule`;
* `DerivedGeometry.Koszul.finite_homologyModule_of_hasAcyclicLinearFibre`.
-/

universe u

open CategoryTheory CommDGAlgCat MvPolynomial

noncomputable section

namespace DerivedGeometry.Koszul

variable {k : Type u} [CommRing k] [Algebra ℚ k] {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) k)

/-- A product of bounding generators. -/
def equationProduct : (d : ℕ) → (Fin d → Fin m) → (algebra f).obj.carrier
  | 0, _ => 1
  | d + 1, w => (generators f).gen (eqIndex f (w 0)) * equationProduct d (Fin.tail w)

theorem equationProduct_mem (d : ℕ) (w : Fin d → Fin m) :
    equationProduct f d w ∈ (algebra f).obj.deg d := by
  induction d with
  | zero => exact SetLike.one_mem_graded (algebra f).obj.deg
  | succ d ih =>
    simpa [equationProduct, degree_eqIndex, add_comm] using
      SetLike.mul_mem_graded ((generators f).gen_mem (eqIndex f (w 0))) (ih (Fin.tail w))

/-- The combinations of the products of a given length with polynomial coefficients. -/
def combination (d : ℕ) :
    ((Fin d → Fin m) → MvPolynomial (Fin n) k) →ₗ[k] (algebra f).obj.carrier :=
  ∑ w, LinearMap.mulLeft k (equationProduct f d w) ∘ₗ
    (Presentation.substitution (coordinate f)).toLinearMap ∘ₗ LinearMap.proj w

theorem combination_apply (d : ℕ) (c : (Fin d → Fin m) → MvPolynomial (Fin n) k) :
    combination f d c =
      ∑ w, equationProduct f d w * Presentation.substitution (coordinate f) (c w) := by
  simp [combination]

theorem combination_mem (d : ℕ) (c : (Fin d → Fin m) → MvPolynomial (Fin n) k) :
    combination f d c ∈ (algebra f).obj.deg d := by
  rw [combination_apply]
  refine Submodule.sum_mem _ fun w _ => ?_
  simpa using SetLike.mul_mem_graded (equationProduct_mem f d w)
    (Presentation.substitution_mem (coordinate f) (c w))

theorem gen_mul_combination (i : (generators f).Index) (d : ℕ)
    (c : (Fin d → Fin m) → MvPolynomial (Fin n) k) :
    (generators f).gen i * combination f d c ∈ ⨆ e, LinearMap.range (combination f e) := by
  classical
  rcases index_cases f i with ⟨l, rfl⟩ | ⟨j, rfl⟩
  · refine Submodule.mem_iSup_of_mem d ⟨fun w => X l * c w, ?_⟩
    rw [combination_apply, combination_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_mul, Presentation.substitution_X, ← mul_assoc, ← mul_assoc, gen_varIndex,
      mul_comm_of_deg_zero (coordinate f l).2.1]
  · refine Submodule.mem_iSup_of_mem (d + 1)
      ⟨fun w => if w 0 = j then c (Fin.tail w) else 0, ?_⟩
    rw [combination_apply, combination_apply, Finset.mul_sum,
      ← Fintype.sum_equiv (Fin.consEquiv fun _ => Fin m) _ _ (fun _ => rfl),
      Fintype.sum_prod_type, Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun w _ => ?_
      simp [Fin.consEquiv, equationProduct, mul_assoc]
    · intro b _ hb
      refine Finset.sum_eq_zero fun w _ => ?_
      simp [Fin.consEquiv, hb]
    · simp

/-- An element of degree `d` is a combination of the products of length `d`. -/
theorem exists_eq_combination (d : ℕ) {r : (algebra f).obj.carrier}
    (hr : r ∈ (algebra f).obj.deg d) : ∃ c, combination f d c = r := by
  classical
  let S := ⨆ e, LinearMap.range (combination f e)
  have h : r ∈ S := by
    refine (generators f).deg_induction (C := (· ∈ S))
      (Submodule.mem_iSup_of_mem 0 ⟨fun _ => 1, ?_⟩) (zero_mem S) (fun _ _ => add_mem)
      (fun c _ => S.smul_mem c) (fun i _ r hr => ?_) hr
    · simp [combination_apply, equationProduct]
    · refine Submodule.iSup_induction _ (motive := fun r => (generators f).gen i * r ∈ S) hr ?_
        (by rw [mul_zero]; exact zero_mem S) fun x y hx hy => by
          rw [mul_add]
          exact add_mem hx hy
      rintro e _ ⟨c, rfl⟩
      exact gen_mul_combination f i e c
  suffices ((DirectSum.decompose (algebra f).obj.deg r) (d : ℤ) : (algebra f).obj.carrier) ∈
      LinearMap.range (combination f d) by
    rwa [DirectSum.decompose_of_mem_same _ hr] at this
  refine Submodule.iSup_induction _ (motive := fun r =>
    ((DirectSum.decompose (algebra f).obj.deg r) (d : ℤ) : (algebra f).obj.carrier) ∈
      LinearMap.range (combination f d)) h ?_ (by simp) fun x y hx hy => by
      simpa [DirectSum.decompose_add] using add_mem hx hy
  rintro e _ ⟨c, rfl⟩
  rcases eq_or_ne e d with rfl | he
  · rw [DirectSum.decompose_of_mem_same _ (combination_mem f e c)]
    exact ⟨c, rfl⟩
  · rw [DirectSum.decompose_of_mem_ne _ (combination_mem f e c) (by exact_mod_cast he)]
    exact zero_mem _

variable [IsNoetherianRing k]

/-- The homology of the algebra of finitely many equations is finitely generated over `H₀`. -/
theorem finite_homologyModule (q : ℤ) :
    Module.Finite (algebra f).homologyZero ((algebra f).homologyModule q) := by
  let s : MvPolynomial (Fin n) k →+* (algebra f).zeroCycles :=
    (MvPolynomial.aeval (coordinate f)).toRingHom
  rcases le_or_gt 0 q with hq | hq
  · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hq
    refine finite_homologyModule_of_forall_exists_eq_sum s
      (fun i => equationProduct f d ((Fintype.equivFin _).symm i)) fun z hz => ?_
    obtain ⟨c, rfl⟩ := exists_eq_combination f d hz.1
    refine ⟨fun i => c ((Fintype.equivFin _).symm i), ?_⟩
    rw [combination_apply]
    exact Fintype.sum_equiv (Fintype.equivFin _).symm _ _ fun _ => rfl
  · refine finite_homologyModule_of_forall_exists_eq_sum s (m := 0) Fin.elim0 fun z hz => ⟨0, ?_⟩
    simpa using ((generators f).eq_zero_of_neg hq hz.1).symm

/-- An algebra with a map with acyclic linear fibre from that of finitely many equations has
finitely generated homology. -/
theorem finite_homologyModule_of_hasAcyclicLinearFibre {A : CommDGAlgCat.{u} k}
    (GA : FreeGenerators A) (φ : algebra f ⟶ A) (h : HasAcyclicLinearFibre φ (generators f))
    (q : ℤ) : Module.Finite A.homologyZero (A.homologyModule q) := by
  refine finite_homologyModule_of_surjective φ (fun y => ?_) (finite_homologyModule f q)
  obtain ⟨⟨z, hz⟩, rfl⟩ := toHomologyModule_surjective q y
  rcases le_or_gt 0 q with hq | hq
  · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hq
    obtain ⟨b, hb, hdb, c, hc, e⟩ := h.exists_cycle_lift GA d hz.1 hz.2
    refine ⟨toHomologyModule (algebra f) _ ⟨b, hb, hdb⟩, ?_⟩
    rw [homologyModuleMap_toHomologyModule]
    refine sub_eq_zero.1 ?_
    rw [← map_sub, toHomologyModule_eq_zero_iff]
    refine ⟨-c, neg_mem hc, ?_⟩
    show A.obj.d (-c) = φ.hom.toAlgHom b - z
    rw [map_neg, e]
    abel
  · refine ⟨0, ?_⟩
    rw [map_zero, eq_comm, toHomologyModule_eq_zero_iff]
    show z ∈ homogeneousBoundaries A q
    rw [GA.eq_zero_of_neg hq hz.1]
    exact zero_mem _

end DerivedGeometry.Koszul

end
