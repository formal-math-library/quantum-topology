/-
Sections of associated bundles at points of a torsor.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Family

/-!
# Associated bundles at points of a torsor

At a point of a torsor the sections of an associated bundle span all rows.  So the translation of
two points is integral on a comatrix if one lattice of sections lies in the other one.

## Main results

* `HopfAlgebra.AffineTorsor.mem_span_comp`: the sections span all rows.
* `HopfAlgebra.AffineTorsor.apply_comatrix_mem`: the entries of the translation.
-/

open TensorProduct WithConv

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {n : ℕ} {c : Fin n → Fin n → H}

/-- At a point of a torsor the sections of an associated bundle span all rows. -/
theorem mem_span_comp (P : AffineTorsor k H B) (hc : FDComod.IsComatrix (k := k) c) {V : Type*}
    [CommRing V] [Algebra k V] (x : P.A →ₐ[k] V) (t : Fin n → V) :
    t ∈ Submodule.span V (Set.range fun v : P.rows c ↦ x ∘ (v : Fin n → P.A)) := by
  have h (z : P.A ⊗[B] P.isAlgebraCoaction.equivariantRows c P.isTorsor.isInvariantOver) :
      x ∘ P.isTorsor.rowsMap c z ∈
        Submodule.span V (Set.range fun v : P.rows c ↦ x ∘ (v : Fin n → P.A)) := by
    induction z using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact (show x ∘ (0 : Fin n → P.A) = 0 from funext fun _ ↦ map_zero x) ▸ Submodule.zero_mem _
    | add u v hu hv =>
      rw [map_add]
      exact (show x ∘ (_ + _ : Fin n → P.A) = _ from funext fun _ ↦ map_add x _ _) ▸
        Submodule.add_mem _ hu hv
    | tmul a v =>
      have e : x ∘ P.isTorsor.rowsMap c (a ⊗ₜ v) = x a • (x ∘ (v : Fin n → P.A)) := by
        refine (congrArg (x ∘ ·) (P.isTorsor.rowsMap_tmul a v)).trans (funext fun _ ↦ ?_)
        exact map_mul x a _
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  rw [← Finset.univ_sum_single t]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  obtain ⟨z, hz⟩ := (P.isTorsor.bijective_rowsMap hc).2 (Pi.single i 1)
  have h1 := h z
  rw [hz] at h1
  have e : Pi.single i (t i) = t i • (x ∘ (Pi.single i 1 : Fin n → P.A)) := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [e]
  exact Submodule.smul_mem _ _ h1

/-- **The translation of two points** is integral on a comatrix if the sections for the first torsor
are sections for the second one. -/
theorem apply_comatrix_mem (hc : FDComod.IsComatrix (k := k) c) {ψ : B →ₐ[k] B'}
    {P₀ P : AffineTorsor k H B} {Q : AffineTorsor k H B'} {f₀ : Hom ψ P₀ Q} {f : Hom ψ P Q}
    (h : Set.range (f₀.mapRows (c := c)) ⊆ Set.range (f.mapRows (c := c))) {K V : Type*}
    [CommRing K] [Algebra k K] [CommRing V] [Algebra k V] {ι : V →ₐ[k] K} {p₀ : P₀.A →ₐ[k] V}
    {p : P.A →ₐ[k] V} {q₀ q : Q.A →ₐ[k] K} (hq₀ : q₀.comp f₀.toAlgHom = ι.comp p₀)
    (hq : q.comp f.toAlgHom = ι.comp p) {g : WithConv (H →ₐ[k] K)}
    (hg : Q.isAlgebraCoaction.act q₀ g = q) (i j : Fin n) : ∃ r, ι r = g.ofConv (c i j) := by
  have key (t : Fin n → V) : ∀ j, ∃ r, ι r = ∑ i, ι (t i) * g.ofConv (c i j) := by
    refine Submodule.span_induction ?_ (fun j ↦ ⟨0, by simp⟩) (fun t t' _ _ ht ht' j ↦ ?_)
      (fun a t _ ht j ↦ ?_) (P₀.mem_span_comp hc p₀ t)
    · rintro _ ⟨v, rfl⟩ j
      obtain ⟨w, hw⟩ := h ⟨v, rfl⟩
      have h1 : Q.coaction.coact (f₀.toAlgHom ((v : Fin n → P₀.A) j)) =
          ∑ i, f₀.toAlgHom ((v : Fin n → P₀.A) i) ⊗ₜ c i j :=
        (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 (f₀.mapRows v).2 j
      have h2 : f.toAlgHom ((w : Fin n → P.A) j) = f₀.toAlgHom ((v : Fin n → P₀.A) j) :=
        congrFun (congrArg Subtype.val hw) j
      refine ⟨p ((w : Fin n → P.A) j), ?_⟩
      rw [← AlgHom.comp_apply, ← hq, AlgHom.comp_apply, h2, ← hg,
        RightComodule.IsAlgebraCoaction.act_apply, h1, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.TensorProduct.lift_tmul]
      exact congrArg (· * _) (DFunLike.congr_fun hq₀ _)
    · obtain ⟨r, hr⟩ := ht j
      obtain ⟨r', hr'⟩ := ht' j
      exact ⟨r + r', by simp [hr, hr', add_mul, Finset.sum_add_distrib]⟩
    · obtain ⟨r, hr⟩ := ht j
      exact ⟨a * r, by simp [hr, Finset.mul_sum, mul_assoc]⟩
  obtain ⟨r, hr⟩ := key (Pi.single i 1) j
  refine ⟨r, hr.trans ((Finset.sum_eq_single i (fun l _ hl ↦ ?_) (by simp)).trans ?_)⟩
  · rw [Pi.single_eq_of_ne hl, map_zero, zero_mul]
  · rw [Pi.single_eq_same, map_one, one_mul]

end HopfAlgebra.AffineTorsor
