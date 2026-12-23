/-
States of maximally entangled pairs of sites, and their symmetry index.
-/
import Canon.Lemmas.Checks.Quantum.BlockStates

/-!
# Maximally entangled pairs of sites

A lattice of spins of one dimension is divided into pairs of sites, and the two sites of every pair
are put into a maximally entangled vector, one that `u ⊗ u` fixes for every unitary matrix `u` with
`u uᵀ = 1`. The resulting pure state is invariant under every on-site action by such matrices. If a
cut of the lattice crosses one of the pairs only, the state is split along the cut, and its symmetry
index there is the class of the projective representation on the sites of that pair which lie on
the chosen side.

## Main declarations

* `Checks.Quantum.tensorUnitary`: one unitary matrix at every site of a volume.
* `Checks.Quantum.exists_pairVector`: the entangled vector of two sites.
* `Checks.Quantum.exists_pairState`: the state of all pairs, and its symmetry index.
-/

open CStarAlgebra Quantum.Lattice InnerProductSpace
open scoped ComplexOrder Matrix

universe u

namespace Checks.Quantum

variable {V : Type*} [DecidableEq V] {n : ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

/-- One unitary matrix at every site of a volume. -/
noncomputable def tensorUnitary (ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A)
    (X : Finset V) : Matrix.unitaryGroup (Fin n) ℂ →* unitary A where
  toFun u := ⟨ι X (productOp fun _ => (u : Matrix (Fin n) (Fin n) ℂ)), Unitary.map_mem (ι X) ⟨by
    rw [star_productOp, productOp_mul]
    simp only [Matrix.mem_unitaryGroup_iff'.1 u.2, productOp_one], by
    rw [star_productOp, productOp_mul]
    simp only [Matrix.mem_unitaryGroup_iff.1 u.2, productOp_one]⟩⟩
  map_one' := Subtype.ext ((congrArg (ι X) productOp_one).trans (map_one _))
  map_mul' u v := Subtype.ext ((congrArg (ι X) (productOp_mul _ _).symm).trans (map_mul _ _ _))

/-- An on-site symmetry conjugates the operators of a volume by its matrix at every site. -/
theorem apply_eq_conj {hι : IsQuasiLocalAlgebra (fun _ => n) ι} {G : Type*} [Group G]
    {U : G →* Matrix.unitaryGroup (Fin n) ℂ} {β : G → A ≃⋆ₐ[ℂ] A}
    (hβ : hι.IsOnSiteAction U Set.univ β) (g : G) (X : Finset V) (a : VolumeOp (fun _ => n) X) :
    β g (ι X a) = tensorUnitary ι X (U g) * ι X a * star (tensorUnitary ι X (U g) : A) := by
  refine (hβ g X a).trans ?_
  simp only [Set.mem_univ, if_true, map_mul, map_star]
  rfl

/-- Some unit vector of two sites is fixed by all orthogonal matrices at both sites. -/
theorem exists_pairVector [NeZero n] {p q : V} (hpq : p ≠ q) :
    ∃ x : EuclideanSpace ℂ (({p, q} : Finset V) → Fin n), ‖x‖ = 1 ∧
      ∀ u : Matrix (Fin n) (Fin n) ℂ, u * uᵀ = 1 →
        (productOp fun _ => u : VolumeOp (fun _ => n) ({p, q} : Finset V)) x = x := by
  obtain ⟨x, hx, h⟩ := exists_pairDefect_apply_eq_zero (n := n) hpq
  refine ⟨x, hx, fun u hu => ?_⟩
  have hp : ({p} : Finset V) ⊆ {p, q} :=
    Finset.singleton_subset_iff.2 (Finset.mem_insert_self p {q})
  have hq : ({q} : Finset V) ⊆ {p, q} := Finset.subset_insert p {q}
  have h1 := h uᵀ
  rw [pairDefect, _root_.sub_apply, sub_eq_zero, Matrix.transpose_transpose] at h1
  rw [productOp_eq_mul (d := fun _ => n) hp hq (Finset.disjoint_singleton.2 hpq)
    (Finset.insert_eq p {q}).symm fun _ => u, mul_apply_eq_comp]
  refine (congrArg _ h1.symm).trans ?_
  have h2 := congrArg (includeHom hp) (singleSiteOp_mul p u uᵀ)
  rw [hu, singleSiteOp_one, map_one, map_mul, includeHom_apply, includeHom_apply] at h2
  rw [← mul_apply_eq_comp]
  exact (congrArg (fun T : VolumeOp (fun _ => n) {p, q} => T x) h2).trans
    (one_apply_eq_self x)

open groupCohomology in
/-- **The index of maximally entangled pairs.**  -/
theorem exists_pairState [NeZero n] [Countable V] (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    {K : Type*} [Countable K] {p q : K → V} (hpq : ∀ k, p k ≠ q k)
    (hB : Pairwise fun j k => Disjoint ({p j, q j} : Finset V) {p k, q k})
    (hcov : ∀ s, ∃ k, s ∈ ({p k, q k} : Finset V)) {Γ : Set V} (k₀ : K)
    (hΓ : ∀ k ≠ k₀, (({p k, q k} : Finset V) : Set V) ⊆ Γ ∨ (({p k, q k} : Finset V) : Set V) ⊆ Γᶜ)
    {F F' : Finset V} (hF : (F : Set V) ⊆ Γ) (hF' : (F' : Set V) ⊆ Γᶜ)
    (hFF : F ∪ F' = {p k₀, q k₀}) :
    ∃ ω : A →ₗ[ℂ] ℂ, IsPureState ω ∧ hι.IsSplit Γ ω ∧
      ∀ (G : Type) [Group G] (U : G →* Matrix.unitaryGroup (Fin n) ℂ) (β : G → A ≃⋆ₐ[ℂ] A),
        hι.IsOnSiteAction U Set.univ β →
        (∀ g, (U g : Matrix (Fin n) (Fin n) ℂ) * (U g : Matrix (Fin n) (Fin n) ℂ)ᵀ = 1) →
        (∀ g a, ω (β g a) = ω a) ∧
        ∀ (Q : Type) [Group Q] (s : Q → G), (∀ a b x, β (s a) (β (s b) x) = β (s (a * b)) x) →
          ∀ κ : H2 (Rep.trivial ℤ Q (Additive Circle)),
            Representation.HasProjectiveClass (fun a => tensorUnitary ι F (U (s a))) κ →
            hι.IsSymmetryIndex Γ (fun a => β (s a)) ω κ := by
  classical
  choose x hx hxu using fun k => exists_pairVector (n := n) (hpq k)
  obtain ⟨ω, hω, hωx, hωu⟩ := exists_blockState hι hB hcov hx
  let B : K → Finset V := fun k => {p k, q k}
  let P : ∀ k, EuclideanSpace ℂ (B k → Fin n) → VolumeOp (fun _ => n) (B k) := fun k z =>
    rankOne ℂ z z
  -- the product state in which the pair `k₀` is not entangled
  obtain ⟨w, hw⟩ := exists_unitary_single (fun _ => (0 : Fin n)) (hx k₀)
  let y : ∀ k, EuclideanSpace ℂ (B k → Fin n) :=
    Function.update x k₀ (EuclideanSpace.single (fun _ => 0) 1)
  have hy₀ : P k₀ (y k₀) = vacuumProj n (B k₀) := by
    rw [vacuumProj_eq_rankOne]
    exact congrArg (P k₀) (Function.update_self k₀ _ x)
  have hy : ∀ k ≠ k₀, y k = x k := fun k hk => Function.update_of_ne hk _ x
  obtain ⟨ψ, hψ, hψy, hψu⟩ := exists_blockState hι hB hcov (x := y) fun k => by
    by_cases hk : k = k₀
    · subst hk
      exact (congrArg norm (Function.update_self k _ x)).trans
        ((PiLp.norm_single 2 _ _ _).trans norm_one)
    · rw [hy k hk, hx]
  have hψx : ∀ k ≠ k₀, ψ (ι (B k) (P k (x k))) = 1 := fun k hk => hy k hk ▸ hψy k
  have hψ₀ : ψ (ι (B k₀) (vacuumProj n (B k₀))) = 1 := hy₀ ▸ hψy k₀
  have hψe : ∀ φ, IsState φ → (∀ k ≠ k₀, φ (ι (B k) (P k (x k))) = 1) →
      φ (ι (B k₀) (vacuumProj n (B k₀))) = 1 → φ = ψ := fun φ hφ h h₀ => hψu φ hφ fun k => by
    by_cases hk : k = k₀
    · subst hk
      exact (congrArg (fun T => φ (ι _ T)) hy₀).trans h₀
    · exact (congrArg (fun z => φ (ι _ (P k z))) (hy k hk)).trans (h k hk)
  have hFB : F ⊆ B k₀ := Finset.subset_union_left.trans hFF.subset
  have hFB' : F' ⊆ B k₀ := Finset.subset_union_right.trans hFF.subset
  have hd : Disjoint F F' := Finset.disjoint_left.2 fun s h h' => hF' h' (hF h)
  have hm : (∀ a ∈ hι.regionAlgebra Γ, ∀ b ∈ hι.regionAlgebra Γᶜ, ψ (a * b) = ψ a * ψ b) ∧
      hι.IsSplit Γ ψ := by
    obtain ⟨φ, hφ, h1, h2, h3, h4⟩ := exists_product_isSplit_iff hι Γ hψ.1
    have h5 : φ = ψ := hψe φ hφ (fun k hk => ?_) ?_
    · rw [h5] at h3 h4
      obtain ⟨L, _, _, _, π, Ω, hπ⟩ :=
        IsQuasiLocalAlgebra.IsSplit.exists_isGNSTriple_of_isState hψ.1
      exact ⟨h3, h4.2 ⟨L, inferInstance, inferInstance, inferInstance, π, Ω, L, inferInstance,
        inferInstance, inferInstance, π, Ω, hπ, hπ, StarAlgEquiv.refl _ _, fun _ _ h => h⟩⟩
    · refine Eq.trans ?_ (hψx k hk)
      exact (hΓ k hk).elim
        (fun h => LinearMap.congr_fun h1 ⟨_, hι.apply_mem_regionAlgebra h _⟩)
        fun h => LinearMap.congr_fun h2 ⟨_, hι.apply_mem_regionAlgebra h _⟩
    · have e1 : φ (ι F (vacuumProj n F)) = 1 :=
        (LinearMap.congr_fun h1 ⟨_, hι.apply_mem_regionAlgebra hF _⟩).trans
          (apply_vacuumProj_of_subset hι hψ.1 hFB hψ₀)
      have e2 : φ (ι F' (vacuumProj n F')) = 1 :=
        (LinearMap.congr_fun h2 ⟨_, hι.apply_mem_regionAlgebra hF' _⟩).trans
          (apply_vacuumProj_of_subset hι hψ.1 hFB' hψ₀)
      rw [vacuumProj, productOp_eq_mul (d := fun _ => n) hFB hFB' hd hFF, map_mul,
        hι.apply_includeOp, hι.apply_includeOp, h3 _ (hι.apply_mem_regionAlgebra hF _) _
          (hι.apply_mem_regionAlgebra hF' _)]
      exact (congrArg₂ (· * ·) e1 e2).trans (one_mul 1)
  -- conjugation by an operator of the pair `k₀` does not change the other pairs
  have hfix : ∀ k ≠ k₀, ∀ (v : unitary A) (T : VolumeOp (fun _ => n) (B k₀)), ι (B k₀) T = v →
      ∀ T' : VolumeOp (fun _ => n) (B k), v * ι (B k) T' * star (v : A) = ι (B k) T' :=
    fun k hk v T hT T' => by
      rw [← hT, (hι.commute_apply (hB hk.symm) T T').eq, hT, mul_assoc,
        Unitary.mul_star_self_of_mem v.2, mul_one]
  let u : unitary A := ⟨ι (B k₀) (star (w : VolumeOp (fun _ => n) (B k₀))),
    Unitary.map_mem (ι (B k₀)) (star w).2⟩
  have hu₀ : (u : A) * ι (B k₀) (P k₀ (x k₀)) * star (u : A) = ι (B k₀) (vacuumProj n (B k₀)) := by
    have h1 : star (w : VolumeOp (fun _ => n) (B k₀)) (x k₀) =
        EuclideanSpace.single (fun _ => 0) 1 := by
      rw [← hw, ← mul_apply_eq_comp, Unitary.star_mul_self_of_mem w.2, one_apply_eq_self]
    have h2 := conj_rankOne (star (w : VolumeOp (fun _ => n) (B k₀))) (x k₀)
    rw [h1, ← vacuumProj_eq_rankOne] at h2
    rw [← h2, map_mul, map_mul]
    exact congrArg (_ * ·) (map_star (ι (B k₀)) _).symm
  have hωψ : ∀ a, ω a = ψ (u * a * star (u : A)) := by
    have h1 := hωu (ψ.comp (Unitary.conjStarAlgAut ℂ A u).toAlgEquiv.toLinearMap)
      (isState_comp hψ.1 _) fun k => ?_
    · exact fun a => (LinearMap.congr_fun h1 a).symm.trans
        (congrArg ψ (Unitary.conjStarAlgAut_apply (S := ℂ) u a))
    · refine (congrArg ψ (Unitary.conjStarAlgAut_apply (S := ℂ) u _)).trans ?_
      by_cases hk : k = k₀
      · subst hk
        exact (congrArg ψ hu₀).trans hψ₀
      · exact (congrArg ψ (hfix k hk u _ rfl _)).trans (hψx k hk)
  refine ⟨ω, hω, isSplit_conj hψ hm.2 hω u hωψ, fun G _ U β hβ hU => ?_⟩
  have hβx : ∀ g k, β g (ι (B k) (P k (x k))) = ι (B k) (P k (x k)) := fun g k => by
    refine (hβ g (B k) _).trans (congrArg (ι (B k)) ?_)
    simp only [Set.mem_univ, if_true]
    exact (conj_rankOne _ (x k)).trans (congrArg (P k) (hxu k _ (hU g)))
  refine ⟨fun g a => LinearMap.congr_fun (hωu (ω.comp (β g).toAlgEquiv.toLinearMap)
    (isState_comp hω.1 _) fun k => (congrArg ω (hβx g k)).trans (hωx k)) a, fun Q _ s hs κ hκ => ?_⟩
  refine isSymmetryIndex_conj hψ hω.1 u hωψ (isSymmetryIndex_of_twist hψ hm.1
    (fun a => hβ.image_regionAlgebra (s a) Γ) (fun a b x _ => hs a b x)
    (fun a => hι.apply_mem_regionAlgebra hF _) (fun a b hb => ?_) (fun a b => ?_) hκ)
  · let t := tensorUnitary ι (B k₀) (U (s a))
    let c := tensorUnitary ι F (U (s a))
    let c' := tensorUnitary ι F' (U (s a))
    have ht : (t : A) = c * c' := by
      refine (congrArg (ι (B k₀)) (productOp_eq_mul (d := fun _ => n) hFB hFB' hd hFF fun _ =>
        (U (s a) : Matrix (Fin n) (Fin n) ℂ))).trans ?_
      rw [map_mul, hι.apply_includeOp, hι.apply_includeOp]
      rfl
    have h1 := hψe (ψ.comp ((β (s a)).trans
      (Unitary.conjStarAlgAut ℂ A (star t))).toAlgEquiv.toLinearMap) (isState_comp hψ.1 _)
        (fun k hk => ?_) ?_
    · have h2 : ψ (star (t : A) * β (s a) b * star (star (t : A))) = ψ b := LinearMap.congr_fun h1 b
      have hc : (c : A) ∈ hι.regionAlgebra Γ := hι.apply_mem_regionAlgebra hF _
      have hc' : (c' : A) ∈ hι.regionAlgebra Γᶜ := hι.apply_mem_regionAlgebra hF' _
      have hβb : β (s a) b ∈ hι.regionAlgebra Γ :=
        (hβ.image_regionAlgebra (s a) Γ).subset ⟨b, hb, rfl⟩
      have h3 := (hι.commute_of_mem_regionAlgebra disjoint_compl_right
        (mul_mem (mul_mem (star_mem hc) hβb) hc) hc').eq
      simp only [mul_assoc] at h3
      rw [ht, star_star, star_mul] at h2
      simp only [mul_assoc] at h2
      rw [h3, ← mul_assoc (star (c' : A)), Unitary.star_mul_self_of_mem c'.2, one_mul] at h2
      exact (congrArg ψ (mul_assoc _ _ _)).trans h2
    · refine (congrArg (fun z => ψ (star (t : A) * z * star (star (t : A)))) (hβx (s a) k)).trans ?_
      exact (congrArg ψ (hfix k hk (star t) _ (map_star _ _) _)).trans (hψx k hk)
    · refine (congrArg (fun z => ψ (star (t : A) * z * star (star (t : A))))
        (apply_eq_conj hβ (s a) (B k₀) _)).trans ((congrArg ψ ?_).trans hψ₀)
      have h3 : star (t : A) * t = 1 := Unitary.star_mul_self_of_mem t.2
      change star (t : A) * (t * _ * star (t : A)) * star (star (t : A)) = _
      rw [star_star, mul_assoc, mul_assoc, h3, mul_one, ← mul_assoc, h3, one_mul]
  · refine (congrArg (· * _) (apply_eq_conj hβ (s a) F _)).trans ?_
    rw [mul_assoc, Unitary.star_mul_self_of_mem (tensorUnitary ι F (U (s a))).2, mul_one]
    rfl

end Checks.Quantum
