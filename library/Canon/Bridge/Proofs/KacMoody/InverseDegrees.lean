import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.TowerGradedEvaluation

/-!
# Degrees of the entries that invert a comparison

For an action on the modules of an algebra, suppose that the comparison of index `n` at a graded
module keeps degrees, the dotted units and counits having their degrees. The comparison and the
matrix of the entries are inverse linear maps, so the entries have the opposite degrees.

## Main statements

* `Canon.TwoKacMoody.Action.isHomogeneous_of_isInverse`: the degrees of the entries.
* `Canon.TwoKacMoody.Action.isHomogeneous_sigmaInv`: the inverse of `σ` keeps degrees.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace Canon.TwoKacMoody.Action

open SignedIndex
open Tower.Grading (IsHomogeneous)

universe u v z

variable {k : Type z} [CommRing k] {B : Type v} [Ring B] [Algebra k B] {I : Type u}
  (A : Action k (ModuleCat.{v} B) I) {i : I} {M : ModuleCat.{v} B} {P : ℤ → Submodule k M}
  {Pef : ℤ → Submodule k ((A.G (pos i)).obj ((A.G (neg i)).obj M) : ModuleCat.{v} B)}
  {Pfe : ℤ → Submodule k ((A.G (neg i)).obj ((A.G (pos i)).obj M) : ModuleCat.{v} B)}

/-- An identity of maps at an element. -/
theorem apply_eq_of_comp_eq {M N L : ModuleCat.{v} B} {f : M ⟶ N} {g : N ⟶ L} {f' : M ⟶ L}
    (e : f ≫ g = f') (m : M) : g.hom (f.hom m) = f'.hom m :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) m

/-- The entries of an inverse of a comparison that keeps degrees have the opposite degrees. -/
theorem isHomogeneous_of_isInverse {n d : ℤ} {e : A.Entries i M} (he : IsInverse n e)
    (hP : iSup P = ⊤) (hP' : iSupIndep P) (hef : iSup Pef = ⊤) (hfe : iSupIndep Pfe)
    (hσ : IsHomogeneous Pef Pfe 0 (A.sigma i i M))
    (hc : ∀ m : ℕ, IsHomogeneous Pef P (d * (2 * m + 1 - n)) (A.dottedCounit i m M))
    (hu : ∀ m : ℕ, IsHomogeneous P Pfe (d * (2 * m + 1 + n)) (A.dottedUnit i m M)) :
    IsHomogeneous Pfe Pef 0 e.crossInv ∧
      (∀ m : ℕ, IsHomogeneous P Pef (d * (n - 1 - 2 * m)) (e.cupInv m)) ∧
      ∀ m : ℕ, IsHomogeneous Pfe P (d * (-n - 1 - 2 * m)) (e.capInv m) := by
  classical
  let EF := (A.G (pos i)).obj ((A.G (neg i)).obj M)
  let FE := (A.G (neg i)).obj ((A.G (pos i)).obj M)
  let L : (EF × (Fin (-n).toNat → M)) →ₗ[k] FE × (Fin n.toNat → M) :=
    (LinearMap.coprod ((A.sigma i i M).hom.restrictScalars k)
      (∑ m : Fin (-n).toNat, (A.dottedUnit i m M).hom.restrictScalars k ∘ₗ LinearMap.proj m)).prod
      (LinearMap.pi fun m => (A.dottedCounit i m M).hom.restrictScalars k ∘ₗ LinearMap.fst k _ _)
  let K : (FE × (Fin n.toNat → M)) →ₗ[k] EF × (Fin (-n).toNat → M) :=
    (LinearMap.coprod (e.crossInv.hom.restrictScalars k)
      (∑ m : Fin n.toNat, (e.cupInv m).hom.restrictScalars k ∘ₗ LinearMap.proj m)).prod
      (LinearMap.pi fun m => (e.capInv m).hom.restrictScalars k ∘ₗ LinearMap.fst k _ _)
  have hL : ∀ f v, L (f, v) = ((A.sigma i i M).hom f +
      ∑ m : Fin (-n).toNat, (A.dottedUnit i m M).hom (v m),
      fun m : Fin n.toNat => (A.dottedCounit i m M).hom f) := fun f v => by
    ext <;> simp [L]
  have hK : ∀ y v, K (y, v) = (e.crossInv.hom y + ∑ m : Fin n.toNat, (e.cupInv m).hom (v m),
      fun m : Fin (-n).toNat => (e.capInv m).hom y) := fun y v => by
    ext <;> simp [K]
  have hlt : ∀ {a : ℤ} (m : Fin a.toNat), ((m : ℕ) : ℤ) < a := fun m => by
    have := m.isLt
    omega
  have hKL : ∀ w, K (L w) = w := by
    rintro ⟨f, v⟩
    refine Prod.ext ?_ (funext fun l => ?_)
    · have h₀ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he.hom_inv) f
      simp only [ModuleCat.hom_add, ModuleCat.hom_sum, ModuleCat.hom_comp, LinearMap.add_apply,
        LinearMap.sum_apply, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
        Finset.sum_range] at h₀
      simp only [hL, hK, map_add, map_sum]
      rw [Finset.sum_eq_zero fun (m : Fin (-n).toNat) _ =>
        apply_eq_of_comp_eq (he.unit_crossInv m (hlt m)) (v m), add_zero]
      exact h₀
    · simp only [hL, hK, map_add, map_sum]
      rw [apply_eq_of_comp_eq (he.sigma_capInv l (hlt l)) f, ModuleCat.hom_zero,
        LinearMap.zero_apply, zero_add, Finset.sum_eq_single l]
      · rw [apply_eq_of_comp_eq (he.unit_capInv l l (hlt l) (hlt l)), if_pos rfl]
        rfl
      · intro m _ hm
        rw [apply_eq_of_comp_eq (he.unit_capInv m l (hlt m) (hlt l)),
          if_neg fun e => hm (Fin.ext e)]
        rfl
      · simp
  have hLK : ∀ w, L (K w) = w := by
    rintro ⟨y, v⟩
    refine Prod.ext ?_ (funext fun l => ?_)
    · have h₀ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he.inv_hom) y
      simp only [ModuleCat.hom_add, ModuleCat.hom_sum, ModuleCat.hom_comp, LinearMap.add_apply,
        LinearMap.sum_apply, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
        Finset.sum_range] at h₀
      simp only [hL, hK, map_add, map_sum]
      rw [Finset.sum_eq_zero fun (m : Fin n.toNat) _ =>
        apply_eq_of_comp_eq (he.cupInv_sigma m (hlt m)) (v m), add_zero]
      exact h₀
    · simp only [hL, hK, map_add, map_sum]
      rw [apply_eq_of_comp_eq (he.crossInv_counit l (hlt l)) y, ModuleCat.hom_zero,
        LinearMap.zero_apply, zero_add, Finset.sum_eq_single l]
      · rw [apply_eq_of_comp_eq (he.cupInv_counit l l (hlt l) (hlt l)), if_pos rfl]
        rfl
      · intro m _ hm
        rw [apply_eq_of_comp_eq (he.cupInv_counit m l (hlt m) (hlt l)),
          if_neg fun e => hm (Fin.ext e)]
        rfl
      · simp
  let s : Fin (-n).toNat → ℤ := fun m => -(d * (2 * (m : ℕ) + 1 + n))
  let t : Fin n.toNat → ℤ := fun m => d * (2 * (m : ℕ) + 1 - n)
  have hdeg : ∀ p, ∀ w ∈ (Pef p).prod (Submodule.pi Set.univ fun m => P (p + s m)),
      L w ∈ (Pfe (p + 0)).prod (Submodule.pi Set.univ fun m => P (p + 0 + t m)) := by
    rintro p ⟨f, v⟩ ⟨hf, hv⟩
    rw [hL]
    refine ⟨add_mem (hσ p f hf) (sum_mem fun m _ => ?_), fun m _ => ?_⟩
    · have := hu m (p + s m) (v m) (hv m trivial)
      rwa [show p + s m + d * (2 * (m : ℕ) + 1 + n) = p + 0 by simp [s]] at this
    · rw [add_zero]
      exact hc m p f hf
  have key : ∀ p w, w ∈ (Pfe p).prod (Submodule.pi Set.univ fun m => P (p + t m)) →
      K w ∈ (Pef p).prod (Submodule.pi Set.univ fun m => P (p + s m)) := fun p w hw =>
    Submodule.mem_of_map_mem_of_injective (f := L) (d := 0)
      (Submodule.iSup_prod_pi_eq_top hef hP s) (Submodule.iSupIndep_prod_pi hfe hP' t)
      (Function.LeftInverse.injective (g := K) hKL) hdeg (p := p) (m := K w)
      (by rw [hLK, add_zero]; exact hw)
  have key₁ : ∀ p, ∀ y ∈ Pfe p, e.crossInv.hom y ∈ Pef p ∧
      ∀ m : Fin (-n).toNat, (e.capInv m).hom y ∈ P (p + s m) := fun p y hy => by
    have := key p (y, 0) ⟨hy, fun _ _ => zero_mem _⟩
    rw [hK] at this
    simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero] at this
    exact ⟨this.1, fun m => this.2 m trivial⟩
  refine ⟨fun p y hy => by rw [add_zero]; exact (key₁ p y hy).1, fun m q v hv => ?_,
    fun m p y hy => ?_⟩
  · rcases lt_or_ge (m : ℤ) n with hm | hm
    · let l : Fin n.toNat := ⟨m, by omega⟩
      have := (key (q + d * (n - 1 - 2 * m)) (0, Pi.single l v) ⟨zero_mem _, fun l' _ => by
        show Pi.single (M := fun _ => M) l v l' ∈ P (q + d * (n - 1 - 2 * m) + t l')
        by_cases hl : l' = l
        · subst hl
          rw [Pi.single_eq_same, show q + d * (n - 1 - 2 * m) + t l = q by simp [t, l]; ring]
          exact hv
        · rw [Pi.single_eq_of_ne hl]
          exact zero_mem _⟩).1
      rw [hK] at this
      simp only [map_zero, zero_add] at this
      rwa [Finset.sum_eq_single l (fun l' _ hl => by rw [Pi.single_eq_of_ne hl, map_zero])
        (fun hl => absurd (Finset.mem_univ l) hl), Pi.single_eq_same] at this
    · rw [he.cupInv_outside m hm]
      exact zero_mem _
  · rcases lt_or_ge (m : ℤ) (-n) with hm | hm
    · have := (key₁ p y hy).2 ⟨m, by omega⟩
      rwa [show p + d * (-n - 1 - 2 * m) = p + s ⟨m, by omega⟩ by simp [s]; ring]
    · rw [he.capInv_outside m hm]
      exact zero_mem _

/-- The inverse of a comparison that keeps degrees keeps degrees. -/
theorem isHomogeneous_sigmaInv {j : I} [IsIso (A.sigma i j M)]
    {Q₁ : ℤ → Submodule k ((A.G (pos i)).obj ((A.G (neg j)).obj M) : ModuleCat.{v} B)}
    {Q₂ : ℤ → Submodule k ((A.G (neg j)).obj ((A.G (pos i)).obj M) : ModuleCat.{v} B)}
    (h₁ : iSup Q₁ = ⊤) (h₂ : iSupIndep Q₂) (hσ : IsHomogeneous Q₁ Q₂ 0 (A.sigma i j M)) :
    IsHomogeneous Q₂ Q₁ 0 (A.sigmaInv i j M) := by
  intro p y hy
  rw [sigmaInv, dif_pos ‹_›, add_zero]
  refine Submodule.mem_of_map_mem_of_injective h₁ h₂
    (f := (A.sigma i j M).hom.restrictScalars k)
    ((ConcreteCategory.isIso_iff_bijective _).1 ‹IsIso (A.sigma i j M)›).1 (d := 0) hσ ?_
  rw [add_zero]
  show (inv (A.sigma i j M) ≫ A.sigma i j M).hom y ∈ _
  rw [IsIso.inv_hom_id]
  exact hy

end Canon.TwoKacMoody.Action

end
