import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Resolution

/-!
# Cohomology classes of cocycles of a resolution

For an exact complex `0 ⟶ M ⟶ K⁰ ⟶ K¹ ⟶ …` the connecting maps send a section over `W` of the
cycles in degree `n` to a class in `Hⁿ(W, M)`, compatibly with restriction. If every `Kᵏ` is
acyclic on `W`, each class arises so and in positive degree exactly the coboundaries give zero.
A class that vanishes on finitely many opens vanishes on their union if the lower cohomology of
the intersections vanishes.

## Main results

* `AlgebraicGeometry.Scheme.Modules.cycleClass` and its properties.
* `AlgebraicGeometry.Scheme.Modules.eq_zero_of_forall_res_finset_sup_eq_zero`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}}

/-- A class of degree at most `N` that vanishes on finitely many opens of a family closed under
intersection vanishes on their union, if the family has no cohomology in degrees below `N`. -/
theorem eq_zero_of_forall_res_finset_sup_eq_zero {M : X.Modules} {P : X.Opens → Prop}
    (hP : ∀ D D', P D → P D' → P (D ⊓ D')) {N : ℕ}
    (hlow : ∀ D, P D → ∀ q < N, ∀ α : openCohomology D M q, α = 0) {σ : Type*} (W : σ → X.Opens)
    (hW : ∀ a, P (W a)) (S : Finset σ) {n : ℕ} (hn : n ≤ N) (α : openCohomology (S.sup W) M n)
    (h : ∀ a (ha : a ∈ S), openCohomologyRes (Finset.le_sup ha) α = 0) : α = 0 := by
  classical
  suffices key : ∀ D, D = S.sup W → ∀ β : openCohomology D M n,
      (∀ a ∈ S, ∀ hle : W a ≤ D, openCohomologyRes hle β = 0) → β = 0 from
    key _ rfl α fun a ha _ ↦ h a ha
  clear h α
  induction n generalizing W S with
  | zero =>
    intro D hD α h
    obtain ⟨s, rfl⟩ := exists_openCohomologyMk₀ α
    suffices hs : s = 0 by
      rw [hs, openCohomologyMk₀, map_zero, Abelian.Ext.mk₀_zero]
    let F : TopCat.Sheaf Ab X := ⟨_, M.isSheaf⟩
    have hle (a : S) : W a.1 ≤ D := (Finset.le_sup a.2).trans hD.ge
    refine F.eq_of_locally_eq' (fun a : S ↦ W a.1) D (fun a ↦ homOfLE (hle a))
      (hD.le.trans (Finset.sup_le fun a ha ↦ le_iSup (fun b : S ↦ W b.1) ⟨a, ha⟩)) s 0 fun a ↦ ?_
    have ha := h a.1 a.2 (hle a)
    rw [openCohomologyRes_mk₀, openCohomologyMk₀, Abelian.Ext.mk₀_eq_zero_iff,
      map_eq_zero_iff _ (freeOpenEquiv (W a.1) M).symm.injective] at ha
    exact ha.trans (map_zero _).symm
  | succ n ih =>
    induction S using Finset.induction with
    | empty =>
      intro D hD α _
      rw [Finset.sup_empty] at hD
      subst hD
      exact openCohomology_bot_eq_zero α
    | insert a T ha hT =>
      intro D hD α h
      rw [Finset.sup_insert] at hD
      subst hD
      refine eq_zero_of_res_eq_zero α (h a (Finset.mem_insert_self a T) le_sup_left)
        (hT _ rfl _ fun b hb hle ↦ ?_) fun β ↦ ⟨0, 0, ?_⟩
      · rw [openCohomologyRes_res]
        exact h b (Finset.mem_insert_of_mem hb) _
      · rw [openCohomologyRes, openCohomologyRes, Abelian.Ext.comp_zero, Abelian.Ext.comp_zero,
          sub_zero]
        exact (ih (fun b ↦ W a ⊓ W b) (fun b ↦ hP _ _ (hW a) (hW b)) T (by omega) _
          (Finset.sup_inf_distrib_left T W (W a)) β
          fun b _ _ ↦ hlow _ (hP _ _ (hW a) (hW b)) n (by omega) _).symm

variable {K : CochainComplex X.Modules ℕ} (hK : ∀ k, (K.sc' k (k + 1) (k + 1 + 1)).Exact)

/-- The extension of the cycles in degree zero by those in degree `n` through the sequences of
cycles. -/
def cyclesExtClass : ∀ n, Abelian.Ext.{u} (kernel (K.d n (n + 1))) (kernel (K.d 0 1)) n
  | 0 => Abelian.Ext.mk₀ (𝟙 _)
  | n + 1 => (cyclesSequence_shortExact hK n).extClass.comp (cyclesExtClass n) (add_comm 1 n)

/-- Composition with the sequences of cycles is injective in positive degree if the terms are
acyclic. -/
theorem eq_zero_of_comp_cyclesExtClass_eq_zero {W : X.Opens} (hW : ∀ k, (K.X k).IsAcyclicOn W)
    (n : ℕ) {j m : ℕ} (hm : j + 1 + n = m)
    (γ : openCohomology W (kernel (K.d n (n + 1))) (j + 1))
    (h : γ.comp (cyclesExtClass hK n) hm = 0) : γ = 0 := by
  induction n generalizing j m with
  | zero =>
    obtain rfl : j + 1 = m := hm
    rwa [cyclesExtClass, Abelian.Ext.comp_mk₀_id] at h
  | succ n ih =>
    have hs := cyclesSequence_shortExact hK n
    rw [cyclesExtClass, ← Abelian.Ext.comp_assoc γ hs.extClass (cyclesExtClass hK n)
      (rfl : j + 1 + 1 = j + 1 + 1) (add_comm 1 n) (by omega)] at h
    have h' := ih (j := j + 1) (by omega) _ h
    obtain ⟨β, rfl⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hs γ rfl h'
    rw [hW n j β, Abelian.Ext.zero_comp]

/-- Composition with the sequences of cycles is surjective if the terms are acyclic. -/
theorem exists_comp_cyclesExtClass_eq {W : X.Opens} (hW : ∀ k, (K.X k).IsAcyclicOn W) (n : ℕ)
    {j m : ℕ} (hm : j + n = m) (α : openCohomology W (kernel (K.d 0 1)) m) :
    ∃ γ : openCohomology W (kernel (K.d n (n + 1))) j, γ.comp (cyclesExtClass hK n) hm = α := by
  induction n generalizing j with
  | zero =>
    obtain rfl : j = m := hm
    exact ⟨α, by rw [cyclesExtClass, Abelian.Ext.comp_mk₀_id]⟩
  | succ n ih =>
    obtain ⟨γ, hγ⟩ := ih (j := j + 1) (by omega)
    have hs := cyclesSequence_shortExact hK n
    obtain ⟨β, rfl⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hs γ (hW n j _) rfl
    refine ⟨β, ?_⟩
    rw [cyclesExtClass, ← hγ]
    exact (Abelian.Ext.comp_assoc _ _ _ rfl (add_comm 1 n) (by omega)).symm

variable {M : X.Modules} (ε : M ⟶ K.X 0) [Mono ε] (w : ε ≫ K.d 0 1 = 0)
  (hε : (ShortComplex.mk ε _ w).Exact)

/-- The cycles in degree zero of a resolution are the resolved module. -/
def cyclesZeroIso : kernel (K.d 0 1) ≅ M :=
  (kernelIsKernel (K.d 0 1)).conePointUniqueUpToIso hε.fIsKernel

/-- The class of a section of the cycles in degree `n` of a resolution of `M`. -/
def cycleClass {n : ℕ} {W : X.Opens} : Γ(kernel (K.d n (n + 1)), W) →+ openCohomology W M n :=
  AddMonoidHom.mk' (fun z ↦ (openCohomologyMk₀ z).comp
    ((cyclesExtClass hK n).comp (Abelian.Ext.mk₀ (cyclesZeroIso ε w hε).hom) (add_zero n))
    (zero_add n)) fun z z' ↦ by
      rw [openCohomologyMk₀, map_add, Abelian.Ext.mk₀_add, Abelian.Ext.add_comp]

theorem cycleClass_apply {n : ℕ} {W : X.Opens} (z : Γ(kernel (K.d n (n + 1)), W)) :
    cycleClass hK ε w hε z = (openCohomologyMk₀ z).comp
      ((cyclesExtClass hK n).comp (Abelian.Ext.mk₀ (cyclesZeroIso ε w hε).hom) (add_zero n))
      (zero_add n) := rfl

/-- Classes of cycles commute with restriction. -/
theorem cycleClass_res {n : ℕ} {W W' : X.Opens} (h : W' ≤ W)
    (z : Γ(kernel (K.d n (n + 1)), W)) :
    cycleClass hK ε w hε (Modules.res _ h z) = openCohomologyRes h (cycleClass hK ε w hε z) := by
  rw [cycleClass_apply, cycleClass_apply, openCohomologyRes_comp, openCohomologyRes_mk₀]

/-- On an open with acyclic terms every class is that of a cycle. -/
theorem cycleClass_surjective {W : X.Opens} (hW : ∀ k, (K.X k).IsAcyclicOn W) (n : ℕ) :
    Function.Surjective (cycleClass hK ε w hε (n := n) (W := W)) := by
  intro α
  obtain ⟨γ, hγ⟩ := exists_comp_cyclesExtClass_eq hK hW n (zero_add n)
    (α.comp (Abelian.Ext.mk₀ (cyclesZeroIso ε w hε).inv) (add_zero n))
  obtain ⟨z, rfl⟩ := exists_openCohomologyMk₀ γ
  refine ⟨z, ?_⟩
  rw [cycleClass_apply]
  rw [← Abelian.Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add n), hγ]
  exact (Abelian.Ext.comp_assoc_of_second_deg_zero _ _ _ _).trans (by
    rw [Abelian.Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Abelian.Ext.comp_mk₀_id])

/-- On an open with acyclic terms a cycle of positive degree with class zero is a coboundary. -/
theorem exists_eq_d_of_cycleClass_eq_zero {W : X.Opens} (hW : ∀ k, (K.X k).IsAcyclicOn W) {n : ℕ}
    (z : Γ(kernel (K.d (n + 1) (n + 1 + 1)), W)) (hz : cycleClass hK ε w hε z = 0) :
    ∃ t : Γ(K.X n, W), (K.d n (n + 1)).app W t = (kernel.ι (K.d (n + 1) (n + 1 + 1))).app W z := by
  have hs := cyclesSequence_shortExact hK n
  have h₁ : (openCohomologyMk₀ z).comp (cyclesExtClass hK (n + 1)) (zero_add (n + 1)) = 0 := by
    have h := congrArg (fun β ↦ β.comp (Abelian.Ext.mk₀ (cyclesZeroIso ε w hε).inv) (add_zero _)) hz
    simp only [Abelian.Ext.zero_comp] at h
    refine Eq.trans ?_ h
    rw [cycleClass_apply, ← Abelian.Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add (n + 1)),
      Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀, Iso.hom_inv_id,
      Abelian.Ext.comp_mk₀_id]
  rw [cyclesExtClass, ← Abelian.Ext.comp_assoc (openCohomologyMk₀ z) hs.extClass
    (cyclesExtClass hK n) (zero_add 1) (add_comm 1 n) (by omega)] at h₁
  obtain ⟨γ, hγ⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hs _ (zero_add 1)
    (eq_zero_of_comp_cyclesExtClass_eq_zero hK hW n (j := 0) (by omega) _ h₁)
  obtain ⟨t, rfl⟩ := exists_openCohomologyMk₀ γ
  rw [openCohomologyMk₀_comp] at hγ
  refine ⟨t, ?_⟩
  rw [← (freeOpenEquiv W _).symm.injective ((Abelian.Ext.mk₀_bijective _ _).1 hγ)]
  exact (congr(($(kernel.lift_ι (K.d (n + 1) (n + 1 + 1)) (K.d n (n + 1))
    (K.d_comp_d _ _ _))).app W t)).symm

/-- The class of a coboundary is zero. -/
theorem cycleClass_eq_zero_of_eq_d {W : X.Opens} {n : ℕ}
    (z : Γ(kernel (K.d (n + 1) (n + 1 + 1)), W)) (t : Γ(K.X n, W))
    (ht : (K.d n (n + 1)).app W t = (kernel.ι (K.d (n + 1) (n + 1 + 1))).app W z) :
    cycleClass hK ε w hε z = 0 := by
  have hs := cyclesSequence_shortExact hK n
  let g := kernel.lift (K.d (n + 1) (n + 1 + 1)) (K.d n (n + 1)) (K.d_comp_d _ _ _)
  obtain rfl : g.app W t = z := app_injective_of_mono (kernel.ι _) W
    ((congr(($(kernel.lift_ι (K.d (n + 1) (n + 1 + 1)) (K.d n (n + 1))
      (K.d_comp_d _ _ _))).app W t)).trans ht)
  rw [cycleClass_apply, ← openCohomologyMk₀_comp, cyclesExtClass,
    Abelian.Ext.comp_assoc_of_second_deg_zero, ← Abelian.Ext.comp_assoc_of_third_deg_zero
      (Abelian.Ext.mk₀ g) _ _ (zero_add _), ← Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ g)
      hs.extClass (cyclesExtClass hK n) (zero_add 1) (add_comm 1 n) (by omega),
    show (Abelian.Ext.mk₀ g).comp hs.extClass (zero_add 1) = 0 from hs.comp_extClass,
    Abelian.Ext.zero_comp, Abelian.Ext.zero_comp, Abelian.Ext.comp_zero]

end AlgebraicGeometry.Scheme.Modules
