import Canon.Lemmas.CategoryTheory.Triangulated.GhostLemma
import Canon.Lemmas.CategoryTheory.Triangulated.PerfectCorepresentation
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt

/-!
# Maps from a generator and extensions of the dual

Let `U` be an object of a triangulated category without self-extensions in nonzero degrees, whose
ring of endomorphisms `R` is left noetherian, and let `S` be built from `U`. If the `R`-modules
`Hom(S, U⟦c + i⟧)` have no extensions by `R` in degree `i`, there are no maps from `U⟦c⟧` to `S`.

## Main definition

* `CategoryTheory.PerfectCorepresentation.dual`: maps to a translate of `U` as a module.

## Main result

* `CategoryTheory.PerfectCorepresentation.eq_zero_of_subsingleton_ext`: the criterion.
-/

noncomputable section

open CategoryTheory Category Limits Pretriangulated Triangulated Abelian
open ZeroObject

universe v

namespace CategoryTheory.PerfectCorepresentation

variable {D : Type*} [Category.{v} D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] {U : D} {R : Type v} [Ring R] (ρ : R ≃+* End U)

/-- Maps to `U⟦j⟧` as a module over the endomorphisms of `U`. -/
def dual (S : D) (j : ℤ) : ModuleCat.{v} R :=
  letI := homModule U ρ S j
  ModuleCat.of R (S ⟶ U⟦j⟧)

/-- Composition with a map as a map of modules. -/
def dualMap {S T : D} (f : S ⟶ T) (j : ℤ) : dual ρ T j →ₗ[R] dual ρ S j :=
  letI := homModule U ρ S j
  letI := homModule U ρ T j
  { toFun := fun (v : T ⟶ U⟦j⟧) => (f ≫ v : S ⟶ U⟦j⟧)
    map_add' := fun _ _ => Preadditive.comp_add ..
    map_smul' := fun _ _ => (assoc _ _ _).symm }

/-- The maps to the translates of `U` are noetherian modules and are zero in almost all degrees. -/
def IsFinite (S : D) : Prop :=
  (∀ j, IsNoetherian R (dual ρ S j)) ∧ ∃ J : Finset ℤ, ∀ j ∉ J, ∀ v : S ⟶ U⟦j⟧, v = 0

variable {ρ}

/-- Composition with a map from a translate of `U` as a linear form. -/
def linearForm {S : D} {c : ℤ} (f : U⟦c⟧ ⟶ S) : dual ρ S c →ₗ[R] R where
  toFun (v : S ⟶ U⟦c⟧) := (scalar U ρ c).symm (f ≫ v : U⟦c⟧ ⟶ U⟦c⟧)
  map_add' (v v' : S ⟶ U⟦c⟧) :=
    (congrArg (scalar U ρ c).symm (Preadditive.comp_add _ _ _ f v v')).trans (map_add _ _ _)
  map_smul' r v := (scalar U ρ c).symm_apply_eq.2 (by
    rw [RingHom.id_apply, smul_eq_mul, map_mul, (scalar U ρ c).apply_symm_apply]
    exact (assoc _ _ _).symm)

/-- Retracts of finite objects are finite. -/
theorem IsFinite.of_retract {S T : D} (hT : IsFinite ρ T) (r : Retract S T) : IsFinite ρ S := by
  obtain ⟨h, J, hJ⟩ := hT
  have hr : ∀ (j : ℤ) (v : S ⟶ U⟦j⟧), r.r ≫ v = 0 → v = 0 := fun j v hv => by
    rw [← id_comp v, ← r.retract, assoc, hv, comp_zero]
  refine ⟨fun j => ?_, J, fun j hj v => hr j v (hJ j hj _)⟩
  have := h j
  exact isNoetherian_of_injective (dualMap ρ r.r j) ((injective_iff_map_eq_zero _).2 (hr j))

variable [HasZeroObject D] [Pretriangulated D]

section Finite

/-- Finite objects are closed under extensions. -/
theorem IsFinite.of_distTriang {T : Triangle D} (hT : T ∈ distTriang D)
    (h₁ : IsFinite ρ T.obj₁) (h₃ : IsFinite ρ T.obj₃) : IsFinite ρ T.obj₂ := by
  classical
  obtain ⟨h₁, J₁, hJ₁⟩ := h₁
  obtain ⟨h₃, J₃, hJ₃⟩ := h₃
  refine ⟨fun j => ?_, J₁ ∪ J₃, fun j hj v => ?_⟩
  · have := h₁ j
    have := h₃ j
    refine isNoetherian_of_range_eq_ker (dualMap ρ T.mor₂ j) (dualMap ρ T.mor₁ j) ?_
    refine le_antisymm (LinearMap.range_le_ker_iff.2 ?_) fun v hv => ?_
    · refine LinearMap.ext fun (w : T.obj₃ ⟶ U⟦j⟧) => ?_
      show T.mor₁ ≫ T.mor₂ ≫ w = 0
      rw [← assoc, comp_distTriang_mor_zero₁₂ T hT, zero_comp]
    · obtain ⟨w, hw⟩ := T.yoneda_exact₂ hT _ hv
      exact ⟨w, hw.symm⟩
  · rw [Finset.notMem_union] at hj
    obtain ⟨w, rfl⟩ := T.yoneda_exact₂ hT v (hJ₁ j hj.1 _)
    rw [hJ₃ j hj.2 w, comp_zero]

variable (hU : ∀ a b : ℤ, a ≠ b → ∀ f : U⟦a⟧ ⟶ U⟦b⟧, f = 0) [IsNoetherianRing R]

include hU

/-- An object built from `U` is finite. -/
theorem isFinite_of_forall_prop {S : D} (hS : ∀ (P : ObjectProperty D) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts], P U → P S) : IsFinite ρ S := by
  let P : ObjectProperty D := fun S => ∀ n : ℤ, IsFinite ρ (S⟦n⟧)
  have hz : ∀ (T : D) (j : ℤ), (∀ v : T ⟶ U⟦j⟧, v = 0) → IsNoetherian R (dual ρ T j) :=
    fun T j h => have : Subsingleton (dual ρ T j) := subsingleton_of_forall_eq 0 h; inferInstance
  have : P.IsStableUnderRetracts := ⟨fun r h n => (h n).of_retract (r.map (shiftFunctor D n))⟩
  have : P.IsClosedUnderIsomorphisms := inferInstance
  have h₂ : P.IsTriangulatedClosed₂ := .mk' fun T hT h h' n =>
    IsFinite.of_distTriang (Triangle.shift_distinguished _ hT n) (h n) (h' n)
  have h₃ : P.IsStableUnderShift ℤ := ⟨fun b => ⟨fun S h n =>
    (h _).of_retract (.ofIso ((shiftFunctorAdd D b n).app S).symm)⟩⟩
  have h₀ : ∀ (n j : ℤ) (v : (0 : D)⟦n⟧ ⟶ U⟦j⟧), v = 0 := fun n j v =>
    ((shiftFunctor D n).map_isZero (isZero_zero D)).eq_of_src _ _
  have : P.IsTriangulated := { exists_zero := ⟨0, isZero_zero D, fun n =>
    ⟨fun j => hz _ j (h₀ n j), ∅, fun j _ => h₀ n j⟩⟩ }
  refine (hS P (fun n => ⟨fun j => ?_, {n}, fun j hj => hU n j (by simpa [eq_comm] using hj)⟩)
    0).of_retract (.ofIso ((shiftFunctorZero D ℤ).app S).symm)
  rcases eq_or_ne n j with rfl | hn
  · exact isNoetherian_of_surjective
      (LinearMap.toSpanSingleton R (dual ρ (U⟦n⟧) n) (𝟙 (U⟦n⟧))) (LinearMap.range_eq_top.2 fun v =>
        ⟨(scalar U ρ n).symm v, (id_comp _).trans ((scalar U ρ n).apply_symm_apply v)⟩)
  · exact hz _ j (hU n j hn)

/-- **Covers.** A finite object has a map to a finite sum of translates of `U` through which all its
maps to translates of `U` factor. -/
theorem IsFinite.exists_cover {S : D} (hS : IsFinite ρ S) :
    ∃ (I : D) (z : S ⟶ I), (∀ (j : ℤ) (v : S ⟶ U⟦j⟧), ∃ w, v = z ≫ w) ∧ IsFinite ρ I ∧
      (∀ j, Module.Projective R (dual ρ I j)) ∧
      (∀ (X : D) (f : X ⟶ I), (∀ (j : ℤ) (v : I ⟶ U⟦j⟧), f ≫ v = 0) → f = 0) ∧
      ∀ (j : ℤ) (φ : dual ρ I j →ₗ[R] R), ∃ y : U⟦j⟧ ⟶ I,
        ∀ v : I ⟶ U⟦j⟧, y ≫ v = scalar U ρ j (φ v) := by
  obtain ⟨h, J, hJ⟩ := hS
  choose p y hy using fun j : ℤ => have := h j; Module.Finite.exists_fin (R := R) (M := dual ρ S j)
  let K : J → D := fun j => cells U (p j) j
  have hK : ∀ (j : ℤ) (v : ⨁ K ⟶ U⟦j⟧), (∀ k : J, (k : ℤ) = j → biproduct.ι K k ≫ v = 0) → v = 0 :=
    fun j v hv => biproduct.hom_ext' _ _ fun k => by
      rcases eq_or_ne (k : ℤ) j with hk | hk
      · rw [hv k hk, comp_zero]
      · exact (cells_hom_eq_zero hU hk _).trans comp_zero.symm
  let C : ∀ j : J, dual ρ (K j) j ≃ₗ[R] (Fin (p j) → R) := fun j => cellsEquiv U ρ (p j) j
  let E : ∀ j : J, dual ρ (⨁ K) j ≃ₗ[R] (Fin (p j) → R) := fun j =>
    LinearEquiv.ofBijective ((C j).toLinearMap ∘ₗ dualMap ρ (biproduct.ι K j) j)
      ⟨(injective_iff_map_eq_zero _).2 fun v hv => hK j v fun k hk => by
          obtain rfl := Subtype.ext hk
          exact (C k).map_eq_zero_iff.1 hv,
        fun r => ⟨biproduct.π K j ≫ (C j).symm r,
          (congrArg (C j) (biproduct.ι_π_self_assoc K j _)).trans ((C j).apply_symm_apply r)⟩⟩
  have h₀ : ∀ j ∉ J, ∀ v : ⨁ K ⟶ U⟦j⟧, v = 0 := fun j hj v =>
    hK j v fun k hk => absurd k.2 (hk ▸ hj)
  refine ⟨⨁ K, biproduct.lift fun j => biproduct.lift (y j), fun j v => ?_,
    ⟨fun j => ?_, J, h₀⟩, fun j => ?_, fun X f hf => ?_, fun j φ => ?_⟩
  · by_cases hj : j ∈ J
    · obtain ⟨r, hr⟩ : ∃ r : Fin (p j) → R, ∑ i, r i • y j i = v :=
        (Submodule.mem_span_range_iff_exists_fun R).1 (hy j ▸ Submodule.mem_top)
      refine ⟨biproduct.π K ⟨j, hj⟩ ≫ (C ⟨j, hj⟩).symm r, ?_⟩
      refine hr.symm.trans ((lift_comp_cellsEquiv_symm ρ (y j) r).symm.trans ?_)
      exact (biproduct.lift_π_assoc (fun j : J => biproduct.lift (y j)) ⟨j, hj⟩ _).symm
    · exact ⟨0, by rw [hJ j hj v, comp_zero]⟩
  · by_cases hj : j ∈ J
    · exact isNoetherian_of_linearEquiv (E ⟨j, hj⟩).symm
    · have : Subsingleton (dual ρ (⨁ K) j) := subsingleton_of_forall_eq 0 (h₀ j hj)
      infer_instance
  · by_cases hj : j ∈ J
    · exact .of_equiv (E ⟨j, hj⟩).symm
    · have : Subsingleton (dual ρ (⨁ K) j) := subsingleton_of_forall_eq 0 (h₀ j hj)
      exact .of_free
  · refine biproduct.hom_ext _ _ fun k => biproduct.hom_ext _ _ fun i => ?_
    rw [assoc, hf, zero_comp, zero_comp]
  · by_cases hj : j ∈ J
    · let ψ := φ ∘ₗ (E ⟨j, hj⟩).symm.toLinearMap
      refine ⟨biproduct.lift (fun i => (scalar U ρ j (ψ fun k => if i = k then 1 else 0) :
        U⟦j⟧ ⟶ U⟦j⟧)) ≫ biproduct.ι K ⟨j, hj⟩, fun v => ?_⟩
      obtain ⟨r, rfl⟩ : ∃ r : Fin (p j) → R, (E ⟨j, hj⟩).symm r = v :=
        ⟨E ⟨j, hj⟩ v, (E ⟨j, hj⟩).symm_apply_apply v⟩
      have hr : biproduct.ι K ⟨j, hj⟩ ≫ (E ⟨j, hj⟩).symm r = (C ⟨j, hj⟩).symm r :=
        ((C ⟨j, hj⟩).symm_apply_eq.2 ((E ⟨j, hj⟩).apply_symm_apply r).symm).symm
      refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) hr).trans ?_)
      refine (lift_comp_cellsEquiv_symm ρ _ r).trans ?_
      refine .trans ?_ (congrArg (scalar U ρ j) (ψ.pi_apply_eq_sum_univ r)).symm
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_mul (scalar U ρ j) _ _).symm
    · refine ⟨0, fun v => zero_comp.trans ?_⟩
      have hv : φ v = 0 := (congrArg φ (h₀ j hj v)).trans (map_zero φ)
      rw [hv, map_zero]

end Finite

/-- The connecting map of duals. -/
def connecting {S I : D} (w : I ⟶ S⟦(1 : ℤ)⟧) (j : ℤ) : dual ρ S j →ₗ[R] dual ρ I (j + 1) where
  toFun (g : S ⟶ U⟦j⟧) := (w ≫ g⟦(1 : ℤ)⟧' ≫ (shiftFunctorAdd D j 1).inv.app U : I ⟶ U⟦j + 1⟧)
  map_add' (g g' : S ⟶ U⟦j⟧) := by
    show w ≫ (g + g')⟦(1 : ℤ)⟧' ≫ _ = w ≫ g⟦(1 : ℤ)⟧' ≫ _ + w ≫ g'⟦(1 : ℤ)⟧' ≫ _
    rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
    rfl
  map_smul' r (g : S ⟶ U⟦j⟧) := by
    show w ≫ (g ≫ (ρ r : U ⟶ U)⟦j⟧' )⟦(1 : ℤ)⟧' ≫ _ = (w ≫ g⟦(1 : ℤ)⟧' ≫ _) ≫ (ρ r : U ⟶ U)⟦j + 1⟧'
    rw [Functor.map_comp, assoc, assoc, assoc]
    exact congrArg (w ≫ g⟦(1 : ℤ)⟧' ≫ ·) ((shiftFunctorAdd D j 1).inv.naturality (ρ r))

section Fibre

variable {S S' I : D} {u : S' ⟶ S} {z : S ⟶ I} {w : I ⟶ S'⟦(1 : ℤ)⟧}
  (hT : Triangle.mk u z w ∈ distTriang D) (hz : ∀ (j : ℤ) (v : S ⟶ U⟦j⟧), ∃ v', v = z ≫ v')

include hT hz

/-- The connecting map of the fibre of a cover is injective. -/
theorem connecting_injective (j : ℤ) : Function.Injective (connecting (ρ := ρ) w j) := by
  refine (injective_iff_map_eq_zero _).2 fun (g : S' ⟶ U⟦j⟧) (hg : w ≫ g⟦(1 : ℤ)⟧' ≫ _ = 0) => ?_
  obtain ⟨f, rfl⟩ := exists_eq_comp_of_comp_eq_zero hT g (by
    rw [← cancel_mono ((shiftFunctorAdd D j 1).inv.app U), zero_comp, assoc, hg])
  obtain ⟨v, rfl⟩ := hz j f
  exact comp_eq_zero hT v

/-- The duals of the fibre of a cover are the syzygies of the duals. -/
theorem exists_shortExact (j : ℤ) :
    ∃ h : ModuleCat.ofHom (connecting (ρ := ρ) w j) ≫ ModuleCat.ofHom (dualMap ρ z (j + 1)) = 0,
      (ShortComplex.mk _ _ h).ShortExact := by
  have hz₀ : z ≫ w = 0 := comp_distTriang_mor_zero₂₃ _ hT
  have hw : ∀ g : S' ⟶ U⟦j⟧, z ≫ w ≫ g⟦(1 : ℤ)⟧' ≫ (shiftFunctorAdd D j 1).inv.app U = 0 := fun g =>
    by rw [← assoc, hz₀, zero_comp]
  refine ⟨ModuleCat.hom_ext (LinearMap.ext hw), .mk' ?_
    ((ModuleCat.mono_iff_injective _).2 (connecting_injective hT hz j))
    ((ModuleCat.epi_iff_surjective _).2 fun v => ?_)⟩
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    refine fun (v : I ⟶ U⟦j + 1⟧) => ⟨fun hv => ?_, fun ⟨g, hg⟩ => hg ▸ hw g⟩
    obtain ⟨g, rfl⟩ := exists_eq_connecting_comp hT v hv
    obtain ⟨f, hf⟩ := (shiftFunctor D (1 : ℤ)).map_surjective
      (g ≫ (shiftFunctorAdd D j 1).hom.app U)
    refine ⟨f, ?_⟩
    show w ≫ f⟦(1 : ℤ)⟧' ≫ _ = _
    rw [hf, assoc, Iso.hom_inv_id_app, comp_id]
  · obtain ⟨w, hw⟩ := hz (j + 1) v
    exact ⟨w, hw.symm⟩

end Fibre

variable (hU : ∀ a b : ℤ, a ≠ b → ∀ f : U⟦a⟧ ⟶ U⟦b⟧, f = 0) [IsNoetherianRing R]

include hU

/-- **Ghosts.** If the duals of `S` have no extensions in the degrees of the diagonal, a map from
`U⟦c⟧` to `S` that is killed by all maps to `U⟦c⟧` is a composite of any number of ghosts. -/
theorem isGhost_of_subsingleton_ext (n : ℕ) {S : D} (hS : IsFinite ρ S) {c : ℤ}
    (hext : ∀ (i : ℕ) (j : ℤ), 1 ≤ i → j = c + i →
      Subsingleton (Ext.{v} (dual ρ S j) (ModuleCat.of R R) i))
    (f : U⟦c⟧ ⟶ S) (hf : ∀ v : S ⟶ U⟦c⟧, f ≫ v = 0) : IsGhost U n f := by
  induction n generalizing S with
  | zero => trivial
  | succ n ih =>
    obtain ⟨I, z, hz, ⟨hI, J, hJ⟩, hproj, hdet, hrep⟩ := hS.exists_cover hU
    obtain ⟨S', u, w, hT⟩ := distinguished_cocone_triangle₁ z
    have hext' : ∀ (i : ℕ) (j : ℤ), j = c + i → ∀ x : Ext.{v} (dual ρ S' j) (ModuleCat.of R R) i,
        ∃ y : Ext.{v} (dual ρ I (j + 1)) (ModuleCat.of R R) i,
          (Ext.mk₀ (ModuleCat.ofHom (connecting w j))).comp y (zero_add i) = x := by
      intro i j hij x
      obtain ⟨h, hs⟩ := exists_shortExact (ρ := ρ) hT hz j
      have := hext (1 + i) (j + 1) (by omega) (by push_cast; omega)
      exact Ext.contravariant_sequence_exact₁ hs _ x rfl (Subsingleton.elim _ _)
    obtain ⟨f₀, rfl⟩ : ∃ f₀ : U⟦c⟧ ⟶ S', f = f₀ ≫ u :=
      Triangle.coyoneda_exact₂ _ hT f (hdet _ (f ≫ z) fun j v => by
        rw [assoc]
        rcases eq_or_ne c j with rfl | hj
        · exact hf _
        · exact hU c j hj _)
    obtain ⟨x, hx⟩ := hext' 0 c (by simp) (Ext.mk₀ (ModuleCat.ofHom (X := dual ρ S' c)
      (linearForm f₀)))
    obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    rw [Ext.mk₀_comp_mk₀] at hx
    have hψ : ∀ v : dual ρ S' c, ψ.hom (connecting w c v) = linearForm f₀ v := fun v =>
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((Ext.mk₀_bijective _ _).1 hx)) v
    obtain ⟨y, hy⟩ := hrep (c + 1) ψ.hom
    obtain ⟨y', hy'⟩ := (shiftFunctor D (1 : ℤ)).map_surjective
      ((shiftFunctorAdd D c 1).inv.app U ≫ y ≫ w)
    refine ⟨S', f₀ - y', u, ih ⟨fun j => ?_, J.image (· - 1), fun j hj v => ?_⟩
      (fun i j hi hij => subsingleton_of_forall_eq 0 fun a => ?_) _ fun v => ?_, fun j v => ?_, ?_⟩
    · have := hI (j + 1)
      exact isNoetherian_of_injective _ (connecting_injective hT hz j)
    · exact connecting_injective (ρ := ρ) hT hz j ((hJ (j + 1) (fun h => hj (Finset.mem_image.2
        ⟨_, h, add_sub_cancel_right j 1⟩)) _).trans (map_zero (connecting (ρ := ρ) w j)).symm)
    · obtain ⟨b, rfl⟩ := hext' i j hij a
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
      have := (IsProjective.iff_projective (dual ρ I (j + 1))).1 (hproj (j + 1))
      rw [Ext.eq_zero_of_projective b, Ext.comp_zero]
    · have hv : f₀ ≫ v = (scalar U ρ c (ψ.hom (connecting w c v)) : U⟦c⟧ ⟶ U⟦c⟧) :=
        (scalar U ρ c).symm_apply_eq.1 (hψ v).symm
      have hyv := hy (connecting (ρ := ρ) w c v)
      rw [Preadditive.sub_comp, hv, sub_eq_zero]
      refine (shiftFunctor D (1 : ℤ)).map_injective
        ((cancel_mono ((shiftFunctorAdd D c 1).inv.app U)).1 ?_)
      rw [Functor.map_comp, hy', assoc, assoc, assoc]
      exact ((shiftFunctorAdd D c 1).inv.naturality _).trans
        (congrArg ((shiftFunctorAdd D c 1).inv.app U ≫ ·) hyv.symm)
    · obtain ⟨v, rfl⟩ := hz j v
      exact comp_eq_zero hT v
    · rw [Preadditive.sub_comp, sub_eq_self]
      refine (shiftFunctor D (1 : ℤ)).map_injective ?_
      have hwu : w ≫ u⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
      rw [Functor.map_comp, hy', assoc, assoc, hwu, comp_zero, comp_zero, Functor.map_zero]

/-- **Maps from a generator vanish** if the duals have no extensions in the degrees of the
diagonal. -/
theorem eq_zero_of_subsingleton_ext {S : D} (hS : ∀ (P : ObjectProperty D) [P.IsTriangulated]
      [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts], P U → P S) {c : ℤ}
    (hext : ∀ (i : ℕ) (j : ℤ), j = c + i →
      Subsingleton (Ext.{v} (dual ρ S j) (ModuleCat.of R R) i)) (f : U⟦c⟧ ⟶ S) : f = 0 := by
  obtain ⟨n, hn⟩ := exists_forall_isGhost hS
  refine hn _ f (isGhost_of_subsingleton_ext hU n (isFinite_of_forall_prop hU hS)
    (fun i j _ hij => hext i j hij) f fun v => ?_)
  have := hext 0 c (by simp)
  have h : ModuleCat.ofHom (X := dual ρ S c) (linearForm f) = 0 :=
    (Ext.mk₀_bijective _ _).1 (Subsingleton.elim _ _)
  have hv : linearForm (ρ := ρ) f v = 0 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) v
  exact (scalar U ρ c).symm.map_eq_zero_iff.1 hv

end CategoryTheory.PerfectCorepresentation

end
