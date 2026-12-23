import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Classes that vanish on all fibres

Let `L ⊣ F` be an adjunction of abelian categories with `L` exact and let `P i` be objects
which detect epimorphisms.  If the groups `Ext (L (P i)) M q` vanish for `0 < q < d`, then a
class in `Ext (L T) M d` that restricts to zero along every map `P i ⟶ T` comes from
`Ext T (F M) d`.  This is the edge exact sequence of the composite functor, obtained by
dimension shifting.

## Main results

* `CategoryTheory.Abelian.Ext.exists_eq_map_comp_counit`
* `CategoryTheory.Adjunction.isIso_unit_of_bijective`
-/

universe w w' v v' u u' t

namespace CategoryTheory

open Limits Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D]
  {L : C ⥤ D} {F : D ⥤ C} (adj : L ⊣ F) {ι : Type t} {P : ι → C}

include adj

/-- The unit of an adjunction is invertible at `T` if composing with it is bijective on the maps
out of objects that detect epimorphisms. -/
theorem Adjunction.isIso_unit_of_bijective
    (hP : ∀ {X Y : C} (g : X ⟶ Y), (∀ i (h : P i ⟶ Y), ∃ l, l ≫ g = h) → Epi g) (T : C)
    (h : ∀ i, Function.Bijective fun f : P i ⟶ T => L.map f) :
    IsIso (adj.unit.app T) := by
  have hη : ∀ i (f : P i ⟶ T),
      adj.homEquiv _ _ (L.map f) = f ≫ adj.unit.app T := fun i f => by
    rw [adj.homEquiv_unit]; exact (adj.unit.naturality f).symm
  have : Epi (adj.unit.app T) := hP _ fun i g => by
    obtain ⟨f, hf⟩ := (h i).2 ((adj.homEquiv _ _).symm g)
    refine ⟨f, ?_⟩
    rw [← hη i f]
    exact (adj.homEquiv _ _).eq_symm_apply.mp hf
  have : Mono (adj.unit.app T) := by
    refine Preadditive.mono_of_cancel_zero _ fun {Z} g hg => ?_
    have hker : ∀ i (f : P i ⟶ Z), f ≫ g = 0 := fun i f => (h i).1 <| by
      change L.map (f ≫ g) = L.map 0
      apply (adj.homEquiv _ _).injective
      erw [hη, hη]
      rw [Category.assoc]
      erw [hg, comp_zero, zero_comp]
    have : Epi (kernel.ι g) := hP _ fun i f => ⟨kernel.lift g f (hker i f), kernel.lift_ι _ _ _⟩
    rw [← cancel_epi (kernel.ι g), kernel.condition, comp_zero]
  exact isIso_of_mono_of_epi _

namespace Abelian.Ext

variable [Abelian D] [HasExt.{w} C] [HasExt.{w'} D] [EnoughInjectives D]
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits F] [F.Additive]

/-- A class in positive degree on `L T` that vanishes on all `L (P i)` over `T` is the image of a
class on `T` with values in `F M`, as soon as the lower positive degrees vanish on every
`L (P i)`. -/
theorem exists_eq_map_comp_counit
    (hP : ∀ {X Y : C} (g : X ⟶ Y), (∀ i (h : P i ⟶ Y), ∃ l, l ≫ g = h) → Epi g)
    {T : C} {d : ℕ} {M : D} (hM : ∀ i q, q < d → Subsingleton (Ext (L.obj (P i)) M (q + 1)))
    (x : Ext (L.obj T) M (d + 1))
    (hx : ∀ i (f : P i ⟶ T), (mk₀ (L.map f)).comp x (zero_add _) = 0) :
    ∃ b : Ext T (F.obj M) (d + 1),
      x = (b.mapExactFunctor L).comp (mk₀ (adj.counit.app M)) (add_zero _) := by
  induction d generalizing M with
  | zero =>
    let I : InjectivePresentation M := Classical.arbitrary _
    let S₀ := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hS₀ : S₀.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    have : Injective S₀.X₂ := I.injective
    obtain ⟨φ₀, rfl⟩ := covariant_sequence_exact₁ (L.obj T) hS₀ x (eq_zero_of_injective _) rfl
    obtain ⟨φ, rfl⟩ := (mk₀_bijective _ _).2 φ₀
    let φ' := adj.homEquiv _ _ φ
    let s := F.map S₀.g
    have hz : F.map S₀.f ≫ s = 0 := by rw [← F.map_comp, S₀.zero, F.map_zero]
    have : Epi (pullback.fst φ' s) := hP _ fun i f => by
      have h0 : (mk₀ (L.map f ≫ φ)).comp hS₀.extClass (zero_add 1) = 0 := by
        rw [← mk₀_comp_mk₀_assoc]; exact hx i f
      obtain ⟨ℓ₀, hℓ⟩ := covariant_sequence_exact₃ _ hS₀ _ rfl h0
      obtain ⟨ℓ, rfl⟩ := (mk₀_bijective _ _).2 ℓ₀
      rw [mk₀_comp_mk₀] at hℓ
      have hℓ' : ℓ ≫ S₀.g = L.map f ≫ φ := (mk₀_bijective _ _).1 hℓ
      refine ⟨pullback.lift f (adj.homEquiv _ _ ℓ) ?_, pullback.lift_fst _ _ _⟩
      change f ≫ adj.homEquiv _ _ φ = _
      rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_right, hℓ']
    let j : F.obj M ⟶ pullback φ' s := pullback.lift 0 (F.map S₀.f) (by rw [Limits.zero_comp, hz])
    let S' := ShortComplex.mk j (pullback.fst φ' s) (pullback.lift_fst _ _ _)
    have hmono : Mono (F.map S₀.f) := by
      have := hS₀.mono_f
      exact preserves_mono_of_preservesLimit _ _
    have : Mono S'.f := mono_of_mono_fac (pullback.lift_snd _ _ _ : j ≫ _ = F.map S₀.f)
    have hS' : S'.ShortExact :=
      { exact := by
          refine S'.exact_of_f_is_kernel (KernelFork.IsLimit.ofι' _ _ fun {Z} k hk => ?_)
          have hk' : (k ≫ pullback.snd φ' s) ≫ F.map S₀.g = 0 := by
            rw [Category.assoc, ← pullback.condition, ← Category.assoc]
            exact (congrArg (· ≫ φ') hk).trans Limits.zero_comp
          have hlim : IsLimit (KernelFork.ofι (F.map S₀.f) hz) :=
            isLimitForkMapOfIsLimit' F S₀.zero hS₀.fIsKernel
          obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hlim (k ≫ pullback.snd φ' s) hk'
          refine ⟨l, pullback.hom_ext ?_ ?_⟩
          · change (l ≫ j) ≫ pullback.fst φ' s = k ≫ pullback.fst φ' s
            rw [Category.assoc, pullback.lift_fst, Limits.comp_zero]
            exact hk.symm
          · change (l ≫ j) ≫ pullback.snd φ' s = k ≫ pullback.snd φ' s
            rw [Category.assoc, pullback.lift_snd]
            exact hl }
    refine ⟨hS'.extClass, ?_⟩
    let τ : S'.map L ⟶ S₀ :=
      { τ₁ := adj.counit.app M
        τ₂ := (adj.homEquiv _ _).symm (pullback.snd φ' s)
        τ₃ := φ
        comm₁₂ := by
          change adj.counit.app M ≫ S₀.f = L.map j ≫ _
          rw [← adj.homEquiv_naturality_left_symm, pullback.lift_snd, adj.homEquiv_counit]
          exact (adj.counit.naturality S₀.f).symm
        comm₂₃ := by
          change (adj.homEquiv _ _).symm _ ≫ S₀.g = L.map _ ≫ φ
          apply (adj.homEquiv _ _).injective
          rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply,
            adj.homEquiv_naturality_left]
          exact pullback.condition.symm }
    rw [mapExactFunctor_extClass]
    exact (ShortComplex.ShortExact.extClass_naturality (hS'.map_of_exact L) hS₀ τ).symm
  | succ d ih =>
    let I : InjectivePresentation M := Classical.arbitrary _
    let S₀ := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hS₀ : S₀.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    have : Injective S₀.X₂ := I.injective
    obtain ⟨φ, rfl⟩ := covariant_sequence_exact₁ (L.obj T) hS₀ x (eq_zero_of_injective _) rfl
    have hN : ∀ i q, q < d → Subsingleton (Ext (L.obj (P i)) S₀.X₃ (q + 1)) := fun i q hq => by
      have := hM i (q + 1) (by lia)
      refine subsingleton_of_forall_eq 0 fun e => ?_
      obtain ⟨e', rfl⟩ := covariant_sequence_exact₃ _ hS₀ e rfl (Subsingleton.elim _ _)
      rw [eq_zero_of_injective e', zero_comp]
    obtain ⟨b, hb⟩ := ih hN φ fun i f => by
      have h0 : ((mk₀ (L.map f)).comp φ (zero_add _)).comp hS₀.extClass rfl = 0 := by
        rw [comp_assoc (mk₀ (L.map f)) φ hS₀.extClass (zero_add _) rfl (by lia)]
        exact hx i f
      obtain ⟨e', he'⟩ := covariant_sequence_exact₃ _ hS₀ _ rfl h0
      rw [← he', eq_zero_of_injective e', zero_comp]
    have hepi : Epi (F.map S₀.g) := hP _ fun i h => by
      have := hM i 0 (by lia)
      obtain ⟨ℓ₀, hℓ⟩ := covariant_sequence_exact₃ _ hS₀ (mk₀ ((adj.homEquiv _ _).symm h)) rfl
        (Subsingleton.elim _ _)
      obtain ⟨ℓ, rfl⟩ := (mk₀_bijective _ _).2 ℓ₀
      rw [mk₀_comp_mk₀] at hℓ
      refine ⟨adj.homEquiv _ _ ℓ, ?_⟩
      rw [← adj.homEquiv_naturality_right, (mk₀_bijective _ _).1 hℓ, Equiv.apply_symm_apply]
    let S' := S₀.map F
    have : Mono S'.f := by
      have := hS₀.mono_f
      exact preserves_mono_of_preservesLimit _ _
    have hS' : S'.ShortExact :=
      { exact := S'.exact_of_f_is_kernel
          (isLimitForkMapOfIsLimit' F S₀.zero hS₀.fIsKernel)
        epi_g := hepi }
    refine ⟨b.comp hS'.extClass rfl, ?_⟩
    let τ : S'.map L ⟶ S₀ :=
      { τ₁ := adj.counit.app _
        τ₂ := adj.counit.app _
        τ₃ := adj.counit.app _
        comm₁₂ := (adj.counit.naturality S₀.f).symm
        comm₂₃ := (adj.counit.naturality S₀.g).symm }
    have h : (hS'.extClass.mapExactFunctor L).comp (mk₀ (adj.counit.app M)) (add_zero 1) =
        (mk₀ (adj.counit.app S₀.X₃)).comp hS₀.extClass (zero_add 1) := by
      rw [mapExactFunctor_extClass]
      exact ShortComplex.ShortExact.extClass_naturality (hS'.map_of_exact L) hS₀ τ
    refine Eq.trans ?_ (congrArg (fun z : Ext (L.obj T) (L.obj (F.obj M)) (d + 1 + 1) =>
      z.comp (mk₀ (adj.counit.app M)) (add_zero _))
      (mapExactFunctor_comp L b hS'.extClass rfl).symm)
    refine Eq.trans ?_ (comp_assoc_of_third_deg_zero _ _ _ rfl).symm
    refine Eq.trans ?_ (congrArg (fun z => (b.mapExactFunctor L).comp z rfl) h).symm
    refine Eq.trans ?_ (comp_assoc_of_second_deg_zero _ _ _ rfl)
    exact congrArg (fun z => z.comp hS₀.extClass rfl) hb

end Abelian.Ext

end CategoryTheory
