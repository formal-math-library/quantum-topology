import Canon.Algebra.MonoidAlgebra.GroupRing
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Balanced tensor products and exact sequences

The balanced tensor product over a ring that need not commute is functorial and right exact in
both factors, and with a free module in either factor it is a sum of copies of the other one.
So tensoring with a free module keeps injective maps.

## Main results

* `BalancedTensorProduct.map`, `BalancedTensorProduct.exact_map_left`,
  `BalancedTensorProduct.exact_map_right`.
* `BalancedTensorProduct.injective_map_of_free_left`,
  `BalancedTensorProduct.injective_map_of_free_right`.
-/

noncomputable section

open MulOpposite

namespace BalancedTensorProduct

variable {D : Type*} [Ring D] {M M' M'' : Type*} [AddCommGroup M] [Module Dᵐᵒᵖ M]
  [AddCommGroup M'] [Module Dᵐᵒᵖ M'] [AddCommGroup M''] [Module Dᵐᵒᵖ M'']
  {N N' N'' : Type*} [AddCommGroup N] [Module D N] [AddCommGroup N'] [Module D N']
  [AddCommGroup N''] [Module D N'']

variable (D M N) in
/-- The elementary tensors, biadditively. -/
def tmulHom : M →+ N →+ BalancedTensorProduct D M N :=
  AddMonoidHom.mk'
    (fun m => AddMonoidHom.mk' (tmul D m) fun n n' => by simp [tmul, TensorProduct.tmul_add])
    fun m m' => AddMonoidHom.ext fun n => by
      show tmul D (m + m') n = tmul D m n + tmul D m' n
      simp [tmul, TensorProduct.add_tmul]

theorem tmulHom_balanced (m : M) (r : D) (n : N) :
    tmulHom D M N (op r • m) n = tmulHom D M N m (r • n) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(m, r, n), rfl⟩)

@[simp]
theorem lift_tmulHom {P : Type*} [AddCommGroup P] (f : M →+ N →+ P)
    (hf : ∀ m r n, f (op r • m) n = f m (r • n)) (m : M) (n : N) :
    lift f hf (tmulHom D M N m n) = f m n :=
  rfl

/-- Two additive maps agree if they do on elementary tensors. -/
theorem addHom_ext {P : Type*} [AddCommGroup P] {φ ψ : BalancedTensorProduct D M N →+ P}
    (h : ∀ m n, φ (tmulHom D M N m n) = ψ (tmulHom D M N m n)) : φ = ψ := by
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul m n => exact h m n
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

/-- Every element is a sum of elementary tensors. -/
theorem tmul_induction {motive : BalancedTensorProduct D M N → Prop} (zero : motive 0)
    (tmul : ∀ m n, motive (tmulHom D M N m n))
    (add : ∀ a b, motive a → motive b → motive (a + b)) (z : BalancedTensorProduct D M N) :
    motive z := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
  induction z using TensorProduct.induction_on with
  | zero => rwa [map_zero]
  | tmul m n => exact tmul m n
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb

/-- The map of balanced tensor products induced by maps of the factors. -/
def map (φ : M →ₗ[Dᵐᵒᵖ] M') (g : N →ₗ[D] N') :
    BalancedTensorProduct D M N →+ BalancedTensorProduct D M' N' :=
  lift (((tmulHom D M' N').compl₂ g.toAddMonoidHom).comp φ.toAddMonoidHom) fun m r n => by
    simp [φ.map_smul, g.map_smul, tmulHom_balanced]

@[simp]
theorem map_tmulHom (φ : M →ₗ[Dᵐᵒᵖ] M') (g : N →ₗ[D] N') (m : M) (n : N) :
    map φ g (tmulHom D M N m n) = tmulHom D M' N' (φ m) (g n) :=
  rfl

theorem map_map (φ : M →ₗ[Dᵐᵒᵖ] M') (φ' : M' →ₗ[Dᵐᵒᵖ] M'') (g : N →ₗ[D] N') (g' : N' →ₗ[D] N'')
    (z : BalancedTensorProduct D M N) :
    map φ' g' (map φ g z) = map (φ' ∘ₗ φ) (g' ∘ₗ g) z :=
  DFunLike.congr_fun (addHom_ext (φ := (map φ' g').comp (map φ g))
    (ψ := map (φ' ∘ₗ φ) (g' ∘ₗ g)) fun _ _ => rfl) z

theorem map_id (z : BalancedTensorProduct D M N) : map LinearMap.id LinearMap.id z = z :=
  DFunLike.congr_fun (addHom_ext (φ := map LinearMap.id LinearMap.id)
    (ψ := AddMonoidHom.id (BalancedTensorProduct D M N)) fun _ _ => rfl) z

theorem map_surjective {φ : M →ₗ[Dᵐᵒᵖ] M'} {g : N →ₗ[D] N'} (hφ : Function.Surjective φ)
    (hg : Function.Surjective g) : Function.Surjective (map φ g) := fun z => by
  induction z using tmul_induction with
  | zero => exact ⟨0, map_zero _⟩
  | tmul m n =>
    obtain ⟨m, rfl⟩ := hφ m
    obtain ⟨n, rfl⟩ := hg n
    exact ⟨_, map_tmulHom φ g m n⟩
  | add a b ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a + b, map_add _ _ _⟩

/-- The tensor product is right exact in the right factor. -/
theorem exact_map_right {f : N →ₗ[D] N'} {g : N' →ₗ[D] N''} (hfg : Function.Exact f g)
    (hg : Function.Surjective g) :
    Function.Exact (map (LinearMap.id : M →ₗ[Dᵐᵒᵖ] M) f) (map LinearMap.id g) := by
  let S := (map (LinearMap.id : M →ₗ[Dᵐᵒᵖ] M) f).range
  let q := QuotientAddGroup.mk' S
  have key : ∀ (m : M) (a b : N'), g a = g b →
      q (tmulHom D M N' m a) = q (tmulHom D M N' m b) := fun m a b h => by
    obtain ⟨n, hn⟩ := (hfg (a - b)).1 (by rw [map_sub, h, sub_self])
    exact (QuotientAddGroup.eq_iff_sub_mem (N := S)).2
      ⟨tmulHom D M N m n, by simp [hn, map_sub]⟩
  choose s hs using hg
  let back : BalancedTensorProduct D M N'' →+ _ := lift
    (AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (fun n => q (tmulHom D M N' m (s n)))
        fun a b => by rw [← map_add q, ← map_add, key m _ (s a + s b) (by simp [hs])])
      fun a b => AddMonoidHom.ext fun n => by simp)
    fun m r n => by
      simp only [AddMonoidHom.mk'_apply, tmulHom_balanced]
      exact key m _ _ (by simp [hs])
  intro z
  constructor
  · intro hz
    have h : back (map LinearMap.id g z) = q z :=
      DFunLike.congr_fun (addHom_ext (φ := back.comp (map LinearMap.id g)) (ψ := q)
        fun m n => key m _ n (hs (g n))) z
    rw [hz, map_zero] at h
    exact (QuotientAddGroup.eq_zero_iff z).1 h.symm
  · rintro ⟨y, rfl⟩
    rw [map_map]
    exact DFunLike.congr_fun (addHom_ext (φ := map _ _) (ψ := 0) fun m n => by
      simp [hfg.apply_apply_eq_zero]) y

/-- The tensor product is right exact in the left factor. -/
theorem exact_map_left {f : M →ₗ[Dᵐᵒᵖ] M'} {g : M' →ₗ[Dᵐᵒᵖ] M''} (hfg : Function.Exact f g)
    (hg : Function.Surjective g) :
    Function.Exact (map f (LinearMap.id : N →ₗ[D] N)) (map g LinearMap.id) := by
  let S := (map f (LinearMap.id : N →ₗ[D] N)).range
  let q := QuotientAddGroup.mk' S
  have key : ∀ (n : N) (a b : M'), g a = g b →
      q (tmulHom D M' N a n) = q (tmulHom D M' N b n) := fun n a b h => by
    obtain ⟨m, hm⟩ := (hfg (a - b)).1 (by rw [map_sub, h, sub_self])
    exact (QuotientAddGroup.eq_iff_sub_mem (N := S)).2
      ⟨tmulHom D M N m n, by simp [hm, map_sub]⟩
  choose s hs using hg
  let back : BalancedTensorProduct D M'' N →+ _ := lift
    (AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (fun n => q (tmulHom D M' N (s m) n))
        fun a b => by simp)
      fun a b => AddMonoidHom.ext fun n => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
        rw [key n _ (s a + s b) (by simp [hs])]
        simp)
    fun m r n => by
      simp only [AddMonoidHom.mk'_apply, ← tmulHom_balanced]
      exact key n _ _ (by simp [hs])
  intro z
  constructor
  · intro hz
    have h : back (map g LinearMap.id z) = q z :=
      DFunLike.congr_fun (addHom_ext (φ := back.comp (map g LinearMap.id)) (ψ := q)
        fun m n => key n _ m (hs (g m))) z
    rw [hz, map_zero] at h
    exact (QuotientAddGroup.eq_zero_iff z).1 h.symm
  · rintro ⟨y, rfl⟩
    rw [map_map]
    exact DFunLike.congr_fun (addHom_ext (φ := map _ _) (ψ := 0) fun m n => by
      simp [hfg.apply_apply_eq_zero]) y

/-- Balance of Tor in degree one, for a presentation of the left factor: if its relations stay
injective after tensoring with a quotient `N''` and the cover keeps the injection into `N'`, then so
does the left factor. -/
theorem injective_map_of_presentation {f : M →ₗ[Dᵐᵒᵖ] M'} {g : M' →ₗ[Dᵐᵒᵖ] M''}
    (hfg : Function.Exact f g) (hg : Function.Surjective g) {i : N →ₗ[D] N'} {p : N' →ₗ[D] N''}
    (hip : Function.Exact i p) (hp : Function.Surjective p)
    (hcover : Function.Injective (map (LinearMap.id : M' →ₗ[Dᵐᵒᵖ] M') i))
    (hrel : Function.Injective (map f (LinearMap.id : N'' →ₗ[D] N''))) :
    Function.Injective (map (LinearMap.id : M'' →ₗ[Dᵐᵒᵖ] M'') i) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := map_surjective (g := (LinearMap.id : N →ₗ[D] N)) hg Function.surjective_id x
  rw [map_map, LinearMap.id_comp, LinearMap.comp_id] at hx
  obtain ⟨z, hz⟩ := (exact_map_left hfg hg (map LinearMap.id i y)).1
    (by rw [map_map, LinearMap.comp_id, LinearMap.id_comp, hx])
  have hzp : map LinearMap.id p z = 0 := by
    refine hrel ?_
    have h1 := congrArg (map (LinearMap.id : M' →ₗ[Dᵐᵒᵖ] M') p) hz
    rw [(exact_map_right hip hp).apply_apply_eq_zero, map_map, LinearMap.id_comp,
      LinearMap.comp_id] at h1
    rw [map_zero, map_map, LinearMap.comp_id, LinearMap.id_comp, h1]
  obtain ⟨w, rfl⟩ := (exact_map_right hip hp z).1 hzp
  have hy : map f LinearMap.id w = y := hcover <| by
    rw [map_map, ← hz, map_map]
    simp
  rw [← hy]
  exact (exact_map_left hfg hg).apply_apply_eq_zero w

section Free

variable (ι : Type*)

variable (D N) in
/-- A free right module tensored with `N` is the sum of copies of `N`. -/
def freeLeft : BalancedTensorProduct D (ι →₀ Dᵐᵒᵖ) N →+ (ι →₀ N) :=
  lift
    (Finsupp.liftAddHom fun i => AddMonoidHom.mk'
      (fun P : Dᵐᵒᵖ => (Finsupp.singleAddHom i).comp (DistribSMul.toAddMonoidHom N P.unop))
      fun P Q => AddMonoidHom.ext fun n => by simp [add_smul, Finsupp.single_add])
    fun m r n => by
      induction m using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [smul_add, map_add, AddMonoidHom.add_apply, ha, hb]
      | single i P => simp [mul_smul]

theorem freeLeft_injective : Function.Injective (freeLeft D N ι) := by
  let inv : (ι →₀ N) →+ BalancedTensorProduct D (ι →₀ Dᵐᵒᵖ) N :=
    Finsupp.liftAddHom fun i => tmulHom D (ι →₀ Dᵐᵒᵖ) N (Finsupp.single i 1)
  refine Function.LeftInverse.injective (g := inv) fun z => ?_
  refine DFunLike.congr_fun (addHom_ext (φ := inv.comp (freeLeft D N ι))
    (ψ := AddMonoidHom.id _) fun m n => ?_) z
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp_all
  | single i P => simp [inv, freeLeft, ← tmulHom_balanced]

/-- Tensoring with a free right module keeps injective maps. -/
theorem injective_map_of_free_left {g : N →ₗ[D] N'} (hg : Function.Injective g) :
    Function.Injective (map (LinearMap.id : (ι →₀ Dᵐᵒᵖ) →ₗ[Dᵐᵒᵖ] ι →₀ Dᵐᵒᵖ) g) := by
  refine Function.Injective.of_comp (f := freeLeft D N' ι) ?_
  have h : ∀ z, freeLeft D N' ι (map LinearMap.id g z) =
      Finsupp.mapRange.addMonoidHom g.toAddMonoidHom (freeLeft D N ι z) :=
    DFunLike.congr_fun (addHom_ext (φ := (freeLeft D N' ι).comp (map LinearMap.id g))
      (ψ := (Finsupp.mapRange.addMonoidHom g.toAddMonoidHom).comp (freeLeft D N ι)) fun m n => by
      induction m using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp_all [Finsupp.mapRange_add]
      | single i P => simp [freeLeft])
  intro a b hab
  simp only [Function.comp_apply, h] at hab
  exact freeLeft_injective ι (Finsupp.mapRange_injective _ (map_zero _) hg hab)

variable (D M) in
/-- A right module tensored with a free one is a sum of copies of it. -/
def freeRight : BalancedTensorProduct D M (ι →₀ D) →+ (ι →₀ M) :=
  lift
    (AddMonoidHom.mk'
      (fun m => Finsupp.mapRange.addMonoidHom (AddMonoidHom.mk' (fun P : D => op P • m)
        fun P Q => by rw [MulOpposite.op_add, add_smul]))
      fun a b => AddMonoidHom.ext fun c => Finsupp.ext fun i => by simp [smul_add])
    fun m r n => Finsupp.ext fun i => by simp [mul_smul]

theorem freeRight_injective : Function.Injective (freeRight D M ι) := by
  let inv : (ι →₀ M) →+ BalancedTensorProduct D M (ι →₀ D) :=
    Finsupp.liftAddHom fun i => (tmulHom D M (ι →₀ D)).flip (Finsupp.single i 1)
  refine Function.LeftInverse.injective (g := inv) fun z => ?_
  refine DFunLike.congr_fun (addHom_ext (φ := inv.comp (freeRight D M ι))
    (ψ := AddMonoidHom.id _) fun m n => ?_) z
  induction n using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp_all
  | single i P => simp [inv, freeRight, tmulHom_balanced]

/-- Tensoring with a free left module keeps injective maps. -/
theorem injective_map_of_free_right {φ : M →ₗ[Dᵐᵒᵖ] M'} (hφ : Function.Injective φ) :
    Function.Injective (map φ (LinearMap.id : (ι →₀ D) →ₗ[D] ι →₀ D)) := by
  refine Function.Injective.of_comp (f := freeRight D M' ι) ?_
  have h : ∀ z, freeRight D M' ι (map φ LinearMap.id z) =
      Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom (freeRight D M ι z) :=
    DFunLike.congr_fun (addHom_ext (φ := (freeRight D M' ι).comp (map φ LinearMap.id))
      (ψ := (Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom).comp (freeRight D M ι)) fun m n =>
      Finsupp.ext fun i => by simp [freeRight, φ.map_smul])
  intro a b hab
  simp only [Function.comp_apply, h] at hab
  exact freeRight_injective ι (Finsupp.mapRange_injective _ (map_zero _) hφ hab)

end Free

end BalancedTensorProduct
