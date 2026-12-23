/-
The dg symmetric monoidal category of chain complexes.
-/
import Canon.CategoryTheory.Linear.DGSymmetricMonoidal
import Canon.Lemmas.ChainFactorization.DerivedExtension.GradedComplex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The dg category of complexes

The chain complexes of modules over a commutative ring are the objects of a dg symmetric monoidal
category. A morphism is a finite sum of homogeneous linear maps, and all signs are Koszul signs.

* `CategoryTheory.ComplexDG R`: the complexes of `R`-modules, as the objects of this category.
-/

universe w v

noncomputable section

namespace CategoryTheory

open ChainFactorization.DerivedExtension ChainFactorization.DerivedExtension.GComplex
open ChainDGCategory DGSymmetricMonoidalCategory
open scoped TensorProduct

variable {R : Type w} [CommRing R]

namespace ComplexDG

section Complexes

variable (X Y Z : GComplex.{w, v} R)

/-- The linear maps of degree `n`. -/
def homSub (n : ℤ) : Submodule R (X.carrier →ₗ[R] Y.carrier) where
  carrier := {f | ∀ (p : ℤ) (x : X.carrier), x ∈ X.deg p → f x ∈ Y.deg (p + n)}
  add_mem' hf hg p x hx := add_mem (hf p x hx) (hg p x hx)
  zero_mem' _ _ _ := zero_mem _
  smul_mem' c _ hf p x hx := Submodule.smul_mem _ c (hf p x hx)

/-- The finite sums of homogeneous linear maps. -/
def hom : Submodule R (X.carrier →ₗ[R] Y.carrier) := ⨆ n, homSub X Y n

/-- The morphisms of degree `n`. -/
def degree (n : ℤ) : Submodule R (hom X Y) := (homSub X Y n).comap (hom X Y).subtype

variable {X Y Z}

theorem homSub_le_hom (n : ℤ) : homSub X Y n ≤ hom X Y := le_iSup (homSub X Y) n

theorem comp_mem_homSub {m n : ℤ} {f : X.carrier →ₗ[R] Y.carrier} {g : Y.carrier →ₗ[R] Z.carrier}
    (hf : f ∈ homSub X Y m) (hg : g ∈ homSub Y Z n) : g ∘ₗ f ∈ homSub X Z (m + n) :=
  fun p x hx => add_assoc p m n ▸ hg _ _ (hf p x hx)

theorem comp_mem_hom {f : X.carrier →ₗ[R] Y.carrier} {g : Y.carrier →ₗ[R] Z.carrier}
    (hf : f ∈ hom X Y) (hg : g ∈ hom Y Z) : g ∘ₗ f ∈ hom X Z := by
  induction hf using Submodule.iSup_induction' with
  | mem m f hf =>
    induction hg using Submodule.iSup_induction' with
    | mem n g hg => exact homSub_le_hom _ (comp_mem_homSub hf hg)
    | zero => simp
    | add g g' _ _ h h' => rw [LinearMap.add_comp]; exact add_mem h h'
  | zero => simp
  | add f f' _ _ h h' => rw [LinearMap.comp_add]; exact add_mem h h'

theorem id_mem_homSub : LinearMap.id ∈ homSub X X 0 := fun p x hx => by rwa [add_zero]

/-- A homogeneous map commutes with the signs of the degrees up to the sign of its degree. -/
theorem sign_comp_sign {n : ℤ} {f : X.carrier →ₗ[R] Y.carrier} (hf : f ∈ homSub X Y n)
    (x : X.carrier) : Y.sign (f (X.sign x)) = koszul R n • f x := by
  revert x
  refine X.induction (by simp) (fun {p x} hx => ?_) (fun x y hx hy => by simp [hx, hy])
  rw [X.sign_apply hx, map_smul, map_smul, Y.sign_apply (hf p x hx), smul_smul, koszul_add,
    ← mul_assoc, koszul_self, one_mul]

/-- The differential `f ↦ d f - (-1)^|f| f d`. -/
def diff : (X.carrier →ₗ[R] Y.carrier) →ₗ[R] (X.carrier →ₗ[R] Y.carrier) where
  toFun f := Y.d ∘ₗ f - Y.sign ∘ₗ f ∘ₗ X.sign ∘ₗ X.d
  map_add' f g := by
    ext x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_add]
    abel
  map_smul' c f := by
    ext x
    simp [smul_sub]

theorem diff_apply {n : ℤ} {f : X.carrier →ₗ[R] Y.carrier} (hf : f ∈ homSub X Y n)
    (x : X.carrier) : diff f x = Y.d (f x) - koszul R n • f (X.d x) := by
  simp [diff, sign_comp_sign hf]

theorem diff_mem {n : ℤ} {f : X.carrier →ₗ[R] Y.carrier} (hf : f ∈ homSub X Y n) :
    diff f ∈ homSub X Y (n - 1) := fun p x hx => by
  rw [diff_apply hf]
  refine sub_mem ?_ (Submodule.smul_mem _ _ ?_)
  · exact add_sub_assoc p n 1 ▸ Y.d_mem (hf p x hx)
  · have := hf _ _ (X.d_mem hx)
    rwa [show p - 1 + n = p + (n - 1) by ring] at this

theorem diff_mem_hom {f : X.carrier →ₗ[R] Y.carrier} (hf : f ∈ hom X Y) : diff f ∈ hom X Y := by
  induction hf using Submodule.iSup_induction' with
  | mem n f hf => exact homSub_le_hom _ (diff_mem hf)
  | zero => simp
  | add f g _ _ h h' => rw [map_add]; exact add_mem h h'

theorem diff_diff {f : X.carrier →ₗ[R] Y.carrier} (hf : f ∈ hom X Y) : diff (diff f) = 0 := by
  induction hf using Submodule.iSup_induction' with
  | mem n f hf =>
    refine LinearMap.ext fun x => ?_
    rw [diff_apply (diff_mem hf), diff_apply hf, diff_apply hf, map_sub, Y.d_d, map_smul, X.d_d,
      map_zero, smul_zero, sub_zero, zero_sub, sub_eq_add_neg n, koszul_add]
    simp [koszul]
  | zero => simp
  | add f g _ _ h h' => rw [map_add, map_add, h, h', add_zero]

theorem diff_comp {n : ℤ} {f : X.carrier →ₗ[R] Y.carrier} {g : Y.carrier →ₗ[R] Z.carrier}
    (hf : f ∈ hom X Y) (hg : g ∈ homSub Y Z n) :
    diff (g ∘ₗ f) = diff g ∘ₗ f + koszul R n • (g ∘ₗ diff f) := by
  induction hf using Submodule.iSup_induction' with
  | mem m f hf =>
    refine LinearMap.ext fun x => ?_
    simp only [diff_apply (comp_mem_homSub hf hg), LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.smul_apply, diff_apply hg, diff_apply hf, map_sub, map_smul, smul_sub, smul_smul,
      add_comm m n, koszul_add]
    abel
  | zero => simp
  | add f f' _ _ h h' =>
    rw [LinearMap.comp_add, map_add, h, h', map_add, LinearMap.comp_add, LinearMap.comp_add,
      smul_add]
    abel

theorem isInternal_degree : DirectSum.IsInternal (degree X Y) := by
  let := Y.decomposition
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_) ?_
  · refine Submodule.disjoint_def.2 fun f hf hf' => Subtype.ext (X.hom_ext fun p x hx => ?_)
    have key : ∀ g ∈ ⨆ (j : ℤ) (_ : j ≠ n), degree X Y j,
        (DirectSum.decompose Y.deg (g.1 x) (p + n) : Y.carrier) = 0 := by
      intro g hg
      induction hg using Submodule.iSup_induction' with
      | mem j g hg =>
        by_cases h : j = n
        · simp only [h, ne_eq, not_true_eq_false, iSup_false, Submodule.mem_bot] at hg
          simp [hg]
        · simp only [ne_eq, h, not_false_eq_true, iSup_pos] at hg
          exact DirectSum.decompose_of_mem_ne Y.deg (hg p x hx) fun h' => h (by omega)
      | zero => simp
      | add g g' _ _ h h' => simp [h, h']
    exact (DirectSum.decompose_of_mem_same Y.deg (hf p x hx)).symm.trans (key f hf')
  · refine Submodule.map_injective_of_injective (hom X Y).subtype_injective ?_
    rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
    exact iSup_congr fun n => Submodule.map_comap_eq_self (by
      rw [Submodule.range_subtype]; exact homSub_le_hom n)

end Complexes

end ComplexDG

variable (R) in
/-- The chain complexes of `R`-modules, as the objects of a dg category. -/
structure ComplexDG where
  /-- The complex. -/
  toGComplex : GComplex.{w, v} R

namespace ComplexDG

instance : Category.{v} (ComplexDG.{w, v} R) where
  Hom X Y := hom X.toGComplex Y.toGComplex
  id _ := ⟨LinearMap.id, homSub_le_hom 0 id_mem_homSub⟩
  comp f g := ⟨g.1 ∘ₗ f.1, comp_mem_hom f.2 g.2⟩

instance : Preadditive (ComplexDG.{w, v} R) where
  homGroup X Y := inferInstanceAs (AddCommGroup (hom X.toGComplex Y.toGComplex))
  add_comp _ _ _ f f' g := Subtype.ext (LinearMap.comp_add f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (LinearMap.add_comp f.1 g'.1 g.1)

instance : Linear R (ComplexDG.{w, v} R) where
  homModule X Y := inferInstanceAs (Module R (hom X.toGComplex Y.toGComplex))
  smul_comp _ _ _ c f g := Subtype.ext (LinearMap.comp_smul g.1 c f.1)
  comp_smul _ _ _ _ _ _ := rfl

instance : ChainDGCategory R (ComplexDG.{w, v} R) where
  homDeg X Y := degree X.toGComplex Y.toGComplex
  decomposition _ _ := isInternal_degree.chooseDecomposition
  d _ _ :=
    { toFun := fun f => ⟨diff f.1, diff_mem_hom f.2⟩
      map_add' := fun f g => Subtype.ext (map_add diff f.1 g.1)
      map_smul' := fun c f => Subtype.ext (map_smul diff c f.1) }
  d_mem := diff_mem
  d_d f := Subtype.ext (diff_diff f.2)
  id_mem _ := id_mem_homSub
  comp_mem := comp_mem_homSub
  d_comp f _ hg := Subtype.ext ((diff_comp f.2 hg).trans (by
    rw [← negOnePow_smul]
    rfl))

section Tensor

variable {X X' X'' Y Y' Y'' Z Z' : GComplex.{w, v} R}

/-- The sign of a degree depends on its parity. -/
theorem koszul_eq {m n : ℤ} (h : Even (m - n)) : koszul R m = koszul R n :=
  congrArg (fun u : ℤˣ => ((u : ℤ) : R)) ((Int.negOnePow_eq_iff m n).2 h)

variable (X) in
/-- The projection to the even degrees. -/
def evenPart : X.carrier →ₗ[R] X.carrier := X.scale fun n => if Even n then 1 else 0

variable (X) in
/-- The projection to the odd degrees. -/
def oddPart : X.carrier →ₗ[R] X.carrier := X.scale fun n => if Even n then 0 else 1

/-- Linear maps on a tensor product agree if they agree on `x ⊗ y` for homogeneous `x`. -/
theorem tensor_ext {N : Type*} [AddCommMonoid N] [Module R N]
    {F G : X.carrier ⊗[R] Y.carrier →ₗ[R] N}
    (h : ∀ (p : ℤ) (x : X.carrier), x ∈ X.deg p → ∀ y, F (x ⊗ₜ y) = G (x ⊗ₜ y)) : F = G :=
  TensorProduct.ext (X.hom_ext fun p x hx => LinearMap.ext fun y => h p x hx y)

/-- A linear map on a tensor product has degree `n` if it raises the degree of `x ⊗ y` by `n`. -/
theorem mem_homSub_tensor {n : ℤ} {F : (X.tensor Y).carrier →ₗ[R] Z.carrier}
    (h : ∀ (p q : ℤ) (x : X.carrier) (y : Y.carrier), x ∈ X.deg p → y ∈ Y.deg q →
      F (x ⊗ₜ[R] y) ∈ Z.deg (p + q + n)) : F ∈ homSub (X.tensor Y) Z n := fun m t ht => by
  refine (iSup_le fun p => Submodule.map₂_le.2 fun x hx y hy => ?_ :
    tensorDeg X Y m ≤ (Z.deg (m + n)).comap F) ht
  have := h p (m - p) x y hx hy
  rwa [add_sub_cancel] at this

/-- The tensor product of two maps: `(f ⊗ g) (x ⊗ y) = (-1) ^ (|g| |x|) f x ⊗ g y`. -/
def tensorMap : (X.carrier →ₗ[R] X'.carrier) →ₗ[R] (Y.carrier →ₗ[R] Y'.carrier) →ₗ[R]
    ((X.tensor Y).carrier →ₗ[R] (X'.tensor Y').carrier) :=
  LinearMap.mk₂ R (fun f g => TensorProduct.map (f ∘ₗ evenPart X) g +
      TensorProduct.map (f ∘ₗ oddPart X) (Y'.sign ∘ₗ g ∘ₗ Y.sign))
    (fun f f' g => by
      simp only [LinearMap.add_comp, TensorProduct.map_add_left]
      abel)
    (fun c f g => by simp only [LinearMap.smul_comp, TensorProduct.map_smul_left, smul_add])
    (fun f g g' => by
      simp only [LinearMap.add_comp, LinearMap.comp_add, TensorProduct.map_add_right]
      abel)
    (fun c f g => by
      simp only [LinearMap.smul_comp, LinearMap.comp_smul, TensorProduct.map_smul_right, smul_add])

theorem tensorMap_tmul (f : X.carrier →ₗ[R] X'.carrier) {q : ℤ} {g : Y.carrier →ₗ[R] Y'.carrier}
    (hg : g ∈ homSub Y Y' q) {p : ℤ} {x : X.carrier} (hx : x ∈ X.deg p) (y : Y.carrier) :
    tensorMap f g (x ⊗ₜ[R] y) = koszul R (q * p) • (f x ⊗ₜ[R] g y) := by
  show TensorProduct.map (f ∘ₗ evenPart X) g (x ⊗ₜ[R] y) +
    TensorProduct.map (f ∘ₗ oddPart X) (Y'.sign ∘ₗ g ∘ₗ Y.sign) (x ⊗ₜ[R] y) = _
  simp only [TensorProduct.map_tmul, LinearMap.comp_apply, evenPart, oddPart, X.scale_apply _ hx,
    sign_comp_sign hg]
  by_cases hp : Even p
  · rw [koszul_eq (m := q * p) (n := 0) (by rw [sub_zero]; exact hp.mul_left q)]
    simp [hp]
  · rw [koszul_eq (m := q * p) (n := q) (by
      obtain ⟨k, hk⟩ := Int.not_even_iff_odd.1 hp
      exact ⟨q * k, by rw [hk]; ring⟩)]
    simp [hp, TensorProduct.tmul_smul]

/-- Without a sign for maps `g` of degree `0`. -/
theorem tensorMap_of_mem_zero (f : X.carrier →ₗ[R] X'.carrier) {g : Y.carrier →ₗ[R] Y'.carrier}
    (hg : g ∈ homSub Y Y' 0) : tensorMap f g = TensorProduct.map f g :=
  tensor_ext fun p x hx y => by
    rw [tensorMap_tmul f hg hx, zero_mul]
    simp [koszul]

theorem tensorMap_mem {m n : ℤ} {f : X.carrier →ₗ[R] X'.carrier} {g : Y.carrier →ₗ[R] Y'.carrier}
    (hf : f ∈ homSub X X' m) (hg : g ∈ homSub Y Y' n) :
    tensorMap f g ∈ homSub (X.tensor Y) (X'.tensor Y') (m + n) :=
  mem_homSub_tensor fun p q x y hx hy => by
    rw [tensorMap_tmul f hg hx]
    exact Submodule.smul_mem _ _ (tmul_mem X' Y' (hf p x hx) (hg q y hy) (by ring))

theorem tensorMap_mem_hom {f : X.carrier →ₗ[R] X'.carrier} {g : Y.carrier →ₗ[R] Y'.carrier}
    (hf : f ∈ hom X X') (hg : g ∈ hom Y Y') :
    tensorMap f g ∈ hom (X.tensor Y) (X'.tensor Y') := by
  induction hf using Submodule.iSup_induction' with
  | mem m f hf =>
    induction hg using Submodule.iSup_induction' with
    | mem n g hg => exact homSub_le_hom _ (tensorMap_mem hf hg)
    | zero => rw [map_zero]; exact zero_mem _
    | add g g' _ _ h h' => rw [map_add]; exact add_mem h h'
  | zero => rw [map_zero]; exact zero_mem _
  | add f f' _ _ h h' => rw [map_add]; exact add_mem h h'

theorem diff_tensorMap {m : ℤ} {f : X.carrier →ₗ[R] X'.carrier} {g : Y.carrier →ₗ[R] Y'.carrier}
    (hf : f ∈ homSub X X' m) (hg : g ∈ hom Y Y') :
    diff (tensorMap f g) = tensorMap (diff f) g + koszul R m • tensorMap f (diff g) := by
  induction hg using Submodule.iSup_induction' with
  | mem n g hg =>
    refine tensor_ext fun p x hx y => ?_
    have h₁ : koszul R (n * (p - 1)) = koszul R (n * p) * koszul R n := by
      rw [← koszul_add]
      exact koszul_eq ⟨-n, by ring⟩
    have h₂ : koszul R ((n - 1) * p) = koszul R (n * p) * koszul R p := by
      rw [← koszul_add]
      exact koszul_eq ⟨-p, by ring⟩
    have hd : tensorMap f g (tensorDiff X Y (x ⊗ₜ[R] y)) =
        (koszul R (n * p) * koszul R n) • (f (X.d x) ⊗ₜ[R] g y) +
          (koszul R p * koszul R (n * p)) • (f x ⊗ₜ[R] g (Y.d y)) := by
      rw [tensorDiff_tmul X Y hx, map_add, map_smul, tensorMap_tmul f hg (X.d_mem hx),
        tensorMap_tmul f hg hx, smul_smul, h₁]
    have hd' : tensorDiff X' Y' (tensorMap f g (x ⊗ₜ[R] y)) = koszul R (n * p) •
        (X'.d (f x) ⊗ₜ[R] g y + (koszul R p * koszul R m) • (f x ⊗ₜ[R] Y'.d (g y))) := by
      rw [tensorMap_tmul f hg hx, map_smul, tensorDiff_tmul X' Y' (hf p x hx), koszul_add]
    have hr : tensorMap (diff f) g (x ⊗ₜ[R] y) = koszul R (n * p) •
        ((X'.d (f x) - koszul R m • f (X.d x)) ⊗ₜ[R] g y) := by
      rw [tensorMap_tmul _ hg hx, diff_apply hf]
    have hs : tensorMap f (diff g) (x ⊗ₜ[R] y) = (koszul R (n * p) * koszul R p) •
        (f x ⊗ₜ[R] (Y'.d (g y) - koszul R n • g (Y.d y))) := by
      rw [tensorMap_tmul f (diff_mem hg) hx, diff_apply hg, h₂]
    rw [diff_apply (tensorMap_mem hf hg), LinearMap.add_apply, LinearMap.smul_apply, hr, hs,
      koszul_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul']
    refine (congrArg₂ (fun a b => a - (koszul R m * koszul R n) • b) hd' hd).trans ?_
    have hn := koszul_self (R := R) n
    linear_combination (norm := module)
      (-(koszul R m * koszul R (n * p)) * hn) • (f (X.d x) ⊗ₜ[R] g y)
  | zero => simp
  | add g g' _ _ h h' =>
    rw [map_add, map_add, h, h', map_add, map_add, map_add, smul_add]
    abel

theorem tensorMap_id : tensorMap (LinearMap.id (M := X.carrier)) (LinearMap.id (M := Y.carrier)) =
    LinearMap.id := by
  rw [tensorMap_of_mem_zero _ id_mem_homSub]
  exact TensorProduct.map_id

theorem tensorMap_comp {m n : ℤ} {f : X.carrier →ₗ[R] X'.carrier}
    (f' : X'.carrier →ₗ[R] X''.carrier) {g : Y.carrier →ₗ[R] Y'.carrier}
    {g' : Y'.carrier →ₗ[R] Y''.carrier} (hf : f ∈ homSub X X' m) (hg : g ∈ hom Y Y')
    (hg' : g' ∈ homSub Y' Y'' n) :
    tensorMap f' g' ∘ₗ tensorMap f g = koszul R (m * n) • tensorMap (f' ∘ₗ f) (g' ∘ₗ g) := by
  induction hg using Submodule.iSup_induction' with
  | mem q g hg =>
    refine tensor_ext fun p x hx y => ?_
    rw [LinearMap.comp_apply, tensorMap_tmul f hg hx, map_smul, tensorMap_tmul f' hg' (hf p x hx),
      LinearMap.smul_apply, tensorMap_tmul _ (comp_mem_homSub hg hg') hx, smul_smul, smul_smul,
      ← koszul_add, ← koszul_add]
    exact congrArg (fun c => c • (f' (f x) ⊗ₜ[R] g' (g y))) (koszul_eq ⟨0, by ring⟩)
  | zero => simp
  | add g g' _ _ h h' => rw [map_add, LinearMap.comp_add, h, h', LinearMap.comp_add, map_add,
      smul_add]

variable (X Y) in
/-- The exchange of two factors: `x ⊗ y ↦ (-1) ^ (|x| |y|) y ⊗ x`. -/
def exchange : (X.tensor Y).carrier →ₗ[R] (Y.tensor X).carrier :=
  (TensorProduct.comm R X.carrier Y.carrier).toLinearMap ∘ₗ
    (TensorProduct.map (evenPart X) LinearMap.id + TensorProduct.map (oddPart X) Y.sign)

theorem exchange_tmul {p q : ℤ} {x : X.carrier} {y : Y.carrier} (hx : x ∈ X.deg p)
    (hy : y ∈ Y.deg q) : exchange X Y (x ⊗ₜ[R] y) = koszul R (p * q) • (y ⊗ₜ[R] x) := by
  show TensorProduct.comm R X.carrier Y.carrier
    (TensorProduct.map (evenPart X) LinearMap.id (x ⊗ₜ[R] y) +
      TensorProduct.map (oddPart X) Y.sign (x ⊗ₜ[R] y)) = _
  simp only [TensorProduct.map_tmul, evenPart, oddPart, X.scale_apply _ hx, Y.sign_apply hy]
  by_cases hp : Even p
  · rw [koszul_eq (m := p * q) (n := 0) (by rw [sub_zero]; exact hp.mul_right q)]
    simp [hp]
  · rw [koszul_eq (m := p * q) (n := q) (by
      obtain ⟨k, hk⟩ := Int.not_even_iff_odd.1 hp
      exact ⟨k * q, by rw [hk]; ring⟩)]
    simp [hp, TensorProduct.tmul_smul]

theorem exchange_mem : exchange X Y ∈ homSub (X.tensor Y) (Y.tensor X) 0 :=
  mem_homSub_tensor fun p q x y hx hy => by
    rw [exchange_tmul hx hy]
    exact Submodule.smul_mem _ _ (tmul_mem Y X hy hx (by ring))

theorem exchange_exchange : exchange Y X ∘ₗ exchange X Y = LinearMap.id :=
  TensorProduct.ext (X.hom_ext fun p x hx => Y.hom_ext fun q y hy => by
    show exchange Y X (exchange X Y (x ⊗ₜ[R] y)) = x ⊗ₜ[R] y
    rw [exchange_tmul hx hy, map_smul, exchange_tmul hy hx, smul_smul, mul_comm q p, koszul_self,
      one_smul])

/-- A map of degree `0` is a cycle if it commutes with the differentials. -/
theorem diff_eq_zero {f : X.carrier →ₗ[R] Y.carrier} (hf : f ∈ homSub X Y 0)
    (h : Y.d ∘ₗ f = f ∘ₗ X.d) : diff f = 0 := LinearMap.ext fun x => by
  rw [diff_apply hf, show Y.d (f x) = f (X.d x) from LinearMap.congr_fun h x]
  simp [koszul]

theorem diff_exchange : diff (exchange X Y) = 0 :=
  diff_eq_zero exchange_mem (TensorProduct.ext (X.hom_ext fun p x hx => Y.hom_ext fun q y hy => by
    show tensorDiff Y X (exchange X Y (x ⊗ₜ[R] y)) = exchange X Y (tensorDiff X Y (x ⊗ₜ[R] y))
    rw [exchange_tmul hx hy, map_smul, tensorDiff_tmul Y X hy, tensorDiff_tmul X Y hx, map_add,
      map_smul, exchange_tmul (X.d_mem hx) hy, exchange_tmul hx (Y.d_mem hy), smul_add, smul_smul,
      smul_smul, ← koszul_add, ← koszul_add, koszul_eq (R := R) (m := p * q + q)
      (n := (p - 1) * q) ⟨q, by ring⟩, koszul_eq (R := R) (m := p + p * (q - 1)) (n := p * q)
      ⟨0, by ring⟩]
    exact add_comm _ _))

theorem exchange_natural {m n : ℤ} {f : X.carrier →ₗ[R] X'.carrier}
    {g : Y.carrier →ₗ[R] Y'.carrier} (hf : f ∈ homSub X X' m) (hg : g ∈ homSub Y Y' n) :
    exchange X' Y' ∘ₗ tensorMap f g = koszul R (m * n) • (tensorMap g f ∘ₗ exchange X Y) :=
  TensorProduct.ext (X.hom_ext fun p x hx => Y.hom_ext fun q y hy => by
    show exchange X' Y' (tensorMap f g (x ⊗ₜ[R] y)) =
      koszul R (m * n) • tensorMap g f (exchange X Y (x ⊗ₜ[R] y))
    rw [tensorMap_tmul f hg hx, map_smul, exchange_tmul (hf p x hx) (hg q y hy),
      exchange_tmul hx hy, map_smul, tensorMap_tmul g hf hy, smul_smul, smul_smul, smul_smul,
      ← koszul_add, ← koszul_add, ← koszul_add]
    exact congrArg (fun c => c • (g y ⊗ₜ[R] f x)) (koszul_eq ⟨n * p, by ring⟩))

variable (X Y Z) in
/-- The associator `(x ⊗ y) ⊗ z ↦ x ⊗ (y ⊗ z)`. -/
def assoc : ((X.tensor Y).tensor Z).carrier ≃ₗ[R] (X.tensor (Y.tensor Z)).carrier :=
  TensorProduct.assoc R X.carrier Y.carrier Z.carrier

theorem assoc_tmul (x : X.carrier) (y : Y.carrier) (z : Z.carrier) :
    assoc X Y Z ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = x ⊗ₜ[R] (y ⊗ₜ[R] z) := rfl

/-- Linear maps on a triple tensor product agree if they agree on products of homogeneous
elements. -/
theorem tensor_ext₃ {N : Type*} [AddCommMonoid N] [Module R N]
    {F G : (X.carrier ⊗[R] Y.carrier) ⊗[R] Z.carrier →ₗ[R] N}
    (h : ∀ (p q : ℤ) (x : X.carrier) (y : Y.carrier), x ∈ X.deg p → y ∈ Y.deg q → ∀ z,
      F ((x ⊗ₜ y) ⊗ₜ z) = G ((x ⊗ₜ y) ⊗ₜ z)) : F = G :=
  TensorProduct.ext (TensorProduct.ext (X.hom_ext fun p x hx => Y.hom_ext fun q y hy =>
    LinearMap.ext fun z => h p q x y hx hy z))

theorem assoc_mem : (assoc X Y Z).toLinearMap ∈ homSub ((X.tensor Y).tensor Z)
    (X.tensor (Y.tensor Z)) 0 := fun m t ht => by
  rw [add_zero]
  refine (iSup_le fun p => Submodule.map₂_le.2 fun t ht z hz => ?_ :
    tensorDeg (X.tensor Y) Z m ≤ ((X.tensor (Y.tensor Z)).deg m).comap (assoc X Y Z).toLinearMap) ht
  refine (iSup_le fun q => Submodule.map₂_le.2 fun x hx y hy => ?_ : tensorDeg X Y p ≤
    ((X.tensor (Y.tensor Z)).deg m).comap ((assoc X Y Z).toLinearMap ∘ₗ
      (TensorProduct.mk R (X.carrier ⊗[R] Y.carrier) Z.carrier).flip z)) ht
  exact tmul_mem X (Y.tensor Z) hx (tmul_mem Y Z hy hz rfl) (by ring)

theorem assoc_symm_mem : (assoc X Y Z).symm.toLinearMap ∈ homSub (X.tensor (Y.tensor Z))
    ((X.tensor Y).tensor Z) 0 := fun m t ht => by
  rw [add_zero]
  refine (iSup_le fun p => Submodule.map₂_le.2 fun x hx t ht => ?_ :
    tensorDeg X (Y.tensor Z) m ≤
      (((X.tensor Y).tensor Z).deg m).comap (assoc X Y Z).symm.toLinearMap) ht
  refine (iSup_le fun q => Submodule.map₂_le.2 fun y hy z hz => ?_ : tensorDeg Y Z (m - p) ≤
    (((X.tensor Y).tensor Z).deg m).comap ((assoc X Y Z).symm.toLinearMap ∘ₗ
      TensorProduct.mk R X.carrier (Y.carrier ⊗[R] Z.carrier) x)) ht
  exact tmul_mem (X.tensor Y) Z (tmul_mem X Y hx hy rfl) hz (by ring)

theorem diff_assoc : diff (assoc X Y Z).toLinearMap = 0 :=
  diff_eq_zero assoc_mem (tensor_ext₃ fun p q x y hx hy z => by
    show tensorDiff X (Y.tensor Z) (x ⊗ₜ[R] (y ⊗ₜ[R] z)) =
      assoc X Y Z (tensorDiff (X.tensor Y) Z ((x ⊗ₜ[R] y) ⊗ₜ[R] z))
    rw [tensorDiff_tmul X (Y.tensor Z) hx, tensorDiff_tmul (X.tensor Y) Z (tmul_mem X Y hx hy rfl)]
    show X.d x ⊗ₜ[R] (y ⊗ₜ[R] z) + koszul R p • (x ⊗ₜ[R] tensorDiff Y Z (y ⊗ₜ[R] z)) =
      assoc X Y Z (tensorDiff X Y (x ⊗ₜ[R] y) ⊗ₜ[R] z +
        koszul R (p + q) • ((x ⊗ₜ[R] y) ⊗ₜ[R] Z.d z))
    rw [tensorDiff_tmul X Y hx, tensorDiff_tmul Y Z hy, TensorProduct.add_tmul, map_add, map_add,
      map_smul, TensorProduct.tmul_add, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      map_smul, koszul_add, smul_add, smul_smul, add_assoc]
    rfl)

theorem assoc_natural (f : X.carrier →ₗ[R] X'.carrier) {g : Y.carrier →ₗ[R] Y'.carrier}
    {h : Z.carrier →ₗ[R] Z'.carrier} (hg : g ∈ hom Y Y') (hh : h ∈ hom Z Z') :
    (assoc X' Y' Z').toLinearMap ∘ₗ tensorMap (X := X.tensor Y) (X' := X'.tensor Y')
        (tensorMap f g) h =
      tensorMap (Y := Y.tensor Z) (Y' := Y'.tensor Z') f (tensorMap g h) ∘ₗ
        (assoc X Y Z).toLinearMap := by
  induction hg using Submodule.iSup_induction' with
  | mem m g hg =>
    induction hh using Submodule.iSup_induction' with
    | mem n h hh =>
      refine tensor_ext₃ fun p q x y hx hy z => ?_
      show assoc X' Y' Z' (tensorMap (X := X.tensor Y) (X' := X'.tensor Y') (tensorMap f g) h
        ((x ⊗ₜ[R] y) ⊗ₜ[R] z)) = tensorMap (Y := Y.tensor Z) (Y' := Y'.tensor Z') f (tensorMap g h)
          (x ⊗ₜ[R] (y ⊗ₜ[R] z))
      rw [tensorMap_tmul (X := X.tensor Y) (X' := X'.tensor Y') _ hh (tmul_mem X Y hx hy rfl),
        tensorMap_tmul (Y := Y.tensor Z) (Y' := Y'.tensor Z') f (tensorMap_mem hg hh) hx,
        tensorMap_tmul f hg hx, tensorMap_tmul g hh hy, map_smul, TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul', map_smul, smul_smul, smul_smul, ← koszul_add, ← koszul_add]
      exact congrArg (fun c => c • (f x ⊗ₜ[R] (g y ⊗ₜ[R] h z))) (koszul_eq ⟨0, by ring⟩)
    | zero => simp
    | add h h' _ _ e e' => rw [map_add, LinearMap.comp_add, e, e', map_add, map_add,
        LinearMap.add_comp]
  | zero => simp
  | add g g' _ _ e e' => rw [map_add, map_add, LinearMap.add_apply, LinearMap.comp_add, e, e',
      map_add, LinearMap.add_apply, map_add, LinearMap.add_comp]

theorem pentagon_eq (W X Y Z : GComplex.{w, v} R) :
    tensorMap (LinearMap.id (M := W.carrier)) (Y := (X.tensor Y).tensor Z)
        (Y' := X.tensor (Y.tensor Z)) (assoc X Y Z).toLinearMap ∘ₗ
      (assoc W (X.tensor Y) Z).toLinearMap ∘ₗ
        tensorMap (X := (W.tensor X).tensor Y) (X' := W.tensor (X.tensor Y))
          (assoc W X Y).toLinearMap (LinearMap.id (M := Z.carrier)) =
      (assoc W X (Y.tensor Z)).toLinearMap ∘ₗ (assoc (W.tensor X) Y Z).toLinearMap := by
  rw [tensorMap_of_mem_zero _ assoc_mem, tensorMap_of_mem_zero _ id_mem_homSub]
  exact TensorProduct.ext_fourfold fun w x y z => rfl

theorem hexagon_eq (X Y Z : GComplex.{w, v} R) :
    (assoc Y Z X).toLinearMap ∘ₗ exchange X (Y.tensor Z) ∘ₗ (assoc X Y Z).toLinearMap =
      tensorMap (LinearMap.id (M := Y.carrier)) (Y := X.tensor Z) (Y' := Z.tensor X)
          (exchange X Z) ∘ₗ (assoc Y X Z).toLinearMap ∘ₗ
        tensorMap (X := X.tensor Y) (X' := Y.tensor X) (exchange X Y)
          (LinearMap.id (M := Z.carrier)) := by
  rw [tensorMap_of_mem_zero _ exchange_mem, tensorMap_of_mem_zero _ id_mem_homSub]
  refine TensorProduct.ext (TensorProduct.ext (X.hom_ext fun p x hx => Y.hom_ext fun q y hy =>
    Z.hom_ext fun r z hz => ?_))
  show assoc Y Z X (exchange X (Y.tensor Z) (x ⊗ₜ[R] (y ⊗ₜ[R] z))) =
    TensorProduct.map LinearMap.id (exchange X Z) (assoc Y X Z (exchange X Y (x ⊗ₜ[R] y) ⊗ₜ[R] z))
  rw [exchange_tmul (Y := Y.tensor Z) hx (tmul_mem Y Z hy hz rfl), exchange_tmul hx hy, map_smul,
    ← TensorProduct.smul_tmul', map_smul, map_smul, assoc_tmul, assoc_tmul, TensorProduct.map_tmul,
    exchange_tmul hx hz, TensorProduct.tmul_smul, smul_smul, ← koszul_add, mul_add]
  rfl

end Tensor

/-- Linear equivalences of degree `0` in both directions are isomorphisms. -/
def isoOfLinearEquiv {X Y : ComplexDG.{w, v} R}
    (e : X.toGComplex.carrier ≃ₗ[R] Y.toGComplex.carrier)
    (h : e.toLinearMap ∈ homSub X.toGComplex Y.toGComplex 0)
    (h' : e.symm.toLinearMap ∈ homSub Y.toGComplex X.toGComplex 0) : X ≅ Y where
  hom := ⟨e.toLinearMap, homSub_le_hom 0 h⟩
  inv := ⟨e.symm.toLinearMap, homSub_le_hom 0 h'⟩
  hom_inv_id := Subtype.ext (LinearMap.ext e.symm_apply_apply)
  inv_hom_id := Subtype.ext (LinearMap.ext e.apply_symm_apply)

instance : DGSymmetricMonoidalCategory R (ComplexDG.{w, v} R) where
  tensorObj X Y := ⟨X.toGComplex.tensor Y.toGComplex⟩
  tensorHom {X X' Y Y'} := LinearMap.mk₂ R
    (fun f g => ⟨tensorMap f.1 g.1, tensorMap_mem_hom f.2 g.2⟩)
    (fun f f' g => Subtype.ext (by
      show tensorMap (f.1 + f'.1) g.1 = tensorMap f.1 g.1 + tensorMap f'.1 g.1
      rw [map_add, LinearMap.add_apply]))
    (fun c f g => Subtype.ext (by
      show tensorMap (c • f.1) g.1 = c • tensorMap f.1 g.1
      rw [map_smul, LinearMap.smul_apply]))
    (fun f g g' => Subtype.ext (map_add (tensorMap f.1) g.1 g'.1))
    (fun c f g => Subtype.ext (map_smul (tensorMap f.1) c g.1))
  tensorHom_mem hf hg := tensorMap_mem hf hg
  d_tensorHom g hf := by
    rw [negOnePow_smul (R := R)]
    exact Subtype.ext (diff_tensorMap hf g.2)
  tensorHom_id X Y := Subtype.ext tensorMap_id
  tensorHom_comp f' g := fun hf hg' => by
    rw [negOnePow_smul (R := R)]
    exact Subtype.ext (tensorMap_comp f'.1 hf g.2 hg')
  associator X Y Z := isoOfLinearEquiv (assoc _ _ _) assoc_mem assoc_symm_mem
  associator_mem X Y Z := ⟨assoc_mem, Subtype.ext diff_assoc⟩
  associator_naturality f g h := Subtype.ext (assoc_natural f.1 g.2 h.2)
  braiding X Y :=
    { hom := ⟨exchange _ _, homSub_le_hom 0 exchange_mem⟩
      inv := ⟨exchange _ _, homSub_le_hom 0 exchange_mem⟩
      hom_inv_id := Subtype.ext exchange_exchange
      inv_hom_id := Subtype.ext exchange_exchange }
  braiding_mem X Y := ⟨exchange_mem, Subtype.ext diff_exchange⟩
  braiding_naturality hf hg := by
    rw [negOnePow_smul (R := R)]
    exact Subtype.ext (exchange_natural hf hg)
  pentagon _ _ _ _ := Subtype.ext (pentagon_eq _ _ _ _)
  hexagon _ _ _ := Subtype.ext (hexagon_eq _ _ _)
  symmetry X Y := Subtype.ext exchange_exchange

end ComplexDG

end CategoryTheory
