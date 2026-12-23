/-
Internally graded complexes: signs, tensor products, direct sums and quotients.
-/
import Canon.ChainFactorization.DGModule

/-!
# Internally graded complexes

The values of a module over a dg symmetric monoidal category are complexes in the internally
graded form of `CategoryTheory.ComplexFamily`.  This file gives that form for a single complex,
with the constructions that the bar resolution and the push-forward use.

* `GComplex.scale`: multiplication of each degree by a scalar.
* `GComplex.tensor`, `GComplex.sum`, `GComplex.quot`: tensor products, direct sums and quotients
  by submodules that are spanned by homogeneous elements and stable under the differential.
-/

universe w v v' u

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory
open scoped TensorProduct DirectSum

variable (R : Type w) [CommRing R]

/-- A complex in internally graded form. -/
structure GComplex where
  /-- The total module. -/
  carrier : ModuleCat.{v} R
  /-- The homogeneous elements. -/
  deg : ℤ → Submodule R carrier
  /-- Unique decomposition into homogeneous parts. -/
  decomposition : DirectSum.Decomposition deg
  /-- The differential. -/
  d : carrier →ₗ[R] carrier
  d_mem : ∀ {n : ℤ} {x : carrier}, x ∈ deg n → d x ∈ deg (n - 1)
  d_d : ∀ x, d (d x) = 0

variable {R}

/-- A decomposition given by a linear map that fixes homogeneous elements. -/
@[instance_reducible]
def decompositionOfLinearMap {M : Type v} [AddCommGroup M] [Module R M] {ℳ : ℤ → Submodule R M}
    (φ : M →ₗ[R] ⨁ n, ℳ n) (hcoe : ∀ x, DirectSum.coeLinearMap ℳ (φ x) = x)
    (hφ : ∀ n (x : ℳ n), φ x = DirectSum.lof R ℤ _ n x) : DirectSum.Decomposition ℳ where
  decompose' := φ
  left_inv x := hcoe x
  right_inv x := by
    show φ (DirectSum.coeLinearMap ℳ x) = x
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | of n x => rw [← DirectSum.lof_eq_of R, DirectSum.coeLinearMap_lof, hφ]

/-- A map into a direct sum of submodules that kills `S` descends to the quotient by `S`. -/
def descendParts {M : Type v} [AddCommGroup M] [Module R M] {N : Type v'} [AddCommGroup N]
    [Module R N] {𝒩 : ℤ → Submodule R N} (S : Submodule R M) (f : M →ₗ[R] ⨁ n, 𝒩 n)
    (h : S ≤ LinearMap.ker f) : (M ⧸ S) →ₗ[R] ⨁ n, 𝒩 n :=
  S.liftQ f h

theorem descendParts_mk {M : Type v} [AddCommGroup M] [Module R M] {N : Type v'} [AddCommGroup N]
    [Module R N] {𝒩 : ℤ → Submodule R N} (S : Submodule R M) (f : M →ₗ[R] ⨁ n, 𝒩 n)
    (h : S ≤ LinearMap.ker f) (x : M) : descendParts S f h (S.mkQ x) = f x :=
  S.liftQ_apply f x

namespace GComplex

/-- One member of a family of complexes. -/
@[reducible]
def ofFamily {ι : Type u} (M : ComplexFamily.{w, v} R ι) (a : ι) : GComplex.{w, v} R where
  carrier := M.obj a
  deg := M.deg a
  decomposition := M.decomposition a
  d := M.d a
  d_mem := M.d_mem
  d_d := M.d_d

variable (C : GComplex.{w, v} R)

/-- The homogeneous parts of an element. -/
def parts : C.carrier →ₗ[R] ⨁ n, C.deg n :=
  letI := C.decomposition
  (DirectSum.decomposeLinearEquiv C.deg).toLinearMap

theorem parts_of_mem {n : ℤ} {x : C.carrier} (hx : x ∈ C.deg n) :
    C.parts x = DirectSum.lof R ℤ _ n ⟨x, hx⟩ := by
  let := C.decomposition
  exact DirectSum.decompose_of_mem C.deg hx

theorem coe_parts (x : C.carrier) : DirectSum.coeLinearMap C.deg (C.parts x) = x :=
  C.decomposition.left_inv x

/-- To prove a property of all elements, prove it for homogeneous ones. -/
theorem induction {P : C.carrier → Prop} (h₀ : P 0) (h : ∀ {n : ℤ} {x}, x ∈ C.deg n → P x)
    (hadd : ∀ x y, P x → P y → P (x + y)) (x : C.carrier) : P x := by
  let := C.decomposition
  exact DirectSum.Decomposition.inductionOn C.deg h₀ (fun m => h m.2) hadd x

/-- Linear maps that agree on homogeneous elements agree. -/
theorem hom_ext {N : Type*} [AddCommMonoid N] [Module R N] {f g : C.carrier →ₗ[R] N}
    (h : ∀ (n : ℤ) (x : C.carrier), x ∈ C.deg n → f x = g x) : f = g :=
  LinearMap.ext (C.induction (by simp) (h _ _) fun x y hx hy => by simp [hx, hy])

/-- Multiplication of the part of degree `n` by `c n`. -/
def scale (c : ℤ → R) : C.carrier →ₗ[R] C.carrier :=
  DirectSum.toModule R ℤ C.carrier (fun n => c n • (C.deg n).subtype) ∘ₗ C.parts

theorem scale_apply (c : ℤ → R) {n : ℤ} {x : C.carrier} (hx : x ∈ C.deg n) :
    C.scale c x = c n • x := by
  simp [scale, C.parts_of_mem hx]

/-- The sign `(-1) ^ n` as a scalar. -/
abbrev koszul (R : Type w) [CommRing R] (n : ℤ) : R := ((n.negOnePow : ℤ) : R)

theorem koszul_add (m n : ℤ) : koszul R (m + n) = koszul R m * koszul R n := by
  simp [koszul, Int.negOnePow_add]

theorem koszul_self (m : ℤ) : koszul R m * koszul R m = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

theorem negOnePow_smul {M : Type*} [AddCommGroup M] [Module R M] (n : ℤ) (x : M) :
    n.negOnePow • x = koszul R n • x := by
  rw [Units.smul_def, Int.cast_smul_eq_zsmul]

/-- The sign of the degree. -/
def sign : C.carrier →ₗ[R] C.carrier := C.scale (koszul R)

theorem sign_apply {n : ℤ} {x : C.carrier} (hx : x ∈ C.deg n) : C.sign x = koszul R n • x :=
  C.scale_apply _ hx

theorem d_sign (x : C.carrier) : C.d (C.sign x) = -C.sign (C.d x) := by
  revert x
  refine C.induction (by simp) (fun {n x} hx => ?_)
    (fun x y hx hy => by simp only [map_add, hx, hy, neg_add])
  rw [C.sign_apply hx, C.sign_apply (C.d_mem hx), map_smul, sub_eq_add_neg, koszul_add]
  simp [koszul]

theorem sign_sign (x : C.carrier) : C.sign (C.sign x) = x := by
  revert x
  refine C.induction (by simp) (fun {n x} hx => ?_) (fun x y hx hy => by simp [hx, hy])
  rw [C.sign_apply hx, map_smul, C.sign_apply hx, smul_smul, koszul_self, one_smul]

variable (D : GComplex.{w, v'} R)

/-- The homogeneous elements of a tensor product. -/
def tensorDeg (n : ℤ) : Submodule R (C.carrier ⊗[R] D.carrier) :=
  ⨆ p : ℤ, Submodule.map₂ (TensorProduct.mk R _ _) (C.deg p) (D.deg (n - p))

theorem tmul_mem {p q n : ℤ} {x : C.carrier} {y : D.carrier} (hx : x ∈ C.deg p)
    (hy : y ∈ D.deg q) (h : p + q = n) : x ⊗ₜ y ∈ tensorDeg C D n :=
  Submodule.mem_iSup_of_mem p (Submodule.apply_mem_map₂ _ hx (by rwa [← h, add_sub_cancel_left]))

/-- To prove a property of all tensors, prove it for products of homogeneous elements. -/
theorem tensor_induction {P : C.carrier ⊗[R] D.carrier → Prop} (h₀ : P 0)
    (h : ∀ {p q : ℤ} {x y}, x ∈ C.deg p → y ∈ D.deg q → P (x ⊗ₜ y))
    (hadd : ∀ x y, P x → P y → P (x + y)) (t : C.carrier ⊗[R] D.carrier) : P t := by
  induction t using TensorProduct.induction_on with
  | zero => exact h₀
  | add x y hx hy => exact hadd x y hx hy
  | tmul x y =>
    revert x
    refine C.induction (by simpa using h₀) (fun hx => ?_)
      (fun a b ha hb => by rw [TensorProduct.add_tmul]; exact hadd _ _ ha hb)
    revert y
    exact D.induction (by simpa using h₀) (fun hy => h hx hy)
      (fun a b ha hb => by rw [TensorProduct.tmul_add]; exact hadd _ _ ha hb)

/-- Products of homogeneous parts, placed in their total degree. -/
def tensorPiece (p q : ℤ) : C.deg p →ₗ[R] D.deg q →ₗ[R] ⨁ n, tensorDeg C D n :=
  LinearMap.mk₂ R
    (fun x y => DirectSum.lof R ℤ (fun n => tensorDeg C D n) (p + q)
      ⟨x.1 ⊗ₜ y.1, tmul_mem C D x.2 y.2 rfl⟩)
    (fun x x' y => by rw [← map_add]; congr 1; exact Subtype.ext (TensorProduct.add_tmul ..))
    (fun c x y => by rw [← map_smul]; congr 1)
    (fun x y y' => by rw [← map_add]; congr 1; exact Subtype.ext (TensorProduct.tmul_add ..))
    (fun c x y => by rw [← map_smul]; congr 1; exact Subtype.ext (TensorProduct.tmul_smul ..))

/-- The parts of a tensor. -/
def tensorParts : C.carrier ⊗[R] D.carrier →ₗ[R] ⨁ n, tensorDeg C D n :=
  TensorProduct.lift ((DirectSum.toModule R ℤ (D.carrier →ₗ[R] ⨁ n, tensorDeg C D n) fun p =>
    ((DirectSum.toModule R ℤ _ fun q => (tensorPiece C D p q).flip) ∘ₗ D.parts).flip) ∘ₗ C.parts)

theorem tensorParts_tmul {p q : ℤ} {x : C.carrier} {y : D.carrier} (hx : x ∈ C.deg p)
    (hy : y ∈ D.deg q) :
    tensorParts C D (x ⊗ₜ y) =
      DirectSum.lof R ℤ (fun n => tensorDeg C D n) (p + q) ⟨x ⊗ₜ y, tmul_mem C D hx hy rfl⟩ := by
  simp [tensorParts, C.parts_of_mem hx, D.parts_of_mem hy, tensorPiece]

/-- A tensor of degree `n` is its own part of that degree. -/
theorem tensorParts_of_mem {n : ℤ} {t : C.carrier ⊗[R] D.carrier} (ht : t ∈ tensorDeg C D n) :
    tensorParts C D t = DirectSum.lof R ℤ (fun m => tensorDeg C D m) n ⟨t, ht⟩ := by
  let S : Submodule R (C.carrier ⊗[R] D.carrier) :=
    { carrier := {t | ∃ ht : t ∈ tensorDeg C D n,
        tensorParts C D t = DirectSum.lof R ℤ (fun m => tensorDeg C D m) n ⟨t, ht⟩}
      add_mem' := fun ⟨ha, ea⟩ ⟨hb, eb⟩ => ⟨add_mem ha hb, by rw [map_add, ea, eb, ← map_add]; rfl⟩
      zero_mem' := ⟨zero_mem _, by rw [map_zero]; exact (map_zero _).symm⟩
      smul_mem' := fun c _ ⟨ha, ea⟩ =>
        ⟨Submodule.smul_mem _ c ha, by rw [map_smul, ea, ← map_smul]; rfl⟩ }
  have key : tensorDeg C D n ≤ S := iSup_le fun p => Submodule.map₂_le.2 fun x hx y hy => by
    refine ⟨tmul_mem C D hx hy (by ring), ?_⟩
    simp only [TensorProduct.mk_apply]
    rw [tensorParts_tmul C D hx hy]
    generalize_proofs h₁ h₂
    revert h₁
    rw [show p + (n - p) = n by ring]
    intro h₁
    rfl
  exact (key ht).2

/-- The differential `d (x ⊗ y) = d x ⊗ y + (-1) ^ |x| x ⊗ d y`. -/
def tensorDiff : C.carrier ⊗[R] D.carrier →ₗ[R] C.carrier ⊗[R] D.carrier :=
  TensorProduct.map C.d LinearMap.id + TensorProduct.map C.sign D.d

theorem tensorDiff_tmul {p : ℤ} {x : C.carrier} (hx : x ∈ C.deg p) (y : D.carrier) :
    tensorDiff C D (x ⊗ₜ y) = C.d x ⊗ₜ y + koszul R p • (x ⊗ₜ D.d y) := by
  simp [tensorDiff, C.sign_apply hx, TensorProduct.smul_tmul']

/-- The tensor product of two complexes. -/
@[reducible]
def tensor : GComplex.{w, max v v'} R where
  carrier := ModuleCat.of R (C.carrier ⊗[R] D.carrier)
  deg := tensorDeg C D
  decomposition := decompositionOfLinearMap (tensorParts C D)
    (fun t => by
      revert t
      refine tensor_induction C D (by simp) (fun hx hy => ?_)
        (fun a b ha hb => by simp [map_add, ha, hb])
      rw [tensorParts_tmul C D hx hy, DirectSum.coeLinearMap_lof])
    (fun n x => tensorParts_of_mem C D x.2)
  d := tensorDiff C D
  d_mem {n t} ht := by
    refine (iSup_le fun p => Submodule.map₂_le.2 fun x hx y hy => ?_ :
      tensorDeg C D n ≤ (tensorDeg C D (n - 1)).comap (tensorDiff C D)) ht
    simp only [Submodule.mem_comap, TensorProduct.mk_apply, tensorDiff_tmul C D hx]
    exact add_mem (tmul_mem C D (C.d_mem hx) hy (by ring))
      (Submodule.smul_mem _ _ (tmul_mem C D hx (D.d_mem hy) (by ring)))
  d_d t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul x y => simp [tensorDiff, C.d_d, D.d_d, d_sign, TensorProduct.neg_tmul]

variable {ι : Type u} (F : ι → GComplex.{w, v} R)

/-- The homogeneous elements of a direct sum. -/
def sumDeg [DecidableEq ι] (n : ℤ) : Submodule R (⨁ i, (F i).carrier) :=
  ⨆ i, ((F i).deg n).map (DirectSum.lof R ι (fun j => (F j).carrier) i)

theorem lof_mem [DecidableEq ι] {i : ι} {n : ℤ} {x : (F i).carrier} (hx : x ∈ (F i).deg n) :
    DirectSum.lof R ι (fun j => (F j).carrier) i x ∈ sumDeg F n :=
  Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem hx)

/-- The parts of an element of a direct sum. -/
def sumParts [DecidableEq ι] : (⨁ i, (F i).carrier) →ₗ[R] ⨁ n, sumDeg F n :=
  DirectSum.toModule R ι _ fun i =>
    (DirectSum.toModule R ℤ _ fun n => DirectSum.lof R ℤ (fun m => sumDeg F m) n ∘ₗ
      LinearMap.codRestrict (sumDeg F n)
        (DirectSum.lof R ι (fun j => (F j).carrier) i ∘ₗ ((F i).deg n).subtype)
        (fun x => lof_mem F x.2)) ∘ₗ (F i).parts

theorem sumParts_lof [DecidableEq ι] {i : ι} {n : ℤ} {x : (F i).carrier}
    (hx : x ∈ (F i).deg n) :
    sumParts F (DirectSum.lof R ι _ i x) =
      DirectSum.lof R ℤ (fun m => sumDeg F m) n ⟨_, lof_mem F hx⟩ := by
  simp only [sumParts, DirectSum.toModule_lof, LinearMap.comp_apply, (F i).parts_of_mem hx]
  rfl

/-- To prove a property of all elements of a direct sum, prove it for homogeneous ones in one
summand. -/
theorem sum_induction [DecidableEq ι] {P : (⨁ i, (F i).carrier) → Prop} (h₀ : P 0)
    (h : ∀ {i : ι} {n : ℤ} {x}, x ∈ (F i).deg n → P (DirectSum.lof R ι _ i x))
    (hadd : ∀ x y, P x → P y → P (x + y)) (t : ⨁ i, (F i).carrier) : P t := by
  induction t using DirectSum.induction_on with
  | zero => exact h₀
  | add x y hx hy => exact hadd x y hx hy
  | of i x =>
    rw [← DirectSum.lof_eq_of R]
    revert x
    exact (F i).induction (by simpa using h₀) h
      (fun a b ha hb => by rw [map_add]; exact hadd _ _ ha hb)

/-- The direct sum of a family of complexes. -/
@[reducible]
def sum [DecidableEq ι] : GComplex.{w, max u v} R where
  carrier := ModuleCat.of R (⨁ i, (F i).carrier)
  deg := sumDeg F
  decomposition := decompositionOfLinearMap (sumParts F)
    (fun t => by
      revert t
      refine sum_induction F (by simp) (fun hx => ?_)
        (fun a b ha hb => by simp [map_add, ha, hb])
      rw [sumParts_lof F hx, DirectSum.coeLinearMap_lof])
    (fun n x => by
      let g : sumDeg F n →ₗ[R] ⨁ m, sumDeg F m := DirectSum.lof R ℤ (fun m => sumDeg F m) n
      obtain ⟨x, hx⟩ := x
      let S : Submodule R (⨁ i, (F i).carrier) :=
        { carrier := {t | ∃ ht : t ∈ sumDeg F n, sumParts F t = g ⟨t, ht⟩}
          add_mem' := fun ⟨ha, ea⟩ ⟨hb, eb⟩ =>
            ⟨add_mem ha hb, by rw [map_add, ea, eb, ← map_add]; rfl⟩
          zero_mem' := ⟨zero_mem _, by rw [map_zero]; exact (map_zero g).symm⟩
          smul_mem' := fun c _ ⟨ha, ea⟩ =>
            ⟨Submodule.smul_mem _ c ha, by rw [map_smul, ea, ← map_smul]; rfl⟩ }
      have key : sumDeg F n ≤ S := iSup_le fun i => Submodule.map_le_iff_le_comap.2 fun y hy =>
        ⟨lof_mem F hy, sumParts_lof F hy⟩
      exact (key hx).2)
  d := DirectSum.lmap fun i => (F i).d
  d_mem {n t} ht := by
    refine (iSup_le fun i => Submodule.map_le_iff_le_comap.2 fun y hy => ?_ :
      sumDeg F n ≤ (sumDeg F (n - 1)).comap (DirectSum.lmap fun i => (F i).d)) ht
    simp only [Submodule.mem_comap, DirectSum.lmap_lof]
    exact lof_mem F ((F i).d_mem hy)
  d_d t := by
    induction t using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | of i x => simp [← DirectSum.lof_eq_of R, (F i).d_d]

variable (S : Submodule R C.carrier) (T : Set C.carrier)

/-- The classes of the elements of one degree. -/
def quotPiece (n : ℤ) : C.deg n →ₗ[R] (C.deg n).map S.mkQ :=
  LinearMap.codRestrict _ (S.mkQ ∘ₗ (C.deg n).subtype)
    (fun x => Submodule.mem_map_of_mem (f := S.mkQ) x.2)

/-- The classes of the parts of an element. -/
def partsQuot : C.carrier →ₗ[R] ⨁ n, ↥((C.deg n).map S.mkQ) :=
  (DirectSum.toModule R ℤ _ fun n =>
    DirectSum.lof R ℤ (fun m => ↥((C.deg m).map S.mkQ)) n ∘ₗ quotPiece C S n) ∘ₗ C.parts

theorem partsQuot_of_mem {n : ℤ} {x : C.carrier} (hx : x ∈ C.deg n) :
    partsQuot C S x =
      DirectSum.lof R ℤ (fun m => ↥((C.deg m).map S.mkQ)) n (quotPiece C S n ⟨x, hx⟩) := by
  simp [partsQuot, C.parts_of_mem hx]

theorem le_ker_partsQuot (hS : S = Submodule.span R T) (hT : ∀ t ∈ T, ∃ n, t ∈ C.deg n) :
    S ≤ LinearMap.ker (partsQuot C S) := fun t ht => by
  refine (Submodule.span_le.2 fun u hu => ?_ :
    Submodule.span R T ≤ LinearMap.ker (partsQuot C S)) (hS ▸ ht)
  obtain ⟨n, hn⟩ := hT u hu
  have h0 : S.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero S).2 (hS ▸ Submodule.subset_span hu)
  have hp : quotPiece C S n ⟨u, hn⟩ = 0 := Subtype.ext h0
  show partsQuot C S u = 0
  rw [partsQuot_of_mem C S hn, hp]
  exact map_zero _

/-- The parts of a class modulo homogeneously spanned relations. -/
def quotParts (hS : S = Submodule.span R T) (hT : ∀ t ∈ T, ∃ n, t ∈ C.deg n) :
    (C.carrier ⧸ S) →ₗ[R] ⨁ n, ↥((C.deg n).map S.mkQ) :=
  descendParts S (partsQuot C S) (le_ker_partsQuot C S T hS hT)

theorem quotParts_mk (hS : S = Submodule.span R T) (hT : ∀ t ∈ T, ∃ n, t ∈ C.deg n) {n : ℤ}
    {x : C.carrier} (hx : x ∈ C.deg n) :
    quotParts C S T hS hT (S.mkQ x) =
      DirectSum.lof R ℤ (fun m => (C.deg m).map S.mkQ) n ⟨_, Submodule.mem_map_of_mem hx⟩ := by
  rw [quotParts, descendParts_mk, partsQuot_of_mem C S hx]
  rfl

/-- The quotient by relations spanned by homogeneous elements and stable under the
differential. -/
@[reducible]
def quot (hS : S = Submodule.span R T) (hT : ∀ t ∈ T, ∃ n, t ∈ C.deg n)
    (hd : S ≤ S.comap C.d) : GComplex.{w, v} R where
  carrier := ModuleCat.of R (C.carrier ⧸ S)
  deg n := (C.deg n).map S.mkQ
  decomposition := decompositionOfLinearMap (quotParts C S T hS hT)
    (fun t => by
      obtain ⟨x, rfl⟩ := S.mkQ_surjective t
      revert x
      refine C.induction (by simp) (fun hx => ?_) (fun a b ha hb => ?_)
      · rw [quotParts_mk C S T hS hT hx, DirectSum.coeLinearMap_lof]
      · simp only [map_add, ha, hb])
    (fun n x => by
      obtain ⟨_, y, hy, rfl⟩ := x
      exact quotParts_mk C S T hS hT hy)
  d := S.mapQ S C.d hd
  d_mem {n t} ht := by
    obtain ⟨y, hy, rfl⟩ := ht
    exact ⟨C.d y, C.d_mem hy, rfl⟩
  d_d t := by
    obtain ⟨y, rfl⟩ := S.mkQ_surjective t
    simp [C.d_d]

end GComplex

end ChainFactorization.DerivedExtension
