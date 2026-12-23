import Canon.Algebra.Lie.Bialgebra.Quantization
import Mathlib.RingTheory.PowerSeries.Basic

noncomputable section

open scoped TensorProduct
open FormalLinearMap (seriesComp seriesTensor seriesConst)
open Finset (antidiagonal)

namespace QuantizationAgreement

section Dictionary

variable {k : Type*} [CommRing k] {V W X V' W' X' : Type*} [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W] [AddCommMonoid X] [Module k X] [AddCommMonoid V'] [Module k V']
  [AddCommMonoid W'] [Module k W'] [AddCommMonoid X'] [Module k X']

variable (k) in
/-- Multiplication by `h` on `V⟦h⟧`: `(h v)₀ = 0` and `(h v)ₙ₊₁ = vₙ`. -/
def shift : (ℕ → V) →ₗ[k] (ℕ → V) where
  toFun v n := if n = 0 then 0 else v (n - 1)
  map_add' v w := by funext n; by_cases h : n = 0 <;> simp [h]
  map_smul' c v := by funext n; by_cases h : n = 0 <;> simp [h]

/-- The constant coefficient of `h v` is zero. -/
@[simp] theorem shift_zero (v : ℕ → V) : shift k v 0 = 0 := by simp [shift]

/-- The coefficient of `hⁿ⁺¹` in `h v` is the coefficient of `hⁿ` in `v`. -/
@[simp] theorem shift_succ (v : ℕ → V) (n : ℕ) : shift k v (n + 1) = v n := by simp [shift]

/-- A series is its constant term plus `h` times the series of its higher coefficients. -/
theorem eq_single_add_shift (v : ℕ → V) :
    v = Pi.single 0 (v 0) + shift k (fun m => v (m + 1)) := by
  funext n
  rcases n with _ | n <;> simp

/-- The map `V⟦h⟧ → W⟦h⟧` of a coefficient sequence `f = Σ hⁿ fₙ`:
`(f v)ₙ = Σ_{i+j=n} fᵢ (vⱼ)`. -/
def seriesApply (f : ℕ → V →ₗ[k] W) : (ℕ → V) →ₗ[k] (ℕ → W) where
  toFun v n := ∑ p ∈ antidiagonal n, f p.1 (v p.2)
  map_add' v w := by funext n; simp [Finset.sum_add_distrib]
  map_smul' c v := by funext n; simp [Finset.smul_sum]

/-- The coefficients of `f v`. -/
theorem seriesApply_apply (f : ℕ → V →ₗ[k] W) (v : ℕ → V) (n : ℕ) :
    seriesApply f v n = ∑ p ∈ antidiagonal n, f p.1 (v p.2) := rfl

/-- On an element `x` of degree `0`, the map of `f` returns the series `Σ hⁿ fₙ(x)`. -/
theorem seriesApply_single (f : ℕ → V →ₗ[k] W) (x : V) :
    seriesApply f (Pi.single 0 x) = fun n => f n x := by
  funext n
  rw [seriesApply_apply, Finset.sum_eq_single_of_mem (n, 0) (by simp)]
  · simp
  · intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    have hj : p.2 ≠ 0 := fun h => hne (Prod.ext (by omega) h)
    rw [Pi.single_eq_of_ne hj, map_zero]

/-- The map of a coefficient sequence commutes with multiplication by `h`. -/
theorem seriesApply_shift (f : ℕ → V →ₗ[k] W) (v : ℕ → V) :
    seriesApply f (shift k v) = shift k (seriesApply f v) := by
  funext n
  rcases n with _ | n
  · simp [seriesApply_apply]
  · rw [seriesApply_apply, Finset.Nat.sum_antidiagonal_succ']
    simp [seriesApply_apply]

/-- The sequence of coefficient maps `x ↦ (F x)ₙ` of a map `F : V⟦h⟧ → W⟦h⟧`, read on the
elements of degree `0`. -/
def coeffMap (F : (ℕ → V) →ₗ[k] (ℕ → W)) (n : ℕ) : V →ₗ[k] W :=
  LinearMap.proj n ∘ₗ F ∘ₗ LinearMap.single k (fun _ : ℕ => V) 0

/-- The `n`-th coefficient map of `F` at `x` is the coefficient of `hⁿ` in `F x`. -/
theorem coeffMap_apply (F : (ℕ → V) →ₗ[k] (ℕ → W)) (n : ℕ) (x : V) :
    coeffMap F n x = F (Pi.single 0 x) n := rfl

/-- A `k`-linear map `V⟦h⟧ → W⟦h⟧` that commutes with multiplication by `h` is the map of its
sequence of coefficient maps. -/
theorem eq_seriesApply (F : (ℕ → V) →ₗ[k] (ℕ → W)) (hF : ∀ v, F (shift k v) = shift k (F v)) :
    F = seriesApply (coeffMap F) := by
  have key : ∀ n (v : ℕ → V), F v n = ∑ p ∈ antidiagonal n, F (Pi.single 0 (v p.2)) p.1 := by
    intro n
    induction n with
    | zero =>
      intro v
      conv_lhs => rw [eq_single_add_shift (k := k) v]
      simp [hF]
    | succ n ih =>
      intro v
      conv_lhs => rw [eq_single_add_shift (k := k) v]
      rw [map_add, Pi.add_apply, hF, shift_succ, ih, Finset.Nat.sum_antidiagonal_succ']
  exact LinearMap.ext fun v => funext fun n => key n v

/-- Two `k`-linear maps `V⟦h⟧ → W⟦h⟧` commuting with multiplication by `h` agree as soon as they
agree on the elements of degree `0`. -/
theorem ext_of_shift (F G : (ℕ → V) →ₗ[k] (ℕ → W)) (hF : ∀ v, F (shift k v) = shift k (F v))
    (hG : ∀ v, G (shift k v) = shift k (G v))
    (h : ∀ x n, F (Pi.single 0 x) n = G (Pi.single 0 x) n) : F = G := by
  rw [eq_seriesApply F hF, eq_seriesApply G hG]
  congr 1
  funext n
  exact LinearMap.ext fun x => h x n

/-- The coefficient sequence of the map of `f` is `f`. -/
theorem coeffMap_seriesApply (f : ℕ → V →ₗ[k] W) : coeffMap (seriesApply f) = f := by
  funext n
  refine LinearMap.ext fun x => ?_
  rw [coeffMap_apply, seriesApply_single]

/-- A coefficient sequence is determined by its map. -/
theorem seriesApply_injective :
    Function.Injective (seriesApply : (ℕ → V →ₗ[k] W) → (ℕ → V) →ₗ[k] (ℕ → W)) := by
  intro f g h
  rw [← coeffMap_seriesApply f, ← coeffMap_seriesApply g, h]

/-- The map of an `h`-constant sequence `seriesConst f` applies `f` coefficientwise. -/
theorem seriesApply_seriesConst (f : V →ₗ[k] W) (v : ℕ → V) :
    seriesApply (seriesConst f) v = fun n => f (v n) := by
  funext n
  rw [seriesApply_apply, Finset.sum_eq_single_of_mem (0, n) (by simp)]
  · simp [seriesConst]
  · intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    have hi : p.1 ≠ 0 := fun h => hne (Prod.ext h (by omega))
    simp only [seriesConst]
    rw [Pi.single_eq_of_ne hi, LinearMap.zero_apply]

/-- The map of `seriesConst LinearMap.id` is the identity. -/
theorem seriesApply_seriesConst_id :
    seriesApply (seriesConst (LinearMap.id : V →ₗ[k] V)) = LinearMap.id :=
  LinearMap.ext fun v => by rw [seriesApply_seriesConst]; rfl

/-- The map of `seriesComp f g` is the composite of the maps of `f` and `g`. -/
theorem seriesApply_seriesComp (f : ℕ → W →ₗ[k] X) (g : ℕ → V →ₗ[k] W) :
    seriesApply (seriesComp f g) = seriesApply f ∘ₗ seriesApply g := by
  rw [eq_seriesApply (seriesApply f ∘ₗ seriesApply g) (fun v => by
    simp only [LinearMap.comp_apply, seriesApply_shift])]
  congr 1
  funext n
  refine LinearMap.ext fun x => ?_
  rw [coeffMap_apply, LinearMap.comp_apply, seriesApply_single, seriesApply_apply]
  simp [seriesComp, LinearMap.sum_apply]

/-- The action of `k⟦h⟧` on `V⟦h⟧`: `(a v)ₙ = Σ_{i+j=n} aᵢ vⱼ`, i.e. a scalar power series
acts on a power series with coefficients in `V` by the Cauchy product of coefficients.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.16.1, p. 117. -/
def psmul (a : PowerSeries k) : (ℕ → V) →ₗ[k] (ℕ → V) :=
  seriesApply fun i => PowerSeries.coeff i a • LinearMap.id

/-- The coefficients of `a v`. -/
theorem psmul_apply (a : PowerSeries k) (v : ℕ → V) (n : ℕ) :
    psmul a v n = ∑ p ∈ antidiagonal n, PowerSeries.coeff p.1 a • v p.2 := rfl

/-- A constant power series acts by its constant. -/
theorem psmul_C (c : k) (v : ℕ → V) : psmul (PowerSeries.C c) v = c • v := by
  have h : (fun i => PowerSeries.coeff i (PowerSeries.C c) • (LinearMap.id : V →ₗ[k] V)) =
      seriesConst (c • LinearMap.id) := by
    funext i
    rcases i with _ | i <;> simp [seriesConst, PowerSeries.coeff_C]
  rw [psmul, h, seriesApply_seriesConst]
  funext n
  simp

/-- The variable `h` acts by the shift. -/
theorem psmul_X : (psmul PowerSeries.X : (ℕ → V) →ₗ[k] (ℕ → V)) = shift k := by
  rw [eq_seriesApply (shift k) (fun _ => rfl), psmul]
  congr 1
  funext n
  refine LinearMap.ext fun x => ?_
  rcases n with _ | _ | n <;> simp [coeffMap_apply, PowerSeries.coeff_X]

/-- Maps of coefficient sequences commute with the scalars: `f (a v) = a (f v)`. -/
theorem seriesApply_psmul (f : ℕ → V →ₗ[k] W) (a : PowerSeries k) (v : ℕ → V) :
    seriesApply f (psmul a v) = psmul a (seriesApply f v) := by
  have h : seriesComp f (fun i => PowerSeries.coeff i a • LinearMap.id) =
      seriesComp (fun i => PowerSeries.coeff i a • LinearMap.id) f := by
    funext n
    simp only [seriesComp]
    conv_lhs => rw [← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine LinearMap.ext fun x => ?_
    simp
  have := congrArg (fun F => seriesApply F v) h
  simp only [seriesApply_seriesComp, LinearMap.comp_apply] at this
  exact this

end Dictionary

/-- A continuous `k⟦h⟧`-linear map `V⟦h⟧ → W⟦h⟧`, for the `h`-adic topologies: additive,
commuting with the action of `k⟦h⟧`, and for every `n` there is `m` such that the series with
no coefficient below degree `m` are sent to series with no coefficient below degree `n`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.16.1, p. 117. -/
structure SeriesHom (k : Type*) [CommRing k] (V W : Type*) [AddCommMonoid V] [Module k V]
    [AddCommMonoid W] [Module k W] where
  /-- The underlying map on coefficient sequences. -/
  toFun : (ℕ → V) → ℕ → W
  map_add' : ∀ v w, toFun (v + w) = toFun v + toFun w
  map_psmul' : ∀ (a : PowerSeries k) v, toFun (psmul a v) = psmul a (toFun v)
  continuous' : ∀ n, ∃ m, ∀ v : ℕ → V, (∀ i < m, v i = 0) → ∀ i < n, toFun v i = 0

namespace SeriesHom

variable {k : Type*} [CommRing k] {V W X : Type*} [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W] [AddCommMonoid X] [Module k X]

/-- Two continuous `k⟦h⟧`-linear maps with the same underlying map are equal. -/
theorem ext {F G : SeriesHom k V W} (h : F.toFun = G.toFun) : F = G := by
  cases F
  cases G
  cases h
  rfl

/-- The composite of two continuous `k⟦h⟧`-linear maps. -/
def comp (F : SeriesHom k W X) (G : SeriesHom k V W) : SeriesHom k V X where
  toFun v := F.toFun (G.toFun v)
  map_add' v w := by rw [G.map_add', F.map_add']
  map_psmul' a v := by rw [G.map_psmul', F.map_psmul']
  continuous' n := by
    obtain ⟨m, hm⟩ := F.continuous' n
    obtain ⟨l, hl⟩ := G.continuous' m
    exact ⟨l, fun v hv => hm _ (hl v hv)⟩

/-- The identity of `V⟦h⟧`. -/
def id : SeriesHom k V V where
  toFun v := v
  map_add' _ _ := rfl
  map_psmul' _ _ := rfl
  continuous' n := ⟨n, fun _ hv => hv⟩

/-- A continuous `k⟦h⟧`-linear map is `k`-linear. -/
def toLinearMap (F : SeriesHom k V W) : (ℕ → V) →ₗ[k] (ℕ → W) where
  toFun := F.toFun
  map_add' := F.map_add'
  map_smul' c v := by
    have h := F.map_psmul' (PowerSeries.C c) v
    rw [psmul_C, psmul_C] at h
    exact h

/-- A continuous `k⟦h⟧`-linear map commutes with multiplication by `h`. -/
theorem map_shift (F : SeriesHom k V W) (v : ℕ → V) :
    F.toLinearMap (shift k v) = shift k (F.toLinearMap v) := by
  have h := F.map_psmul' PowerSeries.X v
  rw [psmul_X, psmul_X] at h
  exact h

end SeriesHom

section Correspondence

variable {k : Type*} [CommRing k] {V W X V' W' X' : Type*} [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W] [AddCommMonoid X] [Module k X] [AddCommMonoid V'] [Module k V']
  [AddCommMonoid W'] [Module k W'] [AddCommMonoid X'] [Module k X']

/-- The continuous `k⟦h⟧`-linear map `Σ hⁿ fₙ` of a coefficient sequence. -/
def toSeriesHom (f : ℕ → V →ₗ[k] W) : SeriesHom k V W where
  toFun := seriesApply f
  map_add' := map_add _
  map_psmul' a v := seriesApply_psmul f a v
  continuous' n := ⟨n, fun v hv i hi => by
    rw [seriesApply_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [hv p.2 (by omega), map_zero]⟩

/-- The identification of sequences `ℕ → (V →ₗ[k] W)` with continuous `k⟦h⟧`-linear maps
`V⟦h⟧ → W⟦h⟧`: a sequence `f` goes to `Σ hⁿ fₙ`, a map `F` to its coefficient maps on the
elements of degree `0`. -/
def seriesEquiv : (ℕ → V →ₗ[k] W) ≃ SeriesHom k V W where
  toFun := toSeriesHom
  invFun F := coeffMap F.toLinearMap
  left_inv f := coeffMap_seriesApply f
  right_inv F := SeriesHom.ext
    (congrArg DFunLike.coe (eq_seriesApply F.toLinearMap F.map_shift)).symm

/-- The underlying map of `seriesEquiv f`. -/
theorem seriesEquiv_toFun (f : ℕ → V →ₗ[k] W) : (seriesEquiv f).toFun = seriesApply f := rfl

/-- Under the identification of sequences with continuous `k⟦h⟧`-linear maps, `seriesComp f g`
corresponds to the composite of the maps of `f` and `g`. -/
theorem seriesEquiv_seriesComp (f : ℕ → W →ₗ[k] X) (g : ℕ → V →ₗ[k] W) :
    seriesEquiv (seriesComp f g) = (seriesEquiv f).comp (seriesEquiv g) :=
  SeriesHom.ext (congrArg DFunLike.coe (seriesApply_seriesComp f g))

/-- Under the identification, `seriesConst LinearMap.id` corresponds to the identity. -/
theorem seriesEquiv_seriesConst_id :
    seriesEquiv (seriesConst (LinearMap.id : V →ₗ[k] V)) = SeriesHom.id :=
  SeriesHom.ext (congrArg DFunLike.coe seriesApply_seriesConst_id)

/-- Under the identification, `seriesConst f` corresponds to the `h`-independent map that applies
`f` to every coefficient: `f` in degree `0`, zero above. -/
theorem seriesEquiv_seriesConst (f : V →ₗ[k] W) (v : ℕ → V) :
    (seriesEquiv (seriesConst f)).toFun v = fun n => f (v n) :=
  seriesApply_seriesConst f v

/-- `seriesComp` is associative. -/
theorem seriesComp_assoc (f : ℕ → X →ₗ[k] X') (g : ℕ → W →ₗ[k] X) (h : ℕ → V →ₗ[k] W) :
    seriesComp (seriesComp f g) h = seriesComp f (seriesComp g h) := by
  apply seriesApply_injective
  simp only [seriesApply_seriesComp, LinearMap.comp_assoc]

/-- `seriesConst LinearMap.id` is a left unit for `seriesComp`. -/
theorem seriesComp_id_left (f : ℕ → V →ₗ[k] W) : seriesComp (seriesConst LinearMap.id) f = f := by
  apply seriesApply_injective
  rw [seriesApply_seriesComp, seriesApply_seriesConst_id, LinearMap.id_comp]

/-- `seriesConst LinearMap.id` is a right unit for `seriesComp`. -/
theorem seriesComp_id_right (f : ℕ → V →ₗ[k] W) :
    seriesComp f (seriesConst LinearMap.id) = f := by
  apply seriesApply_injective
  rw [seriesApply_seriesComp, seriesApply_seriesConst_id, LinearMap.comp_id]

/-- Composing two `h`-constant sequences gives the `h`-constant sequence of the composite. -/
theorem seriesComp_const (f : W →ₗ[k] X) (g : V →ₗ[k] W) :
    seriesComp (seriesConst f) (seriesConst g) = seriesConst (f ∘ₗ g) := by
  apply seriesApply_injective
  refine LinearMap.ext fun v => ?_
  rw [seriesApply_seriesComp, LinearMap.comp_apply, seriesApply_seriesConst,
    seriesApply_seriesConst, seriesApply_seriesConst]
  rfl

/-- Tensoring two `h`-constant sequences gives the `h`-constant sequence of the tensor product. -/
theorem seriesTensor_const (f : V →ₗ[k] W) (g : V' →ₗ[k] W') :
    seriesTensor (seriesConst f) (seriesConst g) = seriesConst (TensorProduct.map f g) := by
  funext n
  rcases n with _ | n
  · simp [seriesTensor, seriesConst]
  · simp [seriesTensor, seriesConst, Finset.Nat.antidiagonal_succ]

/-- The identification `V⟦h⟧ ⊗ V'⟦h⟧ → (V ⊗ V')⟦h⟧` on elements:
`v ⊗ v' ↦ Σ hⁿ Σ_{i+j=n} vᵢ ⊗ v'ⱼ`.
The bilinear map sends a pair of series to the series whose `n`-th coefficient is the
antidiagonal sum `∑_{i+j=n} vᵢ ⊗ v'ⱼ`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.16.1, p. 117. -/
def seriesTmul : (ℕ → V) →ₗ[k] (ℕ → V') →ₗ[k] (ℕ → V ⊗[k] V') :=
  LinearMap.mk₂ k (fun v v' n => ∑ p ∈ antidiagonal n, v p.1 ⊗ₜ[k] v' p.2)
    (fun v w v' => by funext n; simp [Finset.sum_add_distrib, TensorProduct.add_tmul])
    (fun c v v' => by funext n; simp [Finset.smul_sum, TensorProduct.smul_tmul'])
    (fun v v' w' => by funext n; simp [Finset.sum_add_distrib, TensorProduct.tmul_add])
    (fun c v v' => by funext n; simp [Finset.smul_sum, TensorProduct.tmul_smul])

/-- The coefficients of the element `v ⊗ v'` of `(V ⊗ V')⟦h⟧`. -/
theorem seriesTmul_apply (v : ℕ → V) (v' : ℕ → V') (n : ℕ) :
    seriesTmul v v' n = ∑ p ∈ antidiagonal n, v p.1 ⊗ₜ[k] v' p.2 := rfl

/-- `(h v) ⊗ v' = h (v ⊗ v')`. -/
theorem seriesTmul_shift_left (v : ℕ → V) (v' : ℕ → V') :
    seriesTmul (k := k) (shift k v) v' = shift k (seriesTmul v v') := by
  funext n
  rcases n with _ | n
  · simp [seriesTmul_apply]
  · rw [seriesTmul_apply, Finset.Nat.sum_antidiagonal_succ]
    simp [seriesTmul_apply]

/-- `v ⊗ (h v') = h (v ⊗ v')`. -/
theorem seriesTmul_shift_right (v : ℕ → V) (v' : ℕ → V') :
    seriesTmul (k := k) v (shift k v') = shift k (seriesTmul v v') := by
  funext n
  rcases n with _ | n
  · simp [seriesTmul_apply]
  · rw [seriesTmul_apply, Finset.Nat.sum_antidiagonal_succ']
    simp [seriesTmul_apply]

/-- The tensor product of two elements of degree `0` is of degree `0`. -/
theorem seriesTmul_single_single (x : V) (x' : V') :
    seriesTmul (Pi.single 0 x) (Pi.single 0 x') = (Pi.single 0 (x ⊗ₜ[k] x') : ℕ → V ⊗[k] V') := by
  funext n
  rcases n with _ | n
  · simp [seriesTmul_apply]
  · rw [seriesTmul_apply, Pi.single_eq_of_ne (Nat.succ_ne_zero n)]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : p.1 = 0
    · rw [Pi.single_eq_of_ne (show p.2 ≠ 0 by omega), TensorProduct.tmul_zero]
    · rw [Pi.single_eq_of_ne h1, TensorProduct.zero_tmul]

/-- The map of `seriesTensor f g` sends `v ⊗ v'` to `f v ⊗ g v'`. -/
theorem seriesApply_seriesTensor_tmul (f : ℕ → V →ₗ[k] W) (g : ℕ → V' →ₗ[k] W') (v : ℕ → V)
    (v' : ℕ → V') :
    seriesApply (seriesTensor f g) (seriesTmul v v') =
      seriesTmul (seriesApply f v) (seriesApply g v') := by
  have h1 : ∀ (x : V) (w : ℕ → V'), seriesApply (seriesTensor f g) (seriesTmul (Pi.single 0 x) w) =
      seriesTmul (seriesApply f (Pi.single 0 x)) (seriesApply g w) := by
    intro x w
    have h := ext_of_shift (seriesApply (seriesTensor f g) ∘ₗ seriesTmul (Pi.single 0 x))
      (seriesTmul (seriesApply f (Pi.single 0 x)) ∘ₗ seriesApply g)
      (fun u => by simp only [LinearMap.comp_apply, seriesTmul_shift_right, seriesApply_shift])
      (fun u => by simp only [LinearMap.comp_apply, seriesTmul_shift_right, seriesApply_shift])
      (fun x' n => by
        simp [seriesTmul_single_single, seriesApply_single, seriesTmul_apply, seriesTensor,
          LinearMap.sum_apply])
    exact LinearMap.congr_fun h w
  have h := ext_of_shift (seriesApply (seriesTensor f g) ∘ₗ seriesTmul.flip v')
    (seriesTmul.flip (seriesApply g v') ∘ₗ seriesApply f)
    (fun u => by
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, seriesTmul_shift_left,
        seriesApply_shift])
    (fun u => by
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, seriesTmul_shift_left,
        seriesApply_shift])
    (fun x n => by simp only [LinearMap.comp_apply, LinearMap.flip_apply]; rw [h1])
  exact LinearMap.congr_fun h v

/-- A sequence `Φ` of maps `V ⊗ V' → W ⊗ W'` has as map the tensor product of the maps of `f`
and `g` on `(V ⊗ V')⟦h⟧` (the map with `v ⊗ v' ↦ f v ⊗ g v'`) exactly when
`Φ = seriesTensor f g`. -/
theorem seriesApply_eq_tensor_iff (f : ℕ → V →ₗ[k] W) (g : ℕ → V' →ₗ[k] W')
    (Φ : ℕ → V ⊗[k] V' →ₗ[k] W ⊗[k] W') :
    (∀ v v', seriesApply Φ (seriesTmul v v') = seriesTmul (seriesApply f v) (seriesApply g v')) ↔
      Φ = seriesTensor f g := by
  constructor
  · intro h
    funext n
    refine TensorProduct.ext' fun x x' => ?_
    have := congr_fun (h (Pi.single 0 x) (Pi.single 0 x')) n
    simpa [seriesTmul_single_single, seriesApply_single, seriesTmul_apply, seriesTensor,
      LinearMap.sum_apply] using this
  · rintro rfl v v'
    exact seriesApply_seriesTensor_tmul f g v v'

/-- Under the identification of sequences with continuous `k⟦h⟧`-linear maps, `seriesTensor f g`
is the coefficient sequence of the induced map `(V ⊗ V')⟦h⟧ → (W ⊗ W')⟦h⟧`: a continuous
`k⟦h⟧`-linear map `Φ` sends every `v ⊗ v'` to `f v ⊗ g v'` if and only if it is the map of
`seriesTensor f g`. -/
theorem seriesEquiv_seriesTensor_iff (f : ℕ → V →ₗ[k] W) (g : ℕ → V' →ₗ[k] W')
    (Φ : SeriesHom k (V ⊗[k] V') (W ⊗[k] W')) :
    (∀ v v', Φ.toFun (seriesTmul v v') =
        seriesTmul ((seriesEquiv f).toFun v) ((seriesEquiv g).toFun v')) ↔
      Φ = seriesEquiv (seriesTensor f g) := by
  obtain ⟨φ, rfl⟩ := seriesEquiv.surjective Φ
  rw [Equiv.apply_eq_iff_eq]
  exact seriesApply_eq_tensor_iff f g φ

/-- The interchange law: the tensor product of two composites is the composite of the two
tensor products. -/
theorem seriesTensor_seriesComp (f : ℕ → W →ₗ[k] X) (g : ℕ → V →ₗ[k] W)
    (f' : ℕ → W' →ₗ[k] X') (g' : ℕ → V' →ₗ[k] W') :
    seriesTensor (seriesComp f g) (seriesComp f' g') =
      seriesComp (seriesTensor f f') (seriesTensor g g') := by
  symm
  refine (seriesApply_eq_tensor_iff _ _ _).1 fun v v' => ?_
  simp only [seriesApply_seriesComp, LinearMap.comp_apply, seriesApply_seriesTensor_tmul]

end Correspondence

end QuantizationAgreement
