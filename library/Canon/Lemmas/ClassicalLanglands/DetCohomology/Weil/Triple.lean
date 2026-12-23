import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.GoodMod
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# A bundle, its determinant and their twists by line bundles, on charts

On the overlap the modules of `E`, `det E`, `L`, `E ⊗ L` and `det E ⊗ L` are given with their
products; the sections on a chart of the last three and of `det E` are spanned by products. Local
frames of `E` and `L` with coordinate forms determine those of all five. A map of the line bundles
bijective along the zero fibre of the coordinate is so for all three twists.

## Main definitions

* `DetCohomology.Weil.Setting`, `DetCohomology.Weil.Triple`, `DetCohomology.Weil.TripleCover`,
  `DetCohomology.Weil.TripleHom`.

## Main statements

* `DetCohomology.Weil.TripleHom.isGoodMod`.
-/

universe u

namespace DetCohomology.Weil

/-- A module over the ring of the overlap. -/
structure Obj (P : Type u) [CommRing P] where
  /-- The sections on the overlap. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module P carrier]

variable {R P : Type u} [CommRing R] [CommRing P] [Algebra R P] {r : ℕ}

instance Obj.addCommGroupCarrier (M : Obj P) : AddCommGroup M.carrier :=
  M.addCommGroup

instance Obj.moduleCarrier (M : Obj P) : Module P M.carrier :=
  M.module

instance Obj.moduleBase (M : Obj P) : Module R M.carrier :=
  Module.compHom M.carrier (algebraMap R P)

instance Obj.isScalarTower (M : Obj P) : IsScalarTower R P M.carrier :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- A bundle on the overlap with its determinant. -/
structure Setting (P : Type u) [CommRing P] (r : ℕ) where
  /-- The bundle. -/
  E : Obj P
  /-- Its determinant. -/
  K : Obj P
  /-- The wedge of `r` sections. -/
  α : E.carrier [⋀^Fin r]→ₗ[P] K.carrier

/-- A line bundle `Y` on the overlap with the twists `X` of `E` and `Z` of `det E` by it. -/
structure Triple (S : Setting P r) where
  /-- The line bundle. -/
  Y : Obj P
  /-- The twist of the bundle. -/
  X : Obj P
  /-- The twist of the determinant. -/
  Z : Obj P
  /-- The product with sections of the bundle. -/
  β : S.E.carrier →ₗ[P] Y.carrier →ₗ[P] X.carrier
  /-- The product with sections of the determinant. -/
  γ : S.K.carrier →ₗ[P] Y.carrier →ₗ[P] Z.carrier

variable {S : Setting P r} (T : Triple S) {A : Subalgebra R P}
  (SE : Submodule A S.E.carrier) (SY : Submodule A T.Y.carrier)

/-- The sections of `E ⊗ L` on a chart. -/
def Triple.spanX : Submodule A T.X.carrier :=
  Submodule.span A {x | ∃ v ∈ SE, ∃ y ∈ SY, T.β v y = x}

/-- The sections of `det E` on a chart. -/
def Setting.spanK (S : Setting P r) {A : Subalgebra R P} (SE : Submodule A S.E.carrier) :
    Submodule A S.K.carrier :=
  Submodule.span A {z | ∃ v : Fin r → S.E.carrier, (∀ i, v i ∈ SE) ∧ S.α v = z}

/-- The sections of `det E ⊗ L` on a chart. -/
def Triple.spanZ : Submodule A T.Z.carrier :=
  Submodule.span A {x | ∃ v : Fin r → S.E.carrier, (∀ i, v i ∈ SE) ∧
    ∃ y ∈ SY, T.γ (S.α v) y = x}

/-- Frames of `E` and `L` on a common family of pieces of a chart, with coordinate forms on the
twists and on the determinant compatible with the products. -/
structure TripleCover (T : Triple S) {A : Subalgebra R P} (SE : Submodule A S.E.carrier)
    (SY : Submodule A T.Y.carrier) where
  /-- The frames of the bundle. -/
  coverE : Cover A SE r
  /-- The generator of the line bundle on a piece. -/
  l : Fin coverE.size → T.Y.carrier
  l_mem : ∀ k, l k ∈ SY
  /-- The coordinate of the line bundle. -/
  ψ : Fin coverE.size → T.Y.carrier →ₗ[P] P
  ψ_mem : ∀ k, ∀ y ∈ SY, ψ k y ∈ A
  ψ_l : ∀ k, ψ k (l k) = coverE.f k
  smul_eqY : ∀ k y, (coverE.f k : P) • y = ψ k y • l k
  /-- The coordinates of `E ⊗ L`. -/
  ξ : Fin coverE.size → Fin r → T.X.carrier →ₗ[P] P
  ξ_β : ∀ k j v y, ξ k j (T.β v y) = coverE.φ k j v * ψ k y
  smul_eqX : ∀ k x,
    (coverE.f k : P) ^ 2 • x = ∑ j, ξ k j x • T.β (coverE.e k j) (l k)
  /-- The coordinate of the determinant. -/
  η : Fin coverE.size → S.K.carrier →ₗ[P] P
  η_α : ∀ k v, η k (S.α v) = Matrix.det (Matrix.of fun i j ↦ coverE.φ k i (v j))
  smul_eqK : ∀ k z, (coverE.f k : P) ^ r • z = η k z • S.α (coverE.e k)
  /-- The coordinate of `det E ⊗ L`. -/
  ζ : Fin coverE.size → T.Z.carrier →ₗ[P] P
  ζ_γ : ∀ k z y, ζ k (T.γ z y) = η k z * ψ k y
  smul_eqZ : ∀ k z,
    (coverE.f k : P) ^ (r + 1) • z = ζ k z • T.γ (S.α (coverE.e k)) (l k)

namespace TripleCover

variable {T SE SY} (K : TripleCover T SE SY)

theorem span_pow (n : ℕ) : Ideal.span (Set.range fun k ↦ K.coverE.f k ^ n) = ⊤ := by
  rw [show (fun k ↦ K.coverE.f k ^ n) = (· ^ n) ∘ K.coverE.f from rfl, Set.range_comp]
  exact Ideal.span_pow_eq_top _ K.coverE.span_f n

theorem φ_e_det (k : Fin K.coverE.size) :
    Matrix.det (Matrix.of fun i j ↦ K.coverE.φ k i (K.coverE.e k j)) = (K.coverE.f k : P) ^ r := by
  rw [show (Matrix.of fun i j ↦ K.coverE.φ k i (K.coverE.e k j)) =
    Matrix.diagonal fun _ ↦ (K.coverE.f k : P) from Matrix.ext fun i j ↦ by
      simp [Matrix.diagonal, K.coverE.φ_e]]
  simp

/-- The frames of the line bundle. -/
def coverY : Cover A SY 1 where
  size := K.coverE.size
  f := K.coverE.f
  span_f := K.coverE.span_f
  e k _ := K.l k
  e_mem k _ := K.l_mem k
  φ k _ := K.ψ k
  φ_mem k _ := K.ψ_mem k
  φ_e k i j := by rw [if_pos (Subsingleton.elim i j), K.ψ_l]
  smul_eq k y := by rw [Fin.sum_univ_one, K.smul_eqY]

/-- The frames of `E ⊗ L`. -/
def coverX : Cover A (T.spanX SE SY) r where
  size := K.coverE.size
  f k := K.coverE.f k ^ 2
  span_f := K.span_pow 2
  e k j := T.β (K.coverE.e k j) (K.l k)
  e_mem k j := Submodule.subset_span ⟨_, K.coverE.e_mem k j, _, K.l_mem k, rfl⟩
  φ := K.ξ
  φ_mem k j x hx := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, y, hy, rfl⟩ := hx
      rw [K.ξ_β]
      exact mul_mem (K.coverE.φ_mem k j v hv) (K.ψ_mem k y hy)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx =>
      rw [Subalgebra.smul_def, map_smul, smul_eq_mul]
      exact mul_mem c.2 hx
  φ_e k i j := by
    rw [K.ξ_β, K.coverE.φ_e, K.ψ_l]
    split <;> simp [sq]
  smul_eq k x := by rw [SubmonoidClass.coe_pow, K.smul_eqX]

/-- The frames of `det E ⊗ L`. -/
def coverZ : Cover A (T.spanZ SE SY) 1 where
  size := K.coverE.size
  f k := K.coverE.f k ^ (r + 1)
  span_f := K.span_pow _
  e k _ := T.γ (S.α (K.coverE.e k)) (K.l k)
  e_mem k _ := Submodule.subset_span ⟨_, K.coverE.e_mem k, _, K.l_mem k, rfl⟩
  φ k _ := K.ζ k
  φ_mem k j x hx := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, y, hy, rfl⟩ := hx
      rw [K.ζ_γ, K.η_α, Matrix.det_apply]
      refine mul_mem (Subalgebra.sum_mem _ fun σ _ ↦ ?_) (K.ψ_mem k y hy)
      rw [Units.smul_def, zsmul_eq_mul]
      exact mul_mem (intCast_mem A _)
        (Subalgebra.prod_mem _ fun i _ ↦ K.coverE.φ_mem k _ _ (hv i))
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx =>
      rw [Subalgebra.smul_def, map_smul, smul_eq_mul]
      exact mul_mem c.2 hx
  φ_e k i j := by
    rw [if_pos (Subsingleton.elim i j), K.ζ_γ, K.η_α, K.φ_e_det, K.ψ_l, SubmonoidClass.coe_pow,
      pow_succ]
  smul_eq k x := by rw [Fin.sum_univ_one, SubmonoidClass.coe_pow, K.smul_eqZ]

end TripleCover

/-- A map of line bundles with the induced maps of the twists. -/
structure TripleHom (T T' : Triple S) where
  /-- The map of line bundles. -/
  Y : T.Y.carrier →ₗ[P] T'.Y.carrier
  /-- The map of the twists of the bundle. -/
  X : T.X.carrier →ₗ[P] T'.X.carrier
  /-- The map of the twists of the determinant. -/
  Z : T.Z.carrier →ₗ[P] T'.Z.carrier
  map_β : ∀ v y, X (T.β v y) = T'.β v (Y y)
  map_γ : ∀ z y, Z (T.γ z y) = T'.γ z (Y y)

namespace TripleHom

variable {T} {T' : Triple S} (σ : TripleHom T T') {SY' : Submodule A T'.Y.carrier}
  (K : TripleCover T SE SY) (K' : TripleCover T' SE SY')

variable {SE SY}

theorem mapsTo_X (h : ∀ y ∈ SY, σ.Y y ∈ SY') :
    ∀ x ∈ T.spanX SE SY, σ.X x ∈ T'.spanX SE SY' := fun x hx ↦ by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, y, hy, rfl⟩ := hx
    exact Submodule.subset_span ⟨v, hv, _, h y hy, (σ.map_β v y).symm⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ c hx

theorem mapsTo_Z (h : ∀ y ∈ SY, σ.Y y ∈ SY') :
    ∀ x ∈ T.spanZ SE SY, σ.Z x ∈ T'.spanZ SE SY' := fun x hx ↦ by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, y, hy, rfl⟩ := hx
    exact Submodule.subset_span ⟨v, hv, _, h y hy, (σ.map_γ _ y).symm⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ c hx

theorem surjective_mod_X {a : P} (h : ∀ y ∈ SY', ∃ x ∈ SY, ∃ z ∈ SY', y = σ.Y x + a • z) :
    ∀ x ∈ T'.spanX SE SY', ∃ w ∈ T.spanX SE SY, ∃ z ∈ T'.spanX SE SY', x = σ.X w + a • z :=
  fun x hx ↦ by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, y, hy, rfl⟩ := hx
    obtain ⟨w, hw, z, hz, rfl⟩ := h y hy
    exact ⟨T.β v w, Submodule.subset_span ⟨v, hv, w, hw, rfl⟩, T'.β v z,
      Submodule.subset_span ⟨v, hv, z, hz, rfl⟩, by rw [map_add, map_smul, σ.map_β]⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨w, hw, z, hz, rfl⟩ := hx
    obtain ⟨w', hw', z', hz', rfl⟩ := hy
    exact ⟨w + w', add_mem hw hw', z + z', add_mem hz hz', by rw [map_add, smul_add]; abel⟩
  | smul c x _ hx =>
    obtain ⟨w, hw, z, hz, rfl⟩ := hx
    exact ⟨c • w, Submodule.smul_mem _ c hw, c • z, Submodule.smul_mem _ c hz,
      by rw [smul_add, LinearMap.map_smul_of_tower, smul_comm]⟩

theorem surjective_mod_Z {a : P} (h : ∀ y ∈ SY', ∃ x ∈ SY, ∃ z ∈ SY', y = σ.Y x + a • z) :
    ∀ x ∈ T'.spanZ SE SY', ∃ w ∈ T.spanZ SE SY, ∃ z ∈ T'.spanZ SE SY', x = σ.Z w + a • z :=
  fun x hx ↦ by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, y, hy, rfl⟩ := hx
    obtain ⟨w, hw, z, hz, rfl⟩ := h y hy
    exact ⟨T.γ (S.α v) w, Submodule.subset_span ⟨v, hv, w, hw, rfl⟩, T'.γ (S.α v) z,
      Submodule.subset_span ⟨v, hv, z, hz, rfl⟩, by rw [map_add, map_smul, σ.map_γ]⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨w, hw, z, hz, rfl⟩ := hx
    obtain ⟨w', hw', z', hz', rfl⟩ := hy
    exact ⟨w + w', add_mem hw hw', z + z', add_mem hz hz', by rw [map_add, smul_add]; abel⟩
  | smul c x _ hx =>
    obtain ⟨w, hw, z, hz, rfl⟩ := hx
    exact ⟨c • w, Submodule.smul_mem _ c hw, c • z, Submodule.smul_mem _ c hz,
      by rw [smul_add, LinearMap.map_smul_of_tower, smul_comm]⟩

include K K' in
/-- A map of line bundles surjective along the zeros of `a` is bijective there on all three
twists. -/
theorem isGoodMod {a : P} (ha : a ∈ A) (hmap : ∀ y ∈ SY, σ.Y y ∈ SY')
    (hsurj : ∀ y ∈ SY', ∃ x ∈ SY, ∃ z ∈ SY', y = σ.Y x + a • z) :
    IsGoodMod σ.X a (T.spanX SE SY) (T'.spanX SE SY') ∧ IsGoodMod σ.Y a SY SY' ∧
      IsGoodMod σ.Z a (T.spanZ SE SY) (T'.spanZ SE SY') := by
  classical
  let g : Fin K.coverE.size → Fin K'.coverE.size → A := fun k m ↦
    ⟨K'.ψ m (σ.Y (K.l k)), K'.ψ_mem m _ (hmap _ (K.l_mem k))⟩
  have hq : ∀ k m, ∃ q d : A, K.coverE.f k * K'.coverE.f m = g k m * q + ⟨a, ha⟩ * d := by
    intro k m
    obtain ⟨w, hw, z, hz, h⟩ := hsurj _ (K'.l_mem m)
    refine ⟨⟨K.ψ k w, K.ψ_mem k w hw⟩, K.coverE.f k * ⟨K'.ψ m z, K'.ψ_mem m z hz⟩,
      Subtype.ext ?_⟩
    have hw' := congrArg (fun y ↦ K'.ψ m (σ.Y y)) (K.smul_eqY k w)
    have h' := congrArg (K'.ψ m) h
    simp only [map_add, map_smul, smul_eq_mul, K'.ψ_l] at hw' h'
    simp only [g, MulMemClass.coe_mul, AddMemClass.coe_add, h']
    rw [mul_add, hw']
    ring
  choose q d hqd using hq
  have hc : ∀ k (p : ℕ) (c : Fin K'.coverE.size → A),
      (∀ m, c m = (K.coverE.f k * K'.coverE.f m) ^ p * (g k m * q k m)) →
      K.coverE.f k ^ (p + 1) ∈ Ideal.span (Set.range c) ⊔ Ideal.span {⟨a, ha⟩} := by
    intro k p c hcm
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun A).1
      (show (1 : A) ∈ Ideal.span (Set.range fun m ↦ K'.coverE.f m ^ (p + 1)) by
        rw [K'.span_pow]; trivial)
    rw [← mul_one (K.coverE.f k ^ (p + 1)), ← hb, Finset.mul_sum]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    rw [smul_eq_mul, mul_left_comm, ← mul_pow,
      show (K.coverE.f k * K'.coverE.f m) ^ (p + 1) =
        c m + (K.coverE.f k * K'.coverE.f m) ^ p * (⟨a, ha⟩ * d k m) by
          rw [hcm, pow_succ]; nth_rw 2 [hqd k m]; ring]
    exact Ideal.mul_mem_left _ _ (Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span ⟨m, rfl⟩))
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _
        (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))))
  let N : Fin K.coverE.size → Fin K'.coverE.size → Matrix (Fin r) (Fin r) A := fun k m ↦
    Matrix.of fun l i ↦ ⟨K.coverE.φ k l (K'.coverE.e m i),
      K.coverE.φ_mem k l _ (K'.coverE.e_mem m i)⟩
  have hNM : ∀ k m l j, ∑ i, (N k m l i : P) * K'.coverE.φ m i (K.coverE.e k j) =
      if l = j then (K.coverE.f k : P) * K'.coverE.f m else 0 := by
    intro k m l j
    have := congrArg (K.coverE.φ k l) (K'.coverE.smul_eq m (K.coverE.e k j))
    simp only [map_smul, map_sum, smul_eq_mul, K.coverE.φ_e] at this
    simp only [N, Matrix.of_apply]
    rw [Finset.sum_congr rfl fun i _ ↦ mul_comm (K.coverE.φ k l (K'.coverE.e m i))
      (K'.coverE.φ m i (K.coverE.e k j)), ← this]
    split <;> simp [mul_comm]
  refine ⟨⟨σ.mapsTo_X hmap, σ.surjective_mod_X hsurj, fun x hx z hz h ↦ ?_⟩,
    ⟨hmap, hsurj, fun x hx z hz h ↦ ?_⟩, ⟨σ.mapsTo_Z hmap, σ.surjective_mod_Z hsurj,
      fun x hx z hz h ↦ ?_⟩⟩
  · refine injective_mod_of_forall K.coverX K'.coverX σ.X ha
      (fun (k : Fin K.coverE.size) (m : Fin K'.coverE.size) ↦
        K.coverE.f k * K'.coverE.f m * (g k m * q k m))
      (fun (k : Fin K.coverE.size) (m : Fin K'.coverE.size) ↦ q k m • N k m)
      (fun (k : Fin K.coverE.size) (m : Fin K'.coverE.size) l j ↦ ?_)
      (fun (k : Fin K.coverE.size) ↦ ?_) hx hz h
    · show ∑ i, ((q k m • N k m) l i : P) * K'.ξ m i (σ.X (T.β (K.coverE.e k j) (K.l k))) = _
      simp only [σ.map_β, K'.ξ_β, Matrix.smul_apply, smul_eq_mul, MulMemClass.coe_mul]
      rw [Finset.sum_congr rfl fun i _ ↦ show (q k m : P) * N k m l i *
        (K'.coverE.φ m i (K.coverE.e k j) * K'.ψ m (σ.Y (K.l k))) =
          (g k m * q k m : P) * ((N k m l i : P) * K'.coverE.φ m i (K.coverE.e k j)) by
        simp only [g]; ring, ← Finset.mul_sum, hNM]
      split <;> simp [mul_comm]
    · refine ⟨1, ?_⟩
      show (K.coverE.f k ^ 2) ^ 1 ∈ _
      rw [pow_one]
      exact hc k 1 _ fun m ↦ by rw [pow_one]
  · refine injective_mod_of_forall K.coverY K'.coverY σ.Y ha
      (fun (k : Fin K.coverE.size) (m : Fin K'.coverE.size) ↦ g k m * q k m)
      (fun (k : Fin K.coverE.size) (m : Fin K'.coverE.size) ↦ Matrix.of fun _ _ ↦ q k m)
      (fun (k : Fin K.coverE.size) (m : Fin K'.coverE.size) l j ↦ ?_)
      (fun (k : Fin K.coverE.size) ↦ ?_) hx hz h
    · show ∑ _i : Fin 1, (q k m : P) * K'.ψ m (σ.Y (K.l k)) = _
      rw [if_pos (Subsingleton.elim l j), Fin.sum_univ_one]
      exact mul_comm _ _
    · refine ⟨1, ?_⟩
      show K.coverE.f k ^ 1 ∈ _
      exact hc k 0 _ fun m ↦ by rw [pow_zero, one_mul]
  · have hη : ∀ k m, K.η k (S.α (K'.coverE.e m)) * K'.η m (S.α (K.coverE.e k)) =
        ((K.coverE.f k : P) * K'.coverE.f m) ^ r := fun k m ↦ by
      have := congrArg (K.η k) (K'.smul_eqK m (S.α (K.coverE.e k)))
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
      rw [mul_comm, ← this, K.η_α k (K.coverE.e k), K.φ_e_det, mul_pow, mul_comm]
    have hηmem : ∀ k m, K.η k (S.α (K'.coverE.e m)) ∈ A := fun k m ↦ by
      rw [K.η_α, Matrix.det_apply]
      refine Subalgebra.sum_mem _ fun s _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
      exact mul_mem (intCast_mem A _)
        (Subalgebra.prod_mem _ fun i _ ↦ K.coverE.φ_mem k _ _ (K'.coverE.e_mem m i))
    refine injective_mod_of_forall K.coverZ K'.coverZ σ.Z ha
      (fun (k : Fin K.coverE.size) (m : Fin K'.coverE.size) ↦
        (K.coverE.f k * K'.coverE.f m) ^ r * (g k m * q k m))
      (fun (k : Fin K.coverE.size) (m : Fin K'.coverE.size) ↦ Matrix.of fun _ _ ↦
        q k m * ⟨K.η k (S.α (K'.coverE.e m)), hηmem k m⟩)
      (fun (k : Fin K.coverE.size) (m : Fin K'.coverE.size) l j ↦ ?_)
      (fun (k : Fin K.coverE.size) ↦ ?_) hx hz h
    · show ∑ _i : Fin 1, ((q k m : P) * K.η k (S.α (K'.coverE.e m))) *
        K'.ζ m (σ.Z (T.γ (S.α (K.coverE.e k)) (K.l k))) = _
      rw [if_pos (Subsingleton.elim l j), Fin.sum_univ_one, σ.map_γ, K'.ζ_γ]
      simp only [g, MulMemClass.coe_mul, SubmonoidClass.coe_pow, ← hη]
      ring
    · refine ⟨1, ?_⟩
      show (K.coverE.f k ^ (r + 1)) ^ 1 ∈ _
      rw [pow_one]
      exact hc k r _ fun m ↦ rfl

end TripleHom

end DetCohomology.Weil
