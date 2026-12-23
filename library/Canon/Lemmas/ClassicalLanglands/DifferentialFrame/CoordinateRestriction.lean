import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.HolonomicLocalization
import Canon.Lemmas.ClassicalLanglands.Holonomic.Operations

/-!
# Restriction and integration in one coordinate

Let a frame `Φ'` of rank `n + 1` on `R'` have coordinates `x`, let `Φ` be a frame of rank `n` on
`R`, mapped to `R'`, and let `t` be the coordinate left out. For a module `M` of growth `n + 1`
over `Φ'`, a module over `Φ` compatibly embedded in the kernel of `x t` or of `∂ t` on `M`, or a
compatible quotient killing the multiples of `x t` or of `∂ t`, has growth `n`. So the inverse
image along a coordinate hyperplane and the direct image along the projection forgetting one
coordinate of a holonomic module are holonomic.

## Main results

* `DifferentialFrame.HasGrowth.of_injective_coord`,
  `DifferentialFrame.HasGrowth.of_surjective_coord`: inverse image to `x t = 0`.
* `DifferentialFrame.HasGrowth.of_injective_op`,
  `DifferentialFrame.HasGrowth.of_surjective_op`: direct image along the coordinate `t`.
-/

noncomputable section

open Module

namespace DifferentialFrame

variable {k R D R' D' : Type*} [Field k] [CommRing R] [Ring D] [CommRing R'] [Algebra k R']
  [Ring D'] [Algebra k D'] {n : ℕ} {Φ : DifferentialFrame R D n}
  {Φ' : DifferentialFrame R' D' (n + 1)} {σ σ' : Type*} {g : σ → R} {g' : σ' → R'}
  {M : Type*} [AddCommGroup M] [Module k M] [Module D' M] [IsScalarTower k D' M]
  {N : Type*} [AddCommGroup N] [Module k N] [Module D N]

/-- A module of growth `d` has a filtration moved one step by given coordinates, by finitely many
given functions and by the derivations, with the same growth. -/
theorem HasGrowth.exists_isFiltration_weylAction (x : Fin (n + 1) → R')
    (hx : ∀ i j, Φ'.der i (x j) = if i = j then 1 else 0) [Fintype σ] (y : σ → R')
    (hk : ∀ c, Φ'.coeff (algebraMap k R' c) = algebraMap k D' c)
    (hg : Algebra.adjoin k (Set.range g') = ⊤) {d : ℕ} (h : Φ'.HasGrowth k g' M d) :
    ∃ (F : ℕ → Submodule k M) (c : ℕ), (Φ'.weylAction (k := k) x hx M).IsFiltration F ∧
      (∀ s j, ∀ m ∈ F j, Φ'.coeff (y s) • m ∈ F (j + 1)) ∧
      (∀ i j, ∀ m ∈ F j, Φ'.op i • m ∈ F (j + 1)) ∧
      ∀ j, Module.finrank k (F j) ≤ c * (j + 1) ^ d := by
  obtain ⟨F, c, hF, hc⟩ := h
  choose a ha using hF.exists_coeff_mem hk hg
  set e := Finset.univ.sup (fun i => a (x i)) + Finset.univ.sup (fun s => a (y s)) + 1 with he
  have hop : ∀ i j, ∀ m ∈ F (e * j), Φ'.op i • m ∈ F (e * (j + 1)) := fun i j m hm =>
    hF.mono (by rw [Nat.mul_succ]; omega) (hF.op_mem i _ m hm)
  refine ⟨fun j => F (e * j), c * e ^ d, ⟨fun p q hpq => hF.mono (Nat.mul_le_mul_left _ hpq),
    fun j => hF.finite _, fun i j m hm => hF.mono ?_ (ha _ _ m hm), hop, fun m => ?_⟩,
    fun s j m hm => hF.mono ?_ (ha _ _ m hm), hop, fun j => (hc _).trans ?_⟩
  · have := Finset.le_sup (f := fun i => a (x i)) (Finset.mem_univ i)
    rw [Nat.mul_succ]
    omega
  · exact (hF.exhaustive m).imp fun j hj => hF.mono (Nat.le_mul_of_pos_left j (by omega)) hj
  · have := Finset.le_sup (f := fun s => a (y s)) (Finset.mem_univ s)
    rw [Nat.mul_succ]
    omega
  · rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [he]; nlinarith) d)

variable (φ : R → R') (t : Fin (n + 1))

omit [Algebra k R'] [Algebra k D'] [IsScalarTower k D' M] in
/-- The filtration induced on a compatibly embedded module. -/
theorem HasGrowth.of_comap {F : ℕ → Submodule k M} (hmono : Monotone F)
    (hfin : ∀ j, Module.Finite k (F j)) (hex : ∀ m, ∃ j, m ∈ F j)
    (hy : ∀ s j, ∀ m ∈ F j, Φ'.coeff (φ (g s)) • m ∈ F (j + 1))
    (hop' : ∀ i j, ∀ m ∈ F j, Φ'.op i • m ∈ F (j + 1)) {ι : N →ₗ[k] M}
    (hι : Function.Injective ι) (hcoeff : ∀ r m, ι (Φ.coeff r • m) = Φ'.coeff (φ r) • ι m)
    (hop : ∀ i m, ι (Φ.op i • m) = Φ'.op (t.succAbove i) • ι m) {c d : ℕ}
    (hc : ∀ j, finrank k ((F j).comap ι) ≤ c * (j + 1) ^ d) : Φ.HasGrowth k g N d := by
  refine ⟨fun j => (F j).comap ι, c, ⟨fun a b h => Submodule.comap_mono (hmono h), fun j => ?_,
    fun s j m hm => ?_, fun i j m hm => ?_, fun m => hex (ι m)⟩, hc⟩
  · have := hfin j
    exact Module.Finite.of_injective (ι.restrict (q := F j) fun _ hm => hm)
      fun a b h => Subtype.ext (hι (congrArg Subtype.val h :))
  · rw [Submodule.mem_comap, hcoeff]
    exact hy s j _ hm
  · rw [Submodule.mem_comap, hop]
    exact hop' _ j _ hm

omit [Algebra k R'] [Algebra k D'] [IsScalarTower k D' M] in
/-- The filtration induced on a compatible quotient. -/
theorem HasGrowth.of_map {F : ℕ → Submodule k M} (hmono : Monotone F)
    (hfin : ∀ j, Module.Finite k (F j)) (hex : ∀ m, ∃ j, m ∈ F j)
    (hy : ∀ s j, ∀ m ∈ F j, Φ'.coeff (φ (g s)) • m ∈ F (j + 1))
    (hop' : ∀ i j, ∀ m ∈ F j, Φ'.op i • m ∈ F (j + 1)) {π : M →ₗ[k] N}
    (hπ : Function.Surjective π) (hcoeff : ∀ r m, π (Φ'.coeff (φ r) • m) = Φ.coeff r • π m)
    (hop : ∀ i m, π (Φ'.op (t.succAbove i) • m) = Φ.op i • π m) {c d : ℕ}
    (hc : ∀ j, finrank k ((F j).map π) ≤ c * (j + 1) ^ d) : Φ.HasGrowth k g N d := by
  refine ⟨fun j => (F j).map π, c, ⟨fun a b h => Submodule.map_mono (hmono h),
    fun j => have := hfin j; inferInstance, ?_, ?_, fun n => ?_⟩, hc⟩
  · rintro s j _ ⟨m, hm, rfl⟩
    exact ⟨_, hy s j m hm, hcoeff _ _⟩
  · rintro i j _ ⟨m, hm, rfl⟩
    exact ⟨_, hop' _ j m hm, hop _ _⟩
  · obtain ⟨m, rfl⟩ := hπ n
    exact (hex m).imp fun j hj => ⟨m, hj, rfl⟩

variable {φ t} [CharZero k] (x : Fin (n + 1) → R')
  (hx : ∀ i j, Φ'.der i (x j) = if i = j then 1 else 0) [Finite σ]
  (hk : ∀ c, Φ'.coeff (algebraMap k R' c) = algebraMap k D' c)
  (hg : Algebra.adjoin k (Set.range g') = ⊤) (h : Φ'.HasGrowth k g' M (n + 1))

include hx hk hg h

/-- **Inverse image to a coordinate hyperplane, kernel**: a module compatibly embedded in the
kernel of a coordinate has growth one less. -/
theorem HasGrowth.of_injective_coord {ι : N →ₗ[k] M} (hι : Function.Injective ι)
    (hcoeff : ∀ r m, ι (Φ.coeff r • m) = Φ'.coeff (φ r) • ι m)
    (hop : ∀ i m, ι (Φ.op i • m) = Φ'.op (t.succAbove i) • ι m)
    (hker : ∀ m, Φ'.coeff (x t) • ι m = 0) : Φ.HasGrowth k g N n := by
  have := Fintype.ofFinite σ
  obtain ⟨F, c, hF, hy, hop', hc⟩ := h.exists_isFiltration_weylAction x hx (φ ∘ g) hk hg
  exact of_comap φ t hF.mono hF.finite hF.exhaustive hy hop' hι hcoeff hop
    (hF.finrank_comap_le hc t hι hker)

/-- **Inverse image to a coordinate hyperplane, cokernel**: a compatible quotient killing the
multiples of a coordinate has growth one less. -/
theorem HasGrowth.of_surjective_coord {π : M →ₗ[k] N} (hπ : Function.Surjective π)
    (hcoeff : ∀ r m, π (Φ'.coeff (φ r) • m) = Φ.coeff r • π m)
    (hop : ∀ i m, π (Φ'.op (t.succAbove i) • m) = Φ.op i • π m)
    (hker : ∀ m, π (Φ'.coeff (x t) • m) = 0) : Φ.HasGrowth k g N n := by
  have := Fintype.ofFinite σ
  obtain ⟨F, c, hF, hy, hop', hc⟩ := h.exists_isFiltration_weylAction x hx (φ ∘ g) hk hg
  exact of_map φ t hF.mono hF.finite hF.exhaustive hy hop' hπ hcoeff hop
    (hF.finrank_map_le hc t hker)

/-- **Direct image along a coordinate, kernel**: a module compatibly embedded in the kernel of a
derivation of the frame has growth one less. -/
theorem HasGrowth.of_injective_op {ι : N →ₗ[k] M} (hι : Function.Injective ι)
    (hcoeff : ∀ r m, ι (Φ.coeff r • m) = Φ'.coeff (φ r) • ι m)
    (hop : ∀ i m, ι (Φ.op i • m) = Φ'.op (t.succAbove i) • ι m)
    (hker : ∀ m, Φ'.op t • ι m = 0) : Φ.HasGrowth k g N n := by
  have := Fintype.ofFinite σ
  obtain ⟨F, c, hF, hy, hop', hc⟩ := h.exists_isFiltration_weylAction x hx (φ ∘ g) hk hg
  exact of_comap φ t hF.mono hF.finite hF.exhaustive hy hop' hι hcoeff hop
    ((hF.fourier t).finrank_comap_le hc t hι fun m => by
      rw [WeylAction.fourier_X_self]
      exact hker m)

/-- **Direct image along a coordinate, cokernel**: a compatible quotient killing the image of a
derivation of the frame has growth one less. -/
theorem HasGrowth.of_surjective_op {π : M →ₗ[k] N} (hπ : Function.Surjective π)
    (hcoeff : ∀ r m, π (Φ'.coeff (φ r) • m) = Φ.coeff r • π m)
    (hop : ∀ i m, π (Φ'.op (t.succAbove i) • m) = Φ.op i • π m)
    (hker : ∀ m, π (Φ'.op t • m) = 0) : Φ.HasGrowth k g N n := by
  have := Fintype.ofFinite σ
  obtain ⟨F, c, hF, hy, hop', hc⟩ := h.exists_isFiltration_weylAction x hx (φ ∘ g) hk hg
  exact of_map φ t hF.mono hF.finite hF.exhaustive hy hop' hπ hcoeff hop
    ((hF.fourier t).finrank_map_le hc t fun m => by
      rw [WeylAction.fourier_X_self]
      exact hker m)

end DifferentialFrame
