import Canon.Lemmas.ComplementaryLemmas.KacMoodyModules.Polar
import Canon.RepresentationTheory.HarishChandraModule.Profinite
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The arc algebra is profinite-dimensional

For a finite-dimensional Lie algebra `g` the loops in `t g[[t]]` form a subalgebra of the affine
algebra `ĝ_κ`, and the ideals `t ^ (n + 1) g[[t]]` make it a profinite-dimensional Lie algebra: they
have finite codimension, their intersection is zero, and every compatible family of classes comes
from an element.
-/

universe u v

open scoped TensorProduct
open LieAlgebra FormalAffineKacMoody LieModule.Cohomology ComplementaryLemmas.Sugawara Module

noncomputable section

namespace ComplementaryLemmas.LoopDatum

open KacMoodyModules

variable {k : Type u} [Field k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- The bracket of `t ^ m g[[t]]` and `t ^ n g[[t]]` lies in `t ^ (m + n) g[[t]]`. -/
theorem lie_mem_congruence {m n : ℕ} {u u' : formalLoopAlgebra k g}
    (hu : u ∈ FormalLoopAlgebra.congruence k g m) (hu' : u' ∈ FormalLoopAlgebra.congruence k g n) :
    ⁅u, u'⁆ ∈ FormalLoopAlgebra.congruence k g (m + n) := by
  refine congruence_induction (P := fun u => ⁅u, u'⁆ ∈ FormalLoopAlgebra.congruence k g (m + n))
    (by rw [loop_zero_lie]; exact zero_mem _)
    (fun u v hu hv => by rw [loop_add_lie]; exact add_mem hu hv) (fun f x hf => ?_) hu
  refine congruence_induction
    (P := fun u' => ⁅f ⊗ₜ[k] x, u'⁆ ∈ FormalLoopAlgebra.congruence k g (m + n))
    (by rw [loop_lie_zero]; exact zero_mem _)
    (fun u v hu hv => by rw [loop_lie_add]; exact add_mem hu hv) (fun h y hh => ?_) hu'
  rw [ExtendScalars.bracket_tmul]
  exact tmul_mem_congruence _ _ fun i hi => coeff_mul_eq_zero hf hh (by omega)

section Coordinates

variable {ι : Type*} (b : Basis ι k g)

/-- The coordinates of a loop with respect to a basis of the Lie algebra: Laurent series. -/
def coord (i : ι) : formalLoopAlgebra k g →ₗ[k] LaurentSeries k :=
  (TensorProduct.rid k (LaurentSeries k)).toLinearMap ∘ₗ (b.coord i).lTensor (LaurentSeries k)

theorem coord_tmul (i : ι) (f : LaurentSeries k) (x : g) :
    coord b i (f ⊗ₜ[k] x) = b.repr x i • f := by
  simp [coord]

theorem sum_coord_tmul [Fintype ι] (u : formalLoopAlgebra k g) :
    ∑ i, coord b i u ⊗ₜ[k] b i = u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv =>
    conv_rhs => rw [← hu, ← hv]
    simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
  | tmul f x =>
    conv_rhs => rw [← b.sum_repr x, TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [coord_tmul, TensorProduct.smul_tmul]

/-- A loop lies in `t ^ N g[[t]]` if and only if its coordinates have order at least `N`. -/
theorem mem_congruence_iff [Finite ι] {N : ℕ} {u : formalLoopAlgebra k g} :
    u ∈ FormalLoopAlgebra.congruence k g N ↔ ∀ i, ∀ m < (N : ℤ), (coord b i u).coeff m = 0 := by
  have := Fintype.ofFinite ι
  refine ⟨fun hu i m hm => ?_, fun h => ?_⟩
  · refine congruence_induction (P := fun u => (coord b i u).coeff m = 0) (by simp)
      (fun u v hu hv => by simp [hu, hv]) (fun f x hf => ?_) hu
    rw [coord_tmul, HahnSeries.coeff_smul, hf m hm, smul_zero]
  · rw [← sum_coord_tmul b u]
    exact Submodule.sum_mem _ fun i _ => tmul_mem_congruence _ _ (h i)

end Coordinates

section Complete

variable [FiniteDimensional k g]

/-- A loop of infinite order is zero. -/
theorem eq_zero_of_forall_mem_congruence {u : formalLoopAlgebra k g}
    (hu : ∀ n : ℕ, u ∈ FormalLoopAlgebra.congruence k g n) : u = 0 := by
  let b := Module.finBasis k g
  refine (sum_coord_tmul b u).symm.trans (Finset.sum_eq_zero fun i _ => ?_)
  have h : coord b i u = 0 := HahnSeries.ext <| funext fun m =>
    (mem_congruence_iff b).1 (hu (m.toNat + 1)) i m (by omega)
  rw [h, TensorProduct.zero_tmul]

/-- The arc algebra `t g[[t]]` is complete. -/
theorem exists_forall_sub_mem_congruence (u : ℕ → formalLoopAlgebra k g)
    (hu : ∀ n, u n ∈ FormalLoopAlgebra.congruence k g 1)
    (hdiff : ∀ m n, m ≤ n → u n - u m ∈ FormalLoopAlgebra.congruence k g (m + 1)) :
    ∃ x ∈ FormalLoopAlgebra.congruence k g 1,
      ∀ n, x - u n ∈ FormalLoopAlgebra.congruence k g (n + 1) := by
  let b := Module.finBasis k g
  let X (i) : LaurentSeries k :=
    HahnSeries.ofPowerSeries ℤ k (PowerSeries.mk fun m => (coord b i (u m)).coeff m)
  have hx (i) : coord b i (∑ i, X i ⊗ₜ[k] b i) = X i := by
    rw [map_sum, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), coord_tmul, b.repr_self,
      Finsupp.single_eq_same, one_smul]
    rw [coord_tmul, b.repr_self, Finsupp.single_eq_of_ne hj.symm, zero_smul]
  have h1 (n : ℕ) : ∑ i, X i ⊗ₜ[k] b i - u n ∈ FormalLoopAlgebra.congruence k g (n + 1) := by
    refine (mem_congruence_iff b).2 fun i m hm => ?_
    rw [map_sub, HahnSeries.coeff_sub, hx]
    rcases lt_or_ge m 0 with h0 | h0
    · have hX : (X i).coeff m = 0 := by
        change (HahnSeries.ofPowerSeries ℤ k _).coeff m = 0
        rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
        rintro ⟨j, rfl⟩
        exact absurd h0 (not_lt.2 (Int.natCast_nonneg j))
      rw [(mem_congruence_iff b).1 (hu n) i m (by omega), sub_zero, hX]
    · lift m to ℕ using h0
      have := (mem_congruence_iff b).1 (hdiff m n (by omega)) i m (by omega)
      rw [map_sub, HahnSeries.coeff_sub, sub_eq_zero] at this
      rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk, this, sub_self]
  exact ⟨_, by simpa using add_mem (h1 0) (hu 0), h1⟩

end Complete

variable [CharZero k] (κ : LinearMap.BilinForm k g) (hκ : κ.lieInvariant g) (hκs : κ.IsSymm)

/-- The element of the affine algebra given by a loop. -/
def ofLoop : formalLoopAlgebra k g →ₗ[k] FormalAffineKacMoody k g κ hκ hκs where
  toFun u := ofProd _ (u, 0)
  map_add' u v := by rw [← of_add, Prod.mk_add_mk, add_zero]
  map_smul' c u := by rw [RingHom.id_apply, ← of_smul, Prod.smul_mk, smul_zero]

theorem ofLoop_injective : Function.Injective (ofLoop κ hκ hκs) := fun _ _ h =>
  congrArg Prod.fst ((ofProd (kacMoodyCocycle k g κ hκ hκs)).injective h)

variable {κ hκ hκs} in
/-- The bracket of two loops without a pole in the affine algebra has no central part. -/
theorem lie_ofLoop {u v : formalLoopAlgebra k g} (hu : u ∈ FormalLoopAlgebra.congruence k g 0)
    (hv : v ∈ FormalLoopAlgebra.congruence k g 0) :
    ⁅ofLoop κ hκ hκs u, ofLoop κ hκ hκs v⁆ = ofLoop κ hκ hκs ⁅u, v⁆ := by
  have h0 := cocycleMap_congruence_zero (κ := κ) (hκ := hκ) (hκs := hκs) hu hv
  change ⁅ofProd (kacMoodyCocycle k g κ hκ hκs) (u, 0), ofProd _ (v, 0)⁆ = ofProd _ (⁅u, v⁆, 0)
  rw [bracket_ofTwoCocycle]
  congr 1
  refine Prod.ext rfl ?_
  simpa [trivial_lie_zero] using h0

/-- The subalgebra `t ^ n g[[t]]` of the affine algebra. -/
def arcs (n : ℕ) : LieSubalgebra k (FormalAffineKacMoody k g κ hκ hκs) where
  toSubmodule := (FormalLoopAlgebra.congruence k g n).map (ofLoop κ hκ hκs)
  lie_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    rw [lie_ofLoop (congruence_anti (Nat.zero_le n) hu) (congruence_anti (Nat.zero_le n) hv)]
    exact ⟨_, congruence_anti (Nat.le_add_right n n) (lie_mem_congruence hu hv), rfl⟩

variable {κ hκ hκs} in
theorem ofLoop_mem_arcs {n : ℕ} {u : formalLoopAlgebra k g} :
    ofLoop κ hκ hκs u ∈ arcs κ hκ hκs n ↔ u ∈ FormalLoopAlgebra.congruence k g n :=
  ⟨fun ⟨_, hv, h⟩ => ofLoop_injective κ hκ hκs h ▸ hv, fun h => ⟨u, h, rfl⟩⟩

theorem arcs_antitone : Antitone (arcs κ hκ hκs) := fun _ _ h =>
  Submodule.map_mono (congruence_anti h)

/-- The bracket of `t ^ m g[[t]]` and `t ^ n g[[t]]` in the affine algebra. -/
theorem lie_mem_arcs {m n : ℕ} {x y : FormalAffineKacMoody k g κ hκ hκs}
    (hx : x ∈ arcs κ hκ hκs m) (hy : y ∈ arcs κ hκ hκs n) : ⁅x, y⁆ ∈ arcs κ hκ hκs (m + n) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  rw [lie_ofLoop (congruence_anti (Nat.zero_le m) hu) (congruence_anti (Nat.zero_le n) hv)]
  exact ⟨_, lie_mem_congruence hu hv, rfl⟩

/-- The ideal `t ^ (n + 1) g[[t]]` of `t g[[t]]`. -/
def arcIdeal (n : ℕ) : LieIdeal k (arcs κ hκ hκs 1) where
  toSubmodule := (arcs κ hκ hκs (n + 1)).toSubmodule.comap (arcs κ hκ hκs 1).toSubmodule.subtype
  lie_mem {x _} hy := arcs_antitone κ hκ hκs (Nat.le_add_left _ _) (lie_mem_arcs κ hκ hκs x.2 hy)

variable {κ hκ hκs} in
theorem mem_arcIdeal {n : ℕ} {x : arcs κ hκ hκs 1} :
    x ∈ arcIdeal κ hκ hκs n ↔ (x : FormalAffineKacMoody k g κ hκ hκs) ∈ arcs κ hκ hκs (n + 1) :=
  Iff.rfl

/-- The ideals `t ^ (n + 1) g[[t]]` make `t g[[t]]` a profinite-dimensional Lie algebra. -/
def arcProfinite [FiniteDimensional k g] : ProfiniteStructure k (arcs κ hκ hκs 1) ℕ where
  ideal := arcIdeal κ hκ hκs
  antitone _ _ h _ hx := arcs_antitone κ hκ hκs (Nat.succ_le_succ h) hx
  finiteCodim n := by
    let b := Module.finBasis k g
    let toLoop : FormalAffineKacMoody k g κ hκ hκs →ₗ[k] formalLoopAlgebra k g :=
      { toFun z := ((ofProd _).symm z).1
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    let φ : arcs κ hκ hκs 1 →ₗ[k] Fin (n + 1) × Fin (finrank k g) → k :=
      LinearMap.pi fun p => HahnSeries.coeff.linearMap (p.1 : ℤ) ∘ₗ coord b p.2 ∘ₗ toLoop ∘ₗ
        (arcs κ hκ hκs 1).toSubmodule.subtype
    have h : (arcIdeal κ hκ hκs n : Submodule k (arcs κ hκ hκs 1)) = LinearMap.ker φ := by
      ext ⟨z, hz⟩
      obtain ⟨u, hu, rfl⟩ := id hz
      refine (ofLoop_mem_arcs.trans (mem_congruence_iff b)).trans ⟨fun h => ?_, fun h i m hm => ?_⟩
      · exact funext fun p => h p.2 _ (by exact_mod_cast p.1.2)
      · rcases lt_or_ge m 0 with h0 | h0
        · exact (mem_congruence_iff b).1 hu i m (by omega)
        · lift m to ℕ using h0
          exact congrFun (LinearMap.mem_ker.1 h) (⟨m, by exact_mod_cast hm⟩, i)
    rw [h]
    exact Module.Finite.equiv φ.quotKerEquivRange.symm
  iInf_eq_bot := eq_bot_iff.2 fun x hx => by
    obtain ⟨u, -, hux⟩ := x.2
    have h0 : u = 0 := eq_zero_of_forall_mem_congruence fun n =>
      congruence_anti (Nat.le_succ n) <| (ofLoop_mem_arcs (κ := κ) (hκ := hκ) (hκs := hκs)).1 <|
        hux ▸ mem_arcIdeal.1 ((LieSubmodule.mem_iInf _).1 hx n)
    exact (LieSubmodule.mem_bot _).2 <| Subtype.ext <|
      hux.symm.trans ((congrArg (ofLoop κ hκ hκs) h0).trans (map_zero _))
  complete f hf := by
    choose u hu hfu using fun n => (f n).2
    obtain ⟨x, hx, h⟩ := exists_forall_sub_mem_congruence u hu fun m n hmn =>
      (ofLoop_mem_arcs (κ := κ) (hκ := hκ) (hκs := hκs)).1 <| by
        rw [map_sub, hfu, hfu]
        exact mem_arcIdeal.1 (hf m n hmn)
    refine ⟨⟨ofLoop κ hκ hκs x, ofLoop_mem_arcs.2 hx⟩, fun n => mem_arcIdeal.2 ?_⟩
    have := (ofLoop_mem_arcs (κ := κ) (hκ := hκ) (hκs := hκs)).2 (h n)
    rwa [map_sub, hfu] at this

/-- The Lie algebra `t g[[t]]` is the limit of nilpotent Lie algebras. -/
theorem lowerCentralSeries_le_arcIdeal (n : ℕ) :
    LieModule.lowerCentralSeries k (arcs κ hκ hκs 1) (arcs κ hκ hκs 1) n ≤ arcIdeal κ hκ hκs n := by
  induction n with
  | zero => exact fun x _ => x.2
  | succ n ih =>
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
    intro x _ y hy
    have := lie_mem_arcs κ hκ hκs x.2 (mem_arcIdeal.1 (ih hy))
    rwa [add_comm] at this

/-- The constant loops, as a homomorphism from the Lie algebra to the affine algebra. -/
def constantLoop : g →ₗ⁅k⁆ FormalAffineKacMoody k g κ hκ hκs where
  toLinearMap := ofLoop κ hκ hκs ∘ₗ TensorProduct.mk k (LaurentSeries k) g 1
  map_lie' {x y} := by
    have h (x : g) : (1 : LaurentSeries k) ⊗ₜ[k] x ∈ FormalLoopAlgebra.congruence k g 0 :=
      tmul_mem_congruence _ _ fun m hm => HahnSeries.coeff_single_of_ne (by omega)
    refine Eq.trans ?_ (lie_ofLoop (h x) (h y)).symm
    rw [ExtendScalars.bracket_tmul, mul_one]
    rfl

theorem constantLoop_injective : Function.Injective (constantLoop κ hκ hκs) := fun x y h => by
  have h0 (x : g) : FormalLoopAlgebra.evalZero k g ((1 : LaurentSeries k) ⊗ₜ[k] x) = x := by
    simp [FormalLoopAlgebra.evalZero]
  rw [← h0 x, ← h0 y]
  exact congrArg _ (ofLoop_injective κ hκ hκs h)

/-- The bracket of a constant loop and any loop has no central part. -/
theorem lie_constantLoop (x y : g) (f : LaurentSeries k) :
    ⁅constantLoop κ hκ hκs x, ofLoop κ hκ hκs (f ⊗ₜ[k] y)⁆ = ofLoop κ hκ hκs (f ⊗ₜ[k] ⁅x, y⁆) := by
  have h0 : cocycleMap k g κ hκ hκs ((1 : LaurentSeries k) ⊗ₜ[k] x) (f ⊗ₜ[k] y) = 0 :=
    (TrivialLieModule.equiv k _ k).injective <| by
      rw [equiv_cocycleMap_tmul, Derivation.map_one_eq_zero, zero_mul, HahnSeries.coeff_zero,
        zero_mul, map_zero]
  change ⁅ofProd (kacMoodyCocycle k g κ hκ hκs) (1 ⊗ₜ[k] x, 0), ofProd _ (f ⊗ₜ[k] y, 0)⁆ =
    ofProd _ (f ⊗ₜ[k] ⁅x, y⁆, 0)
  rw [bracket_ofTwoCocycle]
  congr 1
  refine Prod.ext ?_ ?_
  · exact (ExtendScalars.bracket_tmul ..).trans (by rw [one_mul])
  · simpa [trivial_lie_zero] using h0

end ComplementaryLemmas.LoopDatum
