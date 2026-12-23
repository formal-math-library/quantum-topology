/-
The splitting of the bordered group of two cones and two circles along a separating torus.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.VerticalComponent
import Canon.Lemmas.LowDimensionalTopology.AmalgamCosetTree
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.BoundaryWord
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.ConeOrders
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.CyclicWord
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Split
import Canon.Other.Proofs.Lemmas.GroupTheory.TreeSplitting

/-!
# The tree of a cabling torus

The group of a planar piece with two cones and two circles splits along the fibre and the circle
around one cone and one boundary circle.  Both boundary subgroups fix vertices of the tree, no
vertex is fixed by all, and a subgroup of the group of an edge is abelian and, unless it is
cyclic, has a power of the fibre, sees every class that kills the fibre and is not zero, and has
an element no power of which is conjugate into a boundary subgroup.

Route: modulo the fibre the group is the free product of the two cones and the first circle, which
is the amalgam of two subgroups along the circle; in the free product of the cones and a group of
order two, with that circle of order two, both boundary circles have infinite order.

## Main results

* `LowDimensionalTopology.SeifertBordered.exists_cableTree`
-/

open Monoid NormalSurfaces.SeifertClass
open Canon.TreeSplitting (PreservesAdj NoInversion)

namespace LowDimensionalTopology.SeifertBordered

variable {α : Fin 2 → ℕ} {β : Fin 2 → ℤ}

/-- A product of two letters of different factors has infinite order. -/
private theorem mul_zpow_ne_one {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {i j : ι}
    (hij : i ≠ j) {a : G i} {b : G j} (ha : a ≠ 1) (hb : b ≠ 1) {n : ℤ} (hn : n ≠ 0) :
    (CoprodI.of a * CoprodI.of b : CoprodI G) ^ n ≠ 1 := by
  classical
  let w : CoprodI.Word G := ⟨[⟨i, a⟩, ⟨j, b⟩], by simp [ha, hb], by simp [hij]⟩
  have hw : w.prod = CoprodI.of a * CoprodI.of b := by simp [w, CoprodI.Word.prod]
  rw [← hw]
  exact FreeProduct.zpow_ne_one (by simpa [w] using hij.symm) (by simp [w]) hn

/-- The generator of the first cone. -/
private def unit₀ : FactorProduct true 0 1 α := factorUnit (.inl 0)

/-- The generator of the second cone. -/
private def unit₁ : FactorProduct true 0 1 α := factorUnit (.inl 1)

/-- The first boundary circle. -/
private def unit₂ : FactorProduct true 0 1 α := factorUnit (.inr (.inl 0))

/-- Values of the three generators give a homomorphism. -/
private theorem exists_hom {W : Type*} [Group W] (a b c : W) (ha : a ^ α 0 = 1)
    (hb : b ^ α 1 = 1) :
    ∃ Θ : FactorProduct true 0 1 α →* W, Θ unit₀ = a ∧ Θ unit₁ = b ∧ Θ unit₂ = c ∧
      Θ lastValue = (a * b * c)⁻¹ := by
  let U : Fin 2 ⊕ (Fin 1 ⊕ Fin 0 × cond true Bool Unit) → W :=
    Sum.elim ![a, b] (Sum.elim (fun _ => c) fun p => p.1.elim0)
  obtain ⟨Θ, hΘ, hlast⟩ := exists_factorHom (α := α) (ε := true) (g := 0) (m := 1) U (by
    rintro (i | j | p)
    · fin_cases i <;> simp [U, ha, hb]
    · simp
    · exact p.1.elim0)
  refine ⟨Θ, hΘ _, hΘ _, hΘ _, ?_⟩
  rw [← inv_inj, ← map_inv, hlast]
  simp [U, surfaceWord_eq, mul_assoc]

/-- Homomorphisms that agree on the three generators are equal. -/
private theorem hom_ext {W : Type*} [Group W] {f f' : FactorProduct true 0 1 α →* W}
    (h₀ : f unit₀ = f' unit₀) (h₁ : f unit₁ = f' unit₁) (h₂ : f unit₂ = f' unit₂) : f = f' := by
  have hx : ∀ x, f (factorUnit x) = f' (factorUnit x) := by
    rintro (i | j | p)
    · fin_cases i
      exacts [h₀, h₁]
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact h₂
    · exact p.1.elim0
  refine CoprodI.ext_hom _ _ fun x => MonoidHom.ext fun a => ?_
  obtain ⟨e, -, he⟩ := exists_zpow_factorUnit x a
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, he, map_zpow, map_zpow, hx]

/-- The generators of the two sides. -/
private def sideGens : Bool → Set (FactorProduct true 0 1 α) :=
  fun i => cond i {unit₁, unit₂} {unit₀, unit₁ * unit₂}

/-- The amalgamated subgroup is on both sides. -/
private theorem zpowers_le (i : Bool) :
    Subgroup.zpowers (unit₁ * unit₂) ≤ Subgroup.closure (sideGens (α := α) i) :=
  Subgroup.zpowers_le.2 <| by
    cases i
    · exact Subgroup.subset_closure (by simp [sideGens])
    · exact mul_mem (Subgroup.subset_closure (by simp [sideGens]))
        (Subgroup.subset_closure (by simp [sideGens]))

/-- The free product is the amalgam of the two sides. -/
private theorem exists_amalgam :
    ∃ Φ : PushoutI (fun i => Subgroup.inclusion (zpowers_le (α := α) i)) →*
        FactorProduct true 0 1 α,
      (∀ i x, Φ (PushoutI.of i x) = x) ∧ Function.Bijective Φ := by
  let φ := fun i => Subgroup.inclusion (zpowers_le (α := α) i)
  let Φ : PushoutI φ →* FactorProduct true 0 1 α :=
    PushoutI.lift (fun _ => Subgroup.subtype _) (Subgroup.subtype _) fun _ => MonoidHom.ext fun _ =>
      rfl
  have hΦ : ∀ i x, Φ (PushoutI.of i x) = x := fun i x => PushoutI.lift_of _ _ _ _
  have h₀ : unit₀ ∈ Subgroup.closure (sideGens (α := α) false) :=
    Subgroup.subset_closure (by simp [sideGens])
  have h₁ : unit₁ ∈ Subgroup.closure (sideGens (α := α) true) :=
    Subgroup.subset_closure (by simp [sideGens])
  have h₂ : unit₂ ∈ Subgroup.closure (sideGens (α := α) true) :=
    Subgroup.subset_closure (by simp [sideGens])
  have hpow : ∀ (i : Bool) (k : Fin 2) (x : Subgroup.closure (sideGens (α := α) i)),
      (x : FactorProduct true 0 1 α) = factorUnit (.inl k) →
        PushoutI.of (φ := φ) i x ^ α k = 1 := fun i k x hx => by
    rw [← map_pow, show x ^ α k = 1 from Subtype.ext (by
      rw [SubgroupClass.coe_pow, hx,
        ← orderOf_factorUnit_inl (ε := true) (g := 0) (m := 1) (α := α) k,
        pow_orderOf_eq_one]
      rfl), map_one]
  obtain ⟨Ψ, e₀, e₁, e₂, -⟩ := exists_hom (α := α) (PushoutI.of (φ := φ) false ⟨_, h₀⟩)
    (PushoutI.of (φ := φ) true ⟨_, h₁⟩) (PushoutI.of (φ := φ) true ⟨_, h₂⟩)
    (hpow _ 0 _ rfl) (hpow _ 1 _ rfl)
  have hΦΨ : Φ.comp Ψ = MonoidHom.id _ :=
    hom_ext (by simp [e₀, hΦ]) (by simp [e₁, hΦ]) (by simp [e₂, hΦ])
  have hΨΦ : Ψ.comp Φ = MonoidHom.id _ := by
    refine PushoutI.hom_ext_nonempty fun i => MonoidHom.ext fun ⟨x, hx⟩ => ?_
    simp only [MonoidHom.comp_apply, hΦ, MonoidHom.id_apply]
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      cases i
      · rcases hx with rfl | rfl
        · exact e₀
        · rw [map_mul, e₁, e₂, ← map_mul]
          exact (PushoutI.of_apply_eq_base φ true ⟨_, Subgroup.mem_zpowers _⟩).trans
            (PushoutI.of_apply_eq_base φ false ⟨_, Subgroup.mem_zpowers _⟩).symm
      · rcases hx with rfl | rfl
        exacts [e₁, e₂]
    | one => exact (map_one Ψ).trans (map_one (PushoutI.of (φ := φ) i)).symm
    | mul x y hx hy hx' hy' =>
      rw [map_mul, hx', hy', ← map_mul]
      rfl
    | inv x hx hx' =>
      rw [map_inv, hx', ← map_inv]
      rfl
  exact ⟨Φ, hΦ, Function.bijective_iff_has_inverse.2
    ⟨Ψ, fun x => DFunLike.congr_fun hΨΦ x, fun x => DFunLike.congr_fun hΦΨ x⟩⟩

/-- Neither side is everything. -/
private theorem closure_ne_top (hα : ∀ i, 2 ≤ α i) (i : Bool) :
    Subgroup.closure (sideGens (α := α) i) ≠ ⊤ := by
  have hgen : ∀ k, (Multiplicative.ofAdd (1 : ZMod (α k))) ≠ 1 ∧
      Multiplicative.ofAdd (1 : ZMod (α k)) ^ α k = 1 := fun k => by
    have : Fact (1 < α k) := ⟨hα k⟩
    exact ⟨fun h => one_ne_zero (ofAdd_eq_one.1 h),
      Multiplicative.toAdd.injective (by simp)⟩
  intro htop
  cases i
  · obtain ⟨Θ, e₀, e₁, e₂, -⟩ := exists_hom (α := α) (1 : Multiplicative (ZMod (α 1)))
      (.ofAdd 1) (.ofAdd 1)⁻¹ (one_pow _) (hgen 1).2
    have : Subgroup.closure (sideGens (α := α) false) ≤ Θ.ker := (Subgroup.closure_le _).2 (by
      rintro _ (rfl | rfl) <;> simp [e₀, e₁, e₂])
    exact (hgen 1).1 (e₁.symm.trans (MonoidHom.mem_ker.1 (this (htop ▸ trivial))))
  · obtain ⟨Θ, e₀, e₁, e₂, -⟩ := exists_hom (α := α) (.ofAdd 1 : Multiplicative (ZMod (α 0)))
      1 1 (hgen 0).2 (one_pow _)
    have : Subgroup.closure (sideGens (α := α) true) ≤ Θ.ker := (Subgroup.closure_le _).2 (by
      rintro _ (rfl | rfl) <;> simp [e₁, e₂])
    exact (hgen 0).1 (e₀.symm.trans (MonoidHom.mem_ker.1 (this (htop ▸ trivial))))

/-- No power of the amalgamated element is conjugate to a power of a boundary circle, in the free
product of the cones and a group of order two. -/
private theorem exists_detect (hα : ∀ i, 2 ≤ α i) :
    ∃ (W : Type) (_ : Group W) (Θ : FactorProduct true 0 1 α →* W),
      Θ (unit₁ * unit₂) ^ 2 = 1 ∧ ∀ p : ℤ, p ≠ 0 →
        Θ unit₂ ^ p ≠ 1 ∧ Θ lastValue ^ p ≠ 1 := by
  let o : Fin 3 → ℕ := ![α 0, α 1, 2]
  let F : Fin 3 → Type := fun x => Multiplicative (ZMod (o x))
  have ho : ∀ x, 2 ≤ o x := fun x => by fin_cases x <;> simp [o, hα]
  let t : ∀ x, F x := fun x => .ofAdd (1 : ZMod (o x))
  have ht : ∀ x, t x ≠ 1 ∧ t x ^ o x = 1 := fun x => by
    have : Fact (1 < o x) := ⟨ho x⟩
    refine ⟨fun h => one_ne_zero (ofAdd_eq_one.1 h), ?_⟩
    show Multiplicative.ofAdd (1 : ZMod (o x)) ^ o x = 1
    rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero]
  let u : Fin 3 → CoprodI F := fun x => CoprodI.of (t x)
  have hu : ∀ x, u x ^ o x = 1 := fun x => by simp only [u, ← map_pow, (ht x).2, map_one]
  obtain ⟨Θ, -, e₁, e₂, e₃⟩ := exists_hom (α := α) (u 0) (u 1) ((u 1)⁻¹ * u 2) (hu 0) (hu 1)
  refine ⟨CoprodI F, inferInstance, Θ, ?_, fun p hp => ⟨?_, ?_⟩⟩
  · rw [map_mul, e₁, e₂, mul_inv_cancel_left]
    exact hu 2
  · rw [e₂, show (u 1)⁻¹ = CoprodI.of (t 1)⁻¹ from (map_inv _ _).symm]
    exact mul_zpow_ne_one (by decide) (inv_ne_one.2 (ht 1).1) (ht 2).1 hp
  · rw [e₃, ← mul_assoc, mul_inv_cancel_right, inv_zpow', ]
    exact mul_zpow_ne_one (by decide) (ht 0).1 (ht 2).1 (neg_ne_zero.2 hp)

/-- A planar group keeps the orientation, so its fibre is central. -/
private theorem commute_fibre {n : ℕ} (x : BorderedGroup true 0 n α β) : Commute x fibre := by
  refine commute_fibre_of_sign (DFunLike.congr_fun (PresentedGroup.ext (φ := sign)
    (ψ := (1 : BorderedGroup true 0 n α β →* ℤˣ)) fun a => ?_) x)
  rcases a with _ | l | p
  · exact sign_fibre
  · exact (sign_of _).trans rfl
  · exact p.1.elim0

/-- A class that kills the fibre and the first circle is zero. -/
private theorem eq_one_of_periph (hα : ∀ i, α i ≠ 0)
    {ν : BorderedGroup true 0 2 α β →* Multiplicative ℤ} (hν : ν fibre = 1)
    (h₀ : ν (periph 0) = 1) : ν = 1 := by
  have h₁ : ν (periph 1) = 1 := by
    have h := sum_periph_eq_zero hα hν
    rw [Fin.sum_univ_two, h₀, toAdd_one, zero_add] at h
    exact Multiplicative.toAdd.injective (h.trans toAdd_one.symm)
  refine PresentedGroup.ext fun a => ?_
  rcases a with _ | l | p
  · exact hν
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) l
    · have h := congrArg (fun y => (ν y).toAdd) (PresentedGroup.one_of_mem
        (rels := borderedRels true 0 2 α β) (Or.inr (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
      simp only [map_mul, map_pow, map_zpow, fibreGen, map_one, toAdd_one] at h
      rw [show PresentedGroup.mk (borderedRels true 0 2 α β) (FreeGroup.of none) = fibre from rfl,
        hν, one_zpow, mul_one, toAdd_pow] at h
      exact Multiplicative.toAdd.injective
        (((smul_eq_zero.1 h).resolve_left (hα i)).trans toAdd_one.symm)
    · fin_cases j
      exacts [h₀, h₁]
  · exact p.1.elim0

/-- **The tree of a cabling torus.** -/
theorem exists_cableTree (hα : ∀ i, 2 ≤ α i)
    {ν : BorderedGroup true 0 2 α β →* Multiplicative ℤ} (hν : ν fibre = 1) (hν1 : ν ≠ 1) :
    ∃ (V : Type) (_ : MulAction (BorderedGroup true 0 2 α β) V) (T : SimpleGraph V),
      T.IsTree ∧ PreservesAdj (BorderedGroup true 0 2 α β) T ∧
      NoInversion (BorderedGroup true 0 2 α β) T ∧
      (∀ v : V, ∃ g : BorderedGroup true 0 2 α β, g • v ≠ v) ∧
      (∀ j, ∃ v : V, ∀ g ∈ (peripheralSubgroup j : Subgroup (BorderedGroup true 0 2 α β)),
        g • v = v) ∧
      ∀ ⦃u v⦄, T.Adj u v → ∀ K : Subgroup (BorderedGroup true 0 2 α β),
        (∀ g ∈ K, g • u = u ∧ g • v = v) →
          (∀ a ∈ K, ∀ b ∈ K, Commute a b) ∧
          (¬ IsCyclic K → (∃ k : ℤ, k ≠ 0 ∧ fibre ^ k ∈ K) ∧
            ∃ g ∈ K, ν g ≠ 1 ∧ ∀ (k : ℕ), k ≠ 0 →
              ∀ (j : Fin 2) (y : BorderedGroup true 0 2 α β),
                y * g ^ k * y⁻¹ ∉ peripheralSubgroup j) := by
  have hα' : ∀ i, α i ≠ 0 := fun i => by have := hα i; omega
  obtain ⟨ρ, hsurj, hker, hρ⟩ := exists_toFreeProduct true 0 1 α β
  obtain ⟨Φ, hΦ, hbij⟩ := exists_amalgam (α := α)
  obtain ⟨T, hT, hadj, hinv, hedge⟩ := exists_tree_of_amalgam _ Φ hΦ hbij
  have hρ₁ : ρ (periph 0) = unit₂ := map_periph_castSucc hρ 0
  have hρ₂ : ρ (periph 1) = lastValue := map_periph_last hρ
  set E : BorderedGroup true 0 2 α β :=
    PresentedGroup.of (some (factorGen (.inl 1))) * periph 0 with hE
  have hρE : ρ E = unit₁ * unit₂ := by rw [hE, map_mul, hρ₁, hρ]; rfl
  have hcone : ν (PresentedGroup.of (some (factorGen (.inl (1 : Fin 2))))) = 1 := by
    have h := congrArg (fun y => (ν y).toAdd) (PresentedGroup.one_of_mem
      (rels := borderedRels true 0 2 α β) (Or.inr (Set.mem_insert_of_mem _ ⟨1, rfl⟩)))
    simp only [map_mul, map_pow, map_zpow, fibreGen, map_one, toAdd_one] at h
    rw [show PresentedGroup.mk (borderedRels true 0 2 α β) (FreeGroup.of none) = fibre from rfl,
      hν, one_zpow, mul_one, toAdd_pow] at h
    exact Multiplicative.toAdd.injective
      (((smul_eq_zero.1 h).resolve_left (hα' 1)).trans toAdd_one.symm)
  have hνE : ν E ≠ 1 := by
    rw [hE, map_mul, hcone, one_mul]
    exact fun h => hν1 (eq_one_of_periph hα' hν h)
  let _ := MulAction.compHom
    ((FactorProduct true 0 1 α ⧸ Subgroup.closure (sideGens (α := α) true)) ⊕
      (FactorProduct true 0 1 α ⧸ Subgroup.closure (sideGens (α := α) false))) ρ
  refine ⟨_, inferInstance, T, hT, fun g _ _ h => hadj (ρ g) h,
    fun g _ _ h e => absurd e (hinv (ρ g) h), ?_, fun j => ?_, fun u v huv K hK => ?_⟩
  · -- neither side is everything
    have hno : ∀ (i : Bool) (x : FactorProduct true 0 1 α),
        ∃ g, ((ρ g * x : FactorProduct true 0 1 α) :
          FactorProduct true 0 1 α ⧸ Subgroup.closure (sideGens (α := α) i)) ≠
            (x : FactorProduct true 0 1 α) := fun i x => by
      by_contra! h
      refine closure_ne_top hα i (eq_top_iff.2 fun f _ => ?_)
      obtain ⟨g, hg⟩ := hsurj (x * f⁻¹ * x⁻¹)
      have h' := QuotientGroup.eq.1 (h g)
      rw [hg] at h'
      convert h' using 1
      group
    rintro (c | c) <;> induction c using QuotientGroup.induction_on with | H x => ?_
    · exact (hno true x).imp fun g hg h => hg (Sum.inl_injective h)
    · exact (hno false x).imp fun g hg h => hg (Sum.inr_injective h)
  · -- the boundary subgroups
    have hfix : ∀ (i : Bool), ρ (periph j) ∈ Subgroup.closure (sideGens (α := α) i) →
        ∀ g ∈ (peripheralSubgroup j : Subgroup (BorderedGroup true 0 2 α β)),
          ρ g ∈ Subgroup.closure (sideGens (α := α) i) := fun i hj g hg => by
      refine (Subgroup.closure_le (K := (Subgroup.closure (sideGens i)).comap ρ)).2 ?_ hg
      rintro _ (rfl | rfl)
      · exact hj
      · rw [SetLike.mem_coe, Subgroup.mem_comap,
          show ρ fibre = 1 from MonoidHom.mem_ker.1 (hker.ge (Subgroup.mem_zpowers _))]
        exact one_mem _
    fin_cases j
    · refine ⟨.inl ((1 : FactorProduct true 0 1 α) : _), fun g hg => congrArg Sum.inl ?_⟩
      refine QuotientGroup.eq.2 ?_
      simpa using hfix true (hρ₁ ▸ Subgroup.subset_closure (by simp [sideGens])) g hg
    · refine ⟨.inr ((1 : FactorProduct true 0 1 α) : _), fun g hg => congrArg Sum.inr ?_⟩
      refine QuotientGroup.eq.2 ?_
      suffices ρ (periph 1) ∈ Subgroup.closure (sideGens (α := α) false) by
        simpa using hfix false this g hg
      obtain ⟨Θ, e₀, e₁, e₂, e₃⟩ := exists_hom (α := α) (unit₀ (α := α)) unit₁ unit₂
        (by rw [unit₀, ← orderOf_factorUnit_inl (ε := true) (g := 0) (m := 1) (α := α) 0];
            exact pow_orderOf_eq_one _)
        (by rw [unit₁, ← orderOf_factorUnit_inl (ε := true) (g := 0) (m := 1) (α := α) 1];
            exact pow_orderOf_eq_one _)
      obtain rfl : Θ = MonoidHom.id _ := hom_ext e₀ e₁ e₂
      rw [hρ₂, show (lastValue : FactorProduct true 0 1 α) = (unit₀ * unit₁ * unit₂)⁻¹ from e₃,
        mul_assoc]
      exact inv_mem (mul_mem (Subgroup.subset_closure (by simp [sideGens]))
        (Subgroup.subset_closure (by simp [sideGens])))
  -- the edges
  obtain ⟨x, hx⟩ := hedge huv
  obtain ⟨X, rfl⟩ := hsurj x
  have hform : ∀ g ∈ K, ∃ a b : ℤ, g = X * (E ^ b * fibre ^ a) * X⁻¹ := fun g hg => by
    obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.1 (hx (ρ g) (hK g hg).1 (hK g hg).2)
    have : (E ^ b)⁻¹ * (X⁻¹ * g * X) ∈ Subgroup.zpowers fibre := by
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hρE, map_mul, map_mul, map_inv,
        hb]
      group
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.1 this
    exact ⟨a, b, by rw [ha]; group⟩
  refine ⟨fun a ha b hb => ?_, fun hcyc => ?_⟩
  · obtain ⟨p, q, rfl⟩ := hform a ha
    obtain ⟨p', q', rfl⟩ := hform b hb
    refine Commute.conj_iff X |>.2 ?_
    have hc := commute_fibre E
    exact ((Commute.zpow_zpow_self E q q').mul_left (hc.zpow_zpow q' p).symm).mul_right
      ((hc.zpow_zpow q p').mul_left (Commute.zpow_zpow_self fibre p p'))
  · refine ⟨?_, ?_⟩
    · obtain ⟨⟨g, hg⟩, hg1, hne⟩ : ∃ g : K, ν g = 1 ∧ g ≠ 1 := by
        by_contra! h
        exact hcyc (isCyclic_of_injective (ν.comp K.subtype)
          ((injective_iff_map_eq_one _).2 h))
      obtain ⟨a, b, rfl⟩ := hform g hg
      obtain rfl : b = 0 := by
        have h : ν E ^ b = 1 := by
          rw [← hg1]
          simp only [map_mul, map_inv, map_zpow, hν, one_zpow, mul_one, mul_inv_cancel_comm]
        exact ((smul_eq_zero.1 ((toAdd_zpow _ _).symm.trans
          ((congrArg Multiplicative.toAdd h).trans toAdd_one))).resolve_right fun h0 =>
            hνE (Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)))
      have hX : X * (E ^ (0 : ℤ) * fibre ^ a) * X⁻¹ = fibre ^ a := by
        rw [zpow_zero, one_mul, ((commute_fibre X).zpow_right a).eq, mul_inv_cancel_right]
      refine ⟨a, ?_, hX ▸ hg⟩
      rintro rfl
      exact hne (Subtype.ext (hX.trans (zpow_zero _)))
    obtain ⟨g, hg, a, b, hb, rfl⟩ : ∃ g ∈ K, ∃ a b : ℤ, b ≠ 0 ∧
        g = X * (E ^ b * fibre ^ a) * X⁻¹ := by
      by_contra! h
      refine hcyc (Subgroup.isCyclic_of_le (H' := Subgroup.zpowers fibre) fun g hg => ?_)
      obtain ⟨a, b, rfl⟩ := hform g hg
      rcases eq_or_ne b 0 with rfl | hb
      · rw [zpow_zero, one_mul, ((commute_fibre X).zpow_right a).eq, mul_inv_cancel_right]
        exact Subgroup.zpow_mem_zpowers _ _
      · exact absurd rfl (h _ hg a b hb)
    have hνg : (ν (X * (E ^ b * fibre ^ a) * X⁻¹)).toAdd = b * (ν E).toAdd := by
      have e : ν (X * (E ^ b * fibre ^ a) * X⁻¹) = ν E ^ b := by
        rw [map_mul, map_mul, map_inv, map_mul, map_zpow, map_zpow, hν, one_zpow, mul_one,
          mul_inv_cancel_comm]
      rw [e, toAdd_zpow, smul_eq_mul]
    have hne : b * (ν E).toAdd ≠ 0 := mul_ne_zero hb fun h =>
      hνE (Multiplicative.toAdd.injective (h.trans toAdd_one.symm))
    refine ⟨_, hg, fun h => hne (hνg ▸ congrArg Multiplicative.toAdd h), fun k hk j y hy => ?_⟩
    obtain ⟨p, q, hpq⟩ := mem_peripheralSubgroup.1 hy
    by_cases hp : p = 0
    · have h := congrArg ν hpq
      rw [hp, zpow_zero, one_mul, map_zpow, hν, one_zpow, map_mul ν _ y⁻¹, map_mul ν y, map_inv,
        mul_inv_cancel_comm, map_pow] at h
      refine mul_ne_zero (Int.natCast_ne_zero.2 hk) hne ?_
      rw [← hνg, ← nsmul_eq_mul, ← toAdd_pow, ← h, toAdd_one]
    · obtain ⟨W, _, Θ, h2, hinf⟩ := exists_detect (α := α) hα
      have hfib : ρ fibre = 1 := MonoidHom.mem_ker.1 (hker.ge (Subgroup.mem_zpowers _))
      have h := congrArg (fun z => Θ (ρ z) ^ (2 : ℤ)) hpq
      simp only [map_mul, map_inv, map_zpow, map_pow, hfib, one_zpow, mul_one, hρE,
        conj_zpow, conj_pow] at h
      rw [map_mul] at h2
      rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul,
        show b * ((k : ℤ) * 2) = (2 : ℕ) * (b * k) by push_cast; ring,
        zpow_mul (Θ unit₁ * Θ unit₂), zpow_natCast,
        h2, one_zpow] at h
      simp only [mul_one, mul_inv_cancel] at h
      fin_cases j
      · exact (hinf _ (mul_ne_zero hp two_ne_zero)).1 (hρ₁ ▸ h)
      · exact (hinf _ (mul_ne_zero hp two_ne_zero)).2 (hρ₂ ▸ h)

end LowDimensionalTopology.SeifertBordered
