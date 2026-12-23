/-
The integrable highest weight modules of affine `sl(N)` as quotients of induced modules.
-/
import Canon.Lemmas.ConformalBlock.Integrable.RootStrings
import Canon.Lemmas.ConformalBlock.Sewing.SpecialLinearDual
import Canon.Lemmas.Lie.EnvelopingCyclic

/-!
# Integrable highest weight modules as quotients of induced modules

Let `V` be the irreducible representation of `sl(N)` of highest weight `λ`.  The constant loops act
on it, the loops that vanish at zero act by zero and the central element by the level.  The module
`H_λ` is the irreducible quotient of the module of the affine Lie algebra that is induced from `V`.

## Main results

* `LieAlgebra.exists_linearEquiv_sl`: irreducible representations of `sl(N)` with the same highest
  weight are isomorphic.
* `CFT.isIntegrableHighestWeight_iff_induced`: the modules `H_λ`.
-/

noncomputable section

open scoped TensorProduct
open LieAlgebra LieAlgebra.SpecialLinear QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

section Induced

variable {k L V M : Type*} [CommRing k] [LieRing L] [LieAlgebra k L] [AddCommGroup V] [Module k V]
  [AddCommGroup M] [Module k M] (ρ : L →ₗ⁅k⁆ Module.End k M)

/-- **Frobenius reciprocity**: a map `e` to a module extends to a map of modules from the enveloping
algebra tensored with the source of `e`.  If `z` acts on `e y` as on `y`, the extension does not see
on which side of the tensor sign `z` stands. -/
theorem exists_inducedMap (e : V →ₗ[k] M) :
    ∃ f : UniversalEnvelopingAlgebra k L ⊗[k] V →ₗ[k] M, (∀ y, f (1 ⊗ₜ y) = e y) ∧
      (∀ z a y, f ((UniversalEnvelopingAlgebra.ι k z * a) ⊗ₜ y) = ρ z (f (a ⊗ₜ y))) ∧
      ∀ z a y y', ρ z (e y) = e y' →
        f ((a * UniversalEnvelopingAlgebra.ι k z) ⊗ₜ y) = f (a ⊗ₜ y') := by
  let R := UniversalEnvelopingAlgebra.lift k ρ
  have hR : ∀ z, R (UniversalEnvelopingAlgebra.ι k z) = ρ z := fun z =>
    UniversalEnvelopingAlgebra.lift_ι_apply ..
  refine ⟨TensorProduct.lift (R.toLinearMap.compl₂ e), fun y => ?_, fun z a y => ?_,
    fun z a y y' h => ?_⟩
  · change R 1 (e y) = e y
    rw [map_one, Module.End.one_apply]
  · change R _ (e y) = ρ z (R a (e y))
    rw [map_mul, hR, Module.End.mul_apply]
  · change R _ (e y) = R a (e y')
    rw [map_mul, hR, Module.End.mul_apply, h]

variable {ρ}

/-- A map of modules to an irreducible module is onto unless it vanishes. -/
theorem surjective_inducedMap (hρ : ∀ S : Submodule k M, (∀ z, ∀ y ∈ S, ρ z y ∈ S) → S = ⊥ ∨ S = ⊤)
    {f : UniversalEnvelopingAlgebra k L ⊗[k] V →ₗ[k] M}
    (hf : ∀ z a y, f ((UniversalEnvelopingAlgebra.ι k z * a) ⊗ₜ y) = ρ z (f (a ⊗ₜ y)))
    {t : UniversalEnvelopingAlgebra k L ⊗[k] V} (ht : f t ≠ 0) : Function.Surjective f := by
  have hmem : f t ∈ LinearMap.range f := ⟨t, rfl⟩
  refine LinearMap.range_eq_top.1 ((hρ _ ?_).resolve_left fun h0 => ht ?_)
  · rintro z _ ⟨t, rfl⟩
    induction t with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | tmul a y => exact ⟨_, hf z a y⟩
    | add s t hs ht => rw [map_add, map_add]; exact add_mem hs ht
  · rwa [h0, Submodule.mem_bot] at hmem

/-- A map of modules from the enveloping algebra tensored with `V` is determined by its restriction
`e` to `V`.  If it does not see on which side of the tensor sign `z` stands, then `z` acts on `e y`
as on `y`. -/
theorem exists_inducedMap_one {f : UniversalEnvelopingAlgebra k L ⊗[k] V →ₗ[k] M}
    (hf : ∀ z a y, f ((UniversalEnvelopingAlgebra.ι k z * a) ⊗ₜ y) = ρ z (f (a ⊗ₜ y))) :
    ∃ e : V →ₗ[k] M, (∀ y, f (1 ⊗ₜ y) = e y) ∧ (e = 0 → f = 0) ∧
      ∀ z y y', (∀ a, f ((a * UniversalEnvelopingAlgebra.ι k z) ⊗ₜ y) = f (a ⊗ₜ y')) →
        ρ z (e y) = e y' := by
  refine ⟨f ∘ₗ TensorProduct.mk k _ V 1, fun y => rfl, fun he => TensorProduct.ext' fun a y => ?_,
    fun z y y' h => ?_⟩
  · induction a using UniversalEnvelopingAlgebra.induction_left with
    | one => exact LinearMap.congr_fun he y
    | add a c ha hc => rw [TensorProduct.add_tmul, map_add, ha, hc, ← map_add]
    | smul c a ha => rw [← TensorProduct.smul_tmul', map_smul, ha]; simp
    | ι_mul z a ha => rw [hf, ha]; simp
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.mk_apply, TensorProduct.mk_apply,
      ← hf, ← h, one_mul, mul_one]

end Induced

variable {n : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A lower root matrix lowers the eigenvalues of the coroot `ρ^∨`. -/
theorem weightCoroot_apply_single (π : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    {i j : Fin (n + 2)} (hij : j < i) (y : V) :
    π (AffineLaurent.weightCoroot (n + 2)) (π (single i j hij.ne' 1) y) =
      π (single i j hij.ne' 1) (π (AffineLaurent.weightCoroot (n + 2)) y) -
        (((i - j - 1 : ℕ) : ℂ) + 1) • π (single i j hij.ne' 1) y := by
  have hlie : ⁅AffineLaurent.weightCoroot (n + 2), single i j hij.ne' (1 : ℂ)⁆ =
      -(((i - j - 1 : ℕ) : ℂ) + 1) • single i j hij.ne' (1 : ℂ) := by
    rw [AffineLaurent.weightCoroot_lie (p := (j : ℤ) - i) fun a b hab => ?_]
    · congr 1
      have : (j : ℕ) < i := hij
      rw [Nat.cast_sub (by omega), Nat.cast_sub this.le]
      push_cast
      ring
    · rw [val_single, Matrix.single_apply, if_neg]
      rintro ⟨rfl, rfl⟩
      exact hab rfl
  have h := rep_lie_apply π (AffineLaurent.weightCoroot (n + 2)) (single i j hij.ne' 1) y
  rw [hlie, map_smul, LinearMap.smul_apply, neg_smul, eq_sub_iff_add_eq] at h
  rw [← h]
  abel

/-- **Irreducible representations of `sl(N)` with the same highest weight are isomorphic**, by a map
that takes one highest weight vector to the other. -/
theorem exists_linearEquiv_sl (π : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W) {u : V} {v : W} (hu : u ≠ 0) (hv : v ≠ 0)
    (hπ : ∀ S : Submodule ℂ V, (∀ x, ∀ y ∈ S, π x y ∈ S) → S = ⊥ ∨ S = ⊤)
    (hσ : ∀ S : Submodule ℂ W, (∀ x, ∀ y ∈ S, σ x y ∈ S) → S = ⊥ ∨ S = ⊤)
    (hupper : ∀ i j : Fin (n + 2), ∀ h : i < j, π (single i j h.ne 1) u = 0)
    (hupper' : ∀ i j : Fin (n + 2), ∀ h : i < j, σ (single i j h.ne 1) v = 0)
    (a : Fin (n + 1) → ℂ) (ha : ∀ i, π (singleSubSingle i.castSucc i.succ 1) u = a i • u)
    (ha' : ∀ i, σ (singleSubSingle i.castSucc i.succ 1) v = a i • v) :
    ∃ e : V ≃ₗ[ℂ] W, (∀ x y, e (π x y) = σ x (e y)) ∧ e u = v := by
  let C : Submodule ℂ (sl (Fin (n + 2)) ℂ) :=
    { carrier := {x | ∃ c : ℂ, π x u = c • u ∧ σ x v = c • v}
      zero_mem' := ⟨0, by simp, by simp⟩
      add_mem' := fun {x y} ⟨c, hc, hc'⟩ ⟨e, he, he'⟩ =>
        ⟨c + e, by simp [hc, he, add_smul], by simp [hc', he', add_smul]⟩
      smul_mem' := fun r x ⟨c, hc, hc'⟩ =>
        ⟨r * c, by simp [hc, smul_smul], by simp [hc', smul_smul]⟩ }
  have hdiag : AffineLaurent.diagonalPart (n + 2) ≤ C :=
    AffineLaurent.diagonalPart_le_span_coroot.trans (Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact ⟨a i, ha i, ha' i⟩))
  let S : Set (sl (Fin (n + 2)) ℂ) := {x | ∃ i j : Fin (n + 2), ∃ h : j < i, x = single i j h.ne' 1}
  obtain ⟨d, hd, hd'⟩ := hdiag AffineLaurent.weightCoroot_mem_diagonalPart
  refine exists_linearEquiv_of_separated π σ hu hv hπ hσ (S := S) (fun x => ?_) hd hd' ?_
  · have hx : x ∈ C ⊔ Submodule.span ℂ S := AffineLaurent.mem_of_single_mem
      (Submodule.mem_sup_left (hdiag (AffineLaurent.diagonalOf_mem_diagonalPart x)))
      fun i j hij _ => by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact Submodule.mem_sup_left ⟨0, (hupper i j hlt).trans (zero_smul ℂ u).symm,
            (hupper' i j hlt).trans (zero_smul ℂ v).symm⟩
        · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, j, hgt, rfl⟩)
    obtain ⟨c, hc, a, ha, rfl⟩ := Submodule.mem_sup.1 hx
    exact ⟨a, ha, by rwa [add_sub_cancel_right]⟩
  · rintro _ ⟨i, j, hij, rfl⟩
    exact ⟨i - j - 1, weightCoroot_apply_single π hij, weightCoroot_apply_single σ hij⟩

end LieAlgebra

namespace CFT

variable {N K : ℕ} {w : Fin (N - 1) → ℤ} {M : Type*} [AddCommGroup M] [Module ℂ M]
  {ρ : AffineLaurent.LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) (K : ℂ) M}
  {v : M} {V : Type*} [AddCommGroup V] [Module ℂ V] {π : sl (Fin N) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V} {u : V}

/-- The irreducible representation of highest weight `λ` is a subspace of `H_λ`: the loops without
negative powers act on it by their constant terms, and the highest weight vectors agree. -/
theorem IsIntegrableHighestWeight.exists_linearMap (hN : 2 ≤ N)
    (h : IsIntegrableHighestWeight N K w ρ v)
    (hπ : ∀ S : Submodule ℂ V, (∀ x, ∀ y ∈ S, π x y ∈ S) → S = ⊥ ∨ S = ⊤) (hu : u ≠ 0)
    (hupper : ∀ i j : Fin N, ∀ h : i < j, π (single i j h.ne 1) u = 0)
    (hweight : ∀ i : Fin (N - 1),
      π (singleSubSingle (⟨i, by omega⟩ : Fin N) (⟨i + 1, by omega⟩ : Fin N) 1) u = (w i : ℂ) • u) :
    ∃ e : V →ₗ[ℂ] M, e u = v ∧ ∀ (c : LaurentSeries ℂ) (x : sl (Fin N) ℂ) y,
      (∀ n < (0 : ℤ), c.coeff n = 0) →
        ρ.toLieHom (AffineLaurent.loop _ _ (c ⊗ₜ x)) (e y) = e (c.coeff 0 • π x y) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨-, hv, hp, hup, hH, hS⟩ := id h
  obtain ⟨hρ, G, hvG, -, -, hsimple, -⟩ := AffineLaurent.exists_grading_sl ρ (fun _ _ => rfl)
    (by exact_mod_cast Nat.succ_ne_zero (K + (n + 1))) hv (fun f x hf => hp f hf x)
    (fun i j _ h => hup i j h) hS (h.exists_pow_rootLoop_apply_eq_zero hN) fun i => ⟨_, hH i⟩
  simp only [AffineLaurent.modeMap_zero_apply] at hsimple
  have hstab : ∀ x, ∀ y ∈ G.level 0, ρ.toLieHom (AffineLaurent.loop _ _
      ((1 : LaurentSeries ℂ) ⊗ₜ x)) y ∈ G.level 0 := fun x y hy => by
    have h := G.mode_mem 0 x 0 y hy
    rw [sub_zero] at h
    exact AffineLaurent.modeMap_zero_apply ρ x ▸ h
  have hlie : ∀ x (c : LaurentSeries ℂ) z y, ρ.toLieHom (AffineLaurent.loop _ _ (c ⊗ₜ ⁅x, z⁆)) y =
      ρ.toLieHom (AffineLaurent.loop _ _ ((1 : LaurentSeries ℂ) ⊗ₜ x))
        (ρ.toLieHom (AffineLaurent.loop _ _ (c ⊗ₜ z)) y) -
      ρ.toLieHom (AffineLaurent.loop _ _ (c ⊗ₜ z))
        (ρ.toLieHom (AffineLaurent.loop _ _ ((1 : LaurentSeries ℂ) ⊗ₜ x)) y) := fun x c z y => by
    rw [← rep_lie_apply, AffineLaurent.loop_one_lie_loop]
  -- the vectors of level zero are killed by the loops that vanish at zero
  let Z : Submodule ℂ M := ⨅ (p : {c : LaurentSeries ℂ // ∀ n ≤ (0 : ℤ), c.coeff n = 0} ×
    sl (Fin (n + 2)) ℂ), LinearMap.ker (ρ.toLieHom (AffineLaurent.loop _ _ (p.1.1 ⊗ₜ p.2)))
  have hZ : ∀ y, y ∈ Z ↔ ∀ c : LaurentSeries ℂ, (∀ n ≤ (0 : ℤ), c.coeff n = 0) → ∀ x,
      ρ.toLieHom (AffineLaurent.loop _ _ (c ⊗ₜ x)) y = 0 := fun y => by
    simp only [Z, Submodule.mem_iInf, LinearMap.mem_ker]
    exact ⟨fun h c hc x => h ⟨⟨c, hc⟩, x⟩, fun h p => h p.1.1 p.1.2 p.2⟩
  have hlevel : G.level 0 ⊓ Z = G.level 0 := by
    refine (hsimple _ inf_le_left fun x y hy =>
      ⟨hstab x y hy.1, (hZ _).2 fun c hc z => ?_⟩).resolve_left fun h0 =>
        hv ((Submodule.mem_bot ℂ).1 (h0 ▸ ⟨hvG, (hZ v).2 hp⟩))
    have h1 := hlie x c z y
    rw [(hZ y).1 hy.2 c hc, (hZ y).1 hy.2 c hc, map_zero, zero_sub, eq_comm, neg_eq_zero] at h1
    exact h1
  let σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (G.level 0) :=
    { toFun := fun x => (ρ.toLieHom (AffineLaurent.loop _ _ ((1 : LaurentSeries ℂ) ⊗ₜ x))).restrict
        (hstab x)
      map_add' := fun x y => LinearMap.ext fun z => Subtype.ext (by simp [TensorProduct.tmul_add])
      map_smul' := fun c x => LinearMap.ext fun z => Subtype.ext (by simp [TensorProduct.tmul_smul])
      map_lie' := fun {x y} => LinearMap.ext fun z => Subtype.ext (hlie x 1 y z) }
  obtain ⟨e, he, hev⟩ := exists_linearEquiv_sl π σ (v := ⟨v, hvG⟩) hu
    (fun h => hv (congrArg Subtype.val h)) hπ (fun S hS => by
      refine (hsimple (S.map (G.level 0).subtype) (Submodule.map_subtype_le _ _) ?_).imp
        (fun h => (Submodule.map_injective_of_injective (G.level 0).injective_subtype).eq_iff.1
          (h.trans (Submodule.map_bot _).symm))
        fun h => Submodule.map_injective_of_injective (G.level 0).injective_subtype
          (h.trans (Submodule.map_subtype_top _).symm)
      rintro x _ ⟨y, hy, rfl⟩
      exact ⟨_, hS x y hy, rfl⟩) hupper (fun i j h => Subtype.ext (hup i j h)) (fun i => w i)
    hweight fun i => Subtype.ext (hH i)
  refine ⟨(G.level 0).subtype ∘ₗ e.toLinearMap, congrArg Subtype.val hev, fun c x y hc => ?_⟩
  have hsplit : c ⊗ₜ[ℂ] x =
      (c - c.coeff 0 • 1) ⊗ₜ x + c.coeff 0 • ((1 : LaurentSeries ℂ) ⊗ₜ x) := by
    rw [TensorProduct.smul_tmul', ← TensorProduct.add_tmul, sub_add_cancel]
  have h0 := (hZ _).1 (hlevel.ge (e y).2).2 (c - c.coeff 0 • 1) (fun n hn => by
    rcases hn.lt_or_eq with h | rfl
    · simp [hc n h, HahnSeries.coeff_one, h.ne]
    · simp) x
  have h1 : (e (π x y) : M) =
      ρ.toLieHom (AffineLaurent.loop _ _ ((1 : LaurentSeries ℂ) ⊗ₜ x)) (e y) :=
    congrArg Subtype.val (he x y)
  rw [map_smul, hsplit, map_add, map_add, map_smul, map_smul]
  exact (congrArg₂ (· + ·) h0 (congrArg (c.coeff 0 • ·) h1.symm)).trans (zero_add _)

/-- **The module `H_λ` is the irreducible quotient of the induced module.**  Let `V` be the
irreducible representation of `sl(N)` with highest weight `λ` in `P_K` and highest weight vector
`u`.  A module `M` of level `K` with a vector `v` is the integrable highest weight module `H_λ`
exactly when it is irreducible and a quotient of the module `U(ĝ) ⊗ V`, tensored over the enveloping
algebra of `g ⊗ ℂ[[t]] ⊕ ℂK`, with `v` the image of `1 ⊗ u`.  Here `g ⊗ t ℂ[[t]]` acts on `V` by
zero and `K` by the level. -/
theorem isIntegrableHighestWeight_iff_induced (hN : 2 ≤ N)
    (hw : w ∈ (CartanDatum.typeA (N - 1)).levelWeights K)
    (hπ : ∀ S : Submodule ℂ V, (∀ x, ∀ y ∈ S, π x y ∈ S) → S = ⊥ ∨ S = ⊤) (hu : u ≠ 0)
    (hupper : ∀ i j : Fin N, ∀ h : i < j, π (single i j h.ne 1) u = 0)
    (hweight : ∀ i : Fin (N - 1),
      π (singleSubSingle (⟨i, by omega⟩ : Fin N) (⟨i + 1, by omega⟩ : Fin N) 1) u = (w i : ℂ) • u) :
    IsIntegrableHighestWeight N K w ρ v ↔
      (Nontrivial M ∧ ∀ S : Submodule ℂ M, (∀ z, ∀ y ∈ S, ρ.toLieHom z y ∈ S) → S = ⊥ ∨ S = ⊤) ∧
      ∃ f : UniversalEnvelopingAlgebra ℂ
          (AffineLaurent (slTraceForm N) (slTraceForm_lieInvariant N) (slTraceForm_isSymm N)) ⊗[ℂ]
            V →ₗ[ℂ] M,
        Function.Surjective f ∧ f (1 ⊗ₜ u) = v ∧
        (∀ z a y, f ((UniversalEnvelopingAlgebra.ι ℂ z * a) ⊗ₜ y) = ρ.toLieHom z (f (a ⊗ₜ y))) ∧
        (∀ a y, f ((a * UniversalEnvelopingAlgebra.ι ℂ (AffineLaurent.center _ _)) ⊗ₜ y) =
          f (a ⊗ₜ ((K : ℂ) • y))) ∧
        ∀ a (c : LaurentSeries ℂ) (x : sl (Fin N) ℂ) y, (∀ n < (0 : ℤ), c.coeff n = 0) →
          f ((a * UniversalEnvelopingAlgebra.ι ℂ (AffineLaurent.loop _ _ (c ⊗ₜ x))) ⊗ₜ y) =
            f (a ⊗ₜ (c.coeff 0 • π x y)) := by
  constructor
  · intro h
    obtain ⟨e, hev, he⟩ := h.exists_linearMap hN hπ hu hupper hweight
    obtain ⟨f, hf, hlin, hbal⟩ := exists_inducedMap ρ.toLieHom e
    have hfu : f (1 ⊗ₜ u) = v := (hf u).trans hev
    exact ⟨⟨⟨v, 0, h.2.1⟩, h.2.2.2.2.2⟩, f,
      surjective_inducedMap h.2.2.2.2.2 hlin (ne_of_eq_of_ne hfu h.2.1), hfu, hlin,
      fun a y => hbal _ a y _ (by rw [ρ.map_center, map_smul]; rfl),
      fun a c x y hc => hbal _ a y _ (he c x y hc)⟩
  · rintro ⟨⟨hM, hS⟩, f, hf, hfu, hlin, -, hbal⟩
    obtain ⟨e, he, he0, hze⟩ := exists_inducedMap_one hlin
    obtain rfl : e u = v := (he u).symm.trans hfu
    have hloop : ∀ (c : LaurentSeries ℂ) (x : sl (Fin N) ℂ) y, (∀ n < (0 : ℤ), c.coeff n = 0) →
        ρ.toLieHom (AffineLaurent.loop _ _ (c ⊗ₜ x)) (e y) = e (c.coeff 0 • π x y) :=
      fun c x y hc => hze _ y _ fun a => hbal a c x y hc
    have hconst : ∀ (x : sl (Fin N) ℂ) y, ρ.toLieHom (AffineLaurent.loop _ _
        ((1 : LaurentSeries ℂ) ⊗ₜ x)) (e y) = e (π x y) := fun x y =>
      (hloop 1 x y fun n hn => by simp [HahnSeries.coeff_one, hn.ne]).trans (by simp)
    refine ⟨hw, fun h0 => ?_, fun c hc x => ?_, fun i j h => ?_, fun i => ?_, hS⟩
    · have hker : LinearMap.ker e = ⊤ := (hπ _ fun x y hy => by
        rw [LinearMap.mem_ker] at hy ⊢
        rw [← hconst, hy, map_zero]).resolve_left fun h => hu ((Submodule.mem_bot ℂ).1 (h ▸ h0))
      obtain ⟨y, hy⟩ := exists_ne (0 : M)
      obtain ⟨t, rfl⟩ := hf y
      exact hy (LinearMap.congr_fun (he0 (LinearMap.ker_eq_top.1 hker)) t)
    · refine (hloop c x u fun n hn => hc n hn.le).trans ?_
      rw [hc 0 le_rfl, zero_smul, map_zero]
    · refine (hconst _ u).trans ?_
      rw [hupper i j h, map_zero]
    · refine (hconst _ u).trans ?_
      rw [hweight i, map_smul]

end CFT
