/-
Conformal blocks at two points of a surface of genus zero for affine sl_N.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.SpecialLinear
import Canon.Lemmas.ConformalBlock.GenusZero.GlobalCoordinate
import Canon.Lemmas.ConformalBlock.Propagation.Blocks
import Canon.Lemmas.ConformalBlock.Sewing.InvariantPairing

/-!
# Two points on a surface of genus zero

In the global coordinate the functions holomorphic off two points are spanned by the powers of
the variable, so after intertwiners of the changes of variable a block is an invariant pairing of
the two modules.  For integrable highest weight modules of affine `sl_N` the blocks hence vanish
unless the weights are dual to each other, and then they form a line.

## Main results

* `CFT.exists_conformalBlocks_equiv_pairing`.
* `CFT.conformalBlocks_eq_bot_of_two_sl`.
* `CFT.nonempty_conformalBlocks_equiv_of_two_sl`.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open Function

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace CFT

open LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear Propagation

section Pairing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ}

/-- At one point a tuple acts as its only series. -/
theorem subsingletonEquiv_tupleAction {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    (ρ : ∀ i, LevelModule hκ hκs ℓ (M i)) (c : ι → LaurentSeries ℂ) (x : g) (t : ⨂[ℂ] i, M i) :
    PiTensorProduct.subsingletonEquiv default (tupleAction ρ c x t) =
      op (ρ default) (c default) x (PiTensorProduct.subsingletonEquiv default t) := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    simp only [map_smul, tupleAction_apply, Fintype.sum_unique, loopMap_apply, factorMap_tprod,
      PiTensorProduct.subsingletonEquiv_apply_tprod, update_self]
  | add a b ha hb => simp only [map_add, ha, hb]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]
  {H : Option ι → Type*} [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]

/-- **Blocks at two points are invariant pairings**, given intertwiners of all changes of
variable on both modules. -/
theorem exists_conformalBlocks_equiv_pairing (hX : RiemannSurface.holomorphicOneForms X = ⊥)
    (P : InsertionData X (Option ι)) (ρ : ∀ j, LevelModule hκ hκs ℓ (H j))
    (hG : ∀ j (σ : LaurentSeries ℂ →ₐ[ℂ] LaurentSeries ℂ),
      (∀ N, ∀ f ∈ LaurentSeries.orderFrom ℂ N, σ f ∈ LaurentSeries.orderFrom ℂ N) →
      (σ (HahnSeries.single 1 1)).coeff 1 ≠ 0 →
      ∃ G : H j ≃ₗ[ℂ] H j, ∀ f x w, G (loopAction (ρ j) f x w) = loopAction (ρ j) (σ f) x (G w)) :
    ∃ L : Module.Dual ℂ (⨂[ℂ] j, H j) ≃ₗ[ℂ] (H none →ₗ[ℂ] Module.Dual ℂ (H (some default))),
      ∀ ψ, ψ ∈ conformalBlocks P ρ ↔
        ∀ m x w' w, L ψ (modeMap (ρ none) m x w') w =
          -L ψ w' (modeMap (ρ (some default)) (-m) x w) := by
  obtain ⟨σ, τ, hσ, hσ1, hτ, hτ1, hspan⟩ := P.exists_expansions_eq_span_monomials hX
  obtain ⟨G, hGσ⟩ := hG none σ hσ hσ1
  obtain ⟨G', hGτ⟩ := hG (some default) τ hτ hτ1
  set S := PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun i : ι => H (some i)) default
  let D : Module.Dual ℂ (⨂[ℂ] j, H j) ≃ₗ[ℂ] (H none →ₗ[ℂ] Module.Dual ℂ (⨂[ℂ] i, H (some i))) :=
    { toFun := fun ψ => insertNone.compr₂ ψ
      map_add' := fun ψ ψ' => rfl
      map_smul' := fun r ψ => rfl
      invFun := ofPartial
      left_inv := fun ψ => ext_insertNone fun m t =>
        LinearMap.congr_fun (LinearMap.congr_fun (ofPartial_insertNone _) m) t
      right_inv := ofPartial_insertNone }
  refine ⟨D.trans (G.symm.arrowCongr (G'.trans S.symm).dualMap), fun ψ => ?_⟩
  set T := D.trans (G.symm.arrowCongr (G'.trans S.symm).dualMap) ψ
  have hT : ∀ w' w, T w' w = insertNone.compr₂ ψ (G w') (S.symm (G' w)) := fun w' w => rfl
  have hact : ∀ (c : P.expansions) x w, tupleAction (fun i => ρ (some i)) (oldPart P.expansions c) x
      (S.symm w) = S.symm (op (ρ (some default)) (c.1 (some default)) x w) := fun c x w => by
    rw [LinearEquiv.eq_symm_apply, subsingletonEquiv_tupleAction, LinearEquiv.apply_symm_apply]
    rfl
  have hmono : ∀ (m : ℤ) x w' w,
      insertNone.compr₂ ψ (op (ρ none) (σ (HahnSeries.single m 1)) x (G w')) (S.symm (G' w)) +
        insertNone.compr₂ ψ (G w')
          (S.symm (op (ρ (some default)) (τ (HahnSeries.single (-m) 1)) x (G' w))) =
      T (modeMap (ρ none) m x w') w + T w' (modeMap (ρ (some default)) (-m) x w) := by
    intro m x w' w
    rw [hT, hT, show G (modeMap (ρ none) m x w') = _ from hGσ (HahnSeries.single m 1) x w',
      show G' (modeMap (ρ (some default)) (-m) x w) = _ from hGτ (HahnSeries.single (-m) 1) x w]
    rfl
  rw [mem_conformalBlocks_option]
  constructor
  · intro h m x w' w
    have hc : (fun j : Option ι => j.elim (σ (HahnSeries.single m 1))
        fun _ => τ (HahnSeries.single (-m) 1)) ∈ P.expansions :=
      hspan.ge (Submodule.subset_span ⟨m, rfl⟩)
    have h' := LinearMap.congr_fun (h ⟨_, hc⟩ x (G w')) (S.symm (G' w))
    rw [LinearMap.add_apply, LinearMap.comp_apply, hact, LinearMap.zero_apply] at h'
    exact eq_neg_of_add_eq_zero_left ((hmono m x w' w).symm.trans h')
  · rintro h ⟨c, hc⟩ x u
    obtain ⟨w', rfl⟩ := G.surjective u
    refine LinearMap.ext fun t => ?_
    obtain ⟨w, rfl⟩ := (G'.trans S.symm).surjective t
    rw [LinearEquiv.trans_apply, LinearMap.add_apply, LinearMap.comp_apply, hact,
      LinearMap.zero_apply]
    show insertNone.compr₂ ψ (op (ρ none) (c none) x (G w')) (S.symm (G' w)) +
      insertNone.compr₂ ψ (G w') (S.symm (op (ρ (some default)) (c (some default)) x (G' w))) = 0
    rw [hspan] at hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨m, rfl⟩ := hc
      exact (hmono m x w' w).trans (by rw [h, neg_add_cancel])
    | zero => simp [op]
    | add a b _ _ ha hb =>
      simp only [Pi.add_apply, op, TensorProduct.add_tmul, map_add, LinearMap.add_apply]
      linear_combination ha + hb
    | smul r a _ ha =>
      simp only [Pi.smul_apply, op, ← TensorProduct.smul_tmul', map_smul, LinearMap.smul_apply,
        smul_eq_mul]
      linear_combination r * ha

end Pairing

variable {n K : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm}
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]
  {H : Option ι → Type*} [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]
  (hX : RiemannSurface.holomorphicOneForms X = ⊥) (P : InsertionData X (Option ι))
  (ρ : ∀ j, LevelModule hκ hκs (K : ℂ) (H j))
  (htr : ∀ A B : sl (Fin (n + 2)) ℂ, κ A B = (A.1 * B.1).trace) (v : ∀ j, H j)
  (a : Option ι → Fin (n + 1) → ℕ) (hv : ∀ j, v j ≠ 0)
  (hpos : ∀ j (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
    (ρ j).toLieHom (loop hκ hκs (f ⊗ₜ x)) (v j) = 0)
  (hupper : ∀ j (b c : Fin (n + 2)) (h : b ≠ c), b < c →
    (ρ j).toLieHom (loop hκ hκs (1 ⊗ₜ single b c h (1 : ℂ))) (v j) = 0)
  (hweight : ∀ j (b : Fin (n + 1)), (ρ j).toLieHom
    (loop hκ hκs (1 ⊗ₜ singleSubSingle b.castSucc b.succ (1 : ℂ))) (v j) = (a j b : ℂ) • v j)
  (hirr : ∀ j, ∀ W : Submodule ℂ (H j), (∀ u, ∀ w ∈ W, (ρ j).toLieHom u w ∈ W) → W = ⊥ ∨ W = ⊤)
  (hnil : ∀ (b c : Fin (n + 2)) (h : b ≠ c) (m : ℤ) (w : H (some default)),
    ∃ k, ((ρ (some default)).toLieHom (rootLoop hκ hκs b c h m) ^ k) w = 0)

include hX htr hv hpos hupper hweight hirr hnil

omit hnil in
/-- Blocks at two points are invariant pairings of the two modules. -/
theorem exists_conformalBlocks_equiv_pairing_sl :
    ∃ L : Module.Dual ℂ (⨂[ℂ] j, H j) ≃ₗ[ℂ] (H none →ₗ[ℂ] Module.Dual ℂ (H (some default))),
      ∀ ψ, ψ ∈ conformalBlocks P ρ ↔
        ∀ m x w' w, L ψ (modeMap (ρ none) m x w') w =
          -L ψ w' (modeMap (ρ (some default)) (-m) x w) :=
  exists_conformalBlocks_equiv_pairing hX P ρ fun j σ hσ hσ1 =>
    exists_intertwiner_sl htr (level_add_ne_zero K n)
      (isSmoothModule_of_irreducible _ (hv j) (hpos j) (hirr j)) (hv j) (hpos j) (hupper j)
      (fun b => ⟨_, hweight j b⟩) (hirr j) σ hσ hσ1

/-- **Two points in genus zero, weights which are not dual**: there are no blocks. -/
theorem conformalBlocks_eq_bot_of_two_sl (hne : a none ≠ fun b => a (some default) b.rev) :
    conformalBlocks P ρ = ⊥ := by
  obtain ⟨L, hL⟩ :=
    exists_conformalBlocks_equiv_pairing_sl hX P ρ htr v a hv hpos hupper hweight hirr
  refine (Submodule.eq_bot_iff _).2 fun ψ hψ => L.map_eq_zero_iff.1 ?_
  exact invariantPairing_eq_zero (ρ (some default)) (ρ none) htr (hv _) (hpos _) (hupper _)
    (hirr _) hnil (a (some default)) (a none) (hweight _) (hpos none) (hupper none) (hweight none)
    hne (fun S hS hst => (hirr none S hst).resolve_left fun h =>
      hv none ((Submodule.mem_bot ℂ).1 (h ▸ hS))) ((hL ψ).1 hψ)

/-- **Two points in genus zero, dual weights**: the blocks form a line. -/
theorem nonempty_conformalBlocks_equiv_of_two_sl (heq : a none = fun b => a (some default) b.rev) :
    Nonempty (conformalBlocks P ρ ≃ₗ[ℂ] ℂ) := by
  obtain ⟨L, hL⟩ :=
    exists_conformalBlocks_equiv_pairing_sl hX P ρ htr v a hv hpos hupper hweight hirr
  obtain ⟨T₀, hT₀, hinv, huniq⟩ := exists_invariantPairing (ρ (some default)) (ρ none) htr (hv _)
    (hpos _) (hupper _) (hirr _) hnil (a (some default)) (a none) (hweight _) (hv none)
    (hpos none) (hupper none) (hweight none) heq (hirr none)
  have hblocks : conformalBlocks P ρ = ℂ ∙ L.symm T₀ := by
    refine le_antisymm (fun ψ hψ => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    · obtain ⟨r, hr⟩ := huniq _ ((hL ψ).1 hψ)
      exact Submodule.mem_span_singleton.2 ⟨r, L.injective (by simp [hr])⟩
    · exact (hL _).2 (by simpa using hinv)
  have hne : L.symm T₀ ≠ 0 := fun h => hT₀ (L.symm.map_eq_zero_iff.1 h)
  exact ⟨(LinearEquiv.ofEq _ _ hblocks).trans (LinearEquiv.toSpanNonzeroSingleton ℂ _ _ hne).symm⟩

end CFT
