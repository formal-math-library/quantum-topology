/-
The open field theories of the ground field with an arbitrary trace.
-/
import Canon.Lemmas.ChainFactorization.ChangeOfBranes.Chains
import Canon.Lemmas.ChainFactorization.ConstantTheory
import Canon.Lemmas.ChainFactorization.OpenPresentation.DiscCells
import Canon.Lemmas.ChainFactorization.Rescaling

/-!
# Open theories with one-dimensional values

The ground field `K` with the trace `x ↦ c x` is a Frobenius algebra for every unit `c`. In its open
theory, which exists over every set of branes, a surface `S` without moduli and with `O₋` outgoing
intervals acts by `c ^ (χ(S) - O₋)`; for `c = -1` surfaces act by signs. Different traces give
theories that are not isomorphic.

* `ChainFactorization.traceOpenTheory`: the theory.
* `ChainFactorization.traceCount_disc`: the values of discs.
* `ChainFactorization.traceCount_mapChains`: the values do not depend on the branes.
* `ChainFactorization.eq_of_iso_traceOpenTheory`: the trace is an invariant.
-/

universe u

noncomputable section

namespace ChainFactorization

open CategoryTheory DGSymmetricMonoidalCategory
open scoped TensorProduct

variable (K : Type u) [Field K] [CharZero K] (L : Type u) (c : Kˣ)

/-- The open theory of the ground field with the trace `x ↦ c x`. -/
def traceOpenTheory : OpenTCFT K 0 L :=
  (restrictTheory (Open.rescale c) (Open.isHSplit_rescale c)).obj (constantOpenTheory K L)

variable {L} in
/-- The number by which a chain acts. -/
def traceCount (α β : OpenClosedBoundary L) : SurfaceChains K 0 α β →ₗ[K] K :=
  pointChainCount K α β ∘ₗ rescaleChains c 0

variable {K L c}

/-- A surface without moduli acts by the power of `c` given by its Euler characteristic, others by
zero. -/
theorem traceCount_chainClass {α β : OpenClosedBoundary L} {l : CellList α β} (hl : l.IsNodal) :
    traceCount K c α β (chainClass K 0 l) =
      if l.degree 0 = 0 then ((c ^ l.detCount : Kˣ) : K) else 0 := by
  rw [traceCount, LinearMap.comp_apply, rescaleChains_chainClass c hl, map_smul,
    pointChainCount_chainClass hl, pointWeight]
  split_ifs
  · exact mul_one _
  · exact mul_zero _

theorem traceOpenTheory_act {X Y : Open K 0 L} (φ : X ⟶ Y) (x : K) :
    (traceOpenTheory K L c).functor.act φ x = traceCount K c _ _ φ.hom * x :=
  rfl

/-- A disc acts by `1` as the unit or the product, by `c` as the pairing and by `c⁻¹` as the
copairing. -/
theorem traceCount_disc (g : Disc L) :
    traceCount K c _ _ (chainClass K 0 g.cell) = match g with
      | .mult M _ => if M.length = 3 then 1 else 0
      | .unit _ => 1
      | .pairing _ _ => (c : K)
      | .copairing _ _ => ((c⁻¹ : Kˣ) : K) := by
  rw [traceCount_chainClass g.isNodal_cell, CellList.detCount_eq_sub, g.degree_cell,
    g.degree_cell]
  cases g with
  | mult M h =>
    have : ((M.length : ℤ) - 3 = 0) ↔ M.length = 3 := by omega
    simp [Disc.deg, this]
  | _ => simp [Disc.deg]

/-- The number by which a chain acts does not depend on the branes. -/
theorem traceCount_mapChains {L' : Type u} (f : L → L') {α β : OpenClosedBoundary L}
    (x : SurfaceChains K 0 α β) :
    traceCount K c _ _ (mapChains f K 0 x) = traceCount K c α β x := by
  refine DFunLike.congr_fun (f := traceCount K c _ _ ∘ₗ mapChains f K 0)
    (g := traceCount K c α β) (surfaceChains_ext fun l hl => ?_) x
  rw [LinearMap.comp_apply, mapChains_chainClass f hl, traceCount_chainClass (hl.mapBranes f),
    traceCount_chainClass hl, CellList.detCount_eq_sub, CellList.detCount_eq_sub,
    CellList.degree_mapBranes, CellList.degree_mapBranes]

/-- The product of two values. -/
theorem traceOpenTheory_μ (X Y : Open K 0 L) (x y : K) :
    (traceOpenTheory K L c).functor.μ X Y (x ⊗ₜ[K] y) = x * y :=
  (constantOpenTheory K L).functor.act_id _

/-- With the trace `x ↦ x` this is the constant theory. -/
theorem nonempty_iso_constantOpenTheory :
    Nonempty (traceOpenTheory K L 1 ≅ constantOpenTheory K L) := by
  have h1 : ∀ (α β : OpenClosedBoundary L) (x : SurfaceChains K 0 α β),
      traceCount K 1 α β x = pointChainCount K α β x := fun α β x => by
    refine DFunLike.congr_fun (surfaceChains_ext fun l hl => ?_) x
    rw [traceCount_chainClass hl, pointChainCount_chainClass hl, pointWeight, one_zpow,
      Units.val_one]
  let u : (traceOpenTheory K L 1).obj ⟶ (constantOpenTheory K L).obj :=
    { app := fun _ => LinearMap.id
      app_mem := fun h => h
      d_app := fun _ => rfl
      app_act := fun {X Y} a (x : K) => congrArg (· * x) (h1 _ _ a.hom)
      app_μ := fun {X Y} x y => traceOpenTheory_μ X Y x y }
  let v : (constantOpenTheory K L).obj ⟶ (traceOpenTheory K L 1).obj :=
    { app := fun _ => LinearMap.id
      app_mem := fun h => h
      d_app := fun _ => rfl
      app_act := fun {X Y} a (x : K) => congrArg (· * x) (h1 _ _ a.hom).symm
      app_μ := fun {X Y} x y => (traceOpenTheory_μ X Y x y).symm }
  exact ⟨ObjectProperty.isoMk _ ⟨u, v, rfl, rfl⟩⟩

/-- **The trace is an invariant of the theory**: if there is a brane, isomorphic theories have the
same trace. -/
theorem eq_of_iso_traceOpenTheory [Nonempty L] {c' : Kˣ}
    (e : traceOpenTheory K L c ≅ traceOpenTheory K L c') : c = c' := by
  obtain ⟨a⟩ := ‹Nonempty L›
  let X : List (L × L) → Open K 0 L := fun s => ⟨⟨openBoundary s⟩, rfl⟩
  let F : ∀ s, K →ₗ[K] K := fun s => e.hom.hom.app (X s)
  have nat : ∀ (g : Disc L) (x : K), F g.target (traceCount K c _ _ (chainClass K 0 g.cell) * x) =
      traceCount K c' _ _ (chainClass K 0 g.cell) * F g.source x := fun g x =>
    e.hom.hom.app_act (a := X g.source) (a' := X g.target)
      (ObjectProperty.homMk (chainClass K 0 g.cell)) x
  have hp := nat (.pairing a a) 1
  have hm := nat (.mult [a, a, a] le_rfl) 1
  have hu := nat (.unit a) 1
  simp only [traceCount_disc, mul_one, one_mul, List.length_cons, List.length_nil, zero_add,
    Nat.reduceAdd, if_true] at hp hm hu
  have h0 : F [] 1 ≠ 0 := fun h => one_ne_zero (α := K) <| by
    have h2 : e.hom.hom ≫ e.inv.hom = 𝟙 (traceOpenTheory K L c).obj :=
      congrArg InducedCategory.Hom.hom e.hom_inv_id
    have hi : e.inv.hom.app (X []) (F [] 1) = (1 : K) :=
      LinearMap.congr_fun (congrFun (congrArg LeftModule.Hom.app h2) (X [])) (1 : K)
    rw [← hi, h]
    exact map_zero _
  have h1 : F [] (c : K) = c * F [] 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  refine Units.ext (mul_right_cancel₀ h0 (h1.symm.trans (hp.trans (congrArg _ ?_))))
  exact hm.symm.trans hu

end ChainFactorization

end
