/-
Juxtaposition takes the graph-like vectors of two combs to that of their concatenation.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.CombConcat
import Canon.Bridge.Proofs.GilmerMasbaum.GraphVector

/-!
# Juxtaposed graph-like vectors

A bilinear map that juxtaposes the petal vectors of two handlebodies commutes with a loop round a
hole, when this loop inserts a strand in its petal.  So it takes the graph-like vectors of two
combs to the graph-like vector of their concatenation.

## Main results

* `Canon.BHMVPlanar.apply_lollipopVector_of_juxtapose`;
* `Canon.BHMVPlanar.apply_graphVector_of_juxtapose`.
-/

noncomputable section

open Finset Function CategoryTheory Module
open Canon.PlanarMatching (petalSize)
open Canon.StrandShift (rowOffset)
open scoped Manifold

namespace Canon

namespace StrandShift

variable {g g' : ℕ} (a : Fin g → ℕ) (b : Fin g' → ℕ)

theorem rowOffset_append_castAdd {n : ℕ} (hn : n ≤ g) :
    rowOffset (Fin.append a b) n = rowOffset a n := by
  simp only [rowOffset, sum_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Fin.val_castAdd, Fin.val_natAdd]
  exact add_eq_left.2 (sum_eq_zero fun i _ => if_neg (by omega))

theorem rowOffset_append_natAdd (n : ℕ) :
    rowOffset (Fin.append a b) (g + n) = petalSize a + rowOffset b n := by
  rw [petalSize_eq_rowOffset]
  simp only [rowOffset, sum_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Fin.val_castAdd, Fin.val_natAdd, Nat.add_lt_add_iff_left]
  congr 1
  exact sum_congr rfl fun i _ => by
    rw [if_pos (show (i : ℕ) < g + n by have := i.isLt; omega), if_pos i.isLt]

theorem append_update_left (i : Fin g) (c : ℕ) :
    Fin.append (update a i c) b = update (Fin.append a b) (Fin.castAdd g' i) c :=
  funext fun j => by
    induction j using Fin.addCases <;> simp [update_apply, Fin.ext_iff]
    omega

theorem append_update_right (i : Fin g') (c : ℕ) :
    Fin.append a (update b i c) = update (Fin.append a b) (Fin.natAdd g i) c :=
  funext fun j => by
    induction j using Fin.addCases <;> simp [update_apply, Fin.ext_iff]
    omega

end StrandShift

namespace TL

variable {K : Type*} [Field K] {δ : K}

/-- A morphism from no points passes what is shifted past its points. -/
theorem mul_eq_sh_mul_of_mem_stableHoms {n : ℕ} {x : StableTangle δ}
    (hx : x ∈ stableHoms δ 0 n) (y : StableTangle δ) :
    x * y = (stableStrands δ).sh n y * x := by
  induction y using stable_induction with
  | of p q f => exact (sh_mul_of_mem_stableHoms hx f).symm
  | zero => simp
  | add y z hy hz => simp [mul_add, add_mul, hy, hz]

/-- An inserted strand of a row keeps a morphism from no points. -/
theorem sh_cup_mul_mem_stableHoms {g : ℕ} (a : Fin g → ℕ) (i : Fin g) {x : StableTangle δ}
    (hx : x ∈ stableHoms δ 0 (petalSize a)) :
    (stableStrands δ).sh (rowOffset a i + a i) (stableStrands δ).cup * x ∈
      stableHoms δ 0 (petalSize (update a i (a i + 1))) := by
  have h₁ := StrandShift.rowOffset_update_add a i 1
  have h₂ := StrandShift.rowOffset_add_two_mul_le a i
  have h₃ := StrandShift.petalSize_eq_rowOffset a
  have h₄ := StrandShift.petalSize_eq_rowOffset (update a i (a i + 1))
  exact mul_mem_stableHoms (pad_mem_stableHoms (k := petalSize a - (rowOffset a i + a i))
    (by omega) (by omega) (sh_mem_stableHoms _ (stableOf_mem _))) hx

end TL

namespace BHMVPlanar

variable {g g' m : ℕ} {A : ℂˣ} {δ : ℂ} (hδ0 : δ ≠ 0)
  (J : bhmvStateSpace ℂ A [g] →ₗ[ℂ] bhmvStateSpace ℂ A [g'] →ₗ[ℂ] bhmvStateSpace ℂ A [g + g'])
  (hJ : ∀ (a : Fin g → ℕ) (b : Fin g' → ℕ) (f : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a))
    (f' : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize b)) (h0 : 0 + 0 = 0)
    (hn : petalSize a + petalSize b = petalSize (Fin.append a b)),
    J (Submodule.mkQ _ (petalVector A δ a f)) (Submodule.mkQ _ (petalVector A δ b f')) =
      Submodule.mkQ _ (petalVector A δ (Fin.append a b)
        (TL.castHom h0 hn (TL.tensorHom δ f f'))))
include hJ

/-- Juxtaposition multiplies the stable tangles of rows. -/
theorem apply_rowVector_of_juxtapose {a : Fin g → ℕ} {b : Fin g' → ℕ} {u v : TL.StableTangle δ}
    (hu : u ∈ TL.stableHoms δ 0 (petalSize a)) (hv : v ∈ TL.stableHoms δ 0 (petalSize b)) :
    J (rowVector A hδ0 a u) (rowVector A hδ0 b v) =
      rowVector A hδ0 (Fin.append a b) (u * v) := by
  obtain ⟨f, rfl⟩ := hu
  obtain ⟨f', rfl⟩ := hv
  have hn : petalSize a + petalSize b = petalSize (Fin.append a b) := by
    rw [StrandShift.petalSize_eq_rowOffset (Fin.append a b),
      StrandShift.rowOffset_append_natAdd a b g', ← StrandShift.petalSize_eq_rowOffset b]
  simp only [rowVector, LinearMap.comp_apply, TL.stableClose_stableOf]
  rw [hJ a b f f' rfl hn, ← TL.stableOf_tensorHom_of_zero, ← TL.stableOf_castHom rfl hn
    (TL.tensorHom δ f f'), TL.stableClose_stableOf]

variable (hm : 1 ≤ m) (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
  (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2))
include hm hord hδ

/-- Juxtaposition takes combs to their concatenation. -/
theorem apply_lollipopVector_of_juxtapose (x : LollipopPath (2 * m - 1) m g)
    (y : LollipopPath (2 * m - 1) m g') :
    J (lollipopVector A hδ0 x) (lollipopVector A hδ0 y) = lollipopVector A hδ0 (x.append y) := by
  rw [lollipopVector_eq_rowVector A hδ0 x, lollipopVector_eq_rowVector A hδ0 y,
    apply_rowVector_of_juxtapose hδ0 J hJ ⟨_, stableOf_stableClose_lollipopForkPath x hm hord hδ hδ0⟩
      ⟨_, stableOf_stableClose_lollipopForkPath y hm hord hδ hδ0⟩,
    lollipopVector_eq_rowVector A hδ0 (x.append y), lollipopForkPath_append,
    show (fun j => ((x.append y).1.1 j : ℕ)) =
        Fin.append (fun j => (x.1.1 j : ℕ)) fun j => (y.1.1 j : ℕ) from funext fun j => by
      induction j using Fin.addCases with
      | left j => simp [LollipopPath.append]
      | right j => simp [LollipopPath.append]]

variable (hloop : ∀ (h : ℕ) (j : Fin h) (a : Fin h → ℕ) (x : TL.StableTangle δ),
    stateMul h ℂ A (loopVector A hδ0 j) (rowVector A hδ0 a x) =
      rowVector A hδ0 (update a j (a j + 1))
        ((TL.stableStrands δ).sh (rowOffset a j + a j) (TL.stableStrands δ).cup * x))
include hloop

omit hJ hloop in
private theorem exists_basis :
    ∀ h : ℕ, ∃ e : Basis (LollipopPath (2 * m - 1) m h) ℂ (bhmvStateSpace ℂ A [h]),
      ∀ x, e x = lollipopVector A hδ0 x := fun h => by
  obtain ⟨e, -, -, he, -⟩ := exists_lollipopBasis_span_eq (g := h) (R := (⊤ : Subring ℂ)) hm hord
    (Subring.mem_top _) (Subring.mem_top _) (fun _ _ => Subring.mem_top _) hδ hδ0
  exact ⟨e, he⟩

/-- A loop round a hole of either part goes to the loop round its hole of the juxtaposition. -/
theorem apply_loopVector_of_juxtapose (x : bhmvStateSpace ℂ A [g])
    (y : bhmvStateSpace ℂ A [g']) :
    (∀ j : Fin g, J (stateMul g ℂ A (loopVector A hδ0 j) x) y =
        stateMul (g + g') ℂ A (loopVector A hδ0 (Fin.castAdd g' j)) (J x y)) ∧
      ∀ j : Fin g', J x (stateMul g' ℂ A (loopVector A hδ0 j) y) =
        stateMul (g + g') ℂ A (loopVector A hδ0 (Fin.natAdd g j)) (J x y) := by
  obtain ⟨e, he⟩ := exists_basis hδ0 hm hord hδ g
  obtain ⟨e', he'⟩ := exists_basis hδ0 hm hord hδ g'
  have hmem : ∀ {h : ℕ} (z : LollipopPath (2 * m - 1) m h),
      (TL.stableStrands δ).lollipopForkPath (A ^ 2) z.loops z.sticks z.colours h ∈
        TL.stableHoms δ 0 (petalSize fun j => (z.1.1 j : ℕ)) := fun z =>
    ⟨_, stableOf_stableClose_lollipopForkPath z hm hord hδ hδ0⟩
  have hleft : ∀ (j : Fin g) p q,
      J (stateMul g ℂ A (loopVector A hδ0 j) (e p)) (e' q) =
        stateMul (g + g') ℂ A (loopVector A hδ0 (Fin.castAdd g' j)) (J (e p) (e' q)) :=
    fun j p q => by
      simp only [he, he', lollipopVector_eq_rowVector, hloop]
      rw [apply_rowVector_of_juxtapose hδ0 J hJ (TL.sh_cup_mul_mem_stableHoms _ j (hmem p))
          (hmem q), apply_rowVector_of_juxtapose hδ0 J hJ (hmem p) (hmem q), hloop,
        Fin.val_castAdd, StrandShift.rowOffset_append_castAdd _ _ j.isLt.le, Fin.append_left,
        mul_assoc, StrandShift.append_update_left]
  have hright : ∀ (j : Fin g') p q,
      J (e p) (stateMul g' ℂ A (loopVector A hδ0 j) (e' q)) =
        stateMul (g + g') ℂ A (loopVector A hδ0 (Fin.natAdd g j)) (J (e p) (e' q)) :=
    fun j p q => by
      simp only [he, he', lollipopVector_eq_rowVector, hloop]
      rw [apply_rowVector_of_juxtapose hδ0 J hJ (hmem p)
          (TL.sh_cup_mul_mem_stableHoms _ j (hmem q)),
        apply_rowVector_of_juxtapose hδ0 J hJ (hmem p) (hmem q), hloop, Fin.val_natAdd,
        StrandShift.rowOffset_append_natAdd, Fin.append_right, ← mul_assoc,
        TL.mul_eq_sh_mul_of_mem_stableHoms (hmem p), mul_assoc,
        (TL.stableStrands δ).sh_sh (add_assoc _ _ _).symm, StrandShift.append_update_right]
  rw [← e.sum_repr x, ← e'.sum_repr y]
  constructor <;> intro j <;>
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hleft, hright]

omit hJ hm hord hδ hloop in
/-- A map that intertwines operators intertwines their products of powers. -/
private theorem map_prod_pow {U V ι : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V]
    [Module ℂ V] (f : U →ₗ[ℂ] V) {Z : ι → Module.End ℂ U} {Z' : ι → Module.End ℂ V}
    (h : ∀ i u, f (Z i u) = Z' i (f u)) (n : ι → ℕ) (l : List ι) (u : U) :
    f ((l.map fun i => Z i ^ n i).prod u) = (l.map fun i => Z' i ^ n i).prod (f u) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    have hpow : ∀ (k : ℕ) (v : U), f ((Z a ^ k) v) = (Z' a ^ k) (f v) := fun k v => by
      induction k generalizing v with
      | zero => rfl
      | succ k ihk => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ihk, h]
    rw [hpow, ih]

omit hJ hm hord hδ hloop in
/-- A bilinear map that intertwines two rows of operators with one row intertwines their
products. -/
private theorem apply_prod_ofFn {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W] {n n' : ℕ} (F : U →ₗ[ℂ] V →ₗ[ℂ] W)
    {X : Fin n → Module.End ℂ U} {Y : Fin n' → Module.End ℂ V}
    {Z : Fin (n + n') → Module.End ℂ W}
    (hX : ∀ i u v, F (X i u) v = Z (Fin.castAdd n' i) (F u v))
    (hY : ∀ i u v, F u (Y i v) = Z (Fin.natAdd n i) (F u v)) {a : Fin n → ℕ} {b : Fin n' → ℕ}
    {c : Fin (n + n') → ℕ} (ha : ∀ i, c (Fin.castAdd n' i) = a i)
    (hb : ∀ i, c (Fin.natAdd n i) = b i) (u : U) (v : V) :
    F ((List.ofFn fun i => X i ^ a i).prod u) ((List.ofFn fun i => Y i ^ b i).prod v) =
      (List.ofFn fun i => Z i ^ c i).prod (F u v) := by
  rw [List.ofFn_add, List.prod_append, Module.End.mul_apply, List.ofFn_eq_map, List.ofFn_eq_map,
    ← LinearMap.flip_apply F, map_prod_pow (F.flip _) (Z' := fun i => Z (Fin.castAdd n' i))
      (fun i u => by simpa using hX i u _),
    LinearMap.flip_apply, map_prod_pow (F _) (Z' := fun i => Z (Fin.natAdd n i))
      (fun i v => hY i _ v), List.ofFn_eq_map, List.ofFn_eq_map]
  have hc : ∀ i : Fin n, Fin.castLE (Nat.le_add_right n n') i = Fin.castAdd n' i := fun _ => rfl
  simp only [hc, ha, hb]

/-- **Juxtaposition takes graph-like vectors to that of the concatenation.** -/
theorem apply_graphVector_of_juxtapose (x : LollipopPath (2 * m - 1) m g)
    (y : LollipopPath (2 * m - 1) m g') :
    J (graphVector A hδ0 x) (graphVector A hδ0 y) = graphVector A hδ0 (x.append y) := by
  have hstep := apply_loopVector_of_juxtapose hδ0 J hJ hm hord hδ hloop
  have hhalve : x.halve.append y.halve = (x.append y).halve :=
    Subtype.ext (Prod.ext (funext fun j => Fin.ext (by
      induction j using Fin.addCases with
      | left j => simp [LollipopPath.append, LollipopPath.halve]
      | right j => simp [LollipopPath.append, LollipopPath.halve])) rfl)
  simp only [graphVector]
  rw [← hhalve, ← apply_lollipopVector_of_juxtapose hδ0 J hJ hm hord hδ]
  refine apply_prod_ofFn J (fun i u v => ?_) (fun i u v => ?_)
    (fun i => by simp [LollipopPath.append]) (fun i => by simp [LollipopPath.append]) _ _
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, map_add, map_smul,
      (hstep u v).1 i]
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, map_add, map_smul,
      (hstep u v).2 i]

end BHMVPlanar

end Canon

end
