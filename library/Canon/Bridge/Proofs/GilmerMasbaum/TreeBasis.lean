/-
Lollipop trees of any bracketing against lollipop combs.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LegPaths
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopBasis
import Canon.Bridge.Proofs.GilmerMasbaum.TreeForks

/-!
# Trees and combs differ by a unimodular change

Fix the loops and the sticks.  The vectors of the trees of forks of any bracketing and those of the
combs are two families of the same size, and each is a combination of the other with coefficients
in every subring that holds the loop value and the quantum integers below the order with their
inverses: the two matrices are inverse to each other.

## Main definitions

* `Canon.BHMVPlanar.treeVector`

## Main results

* `Canon.BHMVPlanar.closureTrace_eq_of_mkQ_petalVector_eq`
* `Canon.BHMVPlanar.exists_treeChange`
-/

noncomputable section

open Set Function Polynomial CategoryTheory
open Canon.TL (truncatedCG colourPaths)
open Canon.PlanarMatching (petalSize)
open Canon.Skein.Encircling (loopEigen rootPoly_dvd)
open scoped Manifold

namespace Canon

/-- The coloured loops of a row, continued by zeros. -/
def BHMVPlanar.loopsExt {g m : ℕ} (a : Fin g → Fin m) (t : ℕ) : ℕ :=
  if h : t < g then (a ⟨t, h⟩ : ℕ) else 0

namespace BHMVPlanar

variable {g m : ℕ} {A : ℂˣ} {δ : ℂ}

/-- The vector of a tree of forks on the sticks of a row of loops. -/
def treeVector (A : ℂˣ) {δ : ℂ} (hδ : δ ≠ 0) (a : Fin g → Fin m) (T : ColourTree) :
    bhmvStateSpace ℂ A [g] :=
  Submodule.mkQ _ (petalVector A δ (fun j => (a j : ℕ))
    (TL.stableClose hδ (petalSize fun j => (a j : ℕ))
      ((TL.stableStrands δ).stickForks (A ^ 2) (loopsExt a) T.leafColour g *
        (TL.stableStrands δ).treeFork (A ^ 2) T)))

variable (hm : 1 ≤ m) (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
  (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2))
include hm hord hδ

/-- Two morphisms into a row of petals that its idempotent fixes and that give one vector pair
alike with everything. -/
theorem closureTrace_eq_of_mkQ_petalVector_eq (a : Fin g → ℕ) (ha : ∀ j, a j < m)
    {f f' : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a)} (hf : f ≫ TL.petalIdem δ a = f)
    (hf' : f' ≫ TL.petalIdem δ a = f')
    (h : (Submodule.mkQ _ (petalVector A δ a f) : bhmvStateSpace ℂ A [g]) =
      Submodule.mkQ _ (petalVector A δ a f'))
    (y : TLCat.of δ (petalSize a) ⟶ TLCat.of δ 0) :
    TL.closureTrace (f ≫ y) = TL.closureTrace (f' ≫ y) := by
  have hA2 : IsPrimitiveRoot ((A : ℂ) ^ 2) (2 * m + 1) := hord.pow (by omega) rfl
  obtain ⟨-, -, hu, hG⟩ := qInt_chebyshevS_gramMatrix_ne_zero hm hord hδ
  set Q : ℂ[X] := ∏ k ∈ Finset.Icc 1 (2 * m - 2), (X - C (loopEigen A k))
  have hQ0 : Q.eval δ ^ g ≠ 0 :=
    pow_ne_zero _ (hδ ▸ eval_prod_loopEigen_ne_zero hA2 (by omega))
  obtain ⟨φ, -, hφ⟩ := exists_probe_of_mem_integralHoms (g := g) (R := (⊤ : Subring ℂ))
    (N := 2 * m - 2) (q := Q) (fun _ => Subring.mem_top _) hδ
    (fun n hn => hG n (by omega)) a (TL.mem_integralHoms_top (TL.petalIdem δ a ≫ y))
  have hval : ∀ f : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a), f ≫ TL.petalIdem δ a = f →
      φ (Submodule.mkQ _ (petalVector A δ a f)) =
        Q.eval δ ^ g * ((∏ j, (TL.closureTrace (TL.jonesWenzl δ (a j)).asHom)⁻¹) *
          TL.closureTrace (f ≫ y)) := fun f hfix => by
    rw [hφ a (fun j => by have := ha j; omega)
      (fun j => rootPoly_dvd A (by have := ha j; omega)) f]
    conv_lhs => rw [← hfix]
    rw [show (f ≫ TL.petalIdem δ a) ≫ TL.petalBand δ a a ≫ TL.petalIdem δ a ≫ y =
        (f ≫ (TL.petalIdem δ a ≫ TL.petalBand δ a a ≫ TL.petalIdem δ a)) ≫ y by
          simp only [Category.assoc],
      TL.petalIdem_comp_petalBand_comp hu (fun j => by have := ha j; omega)
        (fun j => by have := ha j; omega) hG, dif_pos rfl, eqToHom_refl, Category.comp_id,
      Linear.comp_smul, Linear.smul_comp, map_smul, smul_eq_mul, hfix]
  have hne : (∏ j, (TL.closureTrace (TL.jonesWenzl δ (a j)).asHom)⁻¹) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => inv_ne_zero
      (TL.closureTrace_jonesWenzl_ne_zero hu (by have := ha j; omega))
  have := congrArg φ h
  rw [hval f hf, hval f' hf'] at this
  exact mul_left_cancel₀ hne (mul_left_cancel₀ hQ0 this)

variable {O : Subring ℂ} (hδO : δ ∈ O)
  (hO : ∀ d : ℕ, d < 2 * m + 1 → qInt (A ^ 2) d ∈ O ∧ (qInt (A ^ 2) d)⁻¹ ∈ O)
include hδO hO

open scoped Classical in
/-- **Trees against combs.**  For fixed loops and sticks the vectors of the trees of a bracketing
and those of the combs are combinations of each other over the subring, by inverse matrices. -/
theorem exists_treeChange (hδ0 : δ ≠ 0) (a : Fin g → Fin m) (s : ℕ → ℕ)
    (hs : ∀ t < g, truncatedCG (2 * m - 1) (loopsExt a t) (loopsExt a t) (s t) = 1)
    (τ : Bracketing) (hτ : τ.size = g) :
    ∃ (M : Matrix (τ.colourings (2 * m - 1) s 0)
          {x : LollipopPath (2 * m - 1) m g // x.1.1 = a ∧ ∀ t < g, x.sticks t = s t} ℂ)
      (N : Matrix {x : LollipopPath (2 * m - 1) m g // x.1.1 = a ∧ ∀ t < g, x.sticks t = s t}
          (τ.colourings (2 * m - 1) s 0) ℂ),
      (∀ T x, M T x ∈ O ∧ N x T ∈ O) ∧ M * N = 1 ∧ N * M = 1 ∧
      (∀ T, treeVector A hδ0 a T.1 = ∑ x, M T x • lollipopVector A hδ0 x.1) ∧
      ∀ x, lollipopVector A hδ0 x.1 = ∑ T, N x T • treeVector A hδ0 a T.1 := by
  obtain ⟨hδq, hq, -, -⟩ := qInt_chebyshevS_gramMatrix_ne_zero hm hord hδ
  have hkr : 2 * m - 1 + 2 ≤ 2 * m + 1 := by omega
  have hext : ∀ j : Fin g, loopsExt a j = (a j : ℕ) := fun j => by rw [loopsExt, dif_pos j.isLt]
  have hbund : ∑ t ∈ Finset.range g, (loopsExt a t + loopsExt a t) =
      petalSize fun j => (a j : ℕ) := TL.sum_range_add_self_eq_petalSize _ hext
  let X := {x : LollipopPath (2 * m - 1) m g // x.1.1 = a ∧ ∀ t < g, x.sticks t = s t}
  let Xa := {x : LollipopPath (2 * m - 1) m g // x.1.1 = a}
  -- trees and their merges
  have hT : ∀ T : τ.colourings (2 * m - 1) s 0, T.1.shape = τ ∧ T.1.root = 0 ∧
      T.1.IsAdmissible (2 * m - 1) ∧ ∀ t < g, T.1.leafColour t = s t := fun T =>
    hτ ▸ Bracketing.mem_colourings.1 T.2
  have hTint : ∀ T : τ.colourings (2 * m - 1) s 0,
      (TL.stableStrands δ).stickForks (A ^ 2) (loopsExt a) T.1.leafColour g *
          (TL.stableStrands δ).treeFork (A ^ 2) T.1 ∈
        TL.stableIntegralHoms O δ 0 (petalSize fun j => (a j : ℕ)) ∧
      (TL.stableStrands δ).treeMerge (A ^ 2) T.1 *
          (TL.stableStrands δ).stickMerges (A ^ 2) (loopsExt a) T.1.leafColour g ∈
        TL.stableIntegralHoms O δ (petalSize fun j => (a j : ℕ)) 0 := fun T => by
    obtain ⟨h1, h0, hadm, hsT⟩ := hT T
    have hleaf : ∀ t < g, truncatedCG (2 * m - 1) (loopsExt a t) (loopsExt a t)
        (T.1.leafColour t) = 1 := fun t ht => by rw [hsT t ht]; exact hs t ht
    obtain ⟨hF, hM⟩ := TL.treeFork_mem_stableIntegralHoms (q := A ^ 2) hδO hO hkr hadm
    obtain ⟨hL, hL'⟩ := TL.stickForks_mem_stableIntegralHoms hδO hO hkr hleaf
    rw [h0, ColourTree.leafSum, h1, hτ] at hF hM
    rw [hbund] at hL hL'
    exact ⟨TL.mul_mem_stableIntegralHoms hδO hL hF, TL.mul_mem_stableIntegralHoms hδO hM hL'⟩
  choose G hGO hG using fun T => TL.exists_integralHoms_stableOf_eq rfl rfl (hTint T).1
  choose Y hYO hY using fun T => TL.exists_integralHoms_stableOf_eq rfl rfl (hTint T).2
  -- combs and their merges
  have hloop : ∀ x : Xa, x.1.loops = loopsExt a := fun x => by
    funext t
    simp only [LollipopPath.loops, loopsExt, x.2]
  have hxs : ∀ (x : Xa) t, t < g →
      truncatedCG (2 * m - 1) (loopsExt a t) (loopsExt a t) (x.1.sticks t) = 1 :=
    fun x t ht => hloop x ▸ x.1.truncatedCG_sticks ht
  have hxint : ∀ x : Xa,
      (TL.stableStrands δ).lollipopForkPath (A ^ 2) (loopsExt a) x.1.sticks x.1.colours g ∈
        TL.stableIntegralHoms O δ 0 (petalSize fun j => (a j : ℕ)) ∧
      (TL.stableStrands δ).lollipopMergePath (A ^ 2) (loopsExt a) x.1.sticks x.1.colours g ∈
        TL.stableIntegralHoms O δ (petalSize fun j => (a j : ℕ)) 0 := fun x => by
    have h := TL.lollipopForkPath_mem_stableIntegralHoms (a := loopsExt a) hδO hO
      (k := 2 * m - 1) (by omega) x.1.colours_zero (hxs x)
      fun t ht => x.1.truncatedCG_colours (t := t) ht
    have h' := TL.lollipopMergePath_mem_stableIntegralHoms (a := loopsExt a) hδO hO
      (k := 2 * m - 1) (by omega) x.1.colours_zero (hxs x)
      fun t ht => x.1.truncatedCG_colours (t := t) ht
    rw [x.1.colours_self, hbund] at h h'
    exact ⟨h, h'⟩
  choose Gx hGxO hGx using fun x => TL.exists_integralHoms_stableOf_eq rfl rfl (hxint x).1
  choose Yx hYxO hYx using fun x => TL.exists_integralHoms_stableOf_eq rfl rfl (hxint x).2
  have hvec : ∀ x : Xa, lollipopVector A hδ0 x.1 =
      Submodule.mkQ _ (petalVector A δ (fun j => (a j : ℕ)) (Gx x)) := fun x => by
    obtain ⟨x, rfl⟩ := x
    rw [lollipopVector, ← TL.stableClose_stableOf hδ0 (Gx _), hGx]
    rfl
  have hvecT : ∀ T, treeVector A hδ0 a T.1 =
      Submodule.mkQ _ (petalVector A δ (fun j => (a j : ℕ)) (G T)) := fun T => by
    rw [treeVector, ← TL.stableClose_stableOf hδ0 (G T), hG]
  have htr : ∀ (C : ℂ) (Z : TLCat.of δ 0 ⟶ TLCat.of δ 0),
      TL.stableOf Z = C • (1 : TL.StableTangle δ) → TL.closureTrace Z = C := fun C Z hZ => by
    rw [TL.stableOf_injective hδ0 (hZ.trans (by rw [map_smul, TL.stableOf_id]) :
        TL.stableOf Z = TL.stableOf (C • 𝟙 (TLCat.of δ 0))),
      map_smul, TL.closureTrace_id, pow_zero, smul_eq_mul, mul_one]
  have hfixG : ∀ T, G T ≫ TL.petalIdem δ (fun j => (a j : ℕ)) = G T := fun T =>
    TL.stableOf_injective hδ0 <| by
      rw [← TL.stableOf_mul, hG, ← mul_assoc,
        TL.stableOf_petalIdem_mul_stickForks hδO hO hδq hq hkr _ hext fun t ht => by
          rw [(hT T).2.2.2 t ht]; exact hs t ht]
  have hfixX : ∀ x, Gx x ≫ TL.petalIdem δ (fun j => (a j : ℕ)) = Gx x := fun x =>
    TL.stableOf_injective hδ0 <| by
      rw [← TL.stableOf_mul, hGx, TL.stableOf_petalIdem_mul_lollipopForkPath hδq hq _ hext
        x.1.colours_zero (hxs x) fun t ht => x.1.truncatedCG_colours ht]
  -- the pairings
  have hXX : ∀ x x' : Xa, ∃ C : ℂ, TL.closureTrace (Gx x ≫ Yx x') = C ∧
      (x ≠ x' → C = 0) ∧ (x = x' → C ≠ 0 ∧ C ∈ O ∧ C⁻¹ ∈ O) := fun x x' => by
    obtain ⟨c, hc, hc0, hc1⟩ := TL.exists_lollipopMergePath_mul_forkPath (a := loopsExt a) hO hδq
      hq hkr x.1.colours_zero x'.1.colours_zero (hxs x) (hxs x')
      (fun t ht => x.1.truncatedCG_colours (t := t) ht)
      fun t ht => x'.1.truncatedCG_colours (t := t) ht
    refine ⟨c, htr _ _ ?_, fun hne => hc0 fun e => hne ?_, fun e => hc1 ?_⟩
    · rw [← TL.stableOf_mul, hGx, hYx, hc, x.1.colours_self, StrandShift.projection_zero]
    · exact Subtype.ext (LollipopPath.ext_of_eq (fun j => by rw [x.2, x'.2])
        (fun t ht => (e.1 t ht).symm) fun t ht => (e.2 t ht).symm)
    · subst e
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  choose CX hCX hCX0 hCX1 using hXX
  have hTT : ∀ T T', ∃ C : ℂ, TL.closureTrace (G T ≫ Y T') = C ∧
      (T ≠ T' → C = 0) ∧ (T = T' → C ≠ 0 ∧ C ∈ O ∧ C⁻¹ ∈ O) := fun T T' => by
    obtain ⟨h1, h0, hadm, hsT⟩ := hT T
    obtain ⟨h1', -, hadm', hsT'⟩ := hT T'
    have hlT : ∀ t < g, T'.1.leafColour t = T.1.leafColour t := fun t ht => by
      rw [hsT t ht, hsT' t ht]
    obtain ⟨u, hu, -, hu1⟩ := TL.exists_stickMerges_mul_stickForks (a := loopsExt a) hO hδq hq
      hkr (fun t ht => by rw [hsT t ht]; exact hs t ht)
      (fun t ht => by rw [hsT' t ht]; exact hs t ht) (s := T.1.leafColour) (s' := T'.1.leafColour)
      (N := g)
    obtain ⟨v, hv, hv0, hv1⟩ := TL.exists_treeMerge_mul_treeFork hO hδq hq hkr hadm hadm'
      (h1'.trans h1.symm) (by rw [h1, hτ]; exact hlT)
    obtain ⟨u0, uO, uO'⟩ := hu1 hlT
    refine ⟨u * v, htr _ _ ?_, fun hne => ?_, fun e => ?_⟩
    · calc TL.stableOf (G T ≫ Y T') = ((TL.stableStrands δ).treeMerge (A ^ 2) T'.1 *
            (TL.stableStrands δ).stickMerges (A ^ 2) (loopsExt a) T'.1.leafColour g) *
          ((TL.stableStrands δ).stickForks (A ^ 2) (loopsExt a) T.1.leafColour g *
            (TL.stableStrands δ).treeFork (A ^ 2) T.1) := by rw [← TL.stableOf_mul, hG, hY]
        _ = (TL.stableStrands δ).treeMerge (A ^ 2) T'.1 *
            (((TL.stableStrands δ).stickMerges (A ^ 2) (loopsExt a) T'.1.leafColour g *
              (TL.stableStrands δ).stickForks (A ^ 2) (loopsExt a) T.1.leafColour g) *
                (TL.stableStrands δ).treeFork (A ^ 2) T.1) := by simp only [mul_assoc]
        _ = _ := by
          rw [hu, smul_mul_assoc, TL.stableOf_bundleIdem_mul_treeFork hδO hO hδq hq hkr hadm
            (by rw [h1, hτ]) (fun t _ => rfl), mul_smul_comm, hv, smul_smul, h0,
            StrandShift.projection_zero]
    · rw [hv0 fun e => hne (Subtype.ext e.symm), mul_zero]
    · obtain ⟨v0, vO, vO'⟩ := hv1 (congrArg Subtype.val e).symm
      exact ⟨mul_ne_zero u0 v0, mul_mem uO vO, by rw [mul_inv]; exact mul_mem uO' vO'⟩
  choose CT hCT hCT0 hCT1 using hTT
  have hTX : ∀ (T) (x : Xa), (¬∀ t < g, x.1.sticks t = s t) →
      TL.closureTrace (G T ≫ Yx x) = 0 := fun T x hx => by
    obtain ⟨-, -, -, hsT⟩ := hT T
    obtain ⟨u, hu, hu0, -⟩ := TL.exists_stickMerges_mul_stickForks (a := loopsExt a) hO hδq hq
      hkr (fun t ht => by rw [hsT t ht]; exact hs t ht) (hxs x) (s := T.1.leafColour)
      (s' := x.1.sticks) (N := g)
    rw [hu0 fun e => hx fun t ht => (e t ht).trans (hsT t ht), zero_smul] at hu
    refine htr _ _ ?_
    rw [← TL.stableOf_mul, hG, hYx, ← TL.mergePath_mul_stickMerges hδq x.1.colours_zero (hxs x)
      fun t ht => x.1.truncatedCG_colours ht, zero_smul, mul_assoc,
      ← mul_assoc ((TL.stableStrands δ).stickMerges (A ^ 2) _ _ g), hu, zero_mul, mul_zero]
  -- the coordinates of a tree among the combs
  let M : Matrix (τ.colourings (2 * m - 1) s 0) X ℂ := fun T x =>
    TL.closureTrace (G T ≫ Yx ⟨x.1, x.2.1⟩) * (CX ⟨x.1, x.2.1⟩ ⟨x.1, x.2.1⟩)⁻¹
  let N : Matrix X (τ.colourings (2 * m - 1) s 0) ℂ := fun x T =>
    TL.closureTrace (Gx ⟨x.1, x.2.1⟩ ≫ Y T) * (CT T T)⁻¹
  obtain ⟨b, -, -, hb, -, -, -, -, hkill⟩ := exists_lollipopBasis_span_eq (g := g)
    (R := (⊤ : Subring ℂ)) hm hord (Subring.mem_top _) (Subring.mem_top _)
      (fun _ _ => Subring.mem_top _) hδ hδ0
  have hexp : ∀ T, ∃ c : Xa → ℂ, treeVector A hδ0 a T.1 = ∑ x, c x • lollipopVector A hδ0 x.1 ∧
      ∀ y, TL.closureTrace (G T ≫ y) = ∑ x, c x * TL.closureTrace (Gx x ≫ y) := fun T => by
    set v := treeVector A hδ0 a T.1 with hv
    have hzero : ∀ x : LollipopPath (2 * m - 1) m g, x.1.1 ≠ a → b.repr v x = 0 := fun x hx => by
      rw [hv, hvecT]
      refine hkill x _ (fun j => (a j).isLt) ?_ (G T) (hfixG T)
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
      exact ⟨j, fun e => hj (Fin.ext e.symm)⟩
    have hsum : v = ∑ x : Xa, b.repr v x.1 • lollipopVector A hδ0 x.1 := by
      conv_lhs => rw [← b.sum_repr v]
      rw [← Finset.sum_subtype (p := fun x : LollipopPath (2 * m - 1) m g => x.1.1 = a)
        (Finset.univ.filter fun x => x.1.1 = a) (fun x => by simp)
        fun x => b.repr v x • lollipopVector A hδ0 x]
      simp only [← hb]
      refine (Finset.sum_filter_of_ne fun x _ h => ?_).symm
      by_contra hx
      exact h (by rw [hzero x hx, zero_smul])
    refine ⟨fun x => b.repr v x.1, hsum, fun y => ?_⟩
    have h : (Submodule.mkQ _ (petalVector A δ (fun j => (a j : ℕ)) (G T)) :
        bhmvStateSpace ℂ A [g]) = Submodule.mkQ _ (petalVector A δ (fun j => (a j : ℕ))
          (∑ x : Xa, b.repr v x.1 • Gx x)) := by
      rw [← hvecT, ← hv]
      simp only [map_sum, map_smul, ← hvec]
      exact hsum
    have hfix : (∑ x : Xa, b.repr v x.1 • Gx x) ≫ TL.petalIdem δ (fun j => (a j : ℕ)) =
        ∑ x : Xa, b.repr v x.1 • Gx x := by
      rw [Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun x _ => by rw [Linear.smul_comp, hfixX]
    rw [closureTrace_eq_of_mkQ_petalVector_eq hm hord hδ _ (fun j => (a j).isLt) (hfixG T)
      hfix h y, Preadditive.sum_comp, map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [Linear.smul_comp, map_smul, smul_eq_mul]
  choose c hc hctr using hexp
  have hcM : ∀ T (x : Xa), c T x * CX x x = TL.closureTrace (G T ≫ Yx x) := fun T x => by
    rw [hctr T (Yx x), Finset.sum_eq_single x]
    · rw [hCX]
    · intro z _ hz
      rw [hCX, hCX0 z x hz, mul_zero]
    · exact fun h => absurd (Finset.mem_univ x) h
  have hsumX : ∀ {V : Type} [AddCommMonoid V] (T : τ.colourings (2 * m - 1) s 0) (F : Xa → V),
      (∀ x, c T x = 0 → F x = 0) →
      ∑ x, F x = ∑ x : X, F ⟨x.1, x.2.1⟩ := fun {V} _ T F hF => by
    rw [← Finset.sum_filter_of_ne (p := fun x : Xa => ∀ t < g, x.1.sticks t = s t)
      fun x _ hne => by_contra fun hx => hne (hF x ?_)]
    · refine Finset.sum_bij' (fun x hx => (⟨x.1, x.2, (Finset.mem_filter.1 hx).2⟩ : X))
        (fun x _ => ⟨x.1, x.2.1⟩) (fun _ _ => Finset.mem_univ _)
        (fun x _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, x.2.2⟩) (fun _ _ => rfl)
        (fun _ _ => rfl) fun _ _ => rfl
    · exact (mul_eq_zero.1 ((hcM T x).trans (hTX T x hx))).resolve_right (hCX1 x x rfl).1
  have hMc : ∀ T (x : X), M T x = c T ⟨x.1, x.2.1⟩ := fun T x => by
    simp only [M]
    rw [← hcM, mul_assoc, mul_inv_cancel₀ (hCX1 _ _ rfl).1, mul_one]
  have hMv : ∀ T, treeVector A hδ0 a T.1 = ∑ x, M T x • lollipopVector A hδ0 x.1 := fun T => by
    rw [hc T, hsumX T (fun x => c T x • lollipopVector A hδ0 x.1) fun x h => by rw [h, zero_smul]]
    exact Finset.sum_congr rfl fun x _ => by rw [hMc]
  have hMN : M * N = 1 := by
    ext T T'
    have hT' : ∑ x, M T x * TL.closureTrace (Gx ⟨x.1, x.2.1⟩ ≫ Y T') = CT T T' := by
      rw [← hCT T T', hctr T (Y T'),
        hsumX T (fun x => c T x * TL.closureTrace (Gx x ≫ Y T')) fun x h => by rw [h, zero_mul]]
      exact Finset.sum_congr rfl fun x _ => by rw [hMc]
    rw [Matrix.mul_apply]
    simp only [N, ← mul_assoc, ← Finset.sum_mul, hT']
    by_cases h : T = T'
    · subst h
      rw [Matrix.one_apply_eq, mul_inv_cancel₀ (hCT1 T T rfl).1]
    · rw [Matrix.one_apply_ne h, hCT0 T T' h, zero_mul]
  have hcard : Fintype.card X = Fintype.card (τ.colourings (2 * m - 1) s 0) := by
    subst hτ
    rw [Fintype.card_coe, Bracketing.card_colourings τ s (Nat.zero_le _), ← Finset.card_univ]
    refine Finset.card_bij' (fun x _ => x.1.1.2.2)
      (fun p hp => ⟨⟨(a, fun j => ⟨s j, ?_⟩, p), fun j => ?_, ?_⟩, rfl, ?_⟩) ?_ ?_ ?_ ?_
    · have := hs j j.isLt
      unfold truncatedCG at this
      split_ifs at this with h
      omega
    · simpa [hext] using hs j j.isLt
    · exact hp
    · exact fun t ht => by simp [LollipopPath.sticks, ht]
    · intro x _
      have := x.1.2.2
      rwa [show (fun j => (x.1.1.2.1 j : ℕ)) = fun t : Fin τ.size => s t from funext fun j => by
        have := x.2.2 j j.isLt
        rwa [LollipopPath.sticks, dif_pos j.isLt] at this] at this
    · exact fun _ _ => Finset.mem_univ _
    · intro x _
      refine Subtype.ext (Subtype.ext (Prod.ext x.2.1.symm (Prod.ext (funext fun j => Fin.ext ?_)
        rfl)))
      have := x.2.2 j j.isLt
      rw [LollipopPath.sticks, dif_pos j.isLt] at this
      exact this.symm
    · exact fun _ _ => rfl
  have hNM : N * M = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard).symm).1 hMN
  refine ⟨M, N, fun T x => ⟨?_, ?_⟩, hMN, hNM, hMv, fun x => ?_⟩
  · exact mul_mem (TL.closureTrace_mem_of_mem_integralHoms hδO
      (TL.comp_mem_integralHoms hδO (hGO T) (hYxO _))) (hCX1 _ _ rfl).2.2
  · exact mul_mem (TL.closureTrace_mem_of_mem_integralHoms hδO
      (TL.comp_mem_integralHoms hδO (hGxO _) (hYO T))) (hCT1 _ _ rfl).2.2
  · simp only [hMv, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, hNM]
    rw [Finset.sum_eq_single x (fun y _ hy => by rw [Matrix.one_apply_ne hy.symm, zero_smul])
      (fun h => absurd (Finset.mem_univ x) h), Matrix.one_apply_eq, one_smul]

end BHMVPlanar

end Canon

end
