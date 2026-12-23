/-
Plücker points in windows of different sizes.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Topology
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Plücker points in larger windows

The window of radius `N + r` of a lattice in the band of radius `N` is its window of radius `N`,
with the coordinates below set to zero and those above left free.  On Plücker coordinates this is
a coordinate map with scalars, so a closed set of lattices has closed Plücker points in every
window containing its band.

## Main results

* `Grassmannian.exists_isClosed_extend`: closed conditions on extended subspaces are closed.
* `LaurentSeries.InBand.window_add`: the larger window.
* `HopfAlgebra.WeightRep.IsClosedSet.isClosed_points`: closedness in every window of the band.
-/

noncomputable section

open Matrix

universe u

namespace Grassmannian

attribute [local instance] AffineVariety.zariskiTopology AffineVariety.projectiveTopology

variable {k : Type*} [Field k] {ι ι' L : Type*} [Fintype ι] [Fintype ι'] [Fintype L]
  (i : ι ↪ ι') (l : L ↪ ι')

/-- The subspace of the larger space with coordinates `l` zero and coordinates `i` in `W`. -/
private def extend (W : Submodule k (ι → k)) : Submodule k (ι' → k) :=
  W.comap (LinearMap.funLeft k k i) ⊓ LinearMap.ker (LinearMap.funLeft k k l)

/-- Extension has minors that are multiples of minors. -/
private theorem exists_minors_extend [DecidableEq ι'] [DecidableEq L]
    (hdisj : ∀ x y, i x ≠ l y) {d d' : ℕ} [Nonempty (Fin d → ι)] (hd' : d' = d + Fintype.card L) :
    ∃ (c : (Fin d' → ι') → k) (J₀ : (Fin d' → ι') → Fin d → ι),
      ∀ (M : Matrix (Fin d) ι k) (W : Submodule k (ι → k)), Presents M W →
        ∃ M' : Matrix (Fin d') ι' k, Presents M' (extend i l W) ∧
          ∀ J, minors M' J = c J * minors M (J₀ J) := by
  classical
  subst hd'
  let e : Fin (d + Fintype.card L) ≃ Fin d ⊕ L :=
    finSumFinEquiv.symm.trans ((Equiv.refl _).sumCongr (Fintype.equivFin L).symm)
  let ext' : Matrix (Fin d) ι k → Matrix (Fin d ⊕ L) ι' k := fun M =>
    fromRows (M * (1 : Matrix ι' ι' k).submatrix i id) ((1 : Matrix ι' ι' k).submatrix l id)
  have hi : ∀ M a x, ext' M (Sum.inl a) (i x) = M a x := fun M a x => by
    simp [ext', Matrix.mul_apply, Matrix.one_apply, i.injective.eq_iff]
  have hi0 : ∀ M a y, (∀ x, i x ≠ y) → ext' M (Sum.inl a) y = 0 := fun M a y hy => by
    simp [ext', Matrix.mul_apply, hy]
  have hl : ∀ M z y, ext' M (Sum.inr z) y = if l z = y then 1 else 0 := fun M z y => by
    simp [ext', Matrix.one_apply]
  have hmin : ∀ J : Fin (d + Fintype.card L) → ι', ∃ (c : k) (J₀ : Fin d → ι),
      ∀ M, minors ((ext' M).submatrix e id) J = c * minors M J₀ := by
    intro J
    by_cases hall : ∀ z, ∃ b, J b = l z
    swap
    · push Not at hall
      obtain ⟨z, hz⟩ := hall
      refine ⟨0, Classical.arbitrary _, fun M => ?_⟩
      rw [zero_mul]
      refine Matrix.det_eq_zero_of_row_eq_zero (e.symm (Sum.inr z)) fun b => ?_
      simp [hl, (hz b).symm]
    choose s hs using hall
    have hsinj : Function.Injective s := fun z z' h => l.injective (by rw [← hs, ← hs, h])
    let f : Fin d ≃ ((Set.range s)ᶜ : Set (Fin (d + Fintype.card L))) :=
      Fintype.equivOfCardEq (by
        rw [Fintype.card_compl_set, Set.card_range_of_injective hsinj, Fintype.card_fin,
          Fintype.card_fin, Nat.add_sub_cancel])
    let q : Fin d ⊕ L ≃ Fin (d + Fintype.card L) :=
      ((Equiv.sumComm _ _).trans ((Equiv.ofInjective s hsinj).sumCongr f)).trans
        (Equiv.Set.sumCompl (Set.range s))
    have hq : ∀ z, q (Sum.inr z) = s z := fun z => by simp [q]
    have hdet : ∀ M, minors ((ext' M).submatrix e id) J = (Equiv.Perm.sign (e.trans q) : ℤ) *
        ((ext' M).submatrix Sum.inl (J ∘ q ∘ Sum.inl)).det := fun M => by
      have hB : (ext' M).submatrix id (J ∘ q) = fromBlocks
          ((ext' M).submatrix Sum.inl (J ∘ q ∘ Sum.inl)) 0
          ((ext' M).submatrix Sum.inr (J ∘ q ∘ Sum.inl)) 1 := by
        refine Matrix.ext fun a b => ?_
        rcases a with a | z <;> rcases b with b | z' <;>
          simp only [submatrix_apply, id, Function.comp_apply, fromBlocks_apply₁₁,
            fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, hq, hs]
        · exact hi0 M a _ fun x => hdisj x z'
        · rw [hl, Matrix.one_apply]
          simp only [l.injective.eq_iff]
      have hperm : ((ext' M).submatrix e id).submatrix id J =
          (((ext' M).submatrix id (J ∘ q)).submatrix q.symm q.symm).submatrix (e.trans q) id := by
        ext a b; simp
      rw [minors, hperm, Matrix.det_permute, Matrix.det_submatrix_equiv_self, hB,
        Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    by_cases hmid : ∀ a, ∃ x, i x = J (q (Sum.inl a))
    · choose J₀ hJ₀ using hmid
      refine ⟨_, J₀, fun M => (hdet M).trans (congrArg (_ * ·) ?_)⟩
      refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
      simp only [submatrix_apply, Function.comp_apply, id, ← hJ₀, hi]
    · push Not at hmid
      obtain ⟨a, ha⟩ := hmid
      refine ⟨0, Classical.arbitrary _, fun M => ?_⟩
      rw [zero_mul, hdet, Matrix.det_eq_zero_of_column_eq_zero a fun x => by
        simpa using hi0 M x _ ha, mul_zero]
  choose c J₀ hc using hmin
  refine ⟨c, J₀, fun M W hM => ⟨(ext' M).submatrix e id, ⟨?_, ?_⟩, fun J => hc J M⟩⟩
  · obtain ⟨J, hJ⟩ := hM.exists_isUnit_minor
    refine ⟨Sum.elim (i ∘ J) l ∘ e, ?_⟩
    have hB : (ext' M).submatrix id (Sum.elim (i ∘ J) l) = fromBlocks (M.submatrix id J) 0
        ((ext' M).submatrix Sum.inr (i ∘ J)) 1 := by
      refine Matrix.ext fun a b => ?_
      rcases a with a | z <;> rcases b with b | z' <;>
        simp only [submatrix_apply, id, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
          fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
          Matrix.zero_apply, hi]
      · exact hi0 M a _ fun x => hdisj x z'
      · rw [hl, Matrix.one_apply]
        simp only [l.injective.eq_iff]
    rw [show ((ext' M).submatrix e id).submatrix id (Sum.elim (i ∘ J) l ∘ e) =
      ((ext' M).submatrix id (Sum.elim (i ∘ J) l)).submatrix e e by ext a b; rfl,
      Matrix.det_submatrix_equiv_self, hB, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    exact hJ
  · ext x
    have hPi : ∀ a, (((1 : Matrix ι' ι' k).submatrix i id) *ᵥ x) a = x (i a) := fun a => by
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    have hPl : ∀ a, (((1 : Matrix ι' ι' k).submatrix l id) *ᵥ x) a = x (l a) := fun a => by
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    rw [extend, Submodule.mem_inf, Submodule.mem_comap, hM.eq_ker, LinearMap.mem_ker,
      LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      show (ext' M).submatrix e id *ᵥ x = (ext' M *ᵥ x) ∘ e from rfl,
      show ext' M *ᵥ x = Sum.elim ((M * (1 : Matrix ι' ι' k).submatrix i id) *ᵥ x)
        ((1 : Matrix ι' ι' k).submatrix l id *ᵥ x) from fromRows_mulVec _ _ _,
      ← Matrix.mulVec_mulVec, show ((1 : Matrix ι' ι' k).submatrix i id) *ᵥ x =
        LinearMap.funLeft k k i x from funext hPi,
      show ((1 : Matrix ι' ι' k).submatrix l id) *ᵥ x = LinearMap.funLeft k k l x from
        funext hPl]
    refine ⟨fun ⟨h₁, h₂⟩ => funext fun a => ?_, fun h => ⟨funext fun a => ?_, funext fun z => ?_⟩⟩
    · simp only [Function.comp_apply, Pi.zero_apply]
      rcases e a with b | z <;> simp [h₁, h₂]
    · simpa using congr_fun h (e.symm (Sum.inl a))
    · simpa using congr_fun h (e.symm (Sum.inr z))

/-- The subspaces whose extension has its Plücker point in a closed set are cut out by a closed
set of Plücker points. -/
theorem exists_isClosed_extend (hdisj : ∀ x y, i x ≠ l y) {d d' : ℕ} [Nonempty (Fin d → ι)]
    [Nonempty (Fin d' → ι')] (hd' : d' = d + Fintype.card L)
    {Z : Set (Projectivization k ((Fin d' → ι') → k))} (hZ : IsClosed Z) :
    ∃ S : Set (Projectivization k ((Fin d → ι) → k)), IsClosed S ∧
      ∀ W : Submodule k (ι → k), Module.finrank k ((ι → k) ⧸ W) = d →
        Module.finrank k ((ι' → k) ⧸ (W.comap (LinearMap.funLeft k k i) ⊓
            LinearMap.ker (LinearMap.funLeft k k l))) = d' ∧
          (pluckerPoint d W ∈ S ↔ pluckerPoint d' (W.comap (LinearMap.funLeft k k i) ⊓
            LinearMap.ker (LinearMap.funLeft k k l)) ∈ Z) := by
  classical
  obtain ⟨c, J₀, hc⟩ := exists_minors_extend (k := k) i l hdisj (d := d) hd'
  let F : ((Fin d → ι) → k) → (Fin d' → ι') → k := fun v J => c J * v (J₀ J)
  have hsmul : ∀ (t : k) v, F (t • v) = t • F v := fun t v => funext fun J => by
    simp [F, mul_left_comm]
  have hF : Continuous F := by
    convert AffineVariety.continuous_polynomialMap
      (fun J => MvPolynomial.C (c J) * MvPolynomial.X (R := k) (J₀ J)) using 1
    funext v J
    rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  refine ⟨AffineVariety.pointsOf (F ⁻¹' AffineVariety.coneOver Z),
    AffineVariety.isClosed_pointsOf ((AffineVariety.isClosed_iff_coneOver.1 hZ).preimage hF)
      (fun t v hv => by
        rw [Set.mem_preimage, hsmul]
        exact AffineVariety.isCone_coneOver Z t _ hv), fun W hW => ?_⟩
  obtain ⟨M, hM⟩ := exists_presents hW
  obtain ⟨M', hM', hmin⟩ := hc M W hM
  obtain ⟨a, ha⟩ := exists_rep_pluckerPoint hM
  have he : F (pluckerPoint d W).rep = (a : k) • minors M' := by
    rw [ha, Units.smul_def, hsmul]
    exact congrArg ((a : k) • ·) (funext fun J => (hmin J).symm)
  refine ⟨?_, ?_⟩
  · obtain ⟨J, hJ⟩ := hM'.exists_isUnit_minor
    obtain ⟨R, hR⟩ := exists_rightInverse hJ
    change Module.finrank k ((ι' → k) ⧸ extend i l W) = d'
    rw [hM'.eq_ker, (LinearMap.quotKerEquivOfSurjective M'.mulVecLin fun v => ⟨R *ᵥ v, by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]⟩).finrank_eq,
      Module.finrank_pi, Fintype.card_fin]
  have hne : (a : k) • minors M' ≠ 0 := smul_ne_zero a.ne_zero hM'.minors_ne_zero
  change F (pluckerPoint d W).rep ∈ AffineVariety.coneOver Z ↔ pluckerPoint d' (extend i l W) ∈ Z
  rw [he, AffineVariety.mem_coneOver_iff hne, pluckerPoint_eq hM',
    (Projectivization.mk_eq_mk_iff' k _ _ hne hM'.minors_ne_zero).2 ⟨a, rfl⟩]

end Grassmannian

namespace LaurentSeries

variable {k : Type*} [Field k] {n : ℕ}

/-- The window of radius `N + r` of a subspace in the band of radius `N`. -/
theorem InBand.window_add {N : ℕ} {Λ : Submodule k (Fin n → LaurentSeries k)} (hΛ : InBand N Λ)
    (r : ℕ) :
    bandWindow (N + r) Λ =
      (bandWindow N Λ).comap (LinearMap.funLeft k k fun p : Fin n × Fin (2 * N) =>
          (p.1, (⟨p.2 + r, by omega⟩ : Fin (2 * (N + r))))) ⊓
        LinearMap.ker (LinearMap.funLeft k k fun p : Fin n × Fin r =>
          (p.1, (⟨p.2, by omega⟩ : Fin (2 * (N + r))))) := by
  ext x
  have hcoeff : ∀ (a : Fin n) (j : Fin (2 * (N + r))),
      (windowVec (N + r) x a).coeff ((j : ℤ) - (N + r : ℕ)) = x (a, j) := fun a j => by
    exact congr_fun (truncate_windowVec x) (a, j)
  rw [bandWindow, Submodule.mem_comap, hΛ.mem_iff, Submodule.mem_inf, Submodule.mem_comap, and_comm,
    LinearMap.mem_ker]
  refine and_congr ?_ ⟨fun h => funext fun p => ?_, fun h a m hm => ?_⟩
  · have he : truncate N (windowVec (N + r) x) = LinearMap.funLeft k k
        (fun p : Fin n × Fin (2 * N) => (p.1, (⟨p.2 + r, by omega⟩ : Fin (2 * (N + r))))) x := by
      refine funext fun p => Eq.trans ?_ (hcoeff p.1 ⟨p.2 + r, by omega⟩)
      change (windowVec (N + r) x p.1).coeff ((p.2 : ℤ) - N) = _
      congr 1
      push_cast
      omega
    rw [he]
  · exact (hcoeff p.1 ⟨p.2, by omega⟩).symm.trans (h p.1 _ (by
      have := p.2.2
      push_cast
      omega))
  · by_cases hlow : m < -((N + r : ℕ) : ℤ)
    · exact coeff_windowVec_of_not_mem x a (Or.inl hlow)
    · have hj : (m + (N + r : ℕ)).toNat < r := by omega
      have h1 := hcoeff a ⟨(m + (N + r : ℕ)).toNat, by omega⟩
      rw [show (((m + (N + r : ℕ)).toNat : ℕ) : ℤ) - (N + r : ℕ) = m by omega] at h1
      exact h1.trans (congr_fun h (a, ⟨_, hj⟩))

end LaurentSeries

namespace HopfAlgebra.WeightRep

attribute [local instance] AffineVariety.zariskiTopology AffineVariety.projectiveTopology

open LaurentSeries Grassmannian
open AlgebraicGeometry (LoopGroup)

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n)
  [Infinite k] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] (b : D.P.Base)

include b in
/-- A closed set inside a band has closed Plücker points in every window containing the band. -/
theorem IsClosedSet.isClosed_points {S : Set (LoopGroup k H k)} (hS : V.IsClosedSet S)
    {N₀ : ℕ} {e : ℤ} (hsub : S ⊆ V.band N₀ e) {N d : ℕ} (hN : N₀ ≤ N)
    (hd : (d : ℤ) = n * N + e) [hne : Nonempty (Fin d → Fin n × Fin (2 * N))] :
    IsClosed (V.points N d S) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨g₀, hg₀⟩
  · simp [points]
  obtain ⟨N₁, e₁, hmem, hcl⟩ := hS
  obtain rfl : e₁ = e := (hmem g₀ hg₀).2.symm.trans (hsub hg₀).2
  let i : Fin n × Fin (2 * N) ↪ Fin n × Fin (2 * (N + N₁)) :=
    ⟨fun p => (p.1, ⟨p.2 + N₁, by omega⟩), fun p q h => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Prod.ext h.1 (Fin.ext (by omega))⟩
  let l : Fin n × Fin N₁ ↪ Fin n × Fin (2 * (N + N₁)) :=
    ⟨fun p => (p.1, ⟨p.2, by omega⟩), fun p q h => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Prod.ext h.1 (Fin.ext h.2)⟩
  set d' := d + Fintype.card (Fin n × Fin N₁) with hd'
  have hd'' : (d' : ℤ) = n * ((N + N₁ : ℕ) : ℤ) + e₁ := by
    rw [hd', Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [hd]
    ring
  have hne' : Nonempty (Fin d' → Fin n × Fin (2 * (N + N₁))) :=
    ⟨fun a => Sum.elim (fun c => i (Classical.arbitrary (Fin d → Fin n × Fin (2 * N)) c))
      (fun z => l ((Fintype.equivFin _).symm z)) (finSumFinEquiv.symm a)⟩
  obtain ⟨Z, hZ, hmemZ⟩ := exists_isClosed_extend i l (fun x y h => by
    have h2 : (x.2 : ℕ) + N₁ = y.2 := congrArg (fun p => (p.2 : ℕ)) h
    have := y.2.2
    omega) (d := d) hd' (hcl (N + N₁) d' (by omega) hd'')
  have hwin : ∀ {Λ : Submodule k (Fin n → LaurentSeries k)}, InBand N₀ Λ →
      Module.finrank k ((Fin n × Fin (2 * N) → k) ⧸ bandWindow N Λ) = d →
      Module.finrank k ((Fin n × Fin (2 * (N + N₁)) → k) ⧸ bandWindow (N + N₁) Λ) = d' ∧
        (pluckerPoint d (bandWindow N Λ) ∈ Z ↔
          pluckerPoint d' (bandWindow (N + N₁) Λ) ∈ V.points (N + N₁) d' S) := fun {Λ} hΛ hΛd => by
    rw [(hΛ.mono hN).window_add N₁]
    exact hmemZ _ hΛd
  convert (isClosed_windowFamily (k := k) n N N₀ d).inter hZ using 1
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    have hgd := V.finrank_of_mem_band b hN hd (hsub hg)
    exact ⟨⟨_, V.window_mem_windowFamily b hN hd (hsub hg), rfl⟩,
      (hwin (hsub hg).1 hgd).2.2 ⟨_, ⟨g, hg, rfl⟩, rfl⟩⟩
  · rintro _ ⟨⟨W, hW, rfl⟩, hWZ⟩
    obtain ⟨Λ, hΛ, -, rfl, hΛd⟩ := (mem_windowFamily_iff hN).1 hW
    obtain ⟨hfr, hiff⟩ := hwin hΛ hΛd
    obtain ⟨g, hg, rfl⟩ := (V.mem_points_iff (hΛ.mono (by omega)) hfr fun g hg =>
      ⟨(hsub hg).1.mono (by omega), V.finrank_of_mem_band b (by omega) hd'' (hsub hg)⟩).1
        (hiff.1 hWZ)
    exact ⟨_, ⟨g, hg, rfl⟩, rfl⟩

end HopfAlgebra.WeightRep
