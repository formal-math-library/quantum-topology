/-
Combinations of knots with chains bound towers.
-/
import Canon.Knot.Solvable.Proofs.Rank.Family
import Canon.Knot.Solvable.Proofs.Rank.SplicePiecesSolution
import Canon.Lemmas.TopologicalTheories.Rank.Combination.DegreeTransfer
import Canon.Lemmas.TopologicalTheories.Rank.Combination.Moves
import Canon.Lemmas.TopologicalTheories.Rank.Combination.SplicePieces
import Canon.Lemmas.TopologicalTheories.Rank.Combination.TowerSum
import Canon.Lemmas.TopologicalTheories.Rank.Orientation.Agrees
import Canon.Lemmas.TopologicalTheories.Rank.Orientation.FundamentalCycle
import Canon.Lemmas.GridConcordance.Slice.ConcordanceSum
import Canon.Lemmas.Knot.HalfSolvable.Exterior
import Canon.Lemmas.Knot.Solvable.SpliceHomology
import Canon.Lemmas.Knot.Solvable.SumTubes

/-!
# Towers for combinations

The orientation of the sphere gives the zero surgery of each knot a degree against each filling.
Choosing the cycle of every chain so that this degree is positive fixes one sign for the copies of
a knot and the opposite one for the copies of its inverse, and the pieces of a connected sum keep
the degree, so their signs are unchanged.

Route: Theorem 8.1 of Cochran, Harvey and Leidy puts the fillings of the summands side by side;
here the sum is a splice of zero surgeries along solid tori (`Knot.exists_sumTubes`) in place of a
cobordism to the disjoint union.

## Main results

* `FarTopology.Rank.exists_positiveTower_sum`: the tower of a connected sum.
* `FarTopology.Rank.hasTowers_of_chains`: combinations of knots with chains bound towers.
-/

open CategoryTheory AlgebraicTopology Function Set Topology Knot
open Manifold (sphereOrientation IsFundamentalCycle)
open TopManifold TopManifold.IsRhoInvariant
open Knot.CappedTube (Sphere₃ IsCapped)
open TopologicalFour.InfiniteRank
open scoped Manifold

noncomputable section

namespace FarTopology.Rank

variable {n : ℕ} {σ : ℕ × Bool → ℤ} {zS : singularChain Sphere₃ 3}

/-- A zero surgery of the knot `K` bounds a tower for the list `l` with the signs `σ`, whose
cycle has positive degree against the sphere. -/
def HasPositiveTower (n : ℕ) (σ : ℕ × Bool → ℤ) (zS : singularChain Sphere₃ 3)
    (K : Link (𝓡 3) Sphere₃ 1) (l : List (ℕ × Bool)) : Prop :=
  ∃ (T : Tube K) (W : Type) (_ : TopologicalSpace W) (i : C(T.ZeroSurgerySpace, W))
    (z : singularChain W 4) (d : ℤ), T.IsZeroFramed ∧ 0 < d ∧ HasSphereDegree T zS i z d ∧
      IsTower n (fun x : Fin l.length => basePrime (l.get x).1) (fun x => σ (l.get x)) i z

/-- **Towers of a connected sum.** -/
theorem exists_positiveTower_sum (hS : IsFundamentalCycle (sphereOrientation 3) zS)
    {K₁ K₂ : Link (𝓡 3) Sphere₃ 1} {v w : List (ℕ × Bool)}
    (hK₁ : HasPositiveTower n σ zS K₁ v) (hK₂ : HasPositiveTower n σ zS K₂ w) :
    ∃ K, IsSphereConnectedSum K₁ K₂ K ∧ HasPositiveTower n σ zS K (v ++ w) := by
  obtain ⟨A₁, W₁, tW₁, j₁, z₁, d₁, hA₁, hd₁0, hd₁, ht₁⟩ := hK₁
  obtain ⟨A₂, W₂, tW₂, j₂, z₂, d₂, hA₂, hd₂0, hd₂, ht₂⟩ := hK₂
  obtain ⟨K, L₁, L₂, hL₁, hL₂, hsum, T, T₁, T₂, ε, c, hε, hε1, hc, -, hT, hTz₁, hTz₂, hs₁, hs₂,
    h₁, h₂, hf₁, hf₂⟩ := exists_sumTubes K₁ K₂
  obtain ⟨H₁, hH₁⟩ := moves_of_isotopic hS hL₁ hA₁ hTz₁
  obtain ⟨H₂, hH₂⟩ := moves_of_isotopic hS hL₂ hA₂ hTz₂
  have hd₁' := hH₁ W₁ j₁ z₁ d₁ hd₁
  have hd₂' := hH₂ W₂ j₂ z₂ d₂ hd₂
  have ht₁' := ht₁.comp_homeomorph H₁
  have ht₂' := ht₂.comp_homeomorph H₂
  rw [mul_one] at hd₁' hd₂'
  set i₁ := j₁.comp (H₁ : C(T₁.ZeroSurgerySpace, A₁.ZeroSurgerySpace))
  set i₂ := j₂.comp (H₂ : C(T₂.ZeroSurgerySpace, A₂.ZeroSurgerySpace))
  have hT₁ : IsCapped 1 ε c T₁ :=
    { sigma := one_mul 1
      eps_pos := hε
      eps_lt_one := hε1
      gap_pos := hc
      standard := fun t w ht => hs₁ t w (by linarith)
      far := fun t w ht => by linarith [hf₁ t w (by linarith)] }
  have hT₂ : IsCapped (-1) ε c T₂ :=
    { sigma := by norm_num
      eps_pos := hε
      eps_lt_one := hε1
      gap_pos := hc
      standard := fun t w ht => hs₂ t w (by linarith)
      far := fun t w ht => by linarith [hf₂ t w (by linarith)] }
  obtain ⟨a₁, a₂, ha₁, ha₂, hcov, hmeet, ⟨hne₁, hhalf₁⟩, hne₂, hhalf₂⟩ :=
    exists_splicePieces hT₁ hT₂ h₁ h₂
  obtain ⟨c₁, hc₁, hC₁⟩ := hT₁.exists_longitude hTz₁
  obtain ⟨c₂, hc₂, hC₂⟩ := hT₂.exists_longitude hTz₂
  obtain ⟨W, tW, i, e₁, e₂, hi, he₁, he₂, hsurj₁, hsurj₂, hbij, hia₁, hia₂, hdis₁, hdis₂, hout₁,
    hout₂, hpre₂, hpre₁⟩ := exists_pieces_of_splice ht₁'.1 ht₂'.1
      hT₁.isOpenEmbedding_solidTorus hT₂.isOpenEmbedding_solidTorus
      (hT₁.bijective_map_solidTorus hTz₁) (hT₂.bijective_map_solidTorus hTz₂) ha₁ ha₂ hc₁ hc₂
      hC₁ hC₂ hcov hmeet
  obtain ⟨⟨hW₁, hWc₁, -⟩, hconn₁, hi₁, hb₁, -⟩ := ht₁'.1.isH1Bordism
  obtain ⟨⟨hW₂, hWc₂, -⟩, hconn₂, hi₂, hb₂, -⟩ := ht₂'.1.isH1Bordism
  obtain ⟨⟨hW, hWc, ⟨o⟩, -⟩, hconn, hie, hib, -⟩ := hi.isH1Bordism
  have := hW.t2Space
  obtain ⟨z₀, hz₀⟩ := exists_isRelativeFundamentalCycle hW o
  obtain ⟨z, hz, hag₁⟩ := exists_agrees_one hW₁ hW he₁ ht₁'.2.1 hz₀
  obtain ⟨t, ht, hag₂⟩ := exists_agrees hW₂ hW he₂ ht₂'.2.1 hz
  obtain ⟨d, -, hd⟩ := exists_hasSphereDegree (T := T) hS hi.isH1Bordism hz
  have hcoord : Continuous fun x : Sphere₃ => x.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
  have hdd₁ : d = 1 * d₁ := by
    refine eq_mul_of_agrees hS hd hd₁' hie hib hi₁.injective hb₁.subset he₁ hag₁
      (E := {x | x ∈ openExterior T ∧ x.1 0 < 0})
      ((isOpen_openExterior T).inter (isOpen_lt hcoord continuous_const))
      (hne₁.elim fun x hx => ⟨x, x.2, hx⟩) (fun x hx => hx.1)
      (fun x hx => (hhalf₁ ⟨x, hx.1⟩ hx.2).elim fun h _ => h)
      he₂.1.isClosed_range.isOpen_compl (fun p hp => (hout₁ hp.1).resolve_right hp.2)
      (fun x h => ?_) fun x => ?_
    · obtain ⟨-, -, -, hne⟩ := hhalf₁ ⟨x, x.2.1⟩ x.2.2
      exact hne (hpre₂ h)
    · obtain ⟨h, hm, heq, -⟩ := hhalf₁ ⟨x, x.2.1⟩ x.2.2
      exact (congrArg i heq).symm.trans (hia₁ _)
  have hdd₂ : d = t * d₂ := by
    refine eq_mul_of_agrees hS hd hd₂' hie hib hi₂.injective hb₂.subset he₂ hag₂
      (E := {x | x ∈ openExterior T ∧ 0 < x.1 0})
      ((isOpen_openExterior T).inter (isOpen_lt continuous_const hcoord))
      (hne₂.elim fun x hx => ⟨x, x.2, hx⟩) (fun x hx => hx.1)
      (fun x hx => (hhalf₂ ⟨x, hx.1⟩ hx.2).elim fun h _ => h)
      he₁.1.isClosed_range.isOpen_compl (fun p hp => (hout₂ hp.1).resolve_right hp.2)
      (fun x h => ?_) fun x => ?_
    · obtain ⟨-, -, -, hne⟩ := hhalf₂ ⟨x, x.2.1⟩ x.2.2
      exact hne (hpre₁ h)
    · obtain ⟨h, hm, heq, -⟩ := hhalf₂ ⟨x, x.2.1⟩ x.2.2
      exact (congrArg i heq).symm.trans (hia₂ _)
  obtain rfl : t = 1 := by
    rcases Int.isUnit_iff.1 ht with h | h
    · exact h
    · subst h
      omega
  let ρ : Fin (v ++ w).length ≃ Fin v.length ⊕ Fin w.length :=
    (finCongr List.length_append).trans finSumFinEquiv.symm
  have hget : ∀ x, (v ++ w).get x = Sum.elim v.get w.get (ρ x) := fun x => by
    obtain ⟨a | b, rfl⟩ := ρ.symm.surjective x
    · rw [ρ.apply_symm_apply]
      simp [ρ, List.getElem_append_left]
    · rw [ρ.apply_symm_apply]
      simp [ρ, List.getElem_append_right]
  refine ⟨K, hsum, T, W, tW, i, z, d, hT, by omega, hd,
    isTower_sum ht₁' ht₂' hi hz he₁ he₂ hag₁ hag₂ hsurj₁ hsurj₂ hbij hdis₁ hdis₂ ρ
      (fun x => ?_) fun x => ?_⟩
  · rw [hget]
    rcases ρ x with a | b <;> rfl
  · rw [hget]
    rcases ρ x with a | b <;> simp

/-- **Combinations of knots with chains bound towers.** -/
theorem hasTowers_of_chains {n : ℕ} {Q : ℕ → Link (𝓡 3) Sphere₃ 1}
    (hQ : ∀ j, HasChainFilling (basePrime j) n (Q j)) : HasTowers n Q := by
  obtain ⟨zS, hS⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace
    (M := Sphere₃) (sphereOrientation 3) finrank_euclideanSpace_fin
  choose T W tW i z hT hc using hQ
  have hdeg := fun j => exists_hasSphereDegree (T := T j) hS (hc j).top.1.isH1Bordism
    (hc j).top.2.1
  choose d hd0 hd using hdeg
  let σ : ℕ × Bool → ℤ := fun x => (if 0 < d x.1 then 1 else -1) * (bif x.2 then 1 else -1)
  have hσ : ∀ x, σ x = 1 ∨ σ x = -1 := fun x => by
    rcases x with ⟨j, _ | _⟩ <;> by_cases h : 0 < d j <;> simp [σ, h]
  let J : ℕ × Bool → Link (𝓡 3) Sphere₃ 1 := fun x =>
    bif x.2 then Q x.1 else (Q x.1).sphereMirror.reverse
  have hone : ∀ x, HasPositiveTower n σ zS (J x) [x] := by
    intro x
    obtain ⟨j, b⟩ := x
    obtain ⟨A, hA, hmoves⟩ : ∃ A : Tube (J (j, b)), A.IsZeroFramed ∧
        Moves zS (bif b then 1 else -1) (T j) A := by
      cases b with
      | true => exact ⟨T j, hT j, moves_of_isZeroFramed hS (hT j) (hT j)⟩
      | false =>
        simp only [J, cond_false]
        exact ⟨((T j).mapDiffeo Braid.reflectDiffeomorph).rev, (Tube.isZeroFramed_rev_iff _).2
          (((T j).isZeroFramed_mapDiffeo_iff _).2 (hT j)), moves_mirrorReverse hS (T j)⟩
    obtain ⟨H, hH⟩ := hmoves
    obtain ⟨m, -, hm⟩ := HalfSolvable.exists_curve_surjective_homology (T j) (hT j)
    have := HalfSolvable.pathConnectedSpace_zeroSurgerySpace (T j)
    obtain ⟨zM, hzM, hdzM, hloc⟩ := hH (W j) (i j) (z j) (d j) (hd j)
    refine ⟨A, W j, tW j, (i j).comp (H : C(A.ZeroSurgerySpace, (T j).ZeroSurgerySpace)),
      σ (j, b) • z j, σ (j, b) * (d j * (bif b then 1 else -1)), hA, ?_,
      ⟨σ (j, b) • zM, by rw [map_zsmul, hzM, map_zsmul],
        by rw [map_zsmul, hdzM, smul_zero], fun y => (hloc y).zsmul _⟩,
      isTower_single (hc j) ((T j).toSurgery.comp m) hm H (hσ _) rfl rfl⟩
    have := hd0 j
    cases b <;> by_cases h : 0 < d j <;> simp [σ, h] <;> omega
  refine ⟨σ, hσ, fun G _ c hc' l hl => ?_⟩
  obtain ⟨L, ⟨A, V, tV, iV, zV, e, hA, -, -, htower⟩, hcL⟩ :=
    exists_knot_of_list hc' J (HasPositiveTower n σ zS) hone
      (fun _ _ _ _ h h' => exists_positiveTower_sum hS h h') l hl
  refine ⟨L, A, A.ZeroSurgerySpace, V, inferInstance, tV, iV, zV, ?_, hA,
    A.isDehnSurgery_zeroSurgerySpace, htower⟩
  rw [hcL]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  rcases x with ⟨j, _ | _⟩
  · exact GridConcordance.map_sphereMirror_reverse hc' (Q j)
  · rfl

end FarTopology.Rank

end
