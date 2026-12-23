/-
Theta functions at end points that are not general.
-/
import Canon.Cluster.GVector
import Canon.Lemmas.Cluster.Scattering.ClusterChamber
import Canon.Lemmas.Cluster.Scattering.LineBrokenLines
import Canon.Lemmas.Cluster.Scattering.PrincipalData
import Canon.Lemmas.Cluster.Scattering.PrincipalWall
import Canon.Lemmas.Cluster.Scattering.StructureConstants
import Canon.Lemmas.Cluster.TropicalValue
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.DisconnectedTheta
import Canon.FurtherTheorems.ThetaBases.ClusterComplex

/-!
# End points that are not general

The theta functions of a cluster scattering diagram at the general points of a chamber come from one
rational function.  At special points of the open chamber, off the walls, this is false: a broken
line must not meet the intersection of two walls, and so lines are lost.  For two exchangeable
variables without an arrow the walls are two coordinate hyperplanes.  A broken line for the exponent
`(-1, -1)` keeps the difference of these two coordinates, so none ends at a point where they are
equal: there the theta function is `0`, and at general points of the chamber it is
`(1 + t₁) (1 + t₂) / (x₁ x₂)`.

## Main statements

* `Checks.SpecialEndPoint.isEmpty_multiplierBrokenLine`: no broken line ends at a point with two
  equal coordinates.
* `Checks.SpecialEndPoint.not_forall_exists_rationalFunction`: the last part of the positivity of
  theta functions is false at special points.
-/

open Cluster GarsideBaxter FurtherTheorems.ThetaBases MvPolynomial

namespace Checks.SpecialEndPoint

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {k : Type*} [CommRing k] {𝔇 : ScatteringDiagram B k}

/-- The points of an initial wall. -/
theorem mem_support_iff {W : Wall B k} {j : ex} (hW : W.IsInitial j) {x : ι → ℝ} :
    x ∈ W.support ↔ x j = 0 := by
  rw [hW.2.1]
  simp [wallHyperplane, intPairing_wallNormal_single]

/-- Two initial walls meet in the singular locus. -/
theorem mem_singularLocus (hw : ∀ j : ex, ∃ W ∈ 𝔇.walls, W.IsInitial j) {e f : ex} (hef : e ≠ f)
    {x : ι → ℝ} (he : x e = 0) (hf : x f = 0) : x ∈ 𝔇.singularLocus := by
  obtain ⟨W, hW, hWe⟩ := hw e
  obtain ⟨V, hV, hVf⟩ := hw f
  refine Or.inr (Set.mem_iUnion₂.2 ⟨W, hW, Set.mem_iUnion₂.2 ⟨V, hV,
    ⟨(mem_support_iff hWe).2 he, (mem_support_iff hVf).2 hf⟩, ?_⟩⟩)
  rw [show W.support = {x | x e = 0} from Set.ext fun x => mem_support_iff hWe,
    show V.support = {x | x f = 0} from Set.ext fun x => mem_support_iff hVf]
  exact Disconnected.finrank_inter fun h => hef (Subtype.ext h)

/-- Without arrows between exchangeable indices no broken line for an exponent with two equal
negative coordinates ends at a point where these two coordinates are equal and positive: it would
pass through the intersection of two walls. -/
theorem isEmpty_multiplierBrokenLine (h0 : ∀ i j : ex, B i j = 0)
    (hw : ∀ j : ex, ∃ W ∈ 𝔇.walls, W.IsInitial j) {e f : ex} (hef : e ≠ f) (d : ι → ℕ+)
    {m : ι → ℤ} (hm : m e < 0) (hmf : m f = m e) {Q : ι → ℝ} (hQ : 0 < Q e) (hQf : Q f = Q e) :
    IsEmpty (MultiplierBrokenLine 𝔇 d m Q) := by
  refine ⟨fun γ => ?_⟩
  have hcoord : ∀ i : ex, ∀ b ∈ γ.bends, b.2.2 i = m i := by
    intro i b hb
    have : IsTrans (ℝ × k × (ι → ℤ)) fun a b => a.2.2 i = b.2.2 i := ⟨fun _ _ _ => Eq.trans⟩
    have h := γ.bend_rule.imp (S := fun a b => a.2.2 i = b.2.2 i) fun a b hab => by
      obtain ⟨-, n, -, j, -, h, -⟩ := hab
      rw [h, Pi.add_apply, Pi.smul_apply, Disconnected.wallExponent_apply_eq_zero h0, smul_zero,
        add_zero]
    exact ((List.pairwise_cons.1 (List.isChain_iff_pairwise.1 h)).1 b hb).symm
  have hpath : ∀ i : ex, ∀ t, brokenPath m (γ.bends.map fun b => (b.1, b.2.2)) Q t i =
      Q i - t * m i := fun i t => brokenPath_coord _ _ _ _ _ fun b hb => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    exact hcoord i c hc
  have hm' : (m e : ℝ) < 0 := by exact_mod_cast hm
  refine γ.avoids_singularLocus (Q e / m e) (div_nonpos_of_nonneg_of_nonpos hQ.le hm'.le)
    (mem_singularLocus hw hef ?_ ?_)
  · rw [hpath, div_mul_cancel₀ _ hm'.ne, sub_self]
  · rw [hpath, hmf, hQf, div_mul_cancel₀ _ hm'.ne, sub_self]

/-- **The end points of theta functions have to be general.**  The last part of the positivity of
theta functions, `Cluster.thetaFunction_positivity`, is false if the end points `Q` are all points
of the open chamber off the walls, in place of those with coordinates linearly independent over `ℚ`:
the theta functions at these points do not come from one rational function. -/
theorem not_forall_exists_rationalFunction :
    ¬ ∀ {n : ℕ} (ex : Finset (Fin n)) (d : Fin n → ℕ+) (ε : Matrix (Fin n) (Fin n) ℤ)
      (_ : ∀ i j, i ∈ ex ∨ j ∈ ex → ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i)),
      let dd : Fin n ⊕ Fin n → ℕ+ := Sum.elim d d
      let B := principalCoefficientMatrix (Matrix.of fun i (j : ex) => dualBasisPoint d (ε j) i) d
      let B₀ : Matrix (Fin (n + n)) (ex.map (Fin.castAddEmb n) : Finset (Fin (n + n))) ℤ :=
        Matrix.of fun i j => Sum.elim (fun a => ε (Sum.elim id id (finSumFinEquiv.symm j.1)) a)
          (fun a => if a = Sum.elim id id (finSumFinEquiv.symm j.1) then 1 else 0)
          (finSumFinEquiv.symm i)
      let x₀ : Fin (n + n) → FractionRing (MvPolynomial (Fin n ⊕ Fin n) ℚ) := fun i =>
        algebraMap (MvPolynomial (Fin n ⊕ Fin n) ℚ) _ (X (finSumFinEquiv.symm i))
      let seed := fun ks : List ex => ks.foldl (fun S (k : ex) => SkewSymmetrizableSeed.mutationAt
        ⟨Fin.castAddEmb n k, Finset.mem_map_of_mem _ k.2⟩ S.1 S.2) (x₀, B₀)
      let chamber : List ex → Set (Fin n ⊕ Fin n → ℝ) := fun ks =>
        interior ((fun Q => Q ∘ Sum.inl) ⁻¹' fockGoncharovChamber ε ks)
      ∀ (𝔇 : ScatteringDiagram B ℚ) (h𝔇 : 𝔇.IsClusterDiagram dd) (m : Fin n → ℤ),
        dualBasisPoint dd (Sum.elim m 0) ∈ 𝔇.thetaIndexSet h𝔇 →
        ∃ f : FractionRing (MvPolynomial (Fin n ⊕ Fin n) ℚ),
          ∀ ks (g : Fin n → Fin n → ℤ),
            (∀ i, IsGVector ε ((seed ks).1 (Fin.castAdd n i)) (g i)) →
            ∀ Q ∈ chamber ks, Q ∉ 𝔇.support →
              ∃ P : (Fin n → ℤ) × (Fin n → ℕ) →₀ ℕ,
                (∀ b e, (P (b, e) : ℚ) = 𝔇.multiplierTheta dd Q (dualBasisPoint dd (Sum.elim m 0))
                  (dualBasisPoint dd (Sum.elim (∑ i, b i • g i) fun j => (e j : ℤ)))) ∧
                f = P.sum fun y c => (c : FractionRing (MvPolynomial (Fin n ⊕ Fin n) ℚ)) *
                  (∏ i, (seed ks).1 (Fin.castAdd n i) ^ y.1 i) *
                  ∏ j, x₀ (Fin.natAdd n j) ^ y.2 j := by
  intro h
  specialize h (n := 2) Finset.univ (fun _ => 1) 0 (by simp)
  extract_lets dd B B₀ x₀ seed chamber at h
  have hdd : dd = fun _ => 1 := by
    funext i
    rcases i with i | i <;> rfl
  have hp : ∀ m : Fin 2 ⊕ Fin 2 → ℤ, dualBasisPoint dd m = m := fun m => by
    funext i
    simp [dualBasisPoint, hdd, OneExchangeable.multiplierLcm_const_one]
  let E : Finset (Fin 2 ⊕ Fin 2) := Finset.univ.map Function.Embedding.inl
  have h0 : ∀ i j : E, B i j = 0 := by
    rintro ⟨i, hi⟩ j
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hi
    simp [B, principalCoefficientMatrix, dualBasisPoint]
  have hinj : Function.Injective B.mulVec := principalCoefficientMatrix_mulVec_injective _ _
  obtain ⟨𝔇, hwalls, h1⟩ := Disconnected.exists_isClusterDiagram_initial h0 hinj
  have h𝔇 : 𝔇.IsClusterDiagram dd := hdd ▸ h1
  have hchamber : chamber [] = interior (positiveChamber E) := by
    refine congrArg interior (Set.ext fun Q => ?_)
    simp [positiveChamber, fockGoncharovChamber, seedCoordinates, E]
  have hsupp : ∀ Q : Fin 2 ⊕ Fin 2 → ℝ, (∀ i ∈ E, 0 < Q i) → Q ∉ 𝔇.support := fun Q hQ h => by
    obtain ⟨W, hW, h⟩ := Set.mem_iUnion₂.1 h
    obtain ⟨j, hj⟩ := hwalls W hW
    exact (hQ j j.2).ne' ((mem_support_iff hj).1 h)
  let p : Fin 2 ⊕ Fin 2 → ℤ := Sum.elim (fun _ => -1) 0
  have hΘ : dualBasisPoint dd p ∈ 𝔇.thetaIndexSet h𝔇 := by
    rw [hp]
    have hm : IsMultiplierExponent dd p := hdd ▸ OneExchangeable.isMultiplierExponent_const_one p
    refine ⟨hm, fun Q hQ hli => ?_⟩
    have hgen := IsGenericOn.of_linearIndependent hli
    rw [h𝔇.finite_iff_finite_support_lineSum (fun μ ν hμν => Finsupp.ext fun i =>
      Nat.cast_injective (R := ℤ) (congrFun (hinj hμν) i)) hgen hm]
    refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun _ => 1)).subset fun ν hν e => ?_
    rw [Function.mem_support, hdd, Disconnected.lineSum_eq_prod h0 hinj h1 p ν Q
      (hgen.isArrivalPoint _)] at hν
    have h2 := Finset.prod_ne_zero_iff.1 hν e (Finset.mem_univ e)
    by_contra h3
    have he : p e = -1 := by
      obtain ⟨e, he⟩ := e
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 he
      rfl
    have h4 : 1 < ν e := not_le.1 h3
    refine h2 ?_
    rw [Disconnected.factor, if_neg (by omega), he]
    simp [Nat.choose_eq_zero_of_lt h4]
  obtain ⟨f, hf⟩ := h 𝔇 h𝔇 (fun _ => -1) hΘ
  specialize hf [] (fun i => Pi.single i 1) (isGVector_principalInitialSeed 0)
  rw [hchamber] at hf
  -- at the point with all coordinates `1` there is no broken line
  have hf0 : f = 0 := by
    have hone : (fun _ => 1 : Fin 2 ⊕ Fin 2 → ℝ) ∈ interior (positiveChamber E) :=
      mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (set_pi_mem_nhds
        (Set.toFinite Set.univ) fun _ _ => Ici_mem_nhds one_pos) fun x hx i _ => hx i trivial)
    obtain ⟨P, hP, rfl⟩ := hf _ hone (hsupp _ fun _ _ => one_pos)
    have hE : IsEmpty (MultiplierBrokenLine 𝔇 dd (dualBasisPoint dd p) fun _ => 1) := by
      rw [hp]
      exact isEmpty_multiplierBrokenLine h0 h𝔇.2.2.1 (e := ⟨Sum.inl 0, by simp [E]⟩)
        (f := ⟨Sum.inl 1, by simp [E]⟩) (by simp) _ (by simp [p]) rfl one_pos rfl
    have hP0 : P = 0 := Finsupp.ext fun ⟨b, e⟩ => by
      have h2 := hP b e
      rw [ScatteringDiagram.multiplierTheta, if_neg, finsum_of_isEmpty] at h2
      · exact_mod_cast h2
      · rw [hp]
        exact fun h => by simpa using congrFun h (Sum.inl 0)
    rw [hP0, Finsupp.sum_zero_index]
  -- at a general point there is one
  obtain ⟨Q, hQ, hli⟩ := exists_mem_interior_positiveChamber E
  have hpos : ∀ i ∈ E, 0 < Q i := fun i hi => pos_of_mem_interior_positiveChamber hQ hli hi
  obtain ⟨P, hP, hfP⟩ := hf Q hQ (hsupp Q hpos)
  have hP1 : P (fun _ => -1, 0) ≠ 0 := by
    have h2 := Disconnected.multiplierTheta_add_wallExponent h0 hinj h1
      (IsGenericOn.of_linearIndependent hli) hpos p 0
    have h3 := hP (fun _ => -1) 0
    have h4 : Sum.elim (∑ i : Fin 2, (-1 : ℤ) • Pi.single (M := fun _ => ℤ) i 1)
        (fun j => ((0 : Fin 2 → ℕ) j : ℤ)) = p + wallExponent B 0 := by
      rw [wallExponent_zero, add_zero]
      funext i
      rcases i with i | i
      · fin_cases i <;> simp [p]
      · simp [p]
    rw [hp, hp, h4, hdd, h2] at h3
    intro h5
    simp [h5] at h3
  have hx : ∀ i, ∃ v, HasTropicalValue (Sum.inl 0) (x₀ i) v := fun i => ⟨_, hasTropicalValue_X _ _⟩
  choose v hv using hx
  let u : (Fin 2 → ℤ) × (Fin 2 → ℕ) → ℤ := fun y =>
    0 + ∑ i, y.1 i * v (Fin.castAdd 2 i) + ∑ j, (y.2 j : ℤ) * v (Fin.natAdd 2 j)
  have hterm : ∀ y ∈ P.support, HasTropicalValue (Sum.inl 0)
      ((P y : FractionRing (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ)) *
        (∏ i, x₀ (Fin.castAdd 2 i) ^ y.1 i) * ∏ j, x₀ (Fin.natAdd 2 j) ^ y.2 j) (u y) :=
    fun y hy => by
      refine ((hasTropicalValue_natCast _ (Finsupp.mem_support_iff.1 hy)).mul
        (hasTropicalValue_prod_zpow _ _ fun i _ => hv _)).mul ?_
      simpa only [zpow_natCast] using
        hasTropicalValue_prod_zpow Finset.univ (fun j => (y.2 j : ℤ)) fun j _ => hv _
  obtain ⟨y, hy, hmin⟩ := P.support.exists_min_image u ⟨_, Finsupp.mem_support_iff.2 hP1⟩
  exact (hasTropicalValue_sum _ hterm hmin hy rfl).ne_zero (hfP.symm.trans hf0)

end Checks.SpecialEndPoint
