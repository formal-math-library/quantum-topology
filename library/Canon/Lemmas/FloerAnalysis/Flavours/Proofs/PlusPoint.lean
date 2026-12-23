/-
The plus homology of complexes with one generator, and diagrams without circles.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.PlusChain
import Canon.Lemmas.FloerAnalysis.Flavours.WeightedCone
import Canon.Lemmas.FloerAnalysis.INV.Proofs.GenusOneDiagram
import Canon.Lemmas.HeegaardFloer.PointModel

/-!
# One generator

A square zero differential with coefficients in a domain on one generator is zero: the first
non-zero multiplicity would square to a non-zero coefficient.  So the plus homology of a diagram
of genus one with one generator is that of a diagram without circles, and the invariance of the
total plus group holds in every genus.

## Main results

* `FloerAnalysis.FlavourLevels.eq_zero_of_unique`: the differential vanishes.
* `FloerAnalysis.FlavourLevels.exists_linearEquiv_of_zero`: two zero differentials.
* `FloerAnalysis.FlavourLevels.exists_plus_equiv_all`: invariance in every genus.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FloerAnalysis.FlavourLevels

variable {R : Type*} [CommRing R] {G G' : Type*}

/-- **A square zero differential on one generator is zero.** -/
theorem eq_zero_of_unique [Subsingleton G] [_root_.IsDomain R] {c : G → G → ℤ → R}
    (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : ∀ v, levelMap c Flavour.plus.levels (levelMap c Flavour.plus.levels v) = 0) (x y : G)
    (n : ℤ) : c x y n = 0 := by
  classical
  obtain rfl := Subsingleton.elim x y
  rcases lt_or_ge n 0 with hn | hn
  · exact hneg x x n hn
  lift n to ℕ using hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have : Finite G := Finite.of_subsingleton
    have hP : IsSummable c Flavour.plus.levels := (isSummable_hat_plus hneg).2
    have hcc : ∀ a b k, k < 0 → convolve c c a b k = (0 : R) := fun a b k hk => by
      rw [convolve, Finset.Icc_eq_empty_of_lt hk]
      simp
    have hb : BddBelow Flavour.plus.levels := bddBelow_Ici
    have : Flavour.plus.levels.OrdConnected := ordConnected_levels _
    have key := congrArg (fun T => T (Finsupp.single (x, (⟨2 * n, show (0 : ℤ) ≤ 2 * n by omega⟩ :
        Flavour.plus.levels)) (1 : R)) (x, ⟨0, le_refl (0 : ℤ)⟩))
      (levelMap_comp (L := Flavour.plus.levels) hneg hneg hP hP
        (isSummable_of_bddBelow hcc hb))
    simp only [LinearMap.comp_apply, hsq, Finsupp.coe_zero, Pi.zero_apply,
      levelMap_single_apply (isSummable_of_bddBelow hcc hb), one_mul,
      sub_zero] at key
    rw [convolve, finsum_eq_single _ x fun a ha => absurd (Subsingleton.elim a x) ha,
      Finset.sum_eq_single_of_mem (n : ℤ) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) fun k hk hkn =>
        ?_, show (2 * n : ℤ) - n = n by ring] at key
    · exact mul_self_eq_zero.1 key.symm
    · rw [Finset.mem_Icc] at hk
      rcases lt_or_gt_of_ne hkn with h | h
      · lift k to ℕ using hk.1
        rw [ih k (by omega), zero_mul]
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, (2 * n : ℤ) - k = j := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
        rw [hj, ih j (by omega), mul_zero]

/-- **Two zero differentials** on sets of generators in bijection have one plus homology. -/
theorem exists_linearEquiv_of_zero [Finite G] [Finite G'] (e : G ≃ G') :
    Nonempty (levelHomology (0 : G → G → ℤ → R) Flavour.plus.levels ≃ₗ[R[X]]
      levelHomology (0 : G' → G' → ℤ → R) Flavour.plus.levels) := by
  classical
  set f : G → G' → ℤ → R := fun x y n => if n = 0 ∧ y = e x then 1 else 0
  have hf : ∀ x y n, n < 0 → f x y n = 0 := fun x y n hn => if_neg fun h => by omega
  have hmap : ∀ (F : Flavour) (hF : IsSummable f F.levels) (v : G × F.levels →₀ R),
      levelMap f F.levels v = Finsupp.mapDomain (Prod.map e id) v := fun F hF v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, Finsupp.mapDomain_add]
    | single p r =>
      obtain ⟨x, i⟩ := p
      refine Finsupp.ext fun ⟨y, k⟩ => ?_
      rw [levelMap_single_apply hF, Finsupp.mapDomain_single, Finsupp.single_apply]
      simp only [f, Prod.map, id_eq, Prod.mk.injEq, sub_eq_zero, Subtype.ext_iff]
      split_ifs with h₁ h₂ h₂ <;> simp_all
  have h0 : ∀ (L : Set ℤ) (v : G × L →₀ R),
      levelMap (0 : G → G → ℤ → R) L v = 0 := fun L v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
    | single p r => simp [levelMap]
  have h0' : ∀ (L : Set ℤ) (v : G' × L →₀ R),
      levelMap (0 : G' → G' → ℤ → R) L v = 0 := fun L v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
    | single p r => simp [levelMap]
  obtain ⟨hH, hP⟩ := isSummable_hat_plus hf
  refine exists_linearEquiv_plus (f := f) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hf
    (fun v => h0 _ _) (fun v => h0' _ _) (fun v => by rw [h0', h0, map_zero])
    (fun v _ hv => ?_) fun w _ => ?_
  · obtain ⟨t, ht⟩ := hv
    rw [h0', eq_comm, hmap _ hH] at ht
    rw [Finsupp.mapDomain_injective (e.injective.prodMap Function.injective_id)
      (ht.trans Finsupp.mapDomain_zero.symm)]
    exact zero_mem _
  · refine ⟨Finsupp.mapDomain (Prod.map e.symm id) w, h0 _ _, ?_⟩
    rw [hmap _ hH, ← Finsupp.mapDomain_comp,
      show Prod.map e id ∘ Prod.map e.symm id = (id : G' × Flavour.hat.levels → _) from
        funext fun p => by simp [Prod.map], Finsupp.mapDomain_id, sub_self]
    exact zero_mem _

/-- Without circles the plus homology is that of one generator with zero differential. -/
theorem exists_linearEquiv_noCircles {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (hd : d = 0) (a b : Fin d → Set S) (z : S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    Nonempty (floerHomology a b z J .plus univ ≃ₗ[(ZMod 2)[X]]
      levelHomology (0 : Unit → Unit → ℤ → ZMod 2) Flavour.plus.levels) := by
  subst hd
  obtain ⟨hU⟩ := PointModel.nonempty_unique_torus_inter a b
  let : Unique ↥(torus a ∩ torus b) := hU
  have hc : (fun x y : (univ : Set ↥(torus a ∩ torus b)) =>
      levelCount SymmetricProductSpace.mk a b z J (x.1 : SymmetricProductSpace S 0) y.1) = 0 := by
    refine funext fun x => funext fun y => funext fun n => ?_
    change levelCount _ _ _ _ _ _ _ n = 0
    rw [levelCount]
    split_ifs
    · rfl
    unfold diskCount
    refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun hφ => ?_
    exact one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).1 hφ.1)
  let e : (univ : Set ↥(torus a ∩ torus b)) ≃ Unit :=
    ⟨fun _ => (), fun _ => ⟨default, trivial⟩, fun x => Subtype.ext (Unique.default_eq _), fun _ => rfl⟩
  have : Finite (univ : Set ↥(torus a ∩ torus b)) := Finite.of_equiv Unit e.symm
  obtain ⟨E⟩ := exists_linearEquiv_of_zero (R := ZMod 2) e
  exact (congrArg (fun c => Nonempty (levelHomology c Flavour.plus.levels ≃ₗ[(ZMod 2)[X]]
    levelHomology (0 : Unit → Unit → ℤ → ZMod 2) Flavour.plus.levels)) hc).mpr ⟨E⟩

/-- The differentials of `+` of admissible diagrams with one basepoint square to zero at a
generic path. -/
def HasPlusSquareZero : Prop :=
  ∀ D : PointedDiagram, D.k = 1 → D.IsAdmissible → ∀ (A : AnalyticData D) (m : Fin D.k),
    A.HoldsForGenericPath fun J => ∀ v,
      levelMap (fun x y : (univ : Set D.Generator) => levelCount SymmetricProductSpace.mk
          (range ∘ D.lower) (range ∘ D.upper) (D.w m) J (x.1 : SymmetricProductSpace D.Surface D.d)
          y.1) Flavour.plus.levels
        (levelMap (fun x y : (univ : Set D.Generator) => levelCount SymmetricProductSpace.mk
          (range ∘ D.lower) (range ∘ D.upper) (D.w m) J (x.1 : SymmetricProductSpace D.Surface D.d)
          y.1) Flavour.plus.levels v) = 0

/-- A diagram of genus one with one generator computes, at a generic path, the homology of one
generator with zero differential. -/
theorem holdsForGenericPath_plus_of_unique (hsq : HasPlusSquareZero) {D : PointedDiagram}
    (hk : D.k = 1) (hD : D.IsAdmissible) [Unique D.Generator] (A : AnalyticData D) (m : Fin D.k) :
    A.HoldsForGenericPath fun J => Nonempty (plusHomology D m J ≃ₗ[(ZMod 2)[X]]
      levelHomology (0 : Unit → Unit → ℤ → ZMod 2) Flavour.plus.levels) := by
  obtain ⟨G, hG, hdense, hGP⟩ := hsq D hk hD A m
  refine ⟨G, hG, hdense, fun J hJ => ?_⟩
  have : Subsingleton (univ : Set D.Generator) :=
    ⟨fun x y => Subtype.ext ((Unique.eq_default _).trans (Unique.eq_default _).symm)⟩
  have hc : (fun x y : (univ : Set D.Generator) => levelCount SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) (D.w m) J.1
      (x.1 : SymmetricProductSpace D.Surface D.d) y.1) = 0 :=
    funext fun x => funext fun y => funext fun n =>
      eq_zero_of_unique (fun x y n hn => if_pos hn) (hGP J hJ) x y n
  let e : (univ : Set D.Generator) ≃ Unit :=
    ⟨fun _ => (), fun _ => ⟨default, trivial⟩, fun x => Subsingleton.elim _ _, fun _ => rfl⟩
  obtain ⟨E⟩ := exists_linearEquiv_of_zero (R := ZMod 2) e
  exact (congrArg (fun c => Nonempty (levelHomology c Flavour.plus.levels ≃ₗ[(ZMod 2)[X]]
    levelHomology (0 : Unit → Unit → ℤ → ZMod 2) Flavour.plus.levels)) hc).mpr ⟨E⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- Every diagram with analytic data is joined, for generic paths, to an admissible pointed
diagram with the same plus homology. -/
theorem exists_pointed_model (I : PlusMoveInputs) (hsq : HasPlusSquareZero)
    (E : AnalyticDiagram o) (hE : E.IsAdmissible) :
    ∃ D : PointedDiagram, D.k = 1 ∧ D.IsAdmissible ∧ D.IsDiagramOf o ∧
      ∀ A : AnalyticData D, ∃ (Q : E.StructurePath → Prop) (Q' : PlusPath D → Prop),
        E.HoldsForGenericPath Q ∧ A.HoldsForGenericPath Q' ∧
        ∀ J J', Q J → Q' J' → ∀ m : Fin D.k,
          Nonempty (E.homology J .plus univ ≃ₗ[(ZMod 2)[X]] plusHomology D m J') := by
  rcases Nat.eq_zero_or_pos (E.genus + 1 - 1) with hd | hd
  · have hg : E.genus = 0 := by omega
    obtain ⟨_, H₁, H₂, S, ι, α, β, z, hdg, B, V, η, h₁, h₂, h₃, h₄, h₅⟩ := E
    dsimp only at hg
    subst hg
    obtain ⟨D, hk, -, hDo, hDA, ⟨hU⟩⟩ := INV.exists_isDiagramOf_genus_one hdg
    refine ⟨D, hk, hDA, hDo, fun A => ⟨fun _ => True,
      fun J' => ∀ m : Fin D.k, Nonempty (plusHomology D m J' ≃ₗ[(ZMod 2)[X]]
        levelHomology (0 : Unit → Unit → ℤ → ZMod 2) Flavour.plus.levels),
      ⟨univ, isOpen_univ, mem_univ _, univ, IsGδ.univ, dense_univ, fun _ _ => trivial⟩, ?_,
      fun J J' _ hJ' m => ?_⟩⟩
    · exact A.toNearlySymmetricData.holdsForGenericPath_forall fun m =>
        holdsForGenericPath_plus_of_unique hsq hk hDA A m
    · obtain ⟨e⟩ := exists_linearEquiv_noCircles rfl _ _ _ J
      obtain ⟨e'⟩ := hJ' m
      exact ⟨e.trans e'.symm⟩
  · have hA := isAdmissible_pointed E hd hE
    refine ⟨AnalyticBridge.pointed E hd, rfl, hA,
      ⟨E.lowerBody, E.upperBody, E.inclusion, E.isDiagram⟩, fun A => ?_⟩
    obtain ⟨P, P', hP, hP', he⟩ := I.refl _ rfl hA (AnalyticBridge.data E hd) A
    refine ⟨P, P', AnalyticBridge.holdsForGenericPath_of_data E hd hP, hP', fun J J' hJ hJ' m => ?_⟩
    have e := he J J' hJ hJ' (0 : Fin 1) m
    rw [plusHomology_pointed E hd J] at e
    exact e

/-- **One total plus group in every genus**: given the single moves, the square and moves
connecting the diagrams, any two admissible diagrams with analytic data have isomorphic plus
homologies for generic paths. -/
theorem exists_plus_equiv_all (I : PlusMoveInputs) (hsq : HasPlusSquareZero)
    (hjoin : ∀ D D' : PointedDiagram, D.k = 1 → D'.k = 1 → D.IsDiagramOf o → D'.IsDiagramOf o →
      D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    (E E' : AnalyticDiagram o) (hE : E.IsAdmissible) (hE' : E'.IsAdmissible) :
    ∃ (Q : E.StructurePath → Prop) (Q' : E'.StructurePath → Prop),
      E.HoldsForGenericPath Q ∧ E'.HoldsForGenericPath Q' ∧
      ∀ J J', Q J → Q' J' →
        Nonempty (E.homology J .plus univ ≃ₗ[(ZMod 2)[X]] E'.homology J' .plus univ) := by
  obtain ⟨D, hk, hA, hDo, hD⟩ := exists_pointed_model I hsq E hE
  obtain ⟨D', hk', hA', hDo', hD'⟩ := exists_pointed_model I hsq E' hE'
  obtain ⟨A⟩ := Diag.nonempty_analyticData D
  obtain ⟨A'⟩ := Diag.nonempty_analyticData D'
  obtain ⟨Q, P, hQ, hP, he⟩ := hD A
  obtain ⟨Q', P', hQ', hP', he'⟩ := hD' A'
  obtain ⟨R, R', hR, hR', hDD⟩ :=
    arePlusIsomorphic_of_joined I hk (hjoin D D' hk hk' hDo hDo' hA hA') A A'
  obtain ⟨J₀, h₀, h₀'⟩ := INV.exists_and A.toNearlySymmetricData hP hR
  obtain ⟨J₁, h₁, h₁'⟩ := INV.exists_and A'.toNearlySymmetricData hP' hR'
  refine ⟨Q, Q', hQ, hQ', fun J J' hJ hJ' => ?_⟩
  obtain ⟨e⟩ := he J J₀ hJ h₀ ⟨0, by omega⟩
  obtain ⟨f⟩ := hDD J₀ J₁ h₀' h₁' ⟨0, by omega⟩ ⟨0, by omega⟩
  obtain ⟨e'⟩ := he' J' J₁ hJ' h₁ ⟨0, by omega⟩
  exact ⟨(e.trans f).trans e'.symm⟩

end FloerAnalysis.FlavourLevels
