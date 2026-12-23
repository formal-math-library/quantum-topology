import Canon.Bridge.Proofs.LMO.Forest
import Canon.Jacobi.Symmetrization
import Canon.Aarhus.Proofs.JacobiIota
import Canon.Aarhus.Proofs.TruncatedValue
import Canon.Lemmas.LMO.SymmetrisedForest
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaReversal
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.MatchingContraction

/-!
# The maps `ι_n` after symmetrisation

Lemma 1.1 of Bar-Natan, Garoufalidis, Rozansky and Thurston, The Århus integral of rational
homology 3-spheres III: on symmetrised diagrams the elements `T_m^n` act as the sum over all
pairings of the legs of each colour when every colour has `2n` legs, and as zero otherwise.

## Main results

* `Canon.FiniteType.LMO.sum_perm_forest_eq_zero`: the symmetrised `T_m^n` vanishes for `m ≠ 2n`.
* `LMO.sum_jValue_setLegs`: the sum over the orders of the legs at one site.
* `LMO.jValue_eq_colourSum`: with `2n` legs on every component the value is the sum over the
  pairings within the components.
* `LMO.jMap_symmetrization`: `j_n` after symmetrisation is the negative-dimensional integral.
-/

noncomputable section

open Jacobi Canon.FiniteType Canon.FiniteType.LeggedGraph

attribute [local instance] LeggedGraph.LegPairing.fintype
attribute [local instance] LeggedGraph.ColourPairing.fintype

namespace List

/-- The sum over the orders of a list without repetition is the sum over the permutations of its
places. -/
theorem sum_map_permutations_eq_sum_perm {α M : Type*} [AddCommMonoid M] [DecidableEq α]
    {l : List α} (hnd : l.Nodup) (F : List α → M) :
    (l.permutations.map F).sum =
      ∑ π : Equiv.Perm (Fin l.length), F (List.ofFn fun i => l.get (π i)) := by
  rw [← List.sum_toFinset F (List.nodup_permutations l hnd)]
  symm
  refine Finset.sum_bij (fun π _ => List.ofFn fun i => l.get (π i)) (fun π _ => ?_)
    (fun π _ π' _ h => ?_) (fun p hp => ?_) (fun π _ => rfl)
  · rw [List.mem_toFinset, List.mem_permutations]
    have := Equiv.Perm.ofFn_comp_perm π l.get
    rwa [List.ofFn_get] at this
  · exact Equiv.ext fun i => List.nodup_iff_injective_get.1 hnd (congrFun (List.ofFn_injective h) i)
  · rw [List.mem_toFinset, List.mem_permutations] at hp
    have hlen := hp.length_eq
    have hpn : p.Nodup := hp.nodup_iff.2 hnd
    choose g hg using fun i : Fin l.length =>
      List.mem_iff_get.1 (hp.mem_iff.1 (List.get_mem p (i.cast hlen.symm)))
    have hinj : Function.Injective g := fun i j h => by
      have := List.nodup_iff_injective_get.1 hpn
        ((hg i).symm.trans ((congrArg l.get h).trans (hg j)))
      simpa using this
    refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj), Finset.mem_univ _, ?_⟩
    refine List.ext_get (by simp [hlen]) fun i h₁ h₂ => ?_
    simp only [List.get_ofFn, Equiv.ofBijective_apply]
    exact hg _

end List

namespace Canon.FiniteType

variable {R : Type} [CommRing R]

namespace LeggedGraph

/-- Graphs of edges with other names of the points. -/
theorem mapLegsCls_chordGraph {J J' : Type} [Fintype J] [Fintype J'] (e : J ≃ J')
    (σ : LegPairing J) :
    mapLegsCls R e (cls R (LMO.chordGraph σ)) =
      cls R (LMO.chordGraph (LegPairing.congr e σ)) := by
  rw [mapLegsCls_cls]
  refine congrArg (cls R) (eq_of_mate fun p => ?_)
  rcases p with ⟨v, -⟩ | j
  · exact v.elim
  · obtain ⟨j, rfl⟩ := e.surjective j
    refine (map_mate ((Equiv.refl _).sumCongr e) _ (Sum.inr j)).trans ?_
    exact congrArg Sum.inr (LegPairing.congr_apply e σ j).symm

/-- Pairing with a graph of edges joins the legs along the edges. -/
theorem pairCls_chordGraph {L : Type} [Fintype L] (c : R) (u : LeggedSpace R L)
    (τ : LegPairing L) :
    pairCls c u (cls R (LMO.chordGraph τ)) =
      joinLegsCls R c τ.2.1 τ.2.2 (mapLegsCls R (Equiv.sumEmpty L Empty).symm u) :=
  LinearMap.congr_fun (f := (pairCls c).flip (cls R (LMO.chordGraph τ)))
    (g := joinLegsCls R c τ.2.1 τ.2.2 ∘ₗ mapLegsCls R (Equiv.sumEmpty L Empty).symm)
    (LeggedGraph.hom_ext fun N G => by
      rw [LinearMap.flip_apply, LinearMap.comp_apply, LMO.pairCls_cls_chordGraph,
        mapLegsCls_cls, joinLegsCls_cls]) u

/-- The union of a family as a linear map of one member. -/
def familyClsAt {k : ℕ} (A : Fin k → Type) [∀ i, Fintype (A i)]
    (f : ∀ i, LeggedSpace R (A i)) (s : Fin k) :
    LeggedSpace R (A s) →ₗ[R] LeggedSpace R (Σ i, A i) where
  toFun v := familyCls R A (Function.update f s v)
  map_add' a b := by
    rw [← sub_eq_iff_eq_add]
    refine (familyCls_sub A (Function.update f s (a + b)) (Function.update f s b)
      (Function.update f s a) s (by simp) (fun i hi => ?_) (fun i hi => ?_)).symm <;>
      simp [Function.update_of_ne hi]
  map_smul' c v := by
    have h := familyCls_smul A (Function.update (fun _ => (1 : R)) s c) (Function.update f s v)
    rw [Finset.prod_update_of_mem (Finset.mem_univ s), Finset.prod_const_one, mul_one] at h
    refine Eq.trans (congrArg _ (funext fun i => ?_)) h
    rcases eq_or_ne i s with rfl | hi
    · simp
    · simp [Function.update_of_ne hi]

/-- Composing with a linear map commutes with the balanced sum. -/
theorem map_balancedSum {L ι : Type} [Fintype L] {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (g : M →ₗ[R] N) (φ : LeggedSpace R Empty →ₗ[R] M) (δ : R)
    (n : ℕ) (c : L → ι) (u : LeggedSpace R L) :
    g (balancedSum φ δ n c u) = balancedSum (g ∘ₗ φ) δ n c u := by
  by_cases h : IsBalanced n c
  · rw [balancedSum_of_isBalanced φ δ h, balancedSum_of_isBalanced (g ∘ₗ φ) δ h, colourSum_apply,
      colourSum_apply, map_sum]
    rfl
  · rw [balancedSum_of_not_isBalanced φ δ h, balancedSum_of_not_isBalanced (g ∘ₗ φ) δ h, map_zero]

end LeggedGraph

namespace LMO

variable [Algebra ℚ R]

/-- The symmetrised `T_m^n` vanishes unless `m = 2n`. -/
theorem sum_perm_forest_eq_zero {n m : ℕ} (h : m ≠ 2 * n) :
    ∑ π : Equiv.Perm (Fin m), mapLegsCls R π (forest R n m) = 0 := by
  have hz := _root_.LMO.apply_forest_eq_zero_of_ne R n (Fin m)
    ((∑ π : Equiv.Perm (Fin m), mapLegsCls R π) ∘ₗ (Space.legged R (Fin m)).toLinearMap)
    (fun σ x => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.sum_apply,
        Space.legged_relabelLegs, mapLegsCls_trans]
      exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun π => rfl)
    (by simpa using h)
  rw [LinearMap.comp_apply, LinearMap.sum_apply] at hz
  simp only [_root_.LMO.forest_other, map_smul]
  rw [← Finset.smul_sum]
  exact (congrArg _ hz).trans (smul_zero _)

/-- `T_{2n}^n` does not see the order of its points. -/
theorem mapLegsCls_forest_of_eq {n m : ℕ} (h : m = 2 * n) (π : Equiv.Perm (Fin m)) :
    mapLegsCls R π (forest R n m) = forest R n m := by
  subst h
  rw [forest_two_mul, map_sum]
  simp only [mapLegsCls_chordGraph]
  exact (LegPairing.congr π).sum_comp fun σ => cls R (chordGraph σ)

/-- `T_{2n}^n` is the sum of all pairings. -/
theorem forest_eq_sum_of_eq {n m : ℕ} (h : m = 2 * n) :
    forest R n m = ∑ σ : LegPairing (Fin m), cls R (chordGraph σ) := by
  subst h
  exact forest_two_mul n

end LMO

end Canon.FiniteType

namespace LMO

variable {R : Type} [CommRing R] [Algebra ℚ R] {k : ℕ}

/-- Reordering the legs at one site permutes the points of one of the elements `T_m^n`. -/
theorem placedForests_setLegs (n : ℕ) (D : TangleDiagram (Fin k)) (s : Fin k)
    (π : Equiv.Perm (Fin (D.numLegs s))) :
    placedForests R n (D.setLegs s (List.ofFn fun l => (D.legs s).get (π l))) =
      mapLegsCls R D.legPlaces (familyClsAt (fun i => Fin (D.numLegs i))
        (fun i => Canon.FiniteType.LMO.forest R n (D.numLegs i)) s
        (mapLegsCls R π (Canon.FiniteType.LMO.forest R n (D.numLegs s)))) := by
  let P : ∀ i, Equiv.Perm (Fin (D.numLegs i)) :=
    Function.update (fun _ => Equiv.refl _) s π
  have hP : Function.update (fun i => Canon.FiniteType.LMO.forest R n (D.numLegs i)) s
      (mapLegsCls R π (Canon.FiniteType.LMO.forest R n (D.numLegs s))) =
      fun i => mapLegsCls R (P i) (Canon.FiniteType.LMO.forest R n (D.numLegs i)) := by
    funext i
    rcases eq_or_ne i s with rfl | hi
    · simp [P]
    · simp [P, Function.update_of_ne hi, mapLegsCls_refl]
  change _ = mapLegsCls R D.legPlaces (familyCls R _ (Function.update _ s _))
  rw [hP, familyCls_mapLegsCls, mapLegsCls_trans]
  refine (placedForests_eq_of (D.setLegs s _) D.numLegs
    ((Equiv.sigmaCongrRight P).trans D.legPlaces) fun i => ?_).symm
  have hperm : (List.ofFn fun l => (D.legs s).get (π l)).Perm (D.legs s) := by
    exact (Equiv.Perm.ofFn_comp_perm π (D.legs s).get).trans (.of_eq (List.ofFn_get _))
  change List.IsRotated _ (Function.update D.legs s (D.reorder s _) i)
  rcases eq_or_ne i s with rfl | hi
  · rw [Function.update_self, D.reorder_of_perm hperm]
    refine ⟨0, (List.rotate_zero _).trans (congrArg List.ofFn (funext fun l => ?_))⟩
    change D.legPlaces ⟨i, P i l⟩ = _
    rw [show P i = π from Function.update_self ..]
    rfl
  · rw [Function.update_of_ne hi, ← D.ofFn_legPlaces i]
    refine ⟨0, (List.rotate_zero _).trans (congrArg List.ofFn (funext fun l => ?_))⟩
    change D.legPlaces ⟨i, P i l⟩ = _
    rw [show P i = Equiv.refl _ from Function.update_of_ne hi ..]
    rfl

/-- The sum over the orders of the legs at one site: zero unless there are `2n` of them, and then
all orders have the value of the diagram. -/
theorem sum_jValue_setLegs (δ : R) (n : ℕ) (D : TangleDiagram (Fin k)) (s : Fin k) :
    ((D.legs s).permutations.map fun p => jValue R δ n (D.setLegs s p)).sum =
      if D.numLegs s = 2 * n then ((D.numLegs s).factorial : R) • jValue R δ n D else 0 := by
  classical
  rw [List.sum_map_permutations_eq_sum_perm (D.legs_nodup s)]
  let ψ : LeggedSpace R (Fin (D.numLegs s)) →ₗ[R] Space R Empty :=
    (Space.legged R Empty).symm.toLinearMap ∘ₗ
      pairCls δ (Space.legged R D.L (D.graph.cls R)) ∘ₗ mapLegsCls R D.legPlaces ∘ₗ
        familyClsAt (fun i => Fin (D.numLegs i))
          (fun i => Canon.FiniteType.LMO.forest R n (D.numLegs i)) s
  have hψ : ∀ π : Equiv.Perm (Fin (D.numLegs s)),
      jValue R δ n (D.setLegs s (List.ofFn fun l => (D.legs s).get (π l))) =
        ψ (mapLegsCls R π (Canon.FiniteType.LMO.forest R n (D.numLegs s))) := fun π => by
    rw [jValue, placedForests_setLegs]
    rfl
  change (∑ π : Equiv.Perm (Fin (D.numLegs s)),
    jValue R δ n (D.setLegs s (List.ofFn fun l => (D.legs s).get (π l)))) = _
  simp only [hψ]
  split_ifs with h
  · simp only [Canon.FiniteType.LMO.mapLegsCls_forest_of_eq h]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul R]
    refine congrArg _ ?_
    simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, familyClsAt, LinearMap.coe_mk,
      AddHom.coe_mk, Function.update_eq_self]
    rfl
  · rw [← map_sum, Canon.FiniteType.LMO.sum_perm_forest_eq_zero h, map_zero]

/-- The sum over all orders of the legs at the sites of a list. -/
theorem sum_jValue_reorderings (δ : R) (n : ℕ) (D : TangleDiagram (Fin k)) :
    ∀ l : List (Fin k), ((D.reorderings l).map (jValue R δ n)).sum =
      if ∀ s ∈ l, D.numLegs s = 2 * n then
        (l.map fun s => ((D.numLegs s).factorial : R)).prod • jValue R δ n D
      else 0
  | [] => by simp
  | s :: l => by
    rw [TangleDiagram.reorderings_cons, TangleSpace.list_sum_map_flatMap]
    have h : ∀ E ∈ D.reorderings l,
        (((E.legs s).permutations.map fun p => E.setLegs s p).map (jValue R δ n)).sum =
          if D.numLegs s = 2 * n then ((D.numLegs s).factorial : R) • jValue R δ n E else 0 := by
      intro E hE
      rw [List.map_map, ← TangleDiagram.numLegs_of_mem_reorderings hE s]
      exact sum_jValue_setLegs δ n E s
    rw [List.map_congr_left h]
    by_cases hs : D.numLegs s = 2 * n
    · simp only [hs, if_true, List.forall_mem_cons, true_and]
      rw [show (fun E => _ • jValue R δ n E) = (fun x => _ • x) ∘ jValue R δ n from rfl,
        ← List.map_map, ← List.smul_sum, sum_jValue_reorderings δ n D l]
      simp [smul_smul, hs]
    · simp [hs]

/-- With `2n` legs on every component the value is the sum over the pairings within the
components. -/
theorem jValue_eq_colourSum (δ : R) (n : ℕ) (D : TangleDiagram (Fin k))
    (hD : ∀ i, D.numLegs i = 2 * n) :
    jValue R δ n D = colourSum (Space.legged R Empty).symm.toLinearMap δ
      (fun l => (D.legPlaces.symm l).1) (Space.legged R D.L (D.graph.cls R)) := by
  classical
  set u := Space.legged R D.L (D.graph.cls R)
  rw [jValue, placedForests, Canon.FiniteType.LMO.circleForests,
    show (fun i => Canon.FiniteType.LMO.forest R n (D.numLegs i)) = fun i =>
      ∑ σ : LegPairing (Fin (D.numLegs i)), cls R (Canon.FiniteType.LMO.chordGraph σ) from
      funext fun i => Canon.FiniteType.LMO.forest_eq_sum_of_eq (hD i),
    Canon.FiniteType.LMO.familyCls_sum, map_sum, map_sum, map_sum,
    ← colourSum_mapLegsCls _ δ D.legPlaces.symm (c := fun l => (D.legPlaces.symm l).1)
      (c' := Sigma.fst) (fun _ => rfl), colourSum_apply]
  let f : (∀ i, LegPairing (Fin (D.numLegs i))) →
      ColourPairing (Sigma.fst : (Σ i, Fin (D.numLegs i)) → Fin k) :=
    fun σ => ⟨Canon.FiniteType.LMO.sigmaPairing σ, fun _ => rfl⟩
  have hf : Function.Bijective f := by
    refine ⟨fun σ σ' h => funext fun i => Subtype.ext (Equiv.ext fun l => ?_), fun τ => ?_⟩
    · have := Equiv.congr_fun (congrArg (fun τ => τ.1.1) h) ⟨i, l⟩
      simpa [f, Canon.FiniteType.LMO.sigmaPairing] using this
    · have hτ : ∀ i (l : Fin (D.numLegs i)), ∃ l', τ.1.1 ⟨i, l⟩ = ⟨i, l'⟩ := fun i l => by
        obtain ⟨j, l', hj⟩ : ∃ j l', τ.1.1 ⟨i, l⟩ = ⟨j, l'⟩ := ⟨_, _, rfl⟩
        obtain rfl : j = i := (congrArg Sigma.fst hj).symm.trans (τ.2 ⟨i, l⟩)
        exact ⟨l', hj⟩
      choose g hg using hτ
      have hgg : ∀ i l, g i (g i l) = l := fun i l => by
        have := τ.1.2.1 ⟨i, l⟩
        rw [hg, hg] at this
        simpa using this
      refine ⟨fun i => ⟨Function.Involutive.toPerm (g i) (hgg i), hgg i, fun l h =>
        τ.1.2.2 ⟨i, l⟩ ((hg i l).trans (congrArg (Sigma.mk i) h))⟩, ?_⟩
      exact Subtype.ext (Subtype.ext (Equiv.ext fun z => (hg z.1 z.2).symm))
  refine Fintype.sum_equiv (Equiv.ofBijective f hf) _ _ fun σ => ?_
  rw [Canon.FiniteType.LMO.familyCls_chordGraph, LinearEquiv.coe_coe,
    ← pairCls_chordGraph, pairCls_mapLegsCls_left, Equiv.symm_symm]
  rfl

end LMO

namespace LMO

variable {K : Type} [Field K] [CharZero K] {k : ℕ}

/-- `j_n` after the symmetrisation of all colours is the negative-dimensional integral of degree
`n`: the sum over the pairings within colours when every colour has `2n` legs, zero otherwise. -/
theorem jMap_symmetrization (δ : K) (n : ℕ) {κ κ' : Fin k → SiteKind}
    (h : ∀ s ∈ List.finRange k, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
    (hκ : ∀ t, t ∉ List.finRange k → κ' t = κ t) (D : TangleDiagram (Fin k)) :
    jMap K κ' δ n (fun i => Or.inl (h i (List.mem_finRange i)).2)
        (symmetrization K (List.finRange k) κ κ' (List.nodup_finRange k) h hκ
          (TangleSpace.of K κ D)) =
      balancedSum (Space.legged K Empty).symm.toLinearMap δ n
        (fun l => (D.legPlaces.symm l).1) (Space.legged K D.L (D.graph.cls K)) := by
  classical
  refine (congrArg _ (TangleSpace.lift_of ..)).trans ?_
  rw [map_smul, map_list_sum, List.map_map,
    show (jMap K κ' δ n (fun i => Or.inl (h i (List.mem_finRange i)).2) ∘ TangleSpace.of K κ') =
      jValue K δ n from funext fun E => TangleSpace.lift_of .., sum_jValue_reorderings]
  have hcard : ∀ i, Nat.card {l : D.L // (D.legPlaces.symm l).1 = i} = D.numLegs i := fun i => by
    rw [Nat.card_congr ((D.legPlaces.symm.subtypeEquiv (q := fun z => z.1 = i) fun _ =>
      Iff.rfl).trans (Equiv.sigmaSubtype i)), Nat.card_fin]
  by_cases hb : ∀ i, D.numLegs i = 2 * n
  · rw [if_pos fun s _ => hb s, balancedSum_of_isBalanced _ _ fun i => (hcard i).trans (hb i),
      ← jValue_eq_colourSum δ n D hb, smul_smul, ← List.prod_map_mul]
    rw [List.prod_eq_one, one_smul]
    simp only [List.mem_map]
    rintro x ⟨s, -, rfl⟩
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  · rw [if_neg fun hl => hb fun i => hl i (List.mem_finRange i), smul_zero,
      balancedSum_of_not_isBalanced]
    exact fun hB => hb fun i => (hcard i).symm.trans (hB i)

/-- The same in the algebra truncated above degree `n`, a circle counting `δ`. -/
theorem mk_jMap_symmetrization (δ : K) (n : ℕ) {κ κ' : Fin k → SiteKind}
    (h : ∀ s ∈ List.finRange k, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
    (hκ : ∀ t, t ∉ List.finRange k → κ' t = κ t) (D : TangleDiagram (Fin k)) :
    Space.Truncated.mk K n (jMap K κ' δ n (fun i => Or.inl (h i (List.mem_finRange i)).2)
        (symmetrization K (List.finRange k) κ κ' (List.nodup_finRange k) h hκ
          (TangleSpace.of K κ D))) =
      balancedSum (Space.leglessClass K n) δ n
        (fun l => (D.legPlaces.symm l).1) (Space.legged K D.L (D.graph.cls K)) := by
  rw [jMap_symmetrization, Space.leglessClass, ← map_balancedSum]
  rfl

end LMO

end
