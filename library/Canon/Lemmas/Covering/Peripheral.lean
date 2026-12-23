/-
Peripheral subgroups in covering spaces.
-/
import Canon.FundamentalGroup.Peripheral
import Canon.Lemmas.FundamentalGroup.Peripheral
import Canon.Manifold3.Incompressible
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Homotopy.Lifting

/-!
# Peripheral subgroups in covering spaces

Let `p : E → X` be a covering map, `A ⊆ X` and `x'` a point of `E` over `x`.  A subgroup of
`π₁(E, x')` that `p` carries into a peripheral subgroup of `A` lies in a peripheral subgroup of
`p ⁻¹' A`, the preimage of a `π₁`-injective set is `π₁`-injective, and over one path component of
`A` there are at least as many components of the preimage as double cosets: when the image of
`π₁(E, x')` is normal, at least the index of its join with the peripheral subgroup.

## Main results

* `IsCoveringMap.exists_le_peripheralSubgroupB`
* `IsCoveringMap.isPi1Injective_preimage`
* `IsCoveringMap.exists_pairwise_not_joined_preimage`
-/

open Set Topology Function
open scoped unitInterval
open FundamentalGroup

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- A path lifts from any point over its start. -/
theorem exists_path_lift (hp : IsCoveringMap p) {x y : X} (γ : Path x y) {e : E} (he : p e = x) :
    ∃ (e' : E) (Γ : Path e e'), p e' = y ∧ ∀ t, p (Γ t) = γ t := by
  have h0 : γ.toContinuousMap 0 = p e := γ.source.trans he.symm
  have hlift := congrFun (hp.liftPath_lifts γ.toContinuousMap e h0)
  exact ⟨_, ⟨hp.liftPath γ.toContinuousMap e h0, hp.liftPath_zero .., rfl⟩,
    (hlift 1).trans γ.target, hlift⟩

/-- Paths from one point with homotopic projections end at one point. -/
theorem target_eq_of_homotopic (hp : IsCoveringMap p) {e a b : E} (Γ : Path e a) (Γ' : Path e b)
    (h : ((⟨p, hp.continuous⟩ : C(E, X)).comp Γ.toContinuousMap).HomotopicRel
      ((⟨p, hp.continuous⟩ : C(E, X)).comp Γ'.toContinuousMap) {0, 1}) : a = b := by
  obtain ⟨F⟩ := (hp.homotopicRel_iff_comp ⟨0, .inl rfl, Γ.source.trans Γ'.source.symm⟩).2 h
  exact Γ.target.symm.trans ((F.eq_fst 0 (.inr rfl)).symm.trans
    ((F.eq_snd 0 (.inr rfl)).trans Γ'.target))

/-- Loops with homotopic projections are homotopic. -/
theorem homotopic_of_map_homotopic (hp : IsCoveringMap p) {e a : E} {Γ Γ' : Path e a}
    (h : (Γ.map hp.continuous).Homotopic (Γ'.map hp.continuous)) : Γ.Homotopic Γ' :=
  (hp.homotopicRel_iff_comp ⟨0, .inl rfl, Γ.source.trans Γ'.source.symm⟩).2 h

/-- A subgroup which the covering map carries into a peripheral subgroup of `A` lies in a
peripheral subgroup of the preimage of `A`. -/
theorem exists_le_peripheralSubgroupB (hp : IsCoveringMap p) {A : Set X} {x' : E}
    {H : Subgroup (FundamentalGroup E x')} {a : A} (γ : Path (a : X) (p x'))
    (hH : H.map (FundamentalGroup.map ⟨p, hp.continuous⟩ x') ≤ peripheralSubgroupB A a γ) :
    ∃ (a' : p ⁻¹' A) (γ' : Path (a' : E) x'), H ≤ peripheralSubgroupB (p ⁻¹' A) a' γ' := by
  obtain ⟨ã, Γ, hã, hΓ⟩ := hp.exists_path_lift γ.symm (e := x') rfl
  have hmem : ã ∈ p ⁻¹' A := by
    rw [mem_preimage, hã]
    exact a.2
  refine ⟨⟨ã, hmem⟩, Γ.symm, fun g hg => ?_⟩
  obtain ⟨l, hl⟩ := (mem_peripheralSubgroup_iff_exists_loop A a γ _).1
    (hH (Subgroup.mem_map_of_mem _ hg))
  induction g using Quotient.inductionOn with
  | _ η =>
  -- lift the loop of `A`, then the path back to the base point
  obtain ⟨⟨b, hb⟩, L, hbp, hL⟩ :=
    (hp.restrictPreimage A).exists_path_lift l (e := ⟨ã, hmem⟩) (Subtype.ext hã)
  have hbp' : p b = a := congrArg Subtype.val hbp
  obtain ⟨e₂, Γ₂, -, hΓ₂⟩ := hp.exists_path_lift γ (e := b) hbp'
  have hhom : (η.map hp.continuous).Homotopic
      (γ.symm.trans ((l.map continuous_subtype_val).trans γ)) :=
    Path.Homotopic.Quotient.exact hl
  have hcomp : ∀ t, p ((Γ.trans ((L.map continuous_subtype_val).trans Γ₂)) t) =
      (γ.symm.trans ((l.map continuous_subtype_val).trans γ)) t := fun t => by
    simp only [Path.trans_apply]
    split_ifs
    · exact hΓ _
    · exact congrArg Subtype.val (hL _)
    · exact hΓ₂ _
  have hrel : ((⟨p, hp.continuous⟩ : C(E, X)).comp η.toContinuousMap).HomotopicRel
      (γ.symm.trans ((l.map continuous_subtype_val).trans γ)).toContinuousMap {0, 1} := hhom
  obtain rfl : x' = e₂ :=
    hp.target_eq_of_homotopic η (Γ.trans ((L.map continuous_subtype_val).trans Γ₂)) (by
      rwa [show (⟨p, hp.continuous⟩ : C(E, X)).comp
          (Γ.trans ((L.map continuous_subtype_val).trans Γ₂)).toContinuousMap =
        (γ.symm.trans ((l.map continuous_subtype_val).trans γ)).toContinuousMap from
          ContinuousMap.ext hcomp])
  obtain rfl : ã = b := hp.target_eq_of_homotopic Γ Γ₂.symm (by
    rw [show (⟨p, hp.continuous⟩ : C(E, X)).comp Γ.toContinuousMap =
      (⟨p, hp.continuous⟩ : C(E, X)).comp Γ₂.symm.toContinuousMap from
        ContinuousMap.ext fun t => (hΓ t).trans (hΓ₂ (σ t)).symm]
    exact ContinuousMap.HomotopicRel.refl _)
  refine (mem_peripheralSubgroup_iff_exists_loop (p ⁻¹' A) ⟨ã, hmem⟩ Γ.symm _).2
    ⟨L, Path.Homotopic.Quotient.eq.2 ?_⟩
  have h : η.Homotopic (Γ.trans ((L.map continuous_subtype_val).trans Γ₂)) :=
    hp.homotopic_of_map_homotopic (hhom.trans (by
      rw [show (Γ.trans ((L.map continuous_subtype_val).trans Γ₂)).map hp.continuous =
        γ.symm.trans ((l.map continuous_subtype_val).trans γ) from Path.ext (funext hcomp)]))
  refine h.trans ?_
  rw [Path.symm_symm]
  exact Path.Homotopic.hcomp (.refl _) (Path.Homotopic.hcomp (.refl _)
    (hp.homotopic_of_map_homotopic (by
      rw [show Γ₂.map hp.continuous = Γ.symm.map hp.continuous from
        Path.ext (funext fun t => (hΓ₂ t).trans ((congrArg γ (unitInterval.symm_symm t).symm).trans
          (hΓ (σ t)).symm))])))

/-- The preimage of a `π₁`-injective set under a covering map is `π₁`-injective. -/
theorem isPi1Injective_preimage (hp : IsCoveringMap p) {A : Set X}
    (hA : Manifold3.IsPi1Injective A) : Manifold3.IsPi1Injective (p ⁻¹' A) := by
  intro a u v huv
  induction u using Quotient.inductionOn with
  | _ u =>
  induction v using Quotient.inductionOn with
  | _ v =>
  have h : (u.map continuous_subtype_val).Homotopic (v.map continuous_subtype_val) :=
    Path.Homotopic.Quotient.exact huv
  let q := hp.restrictPreimage A
  have h2 : ((u.map q.continuous).map continuous_subtype_val).Homotopic
      ((v.map q.continuous).map continuous_subtype_val) := h.map ⟨p, hp.continuous⟩
  exact Quotient.sound (q.homotopic_of_map_homotopic
    (Path.Homotopic.Quotient.exact (hA (A.restrictPreimage p a)
      (a₁ := fromPath (Path.Homotopic.Quotient.mk (u.map q.continuous)))
      (a₂ := fromPath (Path.Homotopic.Quotient.mk (v.map q.continuous)))
      (Path.Homotopic.Quotient.eq.2 h2))))

/-- Over a path component of `A` the preimage has, for a normal image of the fundamental group,
at least as many path components as cosets of the join of that image with the peripheral
subgroup. -/
theorem exists_pairwise_not_joined_preimage (hp : IsCoveringMap p) {A : Set X} {x' : E} {a : A}
    (γ : Path (a : X) (p x')) {N : Subgroup (FundamentalGroup X (p x'))} [N.Normal]
    (hN : (FundamentalGroup.map ⟨p, hp.continuous⟩ x').range ≤ N) :
    ∃ f : FundamentalGroup X (p x') ⧸ (N ⊔ peripheralSubgroupB A a γ) → p ⁻¹' A,
      Pairwise fun i j => ¬ Joined (f i) (f j) := by
  choose q hq using fun i : FundamentalGroup X (p x') ⧸ (N ⊔ peripheralSubgroupB A a γ) =>
    Path.Homotopic.Quotient.mk_surjective (toPath i.out⁻¹)
  choose e Γ he hΓ using fun i => hp.exists_path_lift ((q i).trans γ.symm) (e := x') rfl
  refine ⟨fun i => ⟨e i, by rw [mem_preimage, he i]; exact a.2⟩, fun i j hij hjoin => hij ?_⟩
  obtain ⟨L⟩ := hjoin
  let π := A.restrictPreimage p
  have hπ : Continuous π := (hp.restrictPreimage A).continuous
  have hi : (a : X) = p (e i) := (he i).symm
  let l : Path a a := (L.map hπ).cast (Subtype.ext hi) (Subtype.ext (he j).symm)
  let η : Path x' x' := (Γ i).trans ((L.map continuous_subtype_val).trans (Γ j).symm)
  have hη : η.map hp.continuous =
      ((q i).trans γ.symm).trans
        ((l.map continuous_subtype_val).trans ((q j).trans γ.symm).symm) := by
    refine Path.ext (funext fun t => ?_)
    show p (η t) = _
    rw [Path.trans_apply ((q i).trans γ.symm), Path.trans_apply (Γ i)]
    split_ifs
    · exact hΓ i _
    · rw [Path.trans_apply (l.map continuous_subtype_val),
        Path.trans_apply (L.map continuous_subtype_val)]
      split_ifs
      · rfl
      · exact hΓ j _
  have hmem : fromPath (Path.Homotopic.Quotient.mk (η.map hp.continuous)) ∈ N :=
    hN ⟨fromPath (Path.Homotopic.Quotient.mk η), rfl⟩
  rw [hη] at hmem
  have hper : fromPath (Path.Homotopic.Quotient.mk
      (γ.symm.trans ((l.map continuous_subtype_val).trans γ))) ∈ peripheralSubgroupB A a γ :=
    (mem_peripheralSubgroup_iff_exists_loop A a γ _).2 ⟨l, rfl⟩
  set z := fromPath (Path.Homotopic.Quotient.mk
      (γ.symm.trans ((l.map continuous_subtype_val).trans γ)))
  have hqi : ∀ i, fromPath (Path.Homotopic.Quotient.mk (q i)) = i.out⁻¹ := fun i => hq i
  have hprod : fromPath (Path.Homotopic.Quotient.mk (((q i).trans γ.symm).trans
      ((l.map continuous_subtype_val).trans ((q j).trans γ.symm).symm))) =
        (fromPath (Path.Homotopic.Quotient.mk (q j)))⁻¹ * z *
          fromPath (Path.Homotopic.Quotient.mk (q i)) := by
    simp only [z, mul_def, inv_def, fromPath, fromArrow, Path.trans_symm, Path.symm_symm,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
  rw [hprod, hqi, hqi, inv_inv] at hmem
  have hN' : N ≤ N ⊔ peripheralSubgroupB A a γ := le_sup_left
  -- conjugate into the join
  have h2 : z * (i.out⁻¹ * j.out) ∈ N := by
    rw [mul_assoc] at hmem
    rw [← mul_assoc]
    exact ‹N.Normal›.mem_comm hmem
  have h3 : i.out⁻¹ * j.out ∈ N ⊔ peripheralSubgroupB A a γ := by
    have := (N ⊔ peripheralSubgroupB A a γ).mul_mem (le_sup_right (a := N) ((inv_mem hper)))
      (hN' h2)
    rwa [inv_mul_cancel_left] at this
  have := QuotientGroup.eq.2 h3
  rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this

end IsCoveringMap
