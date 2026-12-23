import Canon.Braid.Pure
import Canon.Lemmas.Braid.Pure
import Canon.Lemmas.ConfigurationSpace.StandardLoops

/-!
# The fundamental group of ordered configurations is the pure braid group

Forgetting the order is injective on fundamental groups, and a loop of unordered configurations
lifts to a loop exactly when the braid is pure, because the lift of a braid ends with the labels
moved by the permutation of the braid.

## Main results

* `ConfigurationSpace.map_mk_injective`: injectivity.
* `ConfigurationSpace.exists_map_mk_eq_iff`: the image consists of the pure braids.
* `ConfigurationSpace.exists_pure_hom_bijective_natTuple`: the isomorphism at `1, …, n`,
  compatible with the one of the unordered configurations.
-/

open Set
open scoped unitInterval

namespace ConfigurationSpace

variable {n : ℕ}

/-- Forgetting the order, as a bundled map. -/
noncomputable def mkMap (n : ℕ) :
    C(TopCat.configurationSpace (Fin n) ℂ, UnorderedConfigurationSpace (Fin n) ℂ) :=
  ⟨UnorderedConfigurationSpace.mk, UnorderedConfigurationSpace.continuous_mk⟩

/-- Forgetting the order is injective on fundamental groups. -/
theorem map_mk_injective (w : TopCat.configurationSpace (Fin n) ℂ) :
    Function.Injective (FundamentalGroup.map (mkMap n) w) :=
  (UnorderedConfigurationSpace.isCoveringMap_mk (ι := Fin n) (M := ℂ)).injective_path_homotopic_map
    w w

/-- The standard punctures with their standard labels. -/
noncomputable def standardTuple (n : ℕ) : TopCat.configurationSpace (Fin n) ℂ :=
  ofDisc n (Braid.stdConf n 1)

/-- **The pure braids.** The loop of a braid at the standard punctures comes from a loop of ordered
configurations exactly when the braid is pure. -/
theorem exists_map_mk_eq_iff (b : Braid.BraidGroup n) :
    (∃ p, FundamentalGroup.map (mkMap n) (standardTuple n) p = toLoops n b) ↔
      b ∈ Braid.PureBraidGroup n := by
  obtain ⟨f, -, hσ⟩ := Braid.exists_braidGroup_hom_bijective n
  obtain ⟨β, q, h1, -, hβ⟩ := exists_motion f hσ b 1
  rw [mul_one] at hβ
  subst hβ
  induction q using Path.Homotopic.Quotient.ind with
  | mk γ =>
  rw [Braid.PureBraidGroup.mem_iff]
  refine ⟨fun ⟨p, hp⟩ => ?_, fun hb => ?_⟩
  · induction p using Path.Homotopic.Quotient.ind with
    | mk δ =>
    obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.1 (hp.trans (h1.symm.trans (motionToLoop_mk γ)))
    have cov := UnorderedConfigurationSpace.isCoveringMap_mk (ι := Fin n) (M := ℂ)
    let Γ : C(I, TopCat.configurationSpace (Fin n) ℂ) :=
      ⟨fun t => ofDisc n (γ t), (ofDisc n).continuous.comp γ.continuous⟩
    have h0 : δ.toContinuousMap 0 = Γ 0 := δ.source.trans (congrArg (ofDisc n) γ.source).symm
    obtain ⟨G⟩ := (cov.homotopicRel_iff_comp (S := ({0, 1} : Set I)) ⟨0, Or.inl rfl, h0⟩).2 ⟨{
      toFun := H
      continuous_toFun := H.continuous
      map_zero_left := fun t => H.apply_zero t
      map_one_left := fun t => H.apply_one t
      prop' := fun s t ht => H.eq_fst s ht }⟩
    have h1' : ofDisc n (Braid.stdConf n (Braid.BraidGroup.toPerm n b)) = standardTuple n := by
      rw [← γ.target]
      exact (G.fst_eq_snd (Or.inr rfl)).symm.trans δ.target
    refine Equiv.ext fun k => ?_
    have := congrFun (congrArg Subtype.val h1') k
    exact Fin.val_injective ((Braid.standardCoord_strictMono n).injective
      (Complex.ofReal_injective this))
  · refine ⟨Path.Homotopic.Quotient.mk ((γ.map (ofDisc n).continuous).cast rfl (by
      rw [hb]; rfl)), ?_⟩
    rw [← h1, motionToLoop_mk]
    rfl

/-- A homeomorphism of the plane applied to every point, on ordered configurations. -/
noncomputable def tupleCongr (e : ℂ ≃ₜ ℂ) :
    TopCat.configurationSpace (Fin n) ℂ ≃ₜ TopCat.configurationSpace (Fin n) ℂ where
  toFun w := ⟨e ∘ w.1, e.injective.comp w.2⟩
  invFun w := ⟨e.symm ∘ w.1, e.symm.injective.comp w.2⟩
  left_inv _ := Subtype.ext (funext fun _ => e.symm_apply_apply _)
  right_inv _ := Subtype.ext (funext fun _ => e.apply_symm_apply _)
  continuous_toFun := UnorderedConfigurationSpace.continuous_tuple fun i =>
    e.continuous.comp (UnorderedConfigurationSpace.continuous_entry i)
  continuous_invFun := UnorderedConfigurationSpace.continuous_tuple fun i =>
    e.symm.continuous.comp (UnorderedConfigurationSpace.continuous_entry i)

/-- The affine bijection carries `1, …, n` to the standard punctures, label by label. -/
theorem tupleCongr_natTuple : tupleCongr (toPunctures n) (natTuple n) = standardTuple n :=
  Subtype.ext (funext fun k => toPunctures_natCast k.val)

/-- **The pure braid group is the fundamental group of the ordered configurations** at `1, …, n`,
compatibly with an isomorphism for the unordered ones that sends the generators to the half
turns; the products run the left loop first. -/
theorem exists_pure_hom_bijective_natTuple (n : ℕ) :
    ∃ (φ : Braid.BraidGroup n →* (FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ)
        (mkMap n (natTuple n)))ᵐᵒᵖ)
      (ψ : ↥(Braid.PureBraidGroup n) →*
        (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) (natTuple n))ᵐᵒᵖ),
      Function.Bijective φ ∧ Function.Bijective ψ ∧
        (∀ b, MonoidHom.op (FundamentalGroup.map (mkMap n) (natTuple n)) (ψ b) = φ b.1) ∧
        ∀ (i : Fin (n - 1)) (γ : Path (mkMap n (natTuple n)) (mkMap n (natTuple n))),
          (∀ t, ∃ w : TopCat.configurationSpace (Fin n) ℂ,
            γ t = mkMap n w ∧ ∀ k, w.1 k = halfTurnPoint i k t) →
          φ (Braid.BraidGroup.σ i) =
            MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
  obtain ⟨φ, hφ, hperm, hγ⟩ := exists_hom_bijective_natTuple n
  refine ⟨φ, ?_⟩
  have hinj : Function.Injective (MonoidHom.op (FundamentalGroup.map (mkMap n) (natTuple n))) :=
    MulOpposite.op_injective.comp ((map_mk_injective _).comp MulOpposite.unop_injective)
  suffices h : ∀ b, b ∈ Braid.PureBraidGroup n ↔
      ∃ p, MonoidHom.op (FundamentalGroup.map (mkMap n) (natTuple n)) p = φ b by
    choose p hp using fun b : ↥(Braid.PureBraidGroup n) => (h b.1).1 b.2
    refine ⟨MonoidHom.mk' p fun a b => hinj (by
      rw [map_mul, hp, hp, hp, Subgroup.coe_mul, map_mul]
      rfl), hφ, ⟨fun a b hab => Subtype.ext (hφ.1 ?_), fun g => ?_⟩, hp, hγ⟩
    · rw [← hp a, ← hp b]
      exact congrArg _ hab
    · obtain ⟨b, hb⟩ := hφ.2 (MonoidHom.op (FundamentalGroup.map (mkMap n) (natTuple n)) g)
      exact ⟨⟨b, (h b).2 ⟨g, hb.symm⟩⟩, hinj ((hp _).trans hb)⟩
  intro b
  obtain ⟨b', hb, hb'⟩ := hperm b
  have hcomm : ∀ p, FundamentalGroup.mapOfEq
      (UnorderedConfigurationSpace.congrHomeomorph (ι := Fin n) (toPunctures n) :
        C(UnorderedConfigurationSpace (Fin n) ℂ, UnorderedConfigurationSpace (Fin n) ℂ))
      congrHomeomorph_natTuple (FundamentalGroup.map (mkMap n) (natTuple n) p) =
      FundamentalGroup.map (mkMap n) (standardTuple n) (FundamentalGroup.mapOfEq
        (tupleCongr (n := n) (toPunctures n) :
          C(TopCat.configurationSpace (Fin n) ℂ, TopCat.configurationSpace (Fin n) ℂ))
        tupleCongr_natTuple p) := fun p => by
    induction p using Path.Homotopic.Quotient.ind with
    | mk δ =>
      refine (FundamentalGroup.mapOfEq_apply _ _ _).trans
        (Eq.trans ?_ (congrArg _ (FundamentalGroup.mapOfEq_apply _ _ _)).symm)
      exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
  rw [show b ∈ Braid.PureBraidGroup n ↔ b' ∈ Braid.PureBraidGroup n by
    rw [Braid.PureBraidGroup.mem_iff, Braid.PureBraidGroup.mem_iff, hb', inv_eq_one],
    ← exists_map_mk_eq_iff]
  refine ⟨fun ⟨p', hp'⟩ => ?_, fun ⟨p', hp'⟩ => ⟨FundamentalGroup.mapOfEq
    (tupleCongr (n := n) (toPunctures n) :
      C(TopCat.configurationSpace (Fin n) ℂ, TopCat.configurationSpace (Fin n) ℂ))
    tupleCongr_natTuple p'.unop, ?_⟩⟩
  · obtain ⟨p, rfl⟩ :=
      ((tupleCongr (n := n) (toPunctures n)).bijective_mapOfEq tupleCongr_natTuple).2 p'
    refine ⟨MulOpposite.op p, MulOpposite.unop_injective ?_⟩
    refine ((UnorderedConfigurationSpace.congrHomeomorph (ι := Fin n)
      (toPunctures n)).bijective_mapOfEq congrHomeomorph_natTuple).1 ?_
    exact (hcomm p).trans (hp'.trans hb)
  · exact (hcomm p'.unop).symm.trans ((congrArg _ (congrArg MulOpposite.unop hp')).trans hb.symm)

end ConfigurationSpace
