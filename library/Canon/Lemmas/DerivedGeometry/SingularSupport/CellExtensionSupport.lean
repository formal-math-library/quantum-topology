import Canon.Lemmas.DerivedGeometry.DGModule.CellQuotient
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentClosure

/-!
# Coherence and singular support of extensions by cells

In a quotient by cells `L ⟶ K ⟶ P` the differential of a cell of `P` splits into its differential
in `P` and a part in `L`.  The latter is a map of `P[-1]` to `L` whose cone is `K`, so `K` is
coherent with singular support in `N` when `L` and `P` are.

## Main results

* `DerivedGeometry.SemifreeModule.IsCellQuotient.exists_retract_cone_attaching`
* `DerivedGeometry.SemifreeModule.IsCellQuotient.isCoherent_middle`
* `DerivedGeometry.SemifreeModule.IsCellQuotient.mapSupport_middle_subset`
-/

universe u

open CategoryTheory

namespace DerivedGeometry.SemifreeModule.IsCellQuotient

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {L K P : SemifreeModule R.obj}
  {i : L.toDGModule ⟶ K.toDGModule} {q : K.toDGModule ⟶ P.toDGModule} {h : L.basis → K.basis}
  {e : P.basis → K.basis} (hq : IsCellQuotient i q h e)

include hq

/-- The inclusion renames the generators in the differentials. -/
theorem differential_incl (l : L.basis) :
    K.differential (h l) = Finsupp.mapDomain h (L.differential l) := by
  have h₁ := i.map_d (L.gen l).val
  rw [L.d_gen, hq.map_gen, K.d_gen] at h₁
  exact h₁.symm.trans (hq.incl_apply _)

/-- **An extension by cells is the cone of the attaching map.** -/
theorem exists_retract_cone_attaching :
    ∃ (a : (P.shift (-1)).toDGModule ⟶ L.toDGModule) (s : K.toDGModule ⟶ (cone a).toDGModule)
      (r : (cone a).toDGModule ⟶ K.toDGModule), s ≫ r = 𝟙 K.toDGModule := by
  classical
  let π : (K.basis →₀ R.obj.carrier) →+ (L.basis →₀ R.obj.carrier) :=
    Finsupp.comapDomain.addMonoidHom hq.injective
  have π_incl : ∀ y : L.basis →₀ R.obj.carrier, π (Finsupp.mapDomain h y) = y := fun y =>
    Finsupp.ext fun l => Finsupp.mapDomain_apply hq.injective y l
  have π_section : ∀ y : P.basis →₀ R.obj.carrier, π (Finsupp.mapDomain e y) = 0 := fun y =>
    Finsupp.ext fun l => Finsupp.mapDomain_of_notMem_range _ _
      fun ⟨p, hp⟩ => hq.section_ne p l hp.symm
  have π_smul : ∀ (c : R.obj.carrier) (x : K.basis →₀ R.obj.carrier), π (c • x) = c • π x :=
    fun _ _ => Finsupp.ext fun _ => rfl
  let v : P.basis → (L.basis →₀ R.obj.carrier) := fun p => π (K.differential (e p))
  have hdec : ∀ p, K.differential (e p) =
      Finsupp.mapDomain h (v p) + Finsupp.mapDomain e (P.differential p) := fun p => by
    obtain ⟨a, b, hab⟩ := hq.exists_decomp (K.differential (e p))
    have hb : b = P.differential p := by
      have h₁ := q.map_d (K.gen (e p)).val
      rw [K.d_gen, hq.proj_gen, P.d_gen, hab] at h₁
      exact (hq.proj_decomp a b).symm.trans h₁
    have ha : v p = a := by
      show π (K.differential (e p)) = a
      rw [hab, map_add, π_incl, π_section, add_zero]
    rw [hab, ha, hb]
  let S := P.shift (-1)
  have hvm : ∀ p : P.basis, v p ∈ L.degSubgroup (S.degree p) := fun p l => by
    have h₁ := K.differential_mem (e p) (h l)
    rw [hq.degree, hq.degree_section] at h₁
    show K.differential (e p) (h l) ∈ R.obj.deg (P.degree p + -1 - L.degree l)
    rwa [show P.degree p + -1 - L.degree l = P.degree p - 1 - L.degree l by ring]
  let w : P.basis → L.toDGModule.carrier := v
  have htw : Twist.twistPow R.obj (-1) = Twist.twist R.obj := by
    refine AddMonoidHom.ext fun x => ?_
    simp [Twist.twistPow, even_neg]
  have hsd : ∀ p, P.shiftDifferential (-1) p =
      -Finsupp.mapRange.addMonoidHom (Twist.twist R.obj) (P.differential p) := fun p => by
    rw [shiftDifferential, suspend, htw, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg,
      Units.val_one, neg_one_zsmul]
  have hπd : ∀ y : P.basis →₀ R.obj.carrier,
      π (extendD R.obj K.differential (Finsupp.mapDomain e y)) =
        Finsupp.linearCombination R.obj.carrier v
          (Finsupp.mapRange.addMonoidHom (Twist.twist R.obj) y) := fun y => by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [Finsupp.mapDomain_add, map_add, hx, hy]
    | single p c =>
      rw [Finsupp.mapDomain_single, extendD_single, map_add, π_smul,
        Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
        Finsupp.linearCombination_single, ← Finsupp.mapDomain_single, π_section, zero_add]
  have hvd : ∀ p, extendD R.obj L.differential (v p) =
      Finsupp.linearCombination R.obj.carrier v (P.shiftDifferential (-1) p) := fun p => by
    rw [hsd, map_neg, ← hπd]
    refine eq_neg_of_add_eq_zero_left ?_
    have h₁ := K.differential_sq (e p)
    rw [hdec, map_add, extendD_mapDomain h _ _ hq.differential_incl] at h₁
    have h₂ := congrArg π h₁
    rwa [map_add, π_incl, map_zero] at h₂
  let a : S.toDGModule ⟶ L.toDGModule := S.lift w (fun p => hvm p) fun p => hvd p
  let g : L.basis ⊕ P.basis → K.basis := Sum.elim h e
  have hg : Function.Bijective g := by
    refine ⟨Function.Injective.sumElim hq.injective hq.injective_section
      fun l p => hq.section_ne p l, fun b => ?_⟩
    obtain ⟨l, rfl⟩ | ⟨p, rfl⟩ := hq.eq_incl_or_eq_section b
    exacts [⟨Sum.inl l, rfl⟩, ⟨Sum.inr p, rfl⟩]
  have hinr : ∀ p : P.basis,
      (coneDifferential (M := S) a (Sum.inr p) : L.basis ⊕ P.basis →₀ R.obj.carrier) =
      Finsupp.mapDomain Sum.inl (v p) + Finsupp.mapDomain Sum.inr (P.differential p) := fun p => by
    have h₁ : coneShift (M := P) (N := L) (P.shiftDifferential (-1) p) =
        -Finsupp.mapDomain Sum.inr (P.differential p) := by
      rw [hsd, map_neg]
      refine congrArg Neg.neg ?_
      refine congrArg (Finsupp.mapDomain Sum.inr) ?_
      refine Finsupp.ext fun j => ?_
      simp [Twist.twist_eq_twistPow, Twist.twistPow_twistPow_self]
    have h₂ : (genValue (M := S) a p : L.basis →₀ R.obj.carrier) = v p := S.lift_gen w _ _ p
    show Finsupp.mapDomain (Sum.inl (β := P.basis)) (genValue (M := S) a p) -
      coneShift (M := P) (N := L) (P.shiftDifferential (-1) p) = _
    rw [h₁, sub_neg_eq_add, h₂]
    rfl
  have hcomp : ∀ y : L.basis →₀ R.obj.carrier,
      Finsupp.mapDomain g (Finsupp.mapDomain (Sum.inl (β := P.basis)) y) =
        Finsupp.mapDomain h y := fun y => (Finsupp.mapDomain_comp (v := y)).symm
  have hcomp' : ∀ y : P.basis →₀ R.obj.carrier,
      Finsupp.mapDomain g (Finsupp.mapDomain (Sum.inr (α := L.basis)) y) =
        Finsupp.mapDomain e y := fun y => (Finsupp.mapDomain_comp (v := y)).symm
  have hgd : ∀ x, K.differential (g x) = Finsupp.mapDomain g ((cone a).differential x) := by
    rintro (l | p)
    · exact (hq.differential_incl l).trans (hcomp _).symm
    · refine (hdec p).trans (Eq.trans ?_ (congrArg (Finsupp.mapDomain g) (hinr p)).symm)
      exact (congrArg₂ (· + ·) (hcomp _).symm (hcomp' _).symm).trans Finsupp.mapDomain_add.symm
  have hgdeg : ∀ x, K.degree (g x) = (cone a).degree x := by
    rintro (l | p)
    · exact hq.degree l
    · exact (hq.degree_section p).trans (neg_add_cancel_right _ _).symm
  let g' := (Equiv.ofBijective g hg).symm
  have hgg : ∀ b, g (g' b) = b := (Equiv.ofBijective g hg).apply_symm_apply
  have hg'd : ∀ b, (cone a).differential (g' b) = Finsupp.mapDomain g' (K.differential b) :=
    fun b => by
      refine Finsupp.mapDomain_injective hg.1 ((hgd (g' b)).symm.trans ?_)
      rw [hgg, ← Finsupp.mapDomain_comp, show g ∘ g' = id from funext hgg, Finsupp.mapDomain_id]
  let s := mapBasis (M := K) (M' := cone a) g'
    (fun b => (hgdeg (g' b)).symm.trans (congrArg K.degree (hgg b))) hg'd
  let r := mapBasis (M := cone a) (M' := K) g hgdeg hgd
  refine ⟨a, s, r, K.hom_ext fun b => ?_⟩
  exact ((congrArg r.toLinearMap (mapBasis_gen (M := K) (M' := cone a) g' _ hg'd b)).trans
    (mapBasis_gen (M := cone a) (M' := K) g hgdeg hgd (g' b))).trans
      (congrArg (fun c => (K.gen c).val) (hgg b))

/-- An extension by cells of coherent modules is coherent. -/
theorem isCoherent_middle [IsNoetherianRing (CommDGAlgCat.zeroHomology R)]
    (hL : L.toDGModule.IsCoherent) (hP : P.toDGModule.IsCoherent) : K.toDGModule.IsCoherent := by
  obtain ⟨a, s, r, hsr⟩ := hq.exists_retract_cone_attaching
  refine (isCoherent_cone a (isCoherent_shift hP (-1)) hL).of_retract (add_zero 0)
    ⟨_, toAddMonoidHom_mem_homCycles s⟩ ⟨_, toAddMonoidHom_mem_homCycles r⟩
    ((DGModule.homComp_homClass _ _ _).trans
      (congrArg DGModule.homClass (Subtype.ext (AddMonoidHom.ext fun x => ?_))))
  exact congrArg (fun f => DGModule.Hom.toLinearMap f x) hsr

/-- The singular support of an extension by cells lies in the union of those of its ends. -/
theorem mapSupport_middle_subset [Fact (IsSemifree R)] :
    DG.mapSupport K ⊆ DG.mapSupport L ∪ DG.mapSupport P :=
  DG.mapSupport_subset_union _ _ fun _ _ => hq.exists_comp_incl

end DerivedGeometry.SemifreeModule.IsCellQuotient
