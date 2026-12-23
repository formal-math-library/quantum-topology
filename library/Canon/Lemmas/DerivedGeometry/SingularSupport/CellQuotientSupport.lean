import Canon.Lemmas.DerivedGeometry.DGModule.CellQuotient
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentClosure

/-!
# Coherence and singular support of quotients by cells

A quotient by cells `L ⟶ K ⟶ P` makes `P` a retract of the cone of `L ⟶ K`: the projection
extends to the cone by zero on the shifted copy of `L`, and the map of `K` into the cone, corrected
by the commutator of the differentials with the projection of `K` onto the cells of `L`, vanishes
on `L`.  So `P` is coherent with singular support in `N` when `L` and `K` are.  In the same way
`L` is a retract, with a shift of one, of the cone of `K ⟶ P`, so it is so when `K` and `P` are.

## Main results

* `DerivedGeometry.SemifreeModule.IsCellQuotient.exists_retract_cone`
* `DerivedGeometry.SemifreeModule.IsCellQuotient.isCoherent`
* `DerivedGeometry.SemifreeModule.IsCellQuotient.singularSupport_subset`
* `DerivedGeometry.SemifreeModule.IsCellQuotient.isCoherent_source`
* `DerivedGeometry.SemifreeModule.IsCellQuotient.singularSupport_source_subset`
-/

universe u

open CategoryTheory

namespace DerivedGeometry.SemifreeModule.IsCellQuotient

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {L K P : SemifreeModule R.obj}
  {i : L.toDGModule ⟶ K.toDGModule} {q : K.toDGModule ⟶ P.toDGModule} {h : L.basis → K.basis}
  {e : P.basis → K.basis} (hq : IsCellQuotient i q h e)

include hq

/-- **The quotient by cells is a retract of the cone of the inclusion.** -/
theorem exists_retract_cone :
    ∃ (s : P.toDGModule ⟶ (cone i).toDGModule) (j : (cone i).toDGModule ⟶ P.toDGModule),
      s ≫ j = 𝟙 P.toDGModule := by
  have hh : IsNullHomotopy i q (fun _ => (0 : P.toDGModule.carrier)) :=
    ⟨fun _ => zero_mem _, fun l => by
      simp only [map_zero, zero_add, Finsupp.linearCombination_apply, smul_zero, Finsupp.sum]
      rw [Finset.sum_const_zero, hq.map_gen, hq.proj_incl]⟩
  let j := coneLift i q (fun _ => (0 : P.toDGModule.carrier)) hh
  let π : (K.basis →₀ R.obj.carrier) →+ (L.basis →₀ R.obj.carrier) :=
    Finsupp.comapDomain.addMonoidHom hq.injective
  have π_incl : ∀ y : L.basis →₀ R.obj.carrier, π (Finsupp.mapDomain h y) = y := fun y =>
    Finsupp.ext fun l => Finsupp.mapDomain_apply hq.injective y l
  have π_smul : ∀ (c : R.obj.carrier) (x : K.basis →₀ R.obj.carrier), π (c • x) = c • π x :=
    fun _ _ => Finsupp.ext fun _ => rfl
  let θ : K.toDGModule.carrier →+ (cone i).toDGModule.carrier := (coneInr i).comp π
  let a₀ : K.toDGModule.carrier →+ (cone i).toDGModule.carrier :=
    coneInl i - ((cone i).toDGModule.d.comp θ + θ.comp K.toDGModule.d)
  have ha₀ : ∀ x, a₀ x =
      coneInl i x - ((cone i).toDGModule.d (θ x) + θ (K.toDGModule.d x)) := fun _ => rfl
  have hdd : ∀ x, (cone i).toDGModule.d ((cone i).toDGModule.d x) = 0 :=
    (cone i).toDGModule.d_d
  have hθsmul : ∀ (c : R.obj.carrier) (x : K.toDGModule.carrier),
      θ (c • x) = Twist.twist R.obj c • θ x := fun c x =>
    (congrArg (coneInr i) (π_smul c x)).trans (coneShift_smul c _)
  have hθmem : ∀ {n : ℤ} {x : K.toDGModule.carrier}, x ∈ K.toDGModule.deg n →
      θ x ∈ (cone i).toDGModule.deg (n + 1) := fun {n x} hx => coneInr_mem i (by
    rw [add_sub_cancel_right]
    intro l
    have := hx (h l)
    rw [hq.degree] at this
    exact this)
  obtain ⟨a, ha⟩ : ∃ a : K.toDGModule ⟶ (cone i).toDGModule, ∀ x, a.toLinearMap x = a₀ x := by
    refine ⟨⟨{ toFun := a₀, map_add' := map_add a₀, map_smul' := fun c x => ?_ },
      fun {n x} hx => ?_, fun x => ?_⟩, fun _ => rfl⟩
    · show a₀ (c • x) = c • a₀ x
      have hdK : K.toDGModule.d (c • x) =
          R.obj.d c • x + Twist.twist R.obj c • K.toDGModule.d x := extendD_smul _ c x
      have hdC : (cone i).toDGModule.d (Twist.twist R.obj c • θ x) =
          R.obj.d (Twist.twist R.obj c) • θ x +
            Twist.twist R.obj (Twist.twist R.obj c) • (cone i).toDGModule.d (θ x) :=
        extendD_smul _ _ _
      have htw : Twist.twist R.obj (Twist.twist R.obj c) = c := by
        rw [Twist.twist_eq_twistPow, Twist.twist_eq_twistPow, Twist.twistPow_twistPow_self]
      rw [ha₀, ha₀, coneInl_smul, hθsmul, hdC, hdK, map_add, hθsmul, hθsmul, Twist.d_twist, htw]
      simp only [neg_smul, smul_add, smul_sub]
      abel
    · show a₀ x ∈ (cone i).toDGModule.deg n
      rw [ha₀]
      refine sub_mem (coneInl_mem i hx) (add_mem ?_ ?_)
      · simpa using (cone i).toDGModule.d_mem (hθmem hx)
      · simpa using hθmem (K.toDGModule.d_mem hx)
    · show a₀ (K.toDGModule.d x) = (cone i).toDGModule.d (a₀ x)
      rw [ha₀, ha₀, map_sub, map_add, d_coneInl, hdd, K.toDGModule.d_d, map_zero]
      abel
  have hai : i ≫ a = 0 := L.hom_ext fun l => by
    rw [DGModule.comp_apply, DGModule.zero_apply, ha, ha₀]
    have hθi : ∀ y : L.toDGModule.carrier, θ (i.toLinearMap y) = coneInr i y := fun y =>
      congrArg (coneInr i) ((congrArg π (hq.incl_apply y)).trans (π_incl y))
    rw [← i.map_d, hθi, hθi, d_coneInr]
    abel
  obtain ⟨s, hs, -⟩ := hq.existsUnique_desc a hai
  refine ⟨s, j, ?_⟩
  obtain ⟨p, -, huniq⟩ := hq.existsUnique_desc q hq.incl_comp_proj
  refine (huniq _ ?_).trans (huniq _ (Category.comp_id _)).symm
  show q ≫ (s ≫ j) = q
  rw [← Category.assoc, hs]
  refine K.hom_ext fun b => ?_
  rw [DGModule.comp_apply, ha, ha₀]
  have hj₀ : ∀ y : L.toDGModule.carrier, j.toLinearMap (coneInr i y) = 0 := fun y => by
    refine ((cone i).apply_eq_extend j _).trans ?_
    refine Eq.trans ?_ ((extend_coneShift (A := R.obj)
      (fun _ : L.basis => (0 : P.toDGModule.carrier))
      (fun b => q.toLinearMap (K.gen b).val) y).trans ?_)
    · refine congrArg (fun v => Finsupp.linearCombination R.obj.carrier v (coneShift y))
        (funext fun x => ?_)
      exact (cone i).lift_gen _ _ _ x
    · simp [Finsupp.linearCombination_apply]
  have hjl : j.toLinearMap (coneInl i (K.gen b).val) = q.toLinearMap (K.gen b).val := by
    refine Eq.trans ?_ (congrArg (fun f => DGModule.Hom.toLinearMap f (K.gen b).val)
      (coneIncl_coneLift i q _ hh))
    rw [DGModule.comp_apply]
    exact congrArg j.toLinearMap (mapBasis_apply (M := K) (M' := cone i) _ _ _ _).symm
  have hjθ : ∀ x, j.toLinearMap (θ x) = 0 := fun x => hj₀ (π x)
  rw [map_sub, map_add, j.map_d, hjl, hjθ, hjθ, map_zero, add_zero, sub_zero]

/-- A quotient by cells of coherent modules is coherent. -/
theorem isCoherent [IsNoetherianRing (CommDGAlgCat.zeroHomology R)]
    (hL : L.toDGModule.IsCoherent) (hK : K.toDGModule.IsCoherent) : P.toDGModule.IsCoherent := by
  obtain ⟨s, j, hsj⟩ := hq.exists_retract_cone
  refine (isCoherent_cone i hL hK).of_retract (add_zero 0) ⟨_, toAddMonoidHom_mem_homCycles s⟩
    ⟨_, toAddMonoidHom_mem_homCycles j⟩ ((DGModule.homComp_homClass _ _ _).trans
      (congrArg DGModule.homClass (Subtype.ext (AddMonoidHom.ext fun x => ?_))))
  exact congrArg (fun f => DGModule.Hom.toLinearMap f x) hsj

/-- The singular support of a quotient by cells of coherent modules lies in the union of those of
its ends. -/
theorem singularSupport_subset [Fact (IsSemifree R)]
    [IsNoetherianRing (CommDGAlgCat.zeroHomology R)]
    (hL : L.toDGModule.IsCoherent) (hK : K.toDGModule.IsCoherent) :
    DG.mapSupport P ⊆ DG.mapSupport K ∪ DG.mapSupport L := by
  obtain ⟨s, j, hsj⟩ := hq.exists_retract_cone
  refine (DG.mapSupport_subset_of_retract (add_zero 0)
    (DGModule.homClass ⟨_, toAddMonoidHom_mem_homCycles s⟩)
    (DGModule.homClass ⟨_, toAddMonoidHom_mem_homCycles j⟩)
    ((DGModule.homComp_homClass _ _ _).trans (congrArg DGModule.homClass
      (Subtype.ext (AddMonoidHom.ext fun x => ?_))))).trans (DG.mapSupport_cone_subset i)
  exact congrArg (fun f => DGModule.Hom.toLinearMap f x) hsj

/-- **The source of the inclusion is a retract of the cone of the projection, shifted by one.** -/
theorem exists_retract_cone_proj :
    ∃ (s : DGModule.homCycles L.toDGModule (cone q).toDGModule 1)
      (j : DGModule.homCycles (cone q).toDGModule L.toDGModule (-1)),
      DGModule.homComp (add_neg_cancel (1 : ℤ)) (DGModule.homClass j) (DGModule.homClass s) =
        DGModule.homId L.toDGModule := by
  have htw : ∀ {n : ℤ} {a : R.obj.carrier}, a ∈ R.obj.deg n →
      Twist.twist R.obj a = (n.negOnePow : ℤ) • a := fun ha => Twist.twist_apply ha
  have hdsmul : ∀ (M : SemifreeModule R.obj) (c : R.obj.carrier) (x : M.toDGModule.carrier),
      M.toDGModule.d (c • x) = R.obj.d c • x + Twist.twist R.obj c • M.toDGModule.d x :=
    fun _ c x => extendD_smul _ c x
  -- the degree one map into the cone
  let a : L.toDGModule.carrier →+ (cone q).toDGModule.carrier :=
    (coneInr q).comp i.toLinearMap.toAddMonoidHom
  have ha : a ∈ DGModule.homCycles L.toDGModule (cone q).toDGModule 1 := by
    refine ⟨⟨fun {m x} hx => coneInr_mem q (by rw [add_sub_cancel_right]; exact i.map_mem hx),
      fun {n c} hc x => ?_⟩, AddMonoidHom.ext fun x => ?_⟩
    · show coneInr q (i.toLinearMap (c • x)) = _
      rw [map_smul, one_mul, ← smul_assoc, ← htw hc]
      exact coneShift_smul c _
    · rw [DGModule.homD_apply, AddMonoidHom.zero_apply]
      show (cone q).toDGModule.d (coneInr q (i.toLinearMap x)) -
        ((1 : ℤ).negOnePow : ℤ) • coneInr q (i.toLinearMap (L.toDGModule.d x)) = 0
      have hqi : q.toLinearMap (i.toLinearMap x) = 0 :=
        congrArg (fun f => DGModule.Hom.toLinearMap f x) hq.incl_comp_proj
      rw [d_coneInr, hqi, map_zero, ← i.map_d, Int.negOnePow_one, Units.val_neg, Units.val_one,
        neg_one_zsmul]
      abel
  -- the retraction
  let π : K.toDGModule.carrier →+ L.toDGModule.carrier :=
    Finsupp.comapDomain.addMonoidHom (M := R.obj.carrier) hq.injective
  let θ : P.toDGModule.carrier →+ K.toDGModule.carrier :=
    Finsupp.mapDomain.addMonoidHom (M := R.obj.carrier) e
  let c₀ : K.toDGModule.carrier →+ L.toDGModule.carrier :=
    π.comp K.toDGModule.d - L.toDGModule.d.comp π
  let b : (cone q).toDGModule.carrier →+ L.toDGModule.carrier :=
    π.comp (coneSnd q) + c₀.comp (θ.comp (coneFst q))
  have π_smul : ∀ (r : R.obj.carrier) (x : K.toDGModule.carrier), π (r • x) = r • π x :=
    fun _ _ => Finsupp.ext fun _ => rfl
  have π_incl : ∀ y, π (i.toLinearMap y) = y := fun y =>
    (congrArg π (hq.incl_apply y)).trans
      (Finsupp.ext fun l => Finsupp.mapDomain_apply hq.injective y l)
  have π_mem : ∀ {n : ℤ} {x : K.toDGModule.carrier}, x ∈ K.toDGModule.deg n →
      π x ∈ L.toDGModule.deg n := fun {n x} hx l => by
    have := hx (h l)
    rwa [hq.degree] at this
  have θ_smul : ∀ (r : R.obj.carrier) (y : P.toDGModule.carrier), θ (r • y) = r • θ y :=
    fun r y => Finsupp.mapDomain_smul r (y : P.basis →₀ R.obj.carrier)
  have hc₀ : ∀ x, c₀ x = π (K.toDGModule.d x) - L.toDGModule.d (π x) := fun _ => rfl
  have c₀_smul : ∀ (r : R.obj.carrier) (x : K.toDGModule.carrier),
      c₀ (r • x) = Twist.twist R.obj r • c₀ x := fun r x => by
    rw [hc₀, hc₀, π_smul, hdsmul K, hdsmul L, map_add, π_smul, π_smul, smul_sub]
    abel
  have c₀_incl : ∀ y, c₀ (i.toLinearMap y) = 0 := fun y => by
    rw [hc₀, ← i.map_d, π_incl, π_incl, sub_self]
  have c₀_proj : ∀ x, c₀ (θ (q.toLinearMap x)) = c₀ x := fun x => by
    obtain ⟨u, v, rfl⟩ := hq.exists_decomp x
    have h₁ : θ (q.toLinearMap (Finsupp.mapDomain h u + Finsupp.mapDomain e v)) =
        Finsupp.mapDomain e v := congrArg θ (hq.proj_decomp u v)
    rw [h₁]
    refine Eq.trans ?_ (map_add c₀ _ _).symm
    exact (zero_add _).symm.trans (congrArg (· + c₀ (Finsupp.mapDomain e v))
      ((congrArg c₀ (hq.incl_apply u)).symm.trans (c₀_incl u)).symm)
  have hb₀ : ∀ x, b x = π (coneSnd q x) + c₀ (θ (coneFst q x)) := fun _ => rfl
  have hb_inr : ∀ y, b (coneInr q y) = π y := fun y => by
    have := coneFst_coneSnd q 0 y
    rw [map_zero, zero_add] at this
    rw [hb₀, this.1, this.2, map_zero, map_zero, add_zero]
  have hb_inl : ∀ y, b (coneInl q y) = c₀ (θ y) := fun y => by
    have := coneFst_coneSnd q y 0
    rw [map_zero, add_zero] at this
    rw [hb₀, this.1, this.2, map_zero, zero_add]
  have b_smul : ∀ (r : R.obj.carrier) (x : (cone q).toDGModule.carrier),
      b (r • x) = Twist.twist R.obj r • b x := fun r x => by
    rw [← coneInl_add_coneInr q x, smul_add, ← coneInl_smul, map_add, map_add, hb_inl, hb_inl,
      hb_inr, θ_smul, c₀_smul, smul_add]
    refine congrArg₂ (· + ·) rfl ?_
    have h₂ : coneInr q (Twist.twist R.obj r • coneSnd q x) = r • coneInr q (coneSnd q x) :=
      (coneShift_smul _ _).trans (by
        rw [Twist.twist_eq_twistPow, Twist.twist_eq_twistPow, Twist.twistPow_twistPow_self]
        rfl)
    rw [← h₂, hb_inr, π_smul]
  have hb : b ∈ DGModule.homCycles (cone q).toDGModule L.toDGModule (-1) := by
    refine ⟨⟨fun {m x} hx => ?_, fun {n r} hr x => ?_⟩, AddMonoidHom.ext fun x => ?_⟩
    · rw [hb₀, ← sub_eq_add_neg]
      have hθ : θ (coneFst q x) ∈ K.toDGModule.deg m := hq.section_mem (coneFst_mem q hx)
      exact add_mem (π_mem (coneSnd_mem q hx))
        (sub_mem (π_mem (K.toDGModule.d_mem hθ)) (L.toDGModule.d_mem (π_mem hθ)))
    · rw [b_smul, htw hr, smul_assoc, neg_one_mul, Int.negOnePow_neg]
    · rw [DGModule.homD_apply, AddMonoidHom.zero_apply, ← coneInl_add_coneInr q x]
      generalize coneFst q x = p
      generalize coneSnd q x = y
      obtain ⟨z, rfl⟩ : ∃ z, q.toLinearMap z = p := ⟨θ p, hq.proj_section p⟩
      rw [map_add (cone q).toDGModule.d, d_coneInl, d_coneInr, map_add b, map_add b, map_sub b,
        map_add L.toDGModule.d, hb_inl, hb_inl,
        hb_inl, hb_inr, hb_inr, ← q.map_d, c₀_proj, c₀_proj, c₀_proj, Int.negOnePow_neg,
        Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul, hc₀, hc₀, hc₀,
        K.toDGModule.d_d, map_zero, map_sub, L.toDGModule.d_d]
      abel
  refine ⟨⟨a, ha⟩, ⟨b, hb⟩, (DGModule.homComp_homClass _ _ _).trans (congrArg DGModule.homClass
    (Subtype.ext (AddMonoidHom.ext fun x => ?_)))⟩
  exact (hb_inr _).trans (π_incl x)

/-- The source of an inclusion by cells is coherent when the target and the quotient are. -/
theorem isCoherent_source [IsNoetherianRing (CommDGAlgCat.zeroHomology R)]
    (hK : K.toDGModule.IsCoherent) (hP : P.toDGModule.IsCoherent) : L.toDGModule.IsCoherent := by
  obtain ⟨s, j, hsj⟩ := hq.exists_retract_cone_proj
  exact (isCoherent_cone q hK hP).of_retract (add_neg_cancel (1 : ℤ)) s j hsj

/-- The singular support of the source of an inclusion by cells lies in the union of those of the
target and of the quotient, when these are coherent. -/
theorem singularSupport_source_subset [Fact (IsSemifree R)]
    [IsNoetherianRing (CommDGAlgCat.zeroHomology R)]
    (hK : K.toDGModule.IsCoherent) (hP : P.toDGModule.IsCoherent) :
    DG.mapSupport L ⊆ DG.mapSupport P ∪ DG.mapSupport K := by
  obtain ⟨s, j, hsj⟩ := hq.exists_retract_cone_proj
  exact (DG.mapSupport_subset_of_retract (add_neg_cancel (1 : ℤ)) (DGModule.homClass s)
    (DGModule.homClass j) hsj).trans (DG.mapSupport_cone_subset q)

end DerivedGeometry.SemifreeModule.IsCellQuotient
