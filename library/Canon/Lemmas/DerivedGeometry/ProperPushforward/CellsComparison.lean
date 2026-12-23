import Canon.Lemmas.DerivedGeometry.ClosedSupport.TorsionBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeQuasiIso
import Canon.Lemmas.DerivedGeometry.FlatDescent.CellHomology
import Canon.Lemmas.DerivedGeometry.ProperPushforward.RegularCells

/-!
# Comparing cell extensions after cobase change

A map of cell extensions of `A` that computes homology up to torsion at `h` becomes bijective on
homology after cobase change along any map of algebras under which the class of `h` is `1`.

* `DerivedGeometry.CellExtension.pushMap`: the map of cobase changes.
* `DerivedGeometry.CellExtension.bijective_homologyModuleMap_pushMap`: the comparison.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry.CellExtension

attribute [local instance] CellExtension.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A C : CommDGAlgCat.{u} k}
  {E₁ E₂ : CellExtension A} (hA : ∀ m : ℤ, m < 0 → ∀ a ∈ A.obj.deg m, a = 0)
  (F : E₁.total ⟶ E₂.total) (hF : E₁.incl ≫ F = E₂.incl) (φ : A ⟶ C)

/-- A map of extensions under the base, as a map of modules. -/
noncomputable def moduleMap :
    (E₁.totalModule hA).toDGModule ⟶ (E₂.totalModule hA).toDGModule where
  toLinearMap :=
    { toFun := fun x => (E₂.totalCoords hA).symm (F.hom.toAlgHom (E₁.totalCoords hA x))
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      map_smul' := fun a x => (E₂.totalCoords hA).injective <| by
        show (E₂.totalCoords hA) ((E₂.totalCoords hA).symm _) = (E₂.totalCoords hA) (a • _)
        rw [AddEquiv.apply_symm_apply, totalCoords_smul, map_mul, totalCoords_smul,
          AddEquiv.apply_symm_apply]
        exact congrArg (· * _) (congrArg (fun G : A ⟶ E₂.total => G.hom.toAlgHom a) hF) }
  map_mem hx := F.hom.map_mem hx
  map_d x := (E₂.totalCoords hA).injective <| by
    show (E₂.totalCoords hA) ((E₂.totalCoords hA).symm _) =
      (E₂.totalCoords hA) ((E₂.totalModule hA).toDGModule.d ((E₂.totalCoords hA).symm _))
    refine ((E₂.totalCoords hA).apply_symm_apply _).trans ?_
    refine ((congrArg F.hom.toAlgHom (totalCoords_d E₁ hA x)).trans (F.hom.map_d _)).trans ?_
    exact ((totalCoords_d E₂ hA _).trans
      (congrArg E₂.total.obj.d ((E₂.totalCoords hA).apply_symm_apply _))).symm

/-- The map of cobase changes of a map of extensions under the base. -/
noncomputable def pushMap : (E₁.push φ).total ⟶ (E₂.push φ).total :=
  E₁.pushDesc φ (E₂.push φ).incl (F ≫ E₂.pushHom φ)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ E₂.pushHom φ) hF).trans (E₂.incl_pushHom φ)))

theorem incl_pushMap : (E₁.push φ).incl ≫ pushMap F hF φ = (E₂.push φ).incl :=
  E₁.incl_pushDesc φ _ _ _

theorem pushHom_pushMap : E₁.pushHom φ ≫ pushMap F hF φ = F ≫ E₂.pushHom φ :=
  E₁.pushHom_pushDesc φ _ _ _

/-- An element of the extension in the coordinates of the cobase change. -/
theorem pushCoords_toBaseChange (E : CellExtension A)
    (y : (E.totalModule hA).toDGModule.carrier) :
    E.pushCoords hA φ ((E.totalModule hA).toBaseChange φ.hom y) =
      (E.pushHom φ).hom.toAlgHom (E.totalCoords hA y) :=
  FreeExtension.ext fun e => (E.coeff_pushHom φ _ e).symm

/-- The base change of the map of modules is the map of cobase changes. -/
theorem pushCoords_baseChangeHom
    (x : ((E₁.totalModule hA).baseChange φ.hom).toDGModule.carrier) :
    E₂.pushCoords hA φ
        ((SemifreeModule.baseChangeHom φ.hom (moduleMap hA F hF)).toLinearMap x) =
      (pushMap F hF φ).hom.toAlgHom (E₁.pushCoords hA φ x) := by
  let M := E₁.totalModule hA
  let g := SemifreeModule.baseChangeHom φ.hom (moduleMap hA F hF)
  change (M.baseChange φ.hom).basis →₀ C.obj.carrier at x
  induction x using Finsupp.induction_linear with
  | zero =>
    refine (congrArg _ (map_zero g.toLinearMap)).trans ((map_zero _).trans ?_)
    exact ((congrArg _ (map_zero _)).trans (map_zero _)).symm
  | add x y hx hy =>
    refine (congrArg _ (map_add g.toLinearMap x y)).trans ((map_add _ _ _).trans ?_)
    refine (congrArg₂ (· + ·) hx hy).trans ?_
    exact ((congrArg _ (map_add _ x y)).trans (map_add _ _ _)).symm
  | single e c =>
    let y : (E₁.totalModule hA).toDGModule.carrier := (M.gen e).val
    have hs : (Finsupp.single e c : (M.baseChange φ.hom).basis →₀ C.obj.carrier) =
        c • M.toBaseChange φ.hom y := by
      refine Eq.trans ?_ (congrArg (c • ·) (SemifreeModule.toBaseChange_gen φ.hom e)).symm
      exact ((Finsupp.smul_single c e 1).trans (congrArg _ (mul_one c))).symm
    refine (congrArg (fun z => E₂.pushCoords hA φ (g.toLinearMap z)) hs).trans ?_
    refine (congrArg (E₂.pushCoords hA φ) ((g.toLinearMap.map_smul c _).trans
      (congrArg (c • ·) (SemifreeModule.baseChangeHom_toBaseChange φ.hom _ y)))).trans ?_
    refine ((E₂.pushCoords_smul hA φ c _).trans ?_).trans
      (congrArg (fun z => (pushMap F hF φ).hom.toAlgHom (E₁.pushCoords hA φ z)) hs).symm
    refine Eq.trans ?_ ((congrArg (pushMap F hF φ).hom.toAlgHom (E₁.pushCoords_smul hA φ c _)).trans
      (map_mul _ _ _)).symm
    refine congrArg₂ (· * ·)
      (congrArg (fun G : C ⟶ (E₂.push φ).total => G.hom.toAlgHom c) (incl_pushMap F hF φ)).symm ?_
    refine (pushCoords_toBaseChange hA φ E₂ _).trans ?_
    refine Eq.trans ?_ (congrArg (pushMap F hF φ).hom.toAlgHom
      (pushCoords_toBaseChange hA φ E₁ y)).symm
    exact (congrArg (fun G : E₁.total ⟶ (E₂.push φ).total =>
      G.hom.toAlgHom (E₁.totalCoords hA y)) (pushHom_pushMap F hF φ)).symm

include hA in
/-- If the base change of the map of modules is a quasi-isomorphism, the map of cobase changes is
bijective on homology. -/
theorem bijective_homologyModuleMap_pushMap_of_quasiIso
    (h : DGModule.quasiIsomorphisms C.obj
      (SemifreeModule.baseChangeHom φ.hom (moduleMap hA F hF))) (n : ℤ) :
    Function.Bijective (homologyModuleMap (pushMap F hF φ) n) := by
  let g := SemifreeModule.baseChangeHom φ.hom (moduleMap hA F hF)
  have hcyc : ∀ {z : ((E₁.totalModule hA).baseChange φ.hom).toDGModule.carrier},
      z ∈ ((E₁.totalModule hA).baseChange φ.hom).toDGModule.cycles n →
        E₁.pushCoords hA φ z ∈ homogeneousCycles (E₁.push φ).total n := fun {z} hz =>
    map_mem_homogeneousCycles (E₁.pushCoords hA φ) (E₁.pushCoords_mem hA φ)
      (E₁.pushCoords_d hA φ) ⟨z, hz⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun c => ?_⟩
  · obtain ⟨⟨p, hp⟩, rfl⟩ := toHomologyModule_surjective n c
    rw [homologyModuleMap_toHomologyModule, toHomologyModule_eq_zero_iff] at hc
    obtain ⟨x, rfl⟩ := (E₁.pushCoords hA φ).surjective p
    have hx : x ∈ ((E₁.totalModule hA).baseChange φ.hom).toDGModule.cycles n :=
      ⟨(E₁.pushCoords_mem hA φ n x).1 hp.1, (E₁.pushCoords hA φ).injective
        ((E₁.pushCoords_d hA φ x).trans (hp.2.trans (map_zero _).symm))⟩
    obtain ⟨w, hw, hdw⟩ := hc
    obtain ⟨w, rfl⟩ := (E₂.pushCoords hA φ).surjective w
    obtain ⟨v, hv, hdv⟩ := (h n).2 x hx ⟨w, (E₂.pushCoords_mem hA φ _ w).1 hw,
      (E₂.pushCoords hA φ).injective ((E₂.pushCoords_d hA φ w).trans
        (hdw.trans (pushCoords_baseChangeHom hA F hF φ x).symm))⟩
    exact (toHomologyModule_eq_zero_iff _).2 ⟨E₁.pushCoords hA φ v,
      (E₁.pushCoords_mem hA φ _ v).2 hv, (E₁.pushCoords_d hA φ v).symm.trans (congrArg _ hdv)⟩
  · obtain ⟨⟨p, hp⟩, rfl⟩ := toHomologyModule_surjective n c
    obtain ⟨y, rfl⟩ := (E₂.pushCoords hA φ).surjective p
    obtain ⟨x, hx, w, hw, hdw⟩ := (h n).1 y ⟨(E₂.pushCoords_mem hA φ n y).1 hp.1,
      (E₂.pushCoords hA φ).injective
        ((E₂.pushCoords_d hA φ y).trans (hp.2.trans (map_zero _).symm))⟩
    refine ⟨toHomologyModule (E₁.push φ).total n ⟨_, hcyc hx⟩, ?_⟩
    rw [homologyModuleMap_toHomologyModule, ← sub_eq_zero, ← map_sub, toHomologyModule_eq_zero_iff]
    refine ⟨E₂.pushCoords hA φ w, (E₂.pushCoords_mem hA φ _ w).2 hw, ?_⟩
    refine (E₂.pushCoords_d hA φ w).symm.trans ((congrArg _ hdw).trans ((map_sub _ _ _).trans ?_))
    exact congrArg (· - _) (pushCoords_baseChangeHom hA F hF φ x)

variable {I : Ideal (zeroCycles A)} (h : zeroCycles A)

include hF in
/-- **A comparison with the quotient by a smaller ideal is torsion.** -/
theorem isTorsionAt_cone_moduleMap (hdisc : ∀ q : ℤ, q ≠ 0 →
      homogeneousCycles A q ≤ homogeneousBoundaries A q)
    (h₁ : IsHomologyQuotient E₁.incl I)
    (h₂ : ∀ q : ℤ, q ≠ 0 → homogeneousCycles E₂.total q ≤ homogeneousBoundaries E₂.total q)
    (hsurj : ∀ x ∈ homogeneousCycles E₂.total 0, ∃ z : zeroCycles A,
      x - E₂.incl.hom.toAlgHom z.1 ∈ homogeneousBoundaries E₂.total 0)
    (hker : ∀ z : zeroCycles A, E₂.incl.hom.toAlgHom z.1 ∈ homogeneousBoundaries E₂.total 0 →
      h * z ∈ I ⊔ zeroBoundaries A) :
    (SemifreeModule.cone (moduleMap hA F hF)).toDGModule.IsTorsionAt h.1 := by
  let M₁ := E₁.totalModule hA
  let M₂ := E₂.totalModule hA
  let g := moduleMap hA F hF
  let T₁ := E₁.totalCoords hA
  let T₂ := E₂.totalCoords hA
  -- `h` annihilates the homology of the source modulo that of the target
  have hFz : ∀ a : A.obj.carrier, F.hom.toAlgHom (E₁.incl.hom.toAlgHom a) =
      E₂.incl.hom.toAlgHom a := fun a => congrArg (fun G : A ⟶ E₂.total => G.hom.toAlgHom a) hF
  have hstep : ∀ q : ℤ, ∀ x ∈ homogeneousCycles E₁.total q,
      F.hom.toAlgHom x ∈ homogeneousBoundaries E₂.total q →
        E₁.incl.hom.toAlgHom h.1 * x ∈ homogeneousBoundaries E₁.total q := by
    intro q x hx hFx
    obtain ⟨z, hz, w, hw, hdw⟩ := h₁.surjective q x hx
    have hz' : E₁.incl.hom.toAlgHom (h.1 * z) ∈ homogeneousBoundaries E₁.total q := by
      have hhz : h.1 * z ∈ homogeneousCycles A q := by
        have := mul_zeroCycle_mem_cycles hz h
        rwa [← CommDGAlgCat.mul_comm_of_deg_zero h.2.1 z] at this
      rw [h₁.mem_boundaries_iff q _ hhz]
      by_cases hq : q = 0
      · subst hq
        refine (mem_relationCycles_zero_iff I (h * ⟨z, hz.1, hz.2⟩)).2 (hker _ ?_)
        have := sub_mem hFx (⟨F.hom.toAlgHom w, F.hom.map_mem hw, (F.hom.map_d w).symm⟩ :
          F.hom.toAlgHom (E₁.total.obj.d w) ∈ homogeneousBoundaries E₂.total 0)
        rwa [hdw, map_sub, sub_sub_cancel, hFz] at this
      · exact boundaries_le_relationCycles I q (hdisc q hq hhz)
    have hhx : E₁.incl.hom.toAlgHom h.1 * (x - E₁.incl.hom.toAlgHom z) ∈
        homogeneousBoundaries E₁.total q := by
      rw [CommDGAlgCat.mul_comm_of_deg_zero (E₁.incl.hom.map_mem h.2.1)]
      exact mul_zeroCycle_mem_boundaries ⟨w, hw, hdw⟩ (zeroCyclesMap E₁.incl h)
    have := add_mem hhx hz'
    rwa [map_mul, mul_sub, sub_add_cancel] at this
  have hsurj' : ∀ q : ℤ, ∀ c ∈ homogeneousCycles E₂.total q, ∃ m ∈ homogeneousCycles E₁.total q,
      F.hom.toAlgHom m - c ∈ homogeneousBoundaries E₂.total q := by
    intro q c hc
    by_cases hq : q = 0
    · subst hq
      obtain ⟨z, hz⟩ := hsurj c hc
      exact ⟨E₁.incl.hom.toAlgHom z.1, map_mem_cycles E₁.incl z.2,
        by rw [hFz, ← neg_sub]; exact neg_mem hz⟩
    · exact ⟨0, zero_mem _, by rw [map_zero, zero_sub]; exact neg_mem (h₂ q hq hc)⟩
  intro n z hz
  obtain ⟨y, hy, x, hx, rfl⟩ := SemifreeModule.exists_eq_conePair g hz.1
  have hd := ((SemifreeModule.extendD_conePair g y x).symm.trans hz.2).trans
    SemifreeModule.conePair_zero.symm
  obtain ⟨e₁, e₂⟩ := SemifreeModule.conePair_injective hd
  have hdy : E₂.total.obj.d (T₂ y) = -F.hom.toAlgHom (T₁ x) :=
    (E₂.totalCoords_d hA y).symm.trans (eq_neg_of_add_eq_zero_left e₁)
  have hdx : E₁.total.obj.d (T₁ x) = 0 :=
    (E₁.totalCoords_d hA x).symm.trans (neg_eq_zero.1 e₂)
  have hxF : F.hom.toAlgHom (T₁ x) ∈ homogeneousBoundaries E₂.total (n - 1) := by
    refine ⟨-T₂ y, ?_, by rw [map_neg, hdy, neg_neg]⟩
    rw [sub_add_cancel]
    exact neg_mem (show T₂ y ∈ E₂.total.obj.deg n from hy)
  obtain ⟨p, hp, hdp⟩ := hstep (n - 1) (T₁ x) ⟨hx, hdx⟩ hxF
  rw [sub_add_cancel] at hp
  have hc : E₂.incl.hom.toAlgHom h.1 * T₂ y + F.hom.toAlgHom p ∈
      homogeneousCycles E₂.total n := by
    refine ⟨add_mem ?_ (F.hom.map_mem hp), ?_⟩
    · have := SetLike.mul_mem_graded (E₂.incl.hom.map_mem h.2.1)
        (show T₂ y ∈ E₂.total.obj.deg n from hy)
      rwa [zero_add] at this
    · show E₂.total.obj.d _ = 0
      rw [map_add, E₂.total.obj.d_mul _ (E₂.incl.hom.map_mem h.2.1), ← E₂.incl.hom.map_d, h.2.2,
        map_zero, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul, hdy,
        ← F.hom.map_d, hdp, map_mul, hFz, mul_neg, neg_add_cancel]
  obtain ⟨m, hm, w, hw, hdw⟩ := hsurj' n _ hc
  refine ⟨1, ?_⟩
  rw [pow_one]
  let w' : M₂.basis →₀ A.obj.carrier := T₂.symm (-w)
  let v' : M₁.basis →₀ A.obj.carrier := T₁.symm (m - p)
  refine DGModule.mem_boundaries.2 ⟨SemifreeModule.conePair w' v',
    SemifreeModule.conePair_mem g (neg_mem hw) ?_, ?_⟩
  · rw [add_sub_cancel_right]
    exact sub_mem hm.1 hp
  refine (SemifreeModule.extendD_conePair g w' v').trans ?_
  refine Eq.trans (congrArg₂ SemifreeModule.conePair (x' := h.1 • y) (y' := h.1 • x) ?_ ?_) ?_
  · refine T₂.injective ?_
    refine (map_add T₂ _ _).trans ?_
    refine (congrArg₂ (· + ·) (E₂.totalCoords_d hA _)
      (rfl : T₂ (g.toLinearMap v') = F.hom.toAlgHom (m - p))).trans ?_
    refine Eq.trans ?_ (E₂.totalCoords_smul hA h.1 y).symm
    show E₂.total.obj.d (-w) + F.hom.toAlgHom (m - p) = _
    rw [map_neg, hdw, map_sub]
    abel
  · refine T₁.injective ((map_neg T₁ _).trans ?_)
    refine (congrArg Neg.neg (E₁.totalCoords_d hA v')).trans ?_
    refine Eq.trans ?_ (E₁.totalCoords_smul hA h.1 x).symm
    show -E₁.total.obj.d (m - p) = _
    rw [map_sub, show E₁.total.obj.d m = 0 from hm.2, zero_sub, neg_neg, hdp]
  · refine Finsupp.ext fun s => ?_
    rcases s with j | i
    · rw [SemifreeModule.conePair_inl]
      exact (congrArg (h.1 * ·) (SemifreeModule.conePair_inl y x j)).symm
    · rw [SemifreeModule.conePair_inr]
      refine Eq.trans ?_ (congrArg (h.1 * ·) (SemifreeModule.conePair_inr y x i)).symm
      rw [Finsupp.smul_apply, smul_eq_mul, Twist.twist_mul, Twist.twist_apply h.2.1,
        Int.negOnePow_zero, Units.val_one, one_smul]

/-- **The comparison after cobase change.** -/
theorem bijective_homologyModuleMap_pushMap (hdisc : ∀ q : ℤ, q ≠ 0 →
      homogeneousCycles A q ≤ homogeneousBoundaries A q)
    (h₁ : IsHomologyQuotient E₁.incl I)
    (h₂ : ∀ q : ℤ, q ≠ 0 → homogeneousCycles E₂.total q ≤ homogeneousBoundaries E₂.total q)
    (hsurj : ∀ x ∈ homogeneousCycles E₂.total 0, ∃ z : zeroCycles A,
      x - E₂.incl.hom.toAlgHom z.1 ∈ homogeneousBoundaries E₂.total 0)
    (hker : ∀ z : zeroCycles A, E₂.incl.hom.toAlgHom z.1 ∈ homogeneousBoundaries E₂.total 0 →
      h * z ∈ I ⊔ zeroBoundaries A)
    (hone : zeroHomologyMap φ (CommDGAlgCat.toZeroHomology A h) = 1)
    (hA : ∀ m : ℤ, m < 0 → ∀ a ∈ A.obj.deg m, a = 0) (n : ℤ) :
    Function.Bijective (homologyModuleMap (pushMap F hF φ) n) := by
  refine bijective_homologyModuleMap_pushMap_of_quasiIso hA F hF φ ?_ n
  have ht := isTorsionAt_baseChange φ h
    (isTorsionAt_cone_moduleMap hA F hF h hdisc h₁ h₂ hsurj hker)
  have hac := DGModule.isAcyclic_of_span_eq_top (f := fun _ : Unit => zeroCyclesMap φ h)
    (by rw [Set.range_const, ← zeroHomologyMap_toZeroHomology, hone, Ideal.span_singleton_one])
    fun _ => ht
  exact SemifreeModule.quasiIsomorphisms_of_coneDifferential_eq (moduleMap hA F hF) φ.hom _
    (SemifreeModule.coneDifferential_baseChangeHom _ φ.hom) fun m _ hz => hac m hz

end DerivedGeometry.CellExtension
