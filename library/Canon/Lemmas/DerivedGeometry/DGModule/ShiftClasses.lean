import Canon.Lemmas.DerivedGeometry.DGModule.ShiftDetection
import Canon.Lemmas.InfinityCat.LeftClasses.Family

/-!
# Classes out of a shift of the algebra

A map out of a shift of the algebra is, up to homotopy, a homology class of its target.  In the
homotopy category of modules the shifts therefore meet only finitely many summands of a coproduct,
a cycle of a direct sum having finite support, and lift along every map whose cone kills them, a
boundary of the cone being a boundary plus the image of a cycle.

## Main results

* `DerivedGeometry.meetsFinitely_shift_unit`, `DerivedGeometry.liftsAlong_shift_unit`.
-/

universe u

open CategoryTheory Limits InfinityCat DerivedGeometry.DGModule

noncomputable section

namespace DerivedGeometry

namespace SemifreeModule

section Chain

variable {k : Type u} [CommRing k] {A : DGAlgCat.{u} k} {M N : SemifreeModule A}

/-- A map followed by the inclusion in its cone is null homotopic. -/
theorem homClass_comp_coneIncl_eq_zero (f : M.toDGModule ⟶ N.toDGModule) :
    homClass (homCycleOfHom (f ≫ coneIncl f)) = 0 := by
  let v : M.basis → (cone f).toDGModule.carrier := fun i =>
    ((cone f).gen (Sum.inr i : N.basis ⊕ M.basis)).val
  have hH := gradedExtend_mem (M := M) (N := (cone f).toDGModule) (n := (1 : ℤ)) (v := v)
    fun i => (cone f).gen_mem (Sum.inr i : N.basis ⊕ M.basis)
  refine (homClass_eq_zero_iff _).2 ⟨_, hH, AddMonoidHom.ext fun x =>
    apply_eq_of_support (homD_one_mem_homCycles hH).1 (homCycleOfHom _).2.1 x fun i _ => ?_⟩
  have hv : M.gradedExtend (cone f).toDGModule 1 v (M.differential i) =
      coneShift (N := N) (M.differential i) := by
    refine Eq.trans ?_ (extend_gen_comp (M := M) (M' := cone f) Sum.inr
        ((M.differential i).mapRange (Twist.twist A) (map_zero _)))
    exact congrArg (Finsupp.linearCombination A.carrier v)
      (Finsupp.ext fun j => (Twist.twist_eq_twistPow (M.differential i j)).symm)
  rw [homD_apply, gradedExtend_gen, M.d_gen, Int.negOnePow_one, Units.val_neg, Units.val_one,
    neg_smul, one_smul, sub_neg_eq_add]
  refine (congrArg₂ (· + ·) ((cone f).d_gen (Sum.inr i : N.basis ⊕ M.basis)) hv).trans ?_
  exact (sub_add_cancel _ _).trans (mapBasis_apply (M := N) (M' := cone f) Sum.inl (fun _ => rfl)
    (fun _ => rfl) (f.toLinearMap (M.gen i).val)).symm

/-- A cycle of the target that is a boundary in the cone is the image of a cycle up to a
boundary. -/
theorem exists_cycle_of_coneIncl_mem_boundaries (f : M.toDGModule ⟶ N.toDGModule) {m : ℤ}
    {z : N.toDGModule.carrier}
    (h : (coneIncl f).toLinearMap z ∈ (cone f).toDGModule.boundaries m) :
    ∃ a ∈ M.toDGModule.cycles m, f.toLinearMap a - z ∈ N.toDGModule.boundaries m := by
  suffices ∀ z : N.basis →₀ A.carrier,
      (coneIncl f).toLinearMap z ∈ (cone f).toDGModule.boundaries m →
      ∃ a ∈ M.toDGModule.cycles m, combMap f a - z ∈ N.toDGModule.boundaries m from this z h
  clear h z
  intro z h
  obtain ⟨(w : N.basis ⊕ M.basis →₀ A.carrier), hw, hwz⟩ := h
  let b : N.basis →₀ A.carrier := Finsupp.comapDomain Sum.inl w Sum.inl_injective.injOn
  let c : M.basis →₀ A.carrier := Finsupp.comapDomain Sum.inr w Sum.inr_injective.injOn
  let a : M.basis →₀ A.carrier := c.mapRange (Twist.twist A) (map_zero _)
  have htt : ∀ x, Twist.twist A (Twist.twist A x) = x := fun x => by
    rw [Twist.twist_eq_twistPow, Twist.twist_eq_twistPow, Twist.twistPow_twistPow_self]
  have hwb : w = Finsupp.mapDomain Sum.inl b + coneShift a := by
    ext (j | i)
    · rw [Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inl_injective, coneShift,
        AddMonoidHom.comp_apply, Finsupp.mapDomain.addMonoidHom_apply,
        Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
      rfl
    · rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add, coneShift,
        AddMonoidHom.comp_apply, Finsupp.mapDomain.addMonoidHom_apply,
        Finsupp.mapDomain_apply Sum.inr_injective]
      exact (htt _).symm
  have hd : (Finsupp.mapDomain Sum.inl (extendD A N.differential b) +
      (Finsupp.mapDomain Sum.inl (combMap f a) - coneShift (extendD A M.differential a)) :
        N.basis ⊕ M.basis →₀ A.carrier) = Finsupp.mapDomain Sum.inl z := by
    rw [← extendD_coneShift f a, ← extendD_mapDomain (A := A) Sum.inl N.differential
      (coneDifferential f) (fun _ => rfl) b, ← map_add, ← hwb]
    exact hwz.trans (mapBasis_apply (M := N) (M' := cone f) Sum.inl (fun _ => rfl)
      (fun _ => rfl) z)
  have ha : a ∈ M.degSubgroup m := fun i => by
    have hi := hw (Sum.inr i : N.basis ⊕ M.basis)
    change w (Sum.inr i) ∈ A.deg (m + 1 - (M.degree i + 1)) at hi
    rw [show m + 1 - (M.degree i + 1) = m - M.degree i by ring] at hi
    exact Twist.twist_mem hi
  refine ⟨a, ⟨ha, Finsupp.ext fun i => ?_⟩, ⟨-b, neg_mem fun j => ?_, ?_⟩⟩
  · have e := DFunLike.congr_fun hd (Sum.inr i)
    rw [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
      Finsupp.mapDomain_of_notMem_range _ _ (by simp),
      Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add, zero_sub, neg_eq_zero, coneShift,
      AddMonoidHom.comp_apply, Finsupp.mapDomain.addMonoidHom_apply,
      Finsupp.mapDomain_apply Sum.inr_injective] at e
    exact (htt _).symm.trans ((congrArg (Twist.twist A) e).trans (map_zero _))
  · exact hw (Sum.inl j : N.basis ⊕ M.basis)
  · refine (map_neg _ _).trans (Finsupp.ext fun j => ?_)
    have e := DFunLike.congr_fun hd (Sum.inl j)
    rw [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.mapDomain_apply Sum.inl_injective,
      Finsupp.mapDomain_apply Sum.inl_injective, Finsupp.mapDomain_apply Sum.inl_injective,
      coneShift, AddMonoidHom.comp_apply, Finsupp.mapDomain.addMonoidHom_apply,
      Finsupp.mapDomain_of_notMem_range _ _ (by simp), sub_zero] at e
    show -(extendD A N.differential b) j = combMap f a j - z j
    rw [← e]
    abel

/-- An element of a coproduct is fixed by a finite sum of projections to the summands. -/
theorem exists_sum_projection {J : Type u} (X : J → SemifreeModule A)
    (z : (sigma X).basis →₀ A.carrier) :
    ∃ (s : Finset J) (p : ∀ j, (sigma X).toDGModule ⟶ (X j).toDGModule),
      (∑ j ∈ s, p j ≫ sigmaIncl X j).toLinearMap z = z := by
  classical
  let p : ∀ j, (sigma X).toDGModule ⟶ (X j).toDGModule := fun j => sigmaDesc X fun t =>
    if h : t = j then eqToHom (congrArg (fun t => (X t).toDGModule) h) else 0
  let s : Finset J := z.support.image fun q : (Σ j, (X j).basis) => q.1
  refine ⟨s, p, ?_⟩
  have key : ∀ t ∈ s, sigmaIncl X t ≫ ∑ j ∈ s, p j ≫ sigmaIncl X j = sigmaIncl X t := by
    intro t ht
    rw [Preadditive.comp_sum, Finset.sum_eq_single_of_mem t ht]
    · rw [← Category.assoc, sigmaIncl_desc, dif_pos rfl, eqToHom_refl, Category.id_comp]
    · intro j _ hj
      rw [← Category.assoc, sigmaIncl_desc, dif_neg (Ne.symm hj), zero_comp]
  rw [(sigma X).apply_eq_extend, Finsupp.linearCombination_apply]
  conv_rhs => rw [← z.sum_single]
  refine Finsupp.sum_congr fun q hq => ?_
  have hgen : (sigma X).gen q = (sigma X).gen (show (sigma X).basis from ⟨q.1, q.2⟩) := rfl
  have e := congrArg (fun t => t.toLinearMap ((X q.1).gen q.2).val)
    (key q.1 (Finset.mem_image.2 ⟨q, hq, rfl⟩))
  simp only [DGModule.comp_apply, sigmaIncl_gen] at e
  rw [hgen, e]
  exact (Finsupp.smul_single (z q) q 1).trans (congrArg _ (mul_one (z q)))

end Chain

end SemifreeModule

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

section Classes

variable {P Q T : SemifreeModule R.1.obj}

/-- The class of a map of modules in the homotopy category of the modules. -/
abbrev moduleClass (g : P.toDGModule ⟶ Q.toDGModule) :
    LeftClass.hoObj (moduleObject R P) ⟶ LeftClass.hoObj (moduleObject R Q) :=
  SSet.Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) (homCycleOfHom g)).toTruncated

theorem moduleClass_comp (g : P.toDGModule ⟶ Q.toDGModule) (h : Q.toDGModule ⟶ T.toDGModule) :
    moduleClass g ≫ moduleClass h = moduleClass (g ≫ h) := by
  obtain ⟨t⟩ := nonempty_compStruct_chainMapEdge g h
  exact SSet.Truncated.HomotopyCategory.homMk_comp_homMk t.toTruncated

theorem exists_moduleClass_eq
    (y : LeftClass.hoObj (moduleObject R P) ⟶ LeftClass.hoObj (moduleObject R Q)) :
    ∃ g, moduleClass g = y := by
  obtain ⟨c, rfl⟩ := exists_homMk_chainMapEdge y
  obtain ⟨g, rfl⟩ := exists_homCycleOfHom_eq c
  exact ⟨g, rfl⟩

theorem exists_hoObj_moduleObject_eq
    (X : ((SSet.truncation 2).obj (moduleCategory R)).HomotopyCategory) :
    ∃ M : SemifreeModule R.1.obj, LeftClass.hoObj (moduleObject R M) = X := by
  obtain ⟨x, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective X
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
  exact ⟨M, rfl⟩

variable [HasZeroMorphisms ((SSet.truncation 2).obj (moduleCategory R)).HomotopyCategory]

/-- The class of the zero map is zero, as it factors through the module without generators. -/
theorem moduleClass_zero : moduleClass (0 : P.toDGModule ⟶ Q.toDGModule) = 0 := by
  let Z : SemifreeModule R.1.obj := SemifreeModule.free _ fun e : PEmpty.{u + 1} => e.elim
  have hZ : ∀ g : P.toDGModule ⟶ Z.toDGModule, g = 0 := fun g =>
    P.hom_ext fun _ => Finsupp.ext fun e : PEmpty.{u + 1} => e.elim
  have h₀ : (0 : LeftClass.hoObj (moduleObject R P) ⟶ LeftClass.hoObj (moduleObject R Z)) =
      moduleClass 0 := by
    obtain ⟨g, hg⟩ := exists_moduleClass_eq (P := P) (Q := Z) 0
    rw [← hg, hZ g]
  have h := congrArg (· ≫ moduleClass (0 : Z.toDGModule ⟶ Q.toDGModule)) h₀
  rw [zero_comp, moduleClass_comp, zero_comp] at h
  exact h.symm

variable [Algebra ℚ k] {n : ℤ}

/-- A class out of a shift of the algebra vanishes exactly when the value at the generator is a
boundary. -/
theorem moduleClass_eq_zero_iff
    (g : ((SemifreeModule.unit R.1.obj).shift n).toDGModule ⟶ Q.toDGModule) :
    moduleClass g = 0 ↔
      g.toLinearMap (((SemifreeModule.unit R.1.obj).shift n).gen PUnit.unit).val ∈
        Q.toDGModule.boundaries n := by
  rw [← moduleClass_zero, homMk_chainMapEdge_eq_iff,
    SemifreeModule.homClass_eq_iff_unitShift g 0 PUnit.unit, DGModule.zero_apply, sub_zero]

variable (R n)

/-- The shifts of the algebra meet finitely many summands of a coproduct. -/
theorem meetsFinitely_shift_unit :
    LeftClass.MeetsFinitely.{u}
      (LeftClass.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n))) := by
  classical
  intro J _ Y c hc α
  obtain ⟨pt, inj⟩ := c
  obtain ⟨P, rfl⟩ := exists_hoObj_moduleObject_eq pt
  let c : Cofan Y := ⟨LeftClass.hoObj (moduleObject R P), inj⟩
  choose M hM using fun s : Shrink.{u} J =>
    exists_hoObj_moduleObject_eq (Y ((equivShrink J).symm s))
  choose g hg using fun s : Shrink.{u} J => exists_moduleClass_eq (P := M s) (Q := P)
    (eqToHom (hM s) ≫ c.inj ((equivShrink J).symm s))
  let G := SemifreeModule.sigmaDesc M g
  let t : ∀ s, Y ((equivShrink J).symm s) ⟶
      LeftClass.hoObj (moduleObject R (SemifreeModule.sigma M)) :=
    fun s => eqToHom (hM s).symm ≫ moduleClass (SemifreeModule.sigmaIncl M s)
  let ψ : c.pt ⟶ LeftClass.hoObj (moduleObject R (SemifreeModule.sigma M)) :=
    Cofan.IsColimit.desc hc fun j =>
      eqToHom (congrArg Y ((equivShrink J).symm_apply_apply j).symm) ≫ t (equivShrink J j)
  have hψ : ψ ≫ moduleClass G = 𝟙 c.pt := by
    refine Cofan.IsColimit.hom_ext hc _ _ fun j => ?_
    obtain ⟨s, rfl⟩ := (equivShrink J).symm.surjective j
    have ht : ∀ s' (e : s' = s),
        eqToHom (congrArg (fun r => Y ((equivShrink J).symm r)) e.symm) ≫ t s' = t s := by
      rintro s' rfl
      exact Category.id_comp _
    have hfac : c.inj ((equivShrink J).symm s) ≫ ψ = t s :=
      (Cofan.IsColimit.fac hc _ _).trans (ht _ ((equivShrink J).apply_symm_apply s))
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ moduleClass G) hfac).trans ?_)).trans
      (Category.comp_id _).symm
    simp only [t, G, Category.assoc, moduleClass_comp, SemifreeModule.sigmaIncl_desc, hg,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl
  obtain ⟨a, ha⟩ := exists_moduleClass_eq (α ≫ ψ)
  obtain ⟨s, p, hsum⟩ := SemifreeModule.exists_sum_projection M
    (a.toLinearMap (((SemifreeModule.unit R.1.obj).shift n).gen PUnit.unit).val)
  refine ⟨s.image (equivShrink J).symm, fun Z h hh => ?_⟩
  obtain ⟨Q, rfl⟩ := exists_hoObj_moduleObject_eq Z
  obtain ⟨H, rfl⟩ := exists_moduleClass_eq h
  have hα : α = moduleClass a ≫ moduleClass G :=
    (Category.comp_id α).symm.trans ((congrArg (α ≫ ·) hψ.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ moduleClass G) ha.symm)))
  refine (congrArg (· ≫ moduleClass H) hα).trans ?_
  rw [moduleClass_comp, moduleClass_comp, moduleClass_eq_zero_iff]
  let ev : ((SemifreeModule.sigma M).toDGModule ⟶ Q.toDGModule) →+ Q.toDGModule.carrier :=
    AddMonoidHom.mk' (fun f => f.toLinearMap
      (a.toLinearMap (((SemifreeModule.unit R.1.obj).shift n).gen PUnit.unit).val)) fun _ _ => rfl
  have e : ev (G ≫ H) = ev (∑ j ∈ s, p j ≫ SemifreeModule.sigmaIncl M j ≫ G ≫ H) := by
    simp only [← Category.assoc, ← Preadditive.sum_comp]
    exact (congrArg (fun x => H.toLinearMap (G.toLinearMap x)) hsum).symm
  refine Eq.mpr (congrArg (· ∈ _) (e.trans (map_sum ev _ _))) (sum_mem fun j hj => ?_)
  have hz := hh _ (Finset.mem_image_of_mem _ hj)
  have hK : moduleClass (g j ≫ H) = 0 := by
    rw [← moduleClass_comp, hg, Category.assoc]
    exact (congrArg (_ ≫ ·) hz).trans comp_zero
  have hK' := (moduleClass_eq_zero_iff (a ≫ p j ≫ g j ≫ H)).1 (by
    rw [← moduleClass_comp, ← moduleClass_comp (p j), hK, comp_zero, comp_zero])
  rw [← SemifreeModule.sigmaIncl_desc M g j] at hK'
  exact hK'

/-- The shifts of the algebra lift along every map whose cokernels kill them. -/
theorem liftsAlong_shift_unit :
    LeftClass.LiftsAlong
      (LeftClass.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n))) := by
  intro A B g α h
  obtain ⟨M, rfl⟩ := exists_hoObj_moduleObject_eq A
  obtain ⟨N, rfl⟩ := exists_hoObj_moduleObject_eq B
  obtain ⟨f, rfl⟩ := exists_moduleClass_eq g
  obtain ⟨a, rfl⟩ := exists_moduleClass_eq α
  have hnull : moduleClass (f ≫ SemifreeModule.coneIncl f) = 0 := by
    rw [← moduleClass_zero, homMk_chainMapEdge_eq_iff,
      SemifreeModule.homClass_comp_coneIncl_eq_zero]
    exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl))
  have hkill := h _ (moduleClass (SemifreeModule.coneIncl f))
    ((moduleClass_comp _ _).trans hnull)
  rw [moduleClass_comp, moduleClass_eq_zero_iff] at hkill
  obtain ⟨x, hx, hxa⟩ := SemifreeModule.exists_cycle_of_coneIncl_mem_boundaries f hkill
  obtain ⟨b, hb⟩ := SemifreeModule.exists_hom_unitShift hx
  refine ⟨moduleClass b, ?_⟩
  rw [moduleClass_comp, homMk_chainMapEdge_eq_iff,
    SemifreeModule.homClass_eq_iff_unitShift (b ≫ f) a PUnit.unit, DGModule.comp_apply]
  exact Eq.mpr (congrArg (fun y => f.toLinearMap y - _ ∈ _) (hb PUnit.unit)) hxa

end Classes

end DerivedGeometry

end
