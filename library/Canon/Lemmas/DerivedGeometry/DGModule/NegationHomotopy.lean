import Canon.Lemmas.DerivedGeometry.DGModule.Cone
import Canon.Lemmas.DerivedGeometry.DGModule.NegationEdge

/-!
# Negation up to a chain homotopy

The edge of a chain endomorphism `f` of a semifree module is homotopic to negation exactly when
`f + id` is the boundary of a map of degree one.  On the cone of an identity this holds for the
identity, which is not negation.

## Main results

* `DerivedGeometry.isNegationEdge_chainMapEdge_iff`;
* `DerivedGeometry.exists_isNegationEdge_ne_negEdge`.
-/

universe u v

open CategoryTheory Simplicial Opposite InfinityCat SSet DerivedGeometry.DGModule

noncomputable section

namespace DerivedGeometry

namespace SemifreeModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} (M : SemifreeModule A)

/-- The cone of an identity is contractible: a generator of the first copy goes to the shifted
one. -/
theorem exists_homD_cone_id :
    ∃ h ∈ gradedHom (cone (𝟙 M.toDGModule)).toDGModule (cone (𝟙 M.toDGModule)).toDGModule 1,
      homD _ _ 1 h = AddMonoidHom.id (cone (𝟙 M.toDGModule)).toDGModule.carrier := by
  let C := cone (𝟙 M.toDGModule)
  let v : C.basis → C.toDGModule.carrier := fun p =>
    Sum.elim (fun j => (C.gen (Sum.inr j)).val) (fun _ => 0) (show M.basis ⊕ M.basis from p)
  have hv : ∀ i : C.basis, v i ∈ C.toDGModule.deg (C.degree i + 1) := by
    rintro (j | i)
    · exact C.gen_mem (Sum.inr j : M.basis ⊕ M.basis)
    · exact zero_mem _
  have hH := gradedExtend_mem (M := C) (N := C.toDGModule) (n := 1) hv
  have hid : AddMonoidHom.id C.toDGModule.carrier ∈ gradedHom C.toDGModule C.toDGModule 0 :=
    ⟨fun hx => by rwa [add_zero], fun _ _ => by simp⟩
  refine ⟨_, hH, AddMonoidHom.ext fun x => apply_eq_of_support (M := C) (N := C.toDGModule) (n := 0)
    (by simpa using homD_mem _ _ hH) hid x fun i _ => ?_⟩
  refine (homD_apply C.toDGModule C.toDGModule 1 _ _).trans ?_
  rw [gradedExtend_gen, C.d_gen, Int.negOnePow_one, Units.val_neg, Units.val_one,
    neg_smul, one_smul, sub_neg_eq_add]
  have hl (y : M.basis →₀ A.carrier) : C.gradedExtend C.toDGModule 1 v
      (show C.basis →₀ A.carrier from y.mapDomain Sum.inl) = coneShift (N := M) y := by
    induction y using Finsupp.induction_linear with
    | zero => exact (congrArg _ Finsupp.mapDomain_zero).trans ((map_zero _).trans (map_zero _).symm)
    | add x y hx hy =>
      refine (congrArg _ Finsupp.mapDomain_add).trans ((map_add _ _ _).trans ?_)
      exact (congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm
    | single i a =>
      refine (congrArg _ Finsupp.mapDomain_single).trans ((C.gradedExtend_single v _ a).trans ?_)
      refine Eq.trans ?_ (coneShift_single i a).symm
      refine (Finsupp.smul_single _ _ _).trans ?_
      rw [smul_eq_mul, mul_one, Twist.twist_eq_twistPow]
      rfl
  have hr (y : M.basis →₀ A.carrier) : C.gradedExtend C.toDGModule 1 v
      (show C.basis →₀ A.carrier from coneShift (N := M) y) = 0 := by
    induction y using Finsupp.induction_linear with
    | zero => exact (congrArg _ (map_zero _)).trans (map_zero _)
    | add x y hx hy =>
      refine (congrArg _ (map_add _ x y)).trans ((map_add _ _ _).trans ?_)
      exact (congrArg₂ (· + ·) hx hy).trans (add_zero _)
    | single i a =>
      refine (congrArg _ (coneShift_single i a)).trans ((C.gradedExtend_single v _ _).trans ?_)
      exact smul_zero _
  have hd (i : M.basis) : C.differential (.inr i : M.basis ⊕ M.basis) =
      Finsupp.single (Sum.inl i) 1 - coneShift (N := M) (M.differential i) :=
    congrArg (· - _) Finsupp.mapDomain_single
  rcases i with j | i
  · refine (congrArg₂ (· + ·) ((C.d_gen _).trans (hd j)) (hl (M.differential j))).trans ?_
    exact sub_add_cancel _ _
  · refine (congrArg₂ (· + ·) (map_zero _) ((congrArg _ (hd i)).trans (map_sub _ _ _))).trans ?_
    refine (zero_add _).trans ((congrArg₂ (· - ·)
      (C.gradedExtend_gen v (.inl i : M.basis ⊕ M.basis)) (hr (M.differential i))).trans ?_)
    exact sub_zero _

end SemifreeModule

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {P : SemifreeModule R.1.obj}

/-- The edge of a chain endomorphism `f` is homotopic to negation exactly when `f + id` is the
boundary of a map of degree one. -/
theorem isNegationEdge_chainMapEdge_iff (f : homCycles P.toDGModule P.toDGModule 0) :
    Prestack.IsNegationEdge (algebraVertex R) (moduleObject R P).1.1
        (chainMapEdge (R := R) f).edge.1.1 ↔
      ∃ h ∈ gradedHom P.toDGModule P.toDGModule 1,
        homD P.toDGModule P.toDGModule 1 h = f.1 + AddMonoidHom.id P.toDGModule.carrier := by
  rw [isNegationEdge_iff_homMk, homMk_chainMapEdge_eq_iff, ← sub_eq_zero]
  refine (homClass_eq_zero_iff (f - negIdCycle P)).trans ?_
  have h : (f - negIdCycle P).1 = f.1 + AddMonoidHom.id P.toDGModule.carrier :=
    (sub_neg_eq_add _ _).trans rfl
  rw [h]
  rfl

omit [Algebra ℚ k] in
/-- Different chain maps have different edges. -/
theorem chainMapEdge_injective {Q : SemifreeModule R.1.obj} :
    Function.Injective fun f : homCycles P.toDGModule Q.toDGModule 0 =>
      (chainMapEdge (R := R) f).edge := by
  intro c c' h
  obtain ⟨f, rfl⟩ := exists_homCycleOfHom_eq c
  obtain ⟨g, rfl⟩ := exists_homCycleOfHom_eq c'
  have h' := congrArg ((moduleNerveIso R).inv.app (op ⦋1⦌))
    ((toModuleCategory_edge f).trans (h.trans (toModuleCategory_edge g).symm))
  have hi (z : (SimplicialNerve (semifreeModules R).Obj) _⦋1⦌) :
      (moduleNerveIso R).inv.app (op ⦋1⦌) ((toModuleCategory R).app (op ⦋1⦌) z) = z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (moduleNerveIso R).hom_inv_id (op ⦋1⦌)) z
  rw [hi, hi] at h'
  exact congrArg homCycleOfHom ((moduleHom_bijective (R := R) _ _).1
    (mk₁_injective (CoherentNerve.ofNerve_app_injective _ _ h')))

/-- **Negation up to homotopy is more than negation.** The identity of the cone of an identity is
homotopic to negation and differs from it. -/
theorem exists_isNegationEdge_ne_negEdge (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    [Nontrivial R.1.obj.carrier] :
    ∃ v : (moduleFamily k) _⦋0⦌,
      Prestack.IsNegationEdge (algebraVertex R) v ((moduleFamily k).σ 0 v) ∧
        (moduleFamily k).σ 0 v ≠ SemifreeTuple.negEdge (v.obj ⟨⟨0⟩⟩) := by
  let C := SemifreeModule.cone (𝟙 (SemifreeModule.unit R.1.obj).toDGModule)
  obtain ⟨h, hh, hid⟩ := SemifreeModule.exists_homD_cone_id (SemifreeModule.unit R.1.obj)
  have he : (chainMapEdge (R := R) (homCycleOfHom (𝟙 C.toDGModule))).edge.1.1 =
      (moduleFamily k).σ 0 (moduleObject R C).1.1 :=
    congrArg (fun z => z.1.1) (chainMapEdge_id R C)
  refine ⟨(moduleObject R C).1.1, he ▸ (isNegationEdge_chainMapEdge_iff _).2
    ⟨h + h, add_mem hh hh, (map_add _ h h).trans (congrArg₂ (· + ·) hid hid)⟩, fun hn => ?_⟩
  have hc := chainMapEdge_injective (R := R) (Subtype.ext (Subtype.ext
    (he.trans (hn.trans (negEdge_eq_chainMapEdge R C)))))
  let x : PUnit.{u + 1} ⊕ PUnit.{u + 1} →₀ R.1.obj.carrier := Finsupp.single (.inl .unit) 1
  have hx : x = -x := congrArg (fun f => f.1 (show C.toDGModule.carrier from x)) hc
  have h1 : (1 : R.1.obj.carrier) = -1 := by
    simpa [x] using congrArg (fun y => y (Sum.inl PUnit.unit)) hx
  let _ : Algebra ℚ R.1.obj.carrier := Algebra.compHom _ (algebraMap ℚ k)
  have h2 : IsUnit (2 : R.1.obj.carrier) := by
    simpa only [map_ofNat] using
      (isUnit_iff_ne_zero.2 (two_ne_zero (α := ℚ))).map (algebraMap ℚ R.1.obj.carrier)
  exact h2.ne_zero (one_add_one_eq_two.symm.trans (eq_neg_iff_add_eq_zero.1 h1))

end DerivedGeometry

end
