import Canon.Lemmas.ComplementaryLemmas.Hypercohomology.AffineOpen

/-!
# Cocycles of one-forms and closed global sections

Let `φ` be a quasi-isomorphism from the de Rham complex of a separated quasi-compact scheme to a
complex `I` of sheaves. A cocycle of one-forms and functions on the affine opens and a closed global
section of `I` of degree one correspond if they differ by sections of degree zero on the affine
opens.

## Main definitions

* `ComplementaryLemmas.Hypercohomology.correspondence`: the correspondence.

## Main results

* `ComplementaryLemmas.Hypercohomology.exists_of_cocycle`: every cocycle corresponds to a section.
* `ComplementaryLemmas.Hypercohomology.exists_of_section`: every closed section corresponds to a cocycle.
* `ComplementaryLemmas.Hypercohomology.mk_eq_zero_iff_of_mem`: coboundaries correspond to differentials.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry AbelianScheme
  KaehlerDifferential TopCat.SheafComplex

noncomputable section

namespace ComplementaryLemmas.Hypercohomology

open DeRham

attribute [local instance] sectionsAlgebra

variable {E : Type u} [Field E] {X : Over (Spec (.of E))} (K : Scheme.DeRhamComplex X.hom)
  (c : LinearMap.ker (differentialOne X fun U : X.left.affineOpens => U.1))

/-- The one-form of a cocycle on an affine open, as a section of the de Rham complex. -/
def cocycleForm (U : X.left.affineOpens) : sec (spaceComplex K) 1 U.1 :=
  (formEquiv K U).symm (c.1.1 U)

variable {K} in
theorem diff_cocycleForm (U : X.left.affineOpens) :
    diff (spaceComplex K) 1 2 U.1 (cocycleForm K c U) = 0 := by
  rw [diff_eq_zero_iff, cocycleForm, LinearEquiv.apply_symm_apply]
  exact cocycle_closed c.2 U

variable [X.left.IsSeparated]

/-- The function of a cocycle on the common part of two affine opens, as a section of the de Rham
complex. -/
def cocycleFunction (U V : X.left.affineOpens) : sec (spaceComplex K) 0 (U.1 ⊓ V.1) :=
  (functionEquiv K ⟨U.1 ⊓ V.1, U.2.inf V.2⟩).symm (c.1.2 U V)

variable {K}

theorem diff_cocycleFunction (U V : X.left.affineOpens) :
    diff (spaceComplex K) 0 1 _ (cocycleFunction K c U V) =
      res (spaceComplex K) inf_le_right (cocycleForm K c V) -
        res (spaceComplex K) inf_le_left (cocycleForm K c U) := by
  refine (formEquiv K ⟨U.1 ⊓ V.1, U.2.inf V.2⟩).injective ?_
  rw [formEquiv_diff, map_sub, formEquiv_res K (U := V), formEquiv_res K (U := U), cocycleFunction,
    cocycleForm, cocycleForm, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  exact (cocycle_forms c.2 U V).symm

theorem cocycleFunction_cocycle (U V W : X.left.affineOpens) :
    res (spaceComplex K) (inf_le_inf_right _ inf_le_right) (cocycleFunction K c V W) -
      res (spaceComplex K) (inf_le_inf_right _ inf_le_left) (cocycleFunction K c U W) +
        res (spaceComplex K) inf_le_left (cocycleFunction K c U V) =
          (0 : sec (spaceComplex K) 0 (U.1 ⊓ V.1 ⊓ W.1)) := by
  refine (functionEquiv K ⟨U.1 ⊓ V.1 ⊓ W.1, (U.2.inf V.2).inf W.2⟩).injective ?_
  rw [map_add, map_sub, functionEquiv_res K (U := ⟨V.1 ⊓ W.1, V.2.inf W.2⟩),
    functionEquiv_res K (U := ⟨U.1 ⊓ W.1, U.2.inf W.2⟩),
    functionEquiv_res K (U := ⟨U.1 ⊓ V.1, U.2.inf V.2⟩), cocycleFunction, cocycleFunction,
    cocycleFunction, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, map_zero]
  exact cocycle_functions (cechOne_eq_zero_of_mem_ker X _ c.2) U V W

variable {I : CochainComplex (TopCat.Sheaf (ModuleCat.{u} E) X.left.toTopCat) ℤ}
  (φ : spaceComplex K ⟶ I)

/-- The closed global sections `y` of degree one of `I` with the cocycles `c` of the Čech–de Rham
complex that they give: on each affine open `U` the section `y` is the sum of the one-form of `c`
and of the differential of a section `t_U`, and the functions of `c` are the differences of the
`t_U`. -/
def correspondence : Submodule E (LinearMap.ker (diff I 1 (1 + 1) ⊤) ×
    LinearMap.ker (differentialOne X fun U : X.left.affineOpens => U.1) ×
      ((U : X.left.affineOpens) → sec I 0 U.1)) where
  carrier := {x | (∀ U : X.left.affineOpens, res I le_top x.1.1 =
      sectionsHom φ 1 U.1 (cocycleForm K x.2.1 U) + diff I 0 1 U.1 (x.2.2 U)) ∧
    ∀ U V : X.left.affineOpens, sectionsHom φ 0 _ (cocycleFunction K x.2.1 U V) =
      res I inf_le_left (x.2.2 U) - res I inf_le_right (x.2.2 V)}
  add_mem' {x y} hx hy := by
    refine ⟨fun U => ?_, fun U V => ?_⟩
    · have h : cocycleForm K (x.2.1 + y.2.1) U = cocycleForm K x.2.1 U + cocycleForm K y.2.1 U :=
        map_add _ _ _
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, map_add, hx.1, hy.1,
        h]
      abel
    · have h : cocycleFunction K (x.2.1 + y.2.1) U V =
          cocycleFunction K x.2.1 U V + cocycleFunction K y.2.1 U V := map_add _ _ _
      simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, map_add, hx.2, hy.2, h]
      abel
  zero_mem' := by
    refine ⟨fun U => ?_, fun U V => ?_⟩
    · have h : cocycleForm K 0 U = 0 := map_zero _
      simp only [Prod.fst_zero, Prod.snd_zero, Submodule.coe_zero, Pi.zero_apply, map_zero, h,
        add_zero]
    · have h : cocycleFunction K 0 U V = 0 := map_zero _
      simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, map_zero, h, sub_zero]
  smul_mem' r x hx := by
    refine ⟨fun U => ?_, fun U V => ?_⟩
    · have h : cocycleForm K (r • x.2.1) U = r • cocycleForm K x.2.1 U :=
        map_smul (formEquiv K U).symm r (x.2.1.1.1 U)
      simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, Pi.smul_apply, map_smul, hx.1, h,
        smul_add]
    · have h : cocycleFunction K (r • x.2.1) U V = r • cocycleFunction K x.2.1 U V :=
        map_smul (functionEquiv K ⟨U.1 ⊓ V.1, U.2.inf V.2⟩).symm r (x.2.1.1.2 U V)
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, hx.2, h, smul_sub]

variable {φ} {c}

/-- A closed global one-form corresponds to its restrictions to the affine opens. -/
theorem mem_correspondence_of_global {y : LinearMap.ker (diff I 1 (1 + 1) ⊤)}
    {z : sec (spaceComplex K) 1 ⊤} (hy : sectionsHom φ 1 ⊤ z = y.1) (hc : c.1.2 = 0)
    (hz : ∀ U, cocycleForm K c U = res (spaceComplex K) le_top z) :
    (y, c, 0) ∈ correspondence φ := by
  constructor
  · intro U
    change res I le_top y.1 = sectionsHom φ 1 U.1 (cocycleForm K c U) + diff I 0 1 U.1 0
    rw [map_zero, add_zero, hz, ← hy, res_sectionsHom]
  · intro U V
    change sectionsHom φ 0 _ (cocycleFunction K c U V) = res I inf_le_left 0 - res I inf_le_right 0
    have h : cocycleFunction K c U V = 0 := by
      rw [cocycleFunction, hc]
      exact map_zero _
    rw [h, map_zero, map_zero, map_zero, sub_zero]

omit [X.left.IsSeparated] in
/-- The affine opens cover the scheme. -/
theorem top_le_iSup_affineOpens : (⊤ : X.left.Opens) ≤ ⨆ U : X.left.affineOpens, U.1 :=
  (iSup_affineOpens_eq_top X.left).ge

variable (c) in
/-- Every cocycle of the Čech–de Rham complex corresponds to a closed global section. -/
theorem exists_of_cocycle [CompactSpace X.left] [(I.X 0).IsFlasque] :
    ∃ y t, (y, c, t) ∈ correspondence φ := by
  obtain ⟨t, ht⟩ := exists_res_sub_res_eq (I := I) (i := 0)
    (c := fun U V => sectionsHom φ 0 _ (cocycleFunction K c U V)) fun U V W => by
      rw [res_sectionsHom, res_sectionsHom, res_sectionsHom, ← map_sub, ← map_add,
        cocycleFunction_cocycle, map_zero]
  obtain ⟨y, hy⟩ := exists_glue (F := I) (i := 1) (fun U : X.left.affineOpens => le_top)
    top_le_iSup_affineOpens
    (fun U => sectionsHom φ 1 U.1 (cocycleForm K c U) + diff I 0 1 U.1 (t U)) fun U V => by
      have h := congrArg (diff I 0 1 (U.1 ⊓ V.1)) (ht U V)
      rw [diff_sectionsHom, diff_cocycleFunction, map_sub, map_sub] at h
      rw [map_add, map_add, res_sectionsHom, res_sectionsHom, res_diff, res_diff]
      linear_combination (norm := module) h
  refine ⟨⟨y, ?_⟩, t, fun U => hy U, fun U V => (ht U V).symm⟩
  refine eq_of_cover (fun U : X.left.affineOpens => le_top) top_le_iSup_affineOpens fun U => ?_
  rw [map_zero, res_diff, hy, map_add, diff_diff, add_zero, diff_sectionsHom]
  exact (congrArg _ (diff_cocycleForm c U)).trans (map_zero _)

variable [QuasiIso φ] (hI : IsZero (I.X (-1)))

include hI

/-- Every closed global section of degree one corresponds to a cocycle of the Čech–de Rham
complex. -/
theorem exists_of_section (y : LinearMap.ker (diff I 1 (1 + 1) ⊤)) :
    ∃ c t, (y, c, t) ∈ correspondence φ := by
  have hy (U : X.left.affineOpens) : diff I 1 2 U.1 (res I le_top y.1) = 0 := by
    rw [← res_diff]
    exact (congrArg _ (LinearMap.mem_ker.1 y.2)).trans (map_zero _)
  choose w t hw ht using fun U => exists_eq_add (φ := φ) hI U (hy U)
  have (U V : X.left.affineOpens) := exists_function_eq (φ := φ) hI
    (w := res (spaceComplex K) (inf_le_right : U.1 ⊓ V.1 ≤ V.1) (w V) -
      res (spaceComplex K) inf_le_left (w U))
    (t := res I (inf_le_left : U.1 ⊓ V.1 ≤ U.1) (t U) - res I inf_le_right (t V))
    (by rw [map_sub, ← res_diff, ← res_diff, hw, hw, map_zero, map_zero, sub_zero])
    (by
      have h := congrArg (res I (inf_le_left : U.1 ⊓ V.1 ≤ U.1)) (ht U)
      have h' := congrArg (res I (inf_le_right : U.1 ⊓ V.1 ≤ V.1)) (ht V)
      rw [map_add, res_res, res_diff, res_sectionsHom] at h h'
      rw [map_sub, map_sub]
      linear_combination (norm := module) h' - h)
  choose f hf hf' using this
  let c : ((U : X.left.affineOpens) → Ω[Γ(X.left, U.1)⁄E]) ×
      ((U V : X.left.affineOpens) → Γ(X.left, U.1 ⊓ V.1)) :=
    (fun U => formEquiv K U (w U), fun U V => functionEquiv K ⟨U.1 ⊓ V.1, U.2.inf V.2⟩ (f U V))
  have hc : c ∈ LinearMap.ker (differentialOne X fun U : X.left.affineOpens => U.1) := by
    refine LinearMap.mem_ker.2 (Prod.ext (funext fun U => ?_) (Prod.ext (funext fun U =>
      funext fun V => ?_) (funext fun U => funext fun V => funext fun W => ?_)))
    · exact (diff_eq_zero_iff K (w U)).1 (hw U)
    · have h := congrArg (formEquiv K ⟨U.1 ⊓ V.1, U.2.inf V.2⟩) (hf U V)
      rw [formEquiv_diff, map_sub, formEquiv_res K (U := V), formEquiv_res K (U := U)] at h
      exact sub_eq_zero.2 h.symm
    · have h := eq_zero_of_sectionsHom_eq_zero (φ := φ) (neg_add_cancel 1) (zero_add 1)
        (isZero_spaceComplex K)
        (f := res (spaceComplex K) (inf_le_inf_right _ inf_le_right) (f V W) -
          res (spaceComplex K) (inf_le_inf_right _ inf_le_left) (f U W) +
            res (spaceComplex K) (inf_le_left : U.1 ⊓ V.1 ⊓ W.1 ≤ _) (f U V))
        (by
          rw [map_add, map_sub, ← res_diff, ← res_diff, ← res_diff, hf, hf, hf]
          simp only [map_sub, res_res]
          abel)
        (by
          rw [map_add, map_sub, ← res_sectionsHom, ← res_sectionsHom, ← res_sectionsHom, hf', hf',
            hf']
          simp only [map_sub, res_res]
          abel)
      replace h := congrArg (functionEquiv K ⟨U.1 ⊓ V.1 ⊓ W.1, (U.2.inf V.2).inf W.2⟩) h
      rw [map_add, map_sub, functionEquiv_res K (U := ⟨V.1 ⊓ W.1, V.2.inf W.2⟩),
        functionEquiv_res K (U := ⟨U.1 ⊓ W.1, U.2.inf W.2⟩),
        functionEquiv_res K (U := ⟨U.1 ⊓ V.1, U.2.inf V.2⟩), map_zero] at h
      exact h
  refine ⟨⟨c, hc⟩, t, fun U => ?_, fun U V => ?_⟩
  · rw [ht U]
    congr 2
    exact ((formEquiv K U).symm_apply_apply _).symm
  · rw [← hf' U V]
    congr 1
    exact (functionEquiv K _).symm_apply_apply _

/-- A closed global section of degree one is a differential if and only if the cocycle that
corresponds to it is a coboundary. -/
theorem mk_eq_zero_iff_of_mem {x} (hx : x ∈ correspondence φ) :
    CohomologyOne.mk X _ x.2.1 = 0 ↔ ∃ s : sec I (1 - 1) ⊤, diff I (1 - 1) 1 ⊤ s = x.1.1 := by
  obtain ⟨y, c, t⟩ := x
  obtain ⟨hy, hc⟩ := hx
  rw [CohomologyOne.mk_eq_zero]
  constructor
  · rintro ⟨g, hg⟩
    let b (U : X.left.affineOpens) : sec (spaceComplex K) 0 U.1 := (functionEquiv K U).symm (g U)
    have hb (U : X.left.affineOpens) : functionEquiv K U (b U) = g U :=
      (functionEquiv K U).apply_symm_apply _
    have hw (U : X.left.affineOpens) :
        cocycleForm K c U = diff (spaceComplex K) 0 1 U.1 (b U) := by
      refine (formEquiv K U).injective ?_
      rw [formEquiv_diff, hb, cocycleForm, LinearEquiv.apply_symm_apply]
      exact (congrFun (congrArg Prod.fst hg) U).symm
    have hf (U V : X.left.affineOpens) : cocycleFunction K c U V =
        res (spaceComplex K) inf_le_right (b V) - res (spaceComplex K) inf_le_left (b U) := by
      refine (functionEquiv K ⟨U.1 ⊓ V.1, U.2.inf V.2⟩).injective ?_
      rw [map_sub, functionEquiv_res K (U := V), functionEquiv_res K (U := U), hb, hb,
        cocycleFunction, LinearEquiv.apply_symm_apply]
      exact (congrFun (congrFun (congrArg Prod.snd hg) U) V).symm
    obtain ⟨s, hs⟩ := exists_glue (F := I) (i := 0) (fun U : X.left.affineOpens => le_top)
      top_le_iSup_affineOpens (fun U => t U + sectionsHom φ 0 U.1 (b U)) fun U V => by
        have h := hc U V
        rw [hf, map_sub] at h
        rw [map_add, map_add, res_sectionsHom, res_sectionsHom]
        linear_combination (norm := module) -h
    refine ⟨s, eq_of_cover (fun U : X.left.affineOpens => le_top) top_le_iSup_affineOpens
      fun U => ?_⟩
    refine (res_diff _ _).trans ((congrArg _ (hs U)).trans (Eq.trans ?_ (hy U).symm))
    refine (map_add (diff I 0 1 U.1) _ _).trans ?_
    rw [diff_sectionsHom, ← hw, add_comm]
  · rintro ⟨s, hs⟩
    have (U : X.left.affineOpens) := exists_function_eq (φ := φ) hI (diff_cocycleForm c U)
      (t := (res I le_top s : sec I 0 U.1) - t U) (by
        have h : diff I 0 1 U.1 (res I le_top s) = _ :=
          (res_diff _ _).symm.trans ((congrArg _ hs).trans (hy U))
        rw [map_sub, h, add_sub_cancel_right])
    choose f hf hf' using this
    refine ⟨fun U => functionEquiv K U (f U), Prod.ext (funext fun U => ?_)
      (funext fun U => funext fun V => ?_)⟩
    · have h := congrArg (formEquiv K U) (hf U)
      rw [formEquiv_diff, cocycleForm, LinearEquiv.apply_symm_apply] at h
      exact h
    · have h := eq_zero_of_sectionsHom_eq_zero (φ := φ) (neg_add_cancel 1) (zero_add 1)
        (isZero_spaceComplex K)
        (f := res (spaceComplex K) (inf_le_right : U.1 ⊓ V.1 ≤ _) (f V) -
          res (spaceComplex K) inf_le_left (f U) - cocycleFunction K c U V)
        (by
          rw [map_sub, map_sub, ← res_diff, ← res_diff, hf, hf, diff_cocycleFunction, sub_self])
        (by
          rw [map_sub, map_sub, ← res_sectionsHom, ← res_sectionsHom, hf', hf', hc]
          simp only [map_sub, res_res]
          abel)
      replace h := congrArg (functionEquiv K ⟨U.1 ⊓ V.1, U.2.inf V.2⟩) h
      rw [map_sub, map_sub, functionEquiv_res K (U := V), functionEquiv_res K (U := U), map_zero,
        cocycleFunction, LinearEquiv.apply_symm_apply] at h
      exact sub_eq_zero.1 h

end ComplementaryLemmas.Hypercohomology
