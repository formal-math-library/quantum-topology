import Canon.Lemmas.ComplementaryLemmas.DeRham.TwoAffine
import Canon.Lemmas.ComplementaryLemmas.Hypercohomology.Forms
import Canon.Lemmas.ComplementaryLemmas.Hypercohomology.QuasiIso
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# Closed sections on affine opens, and flasque cocycles

## Main results

* `ComplementaryLemmas.Hypercohomology.exists_eq_add`: for a quasi-isomorphism from the de Rham complex to
  a complex `I`, a closed section of `I` of degree one on an affine open is a closed one-form, up to
  a differential.
* `ComplementaryLemmas.Hypercohomology.exists_res_sub_res_eq`: on a quasi-compact scheme a cocycle of
  sections of a flasque sheaf on the affine opens is a coboundary.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry AbelianScheme
  TopCat.SheafComplex

noncomputable section

namespace ComplementaryLemmas.Hypercohomology

open DeRham

section Flasque

variable {R : Type u} [Ring R] {X : Scheme.{u}} [CompactSpace X]
  {I : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X.toTopCat) ℤ} {i : ℤ} [(I.X i).IsFlasque]

/-- On a quasi-compact scheme a cocycle of sections of a flasque sheaf on the intersections of the
affine opens is a coboundary. -/
theorem exists_res_sub_res_eq {c : (U V : X.affineOpens) → sec I i (U.1 ⊓ V.1)}
    (hc : ∀ U V W : X.affineOpens, res I (inf_le_inf_right _ inf_le_right) (c V W) -
      res I (inf_le_inf_right _ inf_le_left) (c U W) + res I inf_le_left (c U V) =
        (0 : sec I i (U.1 ⊓ V.1 ⊓ W.1))) :
    ∃ t : (U : X.affineOpens) → sec I i U.1, ∀ U V : X.affineOpens,
      res I inf_le_left (t U) - res I inf_le_right (t V) = c U V := by
  have hc' {U V W : X.affineOpens} {S : X.Opens} (hU : S ≤ U.1) (hV : S ≤ V.1) (hW : S ≤ W.1) :
      res I (le_inf hU hW) (c U W) - res I (le_inf hV hW) (c V W) =
        res I (le_inf hU hV) (c U V) := by
    have := congrArg (res I (le_inf (le_inf hU hV) hW)) (hc U V W)
    rw [map_add, map_sub, res_res, res_res, res_res, map_zero] at this
    linear_combination (norm := module) -this
  let P (Z : X.Opens) : Prop := ∃ t : (U : X.affineOpens) → sec I i (U.1 ⊓ Z),
    ∀ (U V : X.affineOpens) (S : X.Opens) (hU : S ≤ U.1) (hV : S ≤ V.1) (hS : S ≤ Z),
      res I (le_inf hU hS) (t U) - res I (le_inf hV hS) (t V) = res I (le_inf hU hV) (c U V)
  suffices h : P ⊤ by
    obtain ⟨t, ht⟩ := h
    refine ⟨fun U => res I (le_inf le_rfl le_top) (t U), fun U V => ?_⟩
    rw [res_res, res_res, ht U V _ inf_le_left inf_le_right le_top, res_self]
  refine compact_open_induction_on (P := P) ⊤ isCompact_univ
    ⟨fun _ => 0, fun U V S hU hV hS => ?_⟩ fun Z _ W ⟨t, ht⟩ => ?_
  · exact eq_of_cover (Vs := fun a : Empty => (a.elim : X.Opens)) (fun a => a.elim)
      (hS.trans bot_le) fun a => a.elim
  · obtain ⟨s, hs⟩ := res_surjective (F := I) (i := i) (inf_le_left : W.1 ⊓ Z ≤ W.1) (t W)
    have hg (U : X.affineOpens) := exists_glue₂ (t U)
      (c U W + res I (inf_le_right : U.1 ⊓ W.1 ≤ W.1) s) (by
        have hW : U.1 ⊓ Z ⊓ (U.1 ⊓ W.1) ≤ W.1 := inf_le_right.trans inf_le_right
        have hZ : U.1 ⊓ Z ⊓ (U.1 ⊓ W.1) ≤ Z := inf_le_left.trans inf_le_right
        have h := ht U W _ (inf_le_left.trans inf_le_left) hW hZ
        rw [← hs, res_res] at h
        rw [map_add, res_res]
        linear_combination (norm := module) h)
    choose g hg hg' using hg
    refine ⟨fun U => res I (inf_sup_left _ _ _).le (g U), fun U V S hU hV hS => ?_⟩
    have hcov : S ≤ S ⊓ Z ⊔ S ⊓ W.1 := (le_inf le_rfl hS).trans (inf_sup_left _ _ _).le
    refine eq_of_cover₂ inf_le_left inf_le_left hcov ?_ ?_
    · have h := ht U V (S ⊓ Z) (inf_le_left.trans hU) (inf_le_left.trans hV) inf_le_right
      rw [← hg U, ← hg V, res_res, res_res] at h
      simpa only [map_sub, res_res] using h
    · have hU' := congrArg (res I (le_inf (inf_le_left.trans hU) inf_le_right : S ⊓ W.1 ≤ _))
        (hg' U)
      have hV' := congrArg (res I (le_inf (inf_le_left.trans hV) inf_le_right : S ⊓ W.1 ≤ _))
        (hg' V)
      have h := hc' (U := U) (V := V) (W := W) (S := S ⊓ W.1) (inf_le_left.trans hU)
        (inf_le_left.trans hV) inf_le_right
      simp only [map_sub, map_add, res_res] at hU' hV' ⊢
      rw [hU', hV', ← h]
      abel

end Flasque

section Affine

attribute [local instance] sectionsAlgebra

variable {E : Type u} [Field E] {X : Over (Spec (.of E))} {K : Scheme.DeRhamComplex X.hom}
  {I : CochainComplex (TopCat.Sheaf (ModuleCat.{u} E) X.left.toTopCat) ℤ} {φ : spaceComplex K ⟶ I}
  [QuasiIso φ] (hI : IsZero (I.X (-1)))

include hI

/-- A closed one-form whose image is the differential of `t` is the differential of a function with
image `t`. -/
theorem exists_function_eq {V : X.left.Opens} {w : sec (spaceComplex K) 1 V} {t : sec I 0 V}
    (hw : diff (spaceComplex K) 1 2 V w = 0) (ht : diff I 0 1 V t = sectionsHom φ 1 V w) :
    ∃ f : sec (spaceComplex K) 0 V, diff (spaceComplex K) 0 1 V f = w ∧ sectionsHom φ 0 V f = t :=
  exists_diff_eq_sectionsHom_eq (φ := φ) (neg_add_cancel 1) (zero_add 1) one_add_one_eq_two
    (isZero_spaceComplex K) hI hw ht

/-- A closed section of degree one that comes from one-forms on two affine opens, up to a
differential, does so on an affine open that they cover. -/
theorem exists_eq_add_of_cover {V W₀ W₁ : X.left.Opens} (hV : IsAffineOpen V)
    (hW₀ : IsAffineOpen W₀) (hW₁ : IsAffineOpen W₁) (hW : IsAffineOpen (W₀ ⊓ W₁)) (h₀ : W₀ ≤ V)
    (h₁ : W₁ ≤ V) (hcov : V ≤ W₀ ⊔ W₁) {y : sec I 1 V}
    {w₀ : sec (spaceComplex K) 1 W₀} {t₀ : sec I 0 W₀} (hw₀ : diff (spaceComplex K) 1 2 W₀ w₀ = 0)
    (hy₀ : res I h₀ y = sectionsHom φ 1 W₀ w₀ + diff I 0 1 W₀ t₀)
    {w₁ : sec (spaceComplex K) 1 W₁} {t₁ : sec I 0 W₁} (hw₁ : diff (spaceComplex K) 1 2 W₁ w₁ = 0)
    (hy₁ : res I h₁ y = sectionsHom φ 1 W₁ w₁ + diff I 0 1 W₁ t₁) :
    ∃ (w : sec (spaceComplex K) 1 V) (t : sec I 0 V),
      diff (spaceComplex K) 1 2 V w = 0 ∧ y = sectionsHom φ 1 V w + diff I 0 1 V t := by
  have hd := congrArg (res I (inf_le_left : W₀ ⊓ W₁ ≤ W₀)) hy₀
  have hd' := congrArg (res I (inf_le_right : W₀ ⊓ W₁ ≤ W₁)) hy₁
  rw [map_add, res_res, res_diff, res_sectionsHom] at hd hd'
  obtain ⟨f, hf, hf'⟩ := exists_function_eq (φ := φ) hI
    (w := res (spaceComplex K) (inf_le_right : W₀ ⊓ W₁ ≤ W₁) w₁ -
      res (spaceComplex K) inf_le_left w₀)
    (t := res I (inf_le_left : W₀ ⊓ W₁ ≤ W₀) t₀ - res I inf_le_right t₁)
    (by rw [map_sub, ← res_diff, ← res_diff, hw₀, hw₁, map_zero, map_zero, sub_zero])
    (by rw [map_sub, map_sub]; linear_combination (norm := module) hd' - hd)
  obtain ⟨b₀, b₁, hb⟩ := exists_sub_eq X hV hW₀ hW₁ hW h₀ h₁ hcov (functionEquiv K ⟨_, hW⟩ f)
  obtain ⟨f₀, rfl⟩ := (functionEquiv K ⟨W₀, hW₀⟩).surjective b₀
  obtain ⟨f₁, rfl⟩ := (functionEquiv K ⟨W₁, hW₁⟩).surjective b₁
  have hb : res (spaceComplex K) inf_le_right f₁ - res (spaceComplex K) inf_le_left f₀ = f := by
    refine (functionEquiv K ⟨_, hW⟩).injective ?_
    rw [map_sub, functionEquiv_res K (U := ⟨W₁, hW₁⟩), functionEquiv_res K (U := ⟨W₀, hW₀⟩)]
    exact hb
  have hdb := congrArg (diff (spaceComplex K) 0 1 (W₀ ⊓ W₁)) hb
  have hφb := congrArg (sectionsHom φ 0 (W₀ ⊓ W₁)) hb
  rw [map_sub, hf] at hdb
  rw [map_sub, hf'] at hφb
  obtain ⟨w, hw, hw'⟩ := exists_glue₂ (w₀ - diff (spaceComplex K) 0 1 W₀ f₀)
    (w₁ - diff (spaceComplex K) 0 1 W₁ f₁) (by
      rw [map_sub, map_sub, res_diff, res_diff]
      linear_combination (norm := module) hdb)
  obtain ⟨t, ht, ht'⟩ := exists_glue₂ (t₀ + sectionsHom φ 0 W₀ f₀) (t₁ + sectionsHom φ 0 W₁ f₁) (by
      rw [map_add, map_add, res_sectionsHom, res_sectionsHom]
      linear_combination (norm := module) -hφb)
  refine ⟨res (spaceComplex K) hcov w, res I hcov t, eq_of_cover₂ h₀ h₁ hcov ?_ ?_,
    eq_of_cover₂ h₀ h₁ hcov ?_ ?_⟩
  · rw [res_diff, res_res, hw, map_sub, hw₀, diff_diff, sub_zero, map_zero]
  · rw [res_diff, res_res, hw', map_sub, hw₁, diff_diff, sub_zero, map_zero]
  · rw [hy₀, map_add, res_sectionsHom, res_diff, res_res, res_res, hw, ht, map_sub, map_add,
      diff_sectionsHom]
    abel
  · rw [hy₁, map_add, res_sectionsHom, res_diff, res_res, res_res, hw', ht', map_sub, map_add,
      diff_sectionsHom]
    abel

variable [X.left.IsSeparated]

/-- On an affine open every closed section of degree one is a closed one-form, up to a
differential. -/
theorem exists_eq_add (U : X.left.affineOpens) {y : sec I 1 U.1} (hy : diff I 1 2 U.1 y = 0) :
    ∃ (w : sec (spaceComplex K) 1 U.1) (t : sec I 0 U.1),
      diff (spaceComplex K) 1 2 U.1 w = 0 ∧ y = sectionsHom φ 1 U.1 w + diff I 0 1 U.1 t := by
  let P (V : X.left.Opens) : Prop := ∀ h : V ≤ U.1,
    ∃ (w : sec (spaceComplex K) 1 V) (t : sec I 0 V), diff (spaceComplex K) 1 2 V w = 0 ∧
      res I h y = sectionsHom φ 1 V w + diff I 0 1 V t
  have hP {V W : X.left.Opens} (hW : P W) (h : V ≤ W) (hWU : W ≤ U.1) : P V := fun hVU => by
    obtain ⟨w, t, hw, ht⟩ := hW hWU
    refine ⟨res (spaceComplex K) h w, res I h t, by rw [← res_diff, hw, map_zero], ?_⟩
    rw [← res_res h hWU, ht, map_add, res_sectionsHom, res_diff]
  let J : Ideal Γ(X.left, U.1) :=
    { carrier := {g | P (X.left.basicOpen g)}
      zero_mem' := fun h => by
        have hb : X.left.basicOpen (0 : Γ(X.left, U.1)) ≤ ⊥ := (X.left.basicOpen_zero U.1).le
        refine ⟨0, 0, map_zero _, eq_of_cover (Vs := fun a : Empty => (a.elim : X.left.Opens))
          (fun a => a.elim) (hb.trans bot_le) fun a => a.elim⟩
      add_mem' := fun {g h} hg hh hU => by
        have ha (f : Γ(X.left, U.1)) : IsAffineOpen (X.left.basicOpen f) := U.2.basicOpen f
        obtain ⟨w₀, t₀, hw₀, ht₀⟩ := hP hg (inf_le_right : X.left.basicOpen (g + h) ⊓ _ ≤ _)
          (X.left.basicOpen_le g) (inf_le_left.trans hU)
        obtain ⟨w₁, t₁, hw₁, ht₁⟩ := hP hh (inf_le_right : X.left.basicOpen (g + h) ⊓ _ ≤ _)
          (X.left.basicOpen_le h) (inf_le_left.trans hU)
        exact exists_eq_add_of_cover hI (ha (g + h)) ((ha _).inf (ha _)) ((ha _).inf (ha _))
          (((ha _).inf (ha _)).inf ((ha _).inf (ha _))) inf_le_left inf_le_left
          (by rw [← inf_sup_left]; exact le_inf le_rfl (X.left.basicOpen_add_le g h)) hw₀
          (by rw [res_res, ht₀]) hw₁ (by rw [res_res, ht₁])
      smul_mem' := fun c g hg => hP hg (by
        rw [smul_eq_mul, X.left.basicOpen_mul]; exact inf_le_right) (X.left.basicOpen_le g) }
  have hJ : J = ⊤ := by
    rw [← top_le_iff, ← (U.2.self_le_iSup_basicOpen_iff (s := {g | g ∈ J})).1 fun x hx => ?_]
    · exact Ideal.span_le.2 fun g hg => hg
    · obtain ⟨W, hW, hxW, w, t, hw, ht⟩ := exists_res_eq_add (φ := φ) (i := 0) (j := 1) (k := 2)
        (by norm_num) (by norm_num) hy hx
      obtain ⟨g, hg, hxg⟩ := U.2.exists_basicOpen_le ⟨x, hxW⟩ hx
      exact Opens.mem_iSup.2 ⟨⟨g, hP (fun _ => ⟨w, t, hw, ht⟩) hg hW⟩, hxg⟩
  have h1 : P (X.left.basicOpen (1 : Γ(X.left, U.1))) := (Ideal.eq_top_iff_one J).1 hJ
  obtain ⟨w, t, hw, ht⟩ := hP h1 (X.left.basicOpen_of_isUnit isUnit_one).ge
    (X.left.basicOpen_le _) le_rfl
  exact ⟨w, t, hw, by rw [← ht, res_self]⟩

end Affine

end ComplementaryLemmas.Hypercohomology
