import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Totalisation
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Coherent modules open by open

At an open `U` the sum of the weights of a coherent module is finitely presented over the ring of
functions, by one presentation valid on all smaller opens.  So it is finite, and where the ring of
a smaller open is a localisation the module is localised accordingly.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.IsCoherent.exists_presentation_tot`
* `AlgebraicGeometry.GradedRingDiagram.IsCoherent.finite_tot`
* `AlgebraicGeometry.GradedRingDiagram.IsCoherent.isLocalizedModule_totRes`
-/

open CategoryTheory LaurentPolynomial LaurentCoaction DirectSum

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} {U V : P} {M : X.Modules}

/-- A function is the sum of its components over any finite set of weights containing those in
which it is non-zero. -/
theorem sum_homComponent (h : U ≤ V) (w : ℤ) (f : X.ring V) {T : Finset ℤ}
    (hT : ∀ d, (X.coaction V f).coeff d ≠ 0 → d + w ∈ T) :
    ∑ e ∈ T, (homComponent h w e f).1 = f := by
  show ∑ e ∈ T, (X.coaction V f).coeff (e - w) = f
  refine Eq.trans ?_ ((X.isCoaction V).1 f)
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single (X.coaction V f), Finsupp.sum, map_sum]
  rw [Finset.sum_congr rfl fun d (_ : d ∈ (X.coaction V f).coeff.support) =>
    show eval₂ (RingHom.id (X.ring V)) 1
        (AddMonoidAlgebra.single d ((X.coaction V f).coeff d)) = (X.coaction V f).coeff d by
      rw [single_eq_C_mul_T, eval₂_C_mul_T, one_zpow, Units.val_one, mul_one]
      rfl]
  exact (Finset.sum_bij_ne_zero (fun d _ _ => d + w)
    (fun d _ hd => hT d hd) (fun a _ _ b _ _ hab => add_right_cancel hab)
    (fun e _ he => ⟨e - w, Finsupp.mem_support_iff.2 he, he, sub_add_cancel e w⟩)
    (fun d _ _ => by rw [add_sub_cancel_right])).symm

namespace IsCoherent

/-- **A coherent module is finitely presented open by open**, by one presentation valid on all
smaller opens. -/
theorem exists_presentation_tot (hM : IsCoherent M) (U : P) :
    ∃ (a b : ℕ) (x : Fin a → Tot M U) (c : Fin a → Fin b → X.ring U),
      ∀ (V : P) (h : U ≤ V),
        Submodule.span (X.ring V) (Set.range fun i => totRes M h (x i)) = ⊤ ∧
          ∀ φ : Fin a → X.ring V, ∑ i, φ i • totRes M h (x i) = 0 ↔
            ∃ γ : Fin b → X.ring V, ∀ i, φ i = ∑ j, X.res h (c i j) * γ j := by
  classical
  obtain ⟨a, b, w, v, x, c, hp⟩ := hM U
  refine ⟨a, b, fun i => totOf M U (w i) (x i), fun i j => (c i j).1, fun V h => ⟨?_, fun φ => ?_⟩⟩
  · refine Submodule.eq_top_iff'.2 fun y => ?_
    induction y using DirectSum.induction_on with
    | zero => exact zero_mem _
    | add y z hy hz => exact add_mem hy hz
    | of e y =>
      obtain ⟨f, rfl⟩ := (hp ⟨V, e⟩ h).1 y
      show totOf M V e _ ∈ _
      rw [map_sum]
      refine sum_mem fun i _ => ?_
      rw [← smul_totRes_totOf h (f i) (x i)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  constructor
  · intro h0
    let T : Finset ℤ := Finset.univ.biUnion fun i =>
      (X.coaction V (φ i)).coeff.support.image (· + w i)
    have hrel (e : ℤ) : ∃ g : ∀ j, (⟨U, v j⟩ : X.Site) ⟶ ⟨V, e⟩,
        ∀ i, homComponent h (w i) e (φ i) = ∑ j, c i j ≫ g j := by
      refine ((hp ⟨V, e⟩ h).2 _).1 ?_
      have := congrArg (fun z : Tot M V => z e) h0
      rw [DFinsupp.finsetSum_apply] at this
      simp only [smul_totRes_totOf_apply] at this
      exact this
    choose g hg using hrel
    refine ⟨fun j => ∑ e ∈ T, (g e j).1, fun i => ?_⟩
    have hT : ∀ d, (X.coaction V (φ i)).coeff d ≠ 0 → d + w i ∈ T := fun d hd =>
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
        Finset.mem_image.2 ⟨d, Finsupp.mem_support_iff.2 hd, rfl⟩⟩
    conv_lhs => rw [← sum_homComponent h (w i) (φ i) hT]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hg e i, Site.sum_coe]
    exact Finset.sum_congr rfl fun j _ => Site.comp_coe_eq (c i j) (g e j) h
  · rintro ⟨γ, hγ⟩
    have hrel (j : Fin b) : ∑ i, (c i j).1 • totOf M U (w i) (x i) = 0 := by
      have h0 : ∑ i, M.obj.map (c i j) (x i) = 0 :=
        ((hp ⟨U, v j⟩ le_rfl).2 _).2 ⟨fun j' => if h' : j = j' then eqToHom (by rw [h']) else 0,
          fun i => by
            rw [Finset.sum_eq_single j (fun m _ hm => by simp [hm.symm]) (by simp)]
            simp⟩
      refine DFinsupp.ext fun e => ?_
      rw [DFinsupp.finsetSum_apply]
      simp only [smul_totOf_apply]
      by_cases he : e = v j
      · subst he
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h0
        exact congrArg (fun f => M.obj.map f (x i))
          (Subtype.ext (homComponent_coe le_rfl (c i j).2.1))
      · refine Finset.sum_eq_zero fun i _ => ?_
        rw [show homComponent (X := X) le_rfl (w i) e (c i j).1 = 0 from Subtype.ext <| by
            show (X.coaction U (c i j).1).coeff (e - w i) = 0
            rw [(mem_piece _).1 (c i j).2.1, coeff_C_mul_T, if_neg]
            show ¬e - w i = v j - w i
            omega,
          Functor.map_zero]
        rfl
    simp only [hγ, Finset.sum_smul, mul_comm (X.res h _), mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := congrArg (totRes M h) (hrel j)
    rw [map_sum, map_zero] at hj
    simp only [LinearMap.map_smulₛₗ] at hj
    rw [← Finset.smul_sum]
    exact (congrArg (γ j • ·) hj).trans (smul_zero _)

/-- A coherent module is finite open by open. -/
theorem finite_tot (hM : IsCoherent M) (U : P) : Module.Finite (X.ring U) (Tot M U) := by
  obtain ⟨a, b, x, c, h⟩ := hM.exists_presentation_tot U
  exact ⟨Submodule.fg_def.2 ⟨_, Set.finite_range _, (h U le_rfl).1⟩⟩

end IsCoherent

/-- Restriction to a smaller open as a linear map over the larger one. -/
def totResHom (M : X.Modules) (h : U ≤ V) :
    (totFunctor U).obj M ⟶ (ModuleCat.restrictScalars (X.res h).toRingHom).obj
      ((totFunctor V).obj M) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (X.res h).toRingHom).obj ((totFunctor V).obj M))
    { toFun := totRes M h
      map_add' := map_add _
      map_smul' := (totRes M h).map_smulₛₗ }

namespace IsCoherent

/-- **A coherent module localises**: if the functions on `V` are those on `U` with `g` inverted,
its sum over the weights at `V` is that at `U` with `g` inverted. -/
theorem isLocalizedModule_totRes (hM : IsCoherent M) (h : U ≤ V) (g : X.ring U)
    (hg : letI := (X.res h).toRingHom.toAlgebra; IsLocalization.Away g (X.ring V)) :
    IsLocalizedModule (Submonoid.powers g) (totResHom M h).hom := by
  let := (X.res h).toRingHom.toAlgebra
  obtain ⟨a, b, x, c, hpres⟩ := hM.exists_presentation_tot U
  obtain ⟨hspanV, hrelV⟩ := hpres V h
  obtain ⟨hspanU, -⟩ := hpres U le_rfl
  have hres (y : Tot M U) : (totResHom M h).hom y = totRes M h y := rfl
  have hsmul (r : X.ring U) (y : Tot M V) :
      (r • (show ((ModuleCat.restrictScalars (X.res h).toRingHom).obj ((totFunctor V).obj M) :
        ModuleCat (X.ring U)) from y)) = X.res h r • y := rfl
  have hxU : Submodule.span (X.ring U) (Set.range x) = ⊤ := by
    rw [← hspanU]
    simp only [totRes_self]
  refine ⟨?_, fun y => ?_, fun {y₁ y₂} hy => ?_⟩
  · rintro ⟨_, n, rfl⟩
    obtain ⟨u, hu⟩ := (IsLocalization.Away.algebraMap_isUnit (S := X.ring V) g).pow n
    refine (Module.End.isUnit_iff _).2 (Function.bijective_iff_has_inverse.2
      ⟨fun y => (u⁻¹ : (X.ring V)ˣ) • (show Tot M V from y), fun y => ?_, fun y => ?_⟩)
    · show (u⁻¹ : (X.ring V)ˣ) • (X.res h (g ^ n) • (show Tot M V from y)) = _
      rw [map_pow, show (X.res h g) ^ n = (u : X.ring V) from hu.symm, ← Units.smul_def,
        inv_smul_smul]
    · show X.res h (g ^ n) • ((u⁻¹ : (X.ring V)ˣ) • (show Tot M V from y)) = _
      rw [map_pow, show (X.res h g) ^ n = (u : X.ring V) from hu.symm, ← Units.smul_def,
        smul_inv_smul]
  · obtain ⟨φ, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (X.ring V)).1
      (show (show Tot M V from y) ∈ Submodule.span (X.ring V)
        (Set.range fun i => totRes M h (x i)) by rw [hspanV]; trivial)
    obtain ⟨n, hn⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers g) φ
    choose r hr using hn
    refine ⟨⟨∑ i, r i • x i, n⟩, ?_⟩
    refine Eq.trans ?_ (hres _).symm
    show X.res h n • ∑ i, φ i • totRes M h (x i) = totRes M h (∑ i, r i • x i)
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smulₛₗ, ← mul_smul]
    congr 1
    exact (Algebra.smul_def (n : X.ring U) (φ i)).symm.trans (hr i).symm
  · change Tot M U at y₁ y₂
    obtain ⟨φ, hφ⟩ := (Submodule.mem_span_range_iff_exists_fun (X.ring U)).1
      (show y₁ - y₂ ∈ Submodule.span (X.ring U) (Set.range x) by rw [hxU]; trivial)
    have h0 : ∑ i, X.res h (φ i) • totRes M h (x i) = 0 := by
      have h1 : totRes M h (∑ i, φ i • x i) = 0 := by
        rw [hφ, map_sub, sub_eq_zero]
        exact hy
      rw [map_sum] at h1
      exact (Finset.sum_congr rfl fun i _ => ((totRes M h).map_smulₛₗ _ _).symm).trans h1
    obtain ⟨γ, hγ⟩ := (hrelV _).1 h0
    obtain ⟨n, hn⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers g) γ
    choose r hr using hn
    have hk (i : Fin a) : ∃ m : Submonoid.powers g,
        (m : X.ring U) * (n * φ i) = m * ∑ j, c i j * r j := by
      refine (IsLocalization.eq_iff_exists (Submonoid.powers g) (X.ring V)).1 ?_
      show X.res h (n * φ i) = X.res h (∑ j, c i j * r j)
      rw [map_mul, hγ i, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, mul_left_comm]
      exact congrArg (X.res h (c i j) * ·)
        ((Algebra.smul_def (n : X.ring U) (γ j)).symm.trans (hr j).symm)
    choose m hm using hk
    have hU0 : ∑ i, (∑ j, c i j * r j) • x i = 0 := by
      obtain ⟨-, hrelU⟩ := hpres U le_rfl
      have := (hrelU fun i => ∑ j, c i j * r j).2 ⟨r, fun i => by simp [X.res_self]⟩
      simpa only [totRes_self] using this
    refine ⟨(∏ i, m i) * n, sub_eq_zero.1 ?_⟩
    show (((∏ i, m i) * n : Submonoid.powers g) : X.ring U) • y₁ -
      (((∏ i, m i) * n : Submonoid.powers g) : X.ring U) • y₂ = 0
    rw [← smul_sub, ← hφ, Finset.smul_sum, Submonoid.coe_mul, Submonoid.coe_finsetProd]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (((Finset.smul_sum (r := ∏ i, (m i : X.ring U))).symm.trans (congrArg _ hU0)).trans
        (smul_zero _))
    rw [← mul_smul, ← mul_smul]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm (m i : X.ring U),
      mul_assoc, mul_assoc, mul_assoc, hm i]

end IsCoherent

end AlgebraicGeometry.GradedRingDiagram
