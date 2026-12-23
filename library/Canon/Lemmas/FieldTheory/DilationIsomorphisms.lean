/-
Actions of the dilations by isomorphisms with the values of the dilates.
-/
import Canon.Lemmas.FieldTheory.SmoothDilates

/-!
# Dilations as isomorphisms

An action of the dilations on a prefactorization algebra `F` is often given by isomorphisms of
`F(U)` with `F(tU)`, one for every open subset `U` and every factor `t > 0`, which commute with all
structure maps.  This is the same as maps from `F(U)` to `F(V)` whenever `tU ⊆ V`.  The factors are
written `exp s`, so that an action is one of the additive group of the reals.

## Main result

* `PrefactorizationAlgebra.DilationAction.existsUnique_toExpDilate_eq_iff`: the two descriptions.
-/

universe v u

open CategoryTheory TopologicalSpace Set
open scoped ContDiff

noncomputable section

namespace PrefactorizationAlgebra.DilationAction

variable {R : Type u} [CommRing R] [Algebra ℝ R] {n : ℕ}
  {F : PrefactorizationAlgebra.{v} R (EuclideanSpace ℝ (Fin n))}
  {probe : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}

theorem dilate_eq_toExpDilate_comp (δ : F.DilationAction probe) {t : ℝ}
    {U V : Opens (EuclideanSpace ℝ (Fin n))} (h : t ∈ dilationDomain U V) {s : ℝ}
    (hs : Real.exp s = t) (hV : expDilate U s ≤ V) :
    δ.dilate h = δ.toExpDilate U s ≫ F.extend hV := by
  subst hs
  ext p a
  exact (δ.extend_toExpDilate hV a).symm

theorem dilate_eq_extend_of_eq_one (δ : F.DilationAction probe) {t : ℝ}
    {U V : Opens (EuclideanSpace ℝ (Fin n))} (h : t ∈ dilationDomain U V) (ht : t = 1)
    (hUV : U ≤ V) : δ.dilate h = F.extend hUV := by
  subst ht
  exact δ.dilate_one h hUV

/-- A smooth action is determined by the infinitesimal dilation and the maps to the dilates. -/
theorem eq_of_toExpDilate_eq {δ δ' : F.DilationAction probe} (h : δ.deriv = δ'.deriv)
    (h' : δ.toExpDilate = δ'.toExpDilate) : δ = δ' := by
  have key : @dilate _ _ _ _ _ _ δ = @dilate _ _ _ _ _ _ δ' := by
    funext t U V ht
    have hV : expDilate U (Real.log t) ≤ V := expDilate_le_iff.2 (by rwa [Real.exp_log ht.1])
    rw [δ.dilate_eq_toExpDilate_comp ht (Real.exp_log ht.1) hV,
      δ'.dilate_eq_toExpDilate_comp ht (Real.exp_log ht.1) hV, h']
  cases δ
  cases δ'
  congr

theorem le_expDilate_zero (U : Opens (EuclideanSpace ℝ (Fin n))) : U ≤ expDilate U 0 := by
  intro y hy
  change Real.exp (-0) • y ∈ U
  rwa [neg_zero, Real.exp_zero, one_smul]

theorem mem_expDilate {U : Opens (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} : y ∈ expDilate U s ↔ Real.exp (-s) • y ∈ U :=
  Iff.rfl

theorem expDilate_expDilate (U : Opens (EuclideanSpace ℝ (Fin n))) (s t : ℝ) :
    expDilate (expDilate U s) t = expDilate U (t + s) := by
  ext y
  simp only [SetLike.mem_coe, mem_expDilate, smul_smul, ← Real.exp_add]
  rw [neg_add_rev]

theorem expDilate_mono {U V : Opens (EuclideanSpace ℝ (Fin n))} (h : U ≤ V) (s : ℝ) :
    expDilate U s ≤ expDilate V s := fun _ hy => h hy

theorem disjoint_expDilate {U V : Opens (EuclideanSpace ℝ (Fin n))} (h : Disjoint U V) (s : ℝ) :
    Disjoint (expDilate U s) (expDilate V s) := by
  rw [disjoint_iff, ← le_bot_iff] at h ⊢
  exact fun y hy => (h (x := Real.exp (-s) • y) hy).elim

/-- **Smooth actions of the dilations by isomorphisms** `σ U s` of `F(U)` with `F(eˢU)`. For an
algebra with convenient values and bounded structure maps and a bounded derivation `D`, the `σ U s`
are the maps of a smooth action with infinitesimal dilation `D`, of exactly one, if and only if they
are bounded isomorphisms, form an action of the additive group of the reals, commute with
extension maps, products and the unit, and depend smoothly on `s` in the value of every open that
contains `eˢU`, the derivative being given by `D`. -/
theorem existsUnique_toExpDilate_eq_iff (hF : F.HasBoundedProducts probe)
    (hd : ∀ U p q, IsScalarlyBoundedMap (fun φ : probe U p => φ.1) (fun φ : probe U q => φ.1) univ
      ((F.obj U).d p q))
    (D : F.Derivation 0)
    (hD : ∀ U p, IsScalarlyBoundedMap (fun φ : probe U p => φ.1) (fun φ : probe U p => φ.1) univ
      (D.app U (add_zero p)))
    (hDd : ∀ U p a, D.app U (add_zero (p + 1)) ((F.obj U).d p (p + 1) a) =
      (F.obj U).d p (p + 1) (D.app U (add_zero p) a))
    (σ : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ), F.obj U ⟶ F.obj (expDilate U s)) :
    (∃! δ : F.DilationAction probe, δ.deriv = D ∧ δ.toExpDilate = σ) ↔
      (∀ U s, IsIso (σ U s) ∧ ∀ p, IsScalarlyBoundedMap (fun φ : probe U p => φ.1)
        (fun φ : probe (expDilate U s) p => φ.1) univ ((σ U s).f p)) ∧
      (∀ U, σ U 0 = F.extend (le_expDilate_zero U)) ∧
      (∀ U s t, σ U s ≫ σ (expDilate U s) t =
        σ U (t + s) ≫ F.extend (expDilate_expDilate U s t).ge) ∧
      (∀ U V (h : U ≤ V) s, F.extend h ≫ σ V s = σ U s ≫ F.extend (expDilate_mono h s)) ∧
      (∀ U V W (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) p q r (hr : p + q = r) s
        (a : (F.obj U).X p) (b : (F.obj V).X q), (σ W s).f r (F.mul hU hV h hr a b) =
          F.mul (expDilate_mono hU s) (expDilate_mono hV s) (disjoint_expDilate h s) hr
            ((σ U s).f p a) ((σ V s).f q b)) ∧
      (∀ s, (σ ⊥ s).f 0 F.one = (F.extend bot_le).f 0 F.one) ∧
      ∀ U V p (a : (F.obj U).X p), ∀ φ ∈ probe V p, ∃ g : ℝ → ℝ,
        ContDiffOn ℝ ∞ g {s | expDilate U s ≤ V} ∧ ∀ s (hs : expDilate U s ≤ V),
          g s = φ ((F.extend hs).f p ((σ U s).f p a)) ∧
          HasDerivWithinAt g (φ ((F.extend hs).f p ((σ U s).f p (D.app U (add_zero p) a))))
            {s | expDilate U s ≤ V} s := by
  constructor
  · rintro ⟨δ, ⟨rfl, rfl⟩, -⟩
    have hexp (U : Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ) :
        Real.exp s ∈ dilationDomain U (expDilate U s) := expDilate_le_iff.1 le_rfl
    refine ⟨fun U s => ⟨⟨δ.dilate (t := Real.exp (-s)) ⟨Real.exp_pos _, fun y hy => hy⟩, ?_, ?_⟩,
      fun p => δ.isScalarlyBoundedMap_dilate _ p⟩,
      fun U => δ.dilate_eq_extend_of_eq_one _ Real.exp_zero _, fun U s t => ?_, fun U V h s => ?_,
      fun U V W hU hV h p q r hr s a b => δ.dilate_mul _ _ _ _ _ _ _ _ _ _ _ _, fun s => ?_,
      fun U V p a φ hφ => ?_⟩
    · have h1 : Real.exp (-s) * Real.exp s = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h2 : Real.exp (-s) * Real.exp s ∈ dilationDomain U U := by
        rw [h1]
        exact ⟨one_pos, fun y hy => by rwa [one_smul]⟩
      exact (δ.dilate_comp _ _ h2).trans
        ((δ.dilate_eq_extend_of_eq_one h2 h1 le_rfl).trans (F.extend_refl U))
    · have h1 : Real.exp s * Real.exp (-s) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h2 : Real.exp s * Real.exp (-s) ∈ dilationDomain (expDilate U s) (expDilate U s) := by
        rw [h1]
        exact ⟨one_pos, fun y hy => by rwa [one_smul]⟩
      exact (δ.dilate_comp _ _ h2).trans
        ((δ.dilate_eq_extend_of_eq_one h2 h1 le_rfl).trans (F.extend_refl _))
    · have h1 : Real.exp t * Real.exp s ∈ dilationDomain U (expDilate (expDilate U s) t) := by
        rw [← Real.exp_add]
        exact expDilate_le_iff.1 (expDilate_expDilate U s t).ge
      exact (δ.dilate_comp _ _ h1).trans
        (δ.dilate_eq_toExpDilate_comp h1 (Real.exp_add t s) _)
    · have h1 : (1 : ℝ) ∈ dilationDomain U V := ⟨one_pos, fun y hy => by rw [one_smul]; exact h hy⟩
      have h2 : Real.exp s * 1 ∈ dilationDomain U (expDilate V s) := by
        rw [mul_one]
        exact expDilate_le_iff.1 (expDilate_mono h s)
      rw [← δ.dilate_one h1 h]
      exact (δ.dilate_comp _ _ h2).trans
        (δ.dilate_eq_toExpDilate_comp h2 (mul_one _).symm _)
    · have h1 : Real.exp s ∈ dilationDomain (⊥ : Opens (EuclideanSpace ℝ (Fin n))) ⊥ :=
        ⟨Real.exp_pos s, fun y hy => hy.elim⟩
      exact (δ.extend_dilate h1 bot_le (hexp ⊥ s) F.one).symm.trans
        (congrArg _ (δ.dilate_unit h1))
    · obtain ⟨g, hg, h⟩ := δ.smooth U V p a φ hφ
      have hm : MapsTo Real.exp {s | expDilate U s ≤ V} (dilationDomain U V) := fun s hs =>
        expDilate_le_iff.1 hs
      refine ⟨g ∘ Real.exp, hg.comp Real.contDiff_exp.contDiffOn hm, fun s hs => ⟨?_, ?_⟩⟩
      · rw [δ.extend_toExpDilate]
        exact (h _ (hm hs)).1
      · rw [δ.extend_toExpDilate]
        refine ((h _ (hm hs)).2.comp s (Real.hasDerivAt_exp s).hasDerivWithinAt hm).congr_deriv ?_
        rw [mul_right_comm, inv_mul_cancel₀ (Real.exp_pos s).ne', _root_.one_mul]
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    have hle {t : ℝ} {U V : Opens (EuclideanSpace ℝ (Fin n))} (h : t ∈ dilationDomain U V) :
        expDilate U (Real.log t) ≤ V := expDilate_le_iff.2 (by rwa [Real.exp_log h.1])
    have hcongr {U V : Opens (EuclideanSpace ℝ (Fin n))} {s s' : ℝ} (e : s = s')
        (h : expDilate U s ≤ V) (h' : expDilate U s' ≤ V) :
        σ U s ≫ F.extend h = σ U s' ≫ F.extend h' := by
      subst e
      rfl
    have hb {U V : Opens (EuclideanSpace ℝ (Fin n))} (h : U ≤ V) (p : ℤ) :
        IsScalarlyBoundedMap (fun φ : probe U p => φ.1) (fun φ : probe V p => φ.1) univ
          ((F.extend h).f p) := fun B _ hB φ => by
      obtain ⟨C, hC⟩ := hF.isScalarlyBounded_mul bot_le h disjoint_bot_left (zero_add p) {F.one} B
        (fun ψ => ⟨|ψ.1 F.one|, fun x hx => by rw [hx]⟩) hB φ
      refine ⟨C, ?_⟩
      rintro _ ⟨b, hb, rfl⟩
      rw [← F.one_mul]
      exact hC _ ⟨_, rfl, b, hb, rfl⟩
    refine ⟨{
      isConvenientOn := hF.isConvenientOn
      isScalarlyBoundedMap_d := hd
      isScalarlyBounded_mul := hF.isScalarlyBounded_mul
      dilate := fun {t U V} h => σ U (Real.log t) ≫ F.extend (hle h)
      isScalarlyBoundedMap_dilate := fun {t U V} h p B hB hB' => ?_
      dilate_one := fun {U V} h hUV => ?_
      dilate_comp := fun {s t U V W} h h' h'' => ?_
      dilate_mul := fun {t U V W U' V' W'} hx hy hz hU hV hd hU' hV' hd' p q r hr a b => ?_
      dilate_unit := fun {t} h => ?_
      deriv := D
      isScalarlyBoundedMap_deriv := hD
      deriv_d := hDd
      smooth := fun U V p a φ hφ => ?_ }, ⟨rfl, ?_⟩, fun δ' h => ?_⟩
    · have := hb (hle h) p _ (subset_univ _) ((h₁ U (Real.log t)).2 p B hB hB')
      rwa [image_image] at this
    · rw [hcongr Real.log_one (hle h) (Real.log_one ▸ hle h), h₂, F.extend_trans]
    · have h1 : expDilate U (Real.log t + Real.log s) ≤ W := by
        have := hle h''
        rwa [Real.log_mul h'.1.ne' h.1.ne'] at this
      rw [hcongr (Real.log_mul h'.1.ne' h.1.ne') (hle h'') h1, Category.assoc,
        ← Category.assoc (F.extend (hle h)), h₄, Category.assoc, ← Category.assoc, h₃,
        Category.assoc, F.extend_trans, F.extend_trans]
    · change (F.extend (hle hz)).f r ((σ W (Real.log t)).f r _) = _
      rw [h₅, F.extend_mul]
      exact (F.mul_extend (hle hx) (hle hy) hU' hV' hd' hr _ _).symm
    · change (F.extend (hle h)).f 0 ((σ ⊥ (Real.log t)).f 0 _) = _
      rw [h₆]
      exact congr(($((F.extend_trans bot_le (hle h)).trans (F.extend_refl ⊥))).f 0 F.one)
    · obtain ⟨g, hg, h⟩ := h₇ U V p a φ hφ
      have hm : MapsTo Real.log (dilationDomain U V) {s | expDilate U s ≤ V} := fun t ht => hle ht
      refine ⟨g ∘ Real.log, hg.comp (Real.contDiffOn_log.mono fun t ht => ht.1.ne') hm,
        fun t ht => ⟨(h _ (hle ht)).1, ?_⟩⟩
      exact ((h _ (hle ht)).2.comp t (Real.hasDerivAt_log ht.1.ne').hasDerivWithinAt hm).congr_deriv
        (_root_.mul_comm _ _)
    · funext U s
      exact (hcongr (Real.log_exp s) _ le_rfl).trans (by rw [F.extend_refl, Category.comp_id])
    · refine eq_of_toExpDilate_eq h.1 (h.2.trans ?_)
      funext U s
      exact ((hcongr (Real.log_exp s) _ le_rfl).trans
        (by rw [F.extend_refl, Category.comp_id])).symm

end PrefactorizationAlgebra.DilationAction
