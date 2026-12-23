/-
The functor of values of surgery rules.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.ValueBand

/-!
# The functor of values

When the value of a Morse function with distinct critical values does not depend on the function,
it is the value of the class of the bordism: this is multiplicative and extends the values of the
diffeomorphisms.

## Main results

* `BordismPresentation.Surgery.Rules.exists_functor`: the values of classes, given that values do
  not depend on the function.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter CategoryTheory BordismB

noncomputable section

namespace BordismPresentation.Surgery.Rules

universe v u

variable {D : Type u} [Category.{v} D] {R : Rules D} {L M : ClosedOrientedManifold 2}

/-- When values do not depend on the function, representatives of one class have one value,
whatever the functions and the intervals. -/
theorem HasValue.unique_of_mk_eq
    (hind : ∀ {L M : ClosedOrientedManifold 2} (W : BordismB L M) {f g : W.carrier → ℝ} {a b : ℝ}
      {v w : R.obj L ⟶ R.obj M}, R.HasValue W f a b v → R.HasValue W g a b w → v = w)
    {W W' : BordismB L M} (e : Hom.mk W = Hom.mk W') {f : W.carrier → ℝ} {f' : W'.carrier → ℝ}
    {a b a' b' : ℝ} {v w : R.obj L ⟶ R.obj M} (hv : R.HasValue W f a b v)
    (hw : R.HasValue W' f' a' b' w) : v = w := by
  obtain ⟨g, hg⟩ := hv.exists_stretch (a' := 0) (b' := max (b - a) (b' - a'))
    (by rw [sub_zero]; exact le_max_left _ _)
  obtain ⟨g', hg'⟩ := hw.exists_stretch (a' := 0) (b' := max (b - a) (b' - a'))
    (by rw [sub_zero]; exact le_max_right _ _)
  obtain ⟨ψ, hψ, hi, ho⟩ := Hom.mk_eq_mk_iff.1 e
  have h := hg.isMorseFunctionOn
  have hback : ∀ {A : ClosedOrientedManifold 2} {c : EuclideanHalfSpace 1 × A.carrier → W.carrier}
      {c' : EuclideanHalfSpace 1 × A.carrier → W'.carrier} {s : ℝ → ℝ},
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × A.carrier, p.1.1 0 < ε →
        g (c p) = s (p.1.1 0)) →
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × A.carrier, p.1.1 0 < ε → ψ (c p) = c' p) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × A.carrier, p.1.1 0 < ε →
        g (ψ.symm (c' p)) = s (p.1.1 0) := by
    rintro A c c' s ⟨ε, hε, he⟩ ⟨δ, hδ, hd⟩
    refine ⟨min ε δ, lt_min hε hδ, fun p hp => ?_⟩
    rw [← hd p (hp.trans_le (min_le_right _ _)), ψ.symm_apply_apply]
    exact he p (hp.trans_le (min_le_left _ _))
  have h' : IsMorseFunctionOn W' (g ∘ ψ.symm) 0 (max (b - a) (b' - a')) :=
    (h.comp h.lt ψ.symm.contMDiff (fun x _ => ψ.symm.isLocalDiffeomorph x)
      (hback h.inCollar hi) (hback h.outCollar ho) fun x hx => h.mem_Ioo _ fun hb => by
        have hint := ((ψ.symm.isLocalDiffeomorph x).isInteriorPoint_iff (by simp)).1
          (((𝓡∂ (2 + 1)).isInteriorPoint_or_isBoundaryPoint x).resolve_right hx)
        exact ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hint hb).1
  obtain ⟨εi, hεi, hi'⟩ := hi
  obtain ⟨εo, hεo, ho'⟩ := ho
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  obtain ⟨v', hv', hvv'⟩ := hg.exists_transport h' ψ hψ
    (fun x => congrArg g (ψ.symm_apply_apply x))
    (Diffeomorph.refl (𝓡 2) L.carrier ∞) (preserves_refl L)
    (Diffeomorph.refl (𝓡 2) M.carrier ∞) (preserves_refl M)
    (fun x => hi' _ (by rw [h0]; exact hεi)) (fun y => ho' _ (by rw [h0]; exact hεo))
  rw [R.map_ofDiffeo_refl, R.map_ofDiffeo_refl, Category.comp_id, Category.id_comp] at hvv'
  exact hvv'.trans (hind W' hv' hg')

/-- **The functor of values.**  When values do not depend on the function, a class has the value
of any Morse function with distinct critical values on a representative; these values are
multiplicative and those of the classes of diffeomorphisms are the given ones. -/
theorem exists_functor (R : Rules D)
    (hind : ∀ {L M : ClosedOrientedManifold 2} (W : BordismB L M) {f g : W.carrier → ℝ} {a b : ℝ}
      {v w : R.obj L ⟶ R.obj M}, R.HasValue W f a b v → R.HasValue W g a b w → v = w) :
    ∃ G : ∀ {L M : ClosedOrientedManifold 2}, (L ⟶ M) → (R.obj L ⟶ R.obj M),
      (∀ {L M N : ClosedOrientedManifold 2} (x : L ⟶ M) (y : M ⟶ N), G (x ≫ y) = G x ≫ G y) ∧
      (∀ {L M : ClosedOrientedManifold 2} (x : L ⟶ M) (hx : Generation.diffeoClasses 2 x),
        G x = R.map x hx) ∧
      ∀ {L M : ClosedOrientedManifold 2} (x : L ⟶ M) (W : BordismB L M) (f : W.carrier → ℝ)
        (a b : ℝ) (v : R.obj L ⟶ R.obj M), x = Hom.mk W → R.HasValue W f a b v → G x = v := by
  have hG : ∀ {L M : ClosedOrientedManifold 2} (x : L ⟶ M), ∃ w, ∀ (W : BordismB L M)
      (f : W.carrier → ℝ) (a b : ℝ) (v : R.obj L ⟶ R.obj M),
      x = Hom.mk W → R.HasValue W f a b v → w = v := by
    intro L M x
    obtain ⟨W, rfl⟩ := Hom.exists_rep x
    obtain ⟨f, hf, hinj⟩ := exists_isMorseFunctionOn W
    obtain ⟨v, hv⟩ := exists_hasValue R hf hinj
    exact ⟨v, fun W' f' a b w e hw => hv.unique_of_mk_eq hind e hw⟩
  choose G hG using @hG
  refine ⟨@G, fun {L M N} x y => ?_, fun {L M} x hx => ?_,
    fun {L M} x W f a b v => hG x W f a b v⟩
  · obtain ⟨W₁, rfl⟩ := Hom.exists_rep x
    obtain ⟨W₂, rfl⟩ := Hom.exists_rep y
    obtain ⟨f₁, h₁, hi₁⟩ := exists_isMorseFunctionOn W₁
    obtain ⟨f₂, h₂, hi₂⟩ := exists_isMorseFunctionOn W₂
    obtain ⟨v₁, hv₁⟩ := exists_hasValue R h₁ hi₁
    obtain ⟨v₂, hv₂⟩ := exists_hasValue R h₂ hi₂
    have hv₂' := hv₂.add_const 1
    rw [zero_add] at hv₂'
    obtain ⟨X, j₁, j₂, f, hgl, hX, hf₁, hf₂, hP₁, hP₂, hcl⟩ :=
      exists_isGluing_isPart h₁ hv₂'.isMorseFunctionOn
    have hinj : InjOn f {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} := by
      have hl : ∀ w, Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f (j₁ w) → f (j₁ w) < 1 ∧
          Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f₁ w := fun w hw => by
        obtain ⟨hM, hC⟩ := hP₁.isMorseFunctionOn hX
        exact ⟨(hM.apply_mem_Ioo_of_isCriticalPoint (hC.ge hw :)).2, hf₁ ▸ (hC.ge hw :)⟩
      have hr : ∀ w, Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f (j₂ w) → 1 < f (j₂ w) ∧
          Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (fun z => f₂ z + 1) w := fun w hw => by
        obtain ⟨hM, hC⟩ := hP₂.isMorseFunctionOn hX
        exact ⟨(hM.apply_mem_Ioo_of_isCriticalPoint (hC.ge hw :)).1, hf₂ ▸ (hC.ge hw :)⟩
      intro x hx y hy e
      rcases hgl.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;>
        rcases hgl.exists_eq y with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · exact congrArg j₁ (hi₁ (hl w hx).2 (hl z hy).2
          ((congrFun hf₁ w).symm.trans (e.trans (congrFun hf₁ z))))
      · exact absurd (e ▸ (hl w hx).1) (hr z hy).1.not_gt
      · exact absurd (e ▸ (hr w hx).1) (hl z hy).1.not_gt
      · exact congrArg j₂ (hv₂'.injOn (hr w hx).2 (hr z hy).2
          ((congrFun hf₂ w).symm.trans (e.trans (congrFun hf₂ z))))
    obtain ⟨εi, hεi, hi'⟩ := hgl.exists_inCollar
    have hcut : IsCut X f 0 1 (1 + 1) W₁ W₂ j₁ j₂ :=
      ⟨hP₁, hP₂, fun x => hi' _ (by
        rw [show (Manifold.halfLineMk 0).1 0 = 0 from Manifold.halfLineCoord_mk_of_nonneg le_rfl]
        exact hεi), hgl.outCollar_zero, hgl.seam, hcl⟩
    have hval := HasValue.comp (R := R) hX hinj hcut (hf₁ ▸ hv₁) (hf₂ ▸ hv₂')
    refine (hG _ X f _ _ _ hcl hval).trans ?_
    rw [hG _ W₁ f₁ _ _ _ rfl hv₁, hG _ W₂ f₂ _ _ _ rfl hv₂]
  · obtain ⟨g, hg, rfl⟩ := hx
    obtain ⟨f, hf, hC⟩ := exists_isMorseFunctionOn_ofDiffeo (zero_lt_one' ℝ) g hg
    exact hG _ _ f 0 1 _ rfl (.regular hf hC (Generation.diffeoClasses.ofDiffeo g hg))

end BordismPresentation.Surgery.Rules
