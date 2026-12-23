import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.SatakeTheory.NerveCartesian

/-!
# The Beck–Chevalley condition for functors

The nerve of a functor is a Beck–Chevalley fibration exactly when the functor is a bifibration in
the sense of ordinary category theory, with the classical Beck–Chevalley condition: over a pullback
square, if two opposite sides are Cartesian and the third is coCartesian, then so is the fourth.

## Main results

* `ComplementaryLemmas.isBeckChevalleyFibrationFor_nerveMap_iff`.
-/

universe u v

open CategoryTheory SSet Simplicial Opposite

namespace ComplementaryLemmas

variable {E B : Type u} [Category.{v} E] [Category.{v} B] (F : E ⥤ B)

/-- The edge of a morphism is coCartesian for the nerve of a functor exactly when the morphism is
coCartesian for the functor. -/
theorem isCocartesianEdge_nerveMap_iff {x y : E} (f : x ⟶ y) :
    IsCocartesianEdge (nerveMap F) (ComposableArrows.mk₁ f) ↔
      ∀ ⦃z : E⦄ (g : x ⟶ z) (w : F.obj y ⟶ F.obj z), F.map f ≫ w = F.map g →
        ∃! h : y ⟶ z, F.map h = w ∧ f ≫ h = g :=
  Iff.trans ⟨InfinityCat.isCoCartesianEdge_of_iso (q := nerveMap F) (.refl _) (.refl _) rfl,
    InfinityCat.isCocartesianEdge_of_iso (p := nerveMap F) (.refl _) (.refl _) rfl⟩
    (InfinityCat.isCoCartesianEdge_nerveMap_mk₁_iff F f)

/-- The edges of the image of a triangle of a nerve. -/
theorem mk₁_map_eq_edge {x y z : E} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z}
    (T : Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk g) (nerve.edgeMk h))
    {x' y' z' : (nerve B) _⦋0⦌} {f' : Edge x' y'} {g' : Edge y' z'} {h' : Edge x' z'}
    (T' : Edge.CompStruct f' g' h') (hT : (nerveMap F).app _ T.simplex = T'.simplex) :
    ComposableArrows.mk₁ (F.map f) = f'.edge ∧ ComposableArrows.mk₁ (F.map g) = g'.edge :=
  ⟨(nerveMap_app_mk₁ F f).symm.trans
      ((T.map (nerveMap F)).d₂.symm.trans ((congrArg ((nerve B).δ 2) hT).trans T'.d₂)),
    (nerveMap_app_mk₁ F g).symm.trans
      ((T.map (nerveMap F)).d₀.symm.trans ((congrArg ((nerve B).δ 0) hT).trans T'.d₀))⟩

variable {F}

/-- A morphism between the targets of two coCartesian morphisms is invertible if its image is. -/
theorem isIso_of_isCocartesianEdge {x y z : E} {f : x ⟶ y} {v : y ⟶ z} [IsIso (F.map v)]
    (hf : IsCocartesianEdge (nerveMap F) (ComposableArrows.mk₁ f))
    (hv : IsCocartesianEdge (nerveMap F) (ComposableArrows.mk₁ (f ≫ v))) : IsIso v := by
  rw [isCocartesianEdge_nerveMap_iff] at hf hv
  obtain ⟨u, ⟨hu, hfu⟩, -⟩ := hv f (inv (F.map v)) (by simp)
  refine ⟨u, (hf f (𝟙 _) (by simp)).unique ⟨by simp [hu], ?_⟩ (by simp),
    (hv (f ≫ v) (𝟙 _) (by simp)).unique ⟨by simp [hu], ?_⟩ (by simp)⟩
  · rw [← Category.assoc, hfu]
  · rw [← Category.assoc, hfu]

/-- A coCartesian morphism followed by an isomorphism is coCartesian. -/
theorem isCocartesianEdge_comp_isIso {x y z : E} {f : x ⟶ y} (v : y ⟶ z) [IsIso v]
    (hf : IsCocartesianEdge (nerveMap F) (ComposableArrows.mk₁ f)) :
    IsCocartesianEdge (nerveMap F) (ComposableArrows.mk₁ (f ≫ v)) := by
  rw [isCocartesianEdge_nerveMap_iff] at hf ⊢
  intro t g w hw
  obtain ⟨k, ⟨hk, hfk⟩, hu⟩ := hf g (F.map v ≫ w) (by rw [← hw, F.map_comp, Category.assoc])
  refine ⟨inv v ≫ k, ⟨by simp [hk], by simp [hfk]⟩, fun l hl => ?_⟩
  rw [← hu (v ≫ l) ⟨by simp [hl.1], by simpa using hl.2⟩, IsIso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The degenerate triangle on a morphism, up to an equality of objects. -/
theorem mk₂_eqToHom {x y y' : B} (f : x ⟶ y) (h : y = y') :
    ComposableArrows.mk₂ (f ≫ eqToHom h) (eqToHom h.symm) =
      (nerve B).σ 1 (ComposableArrows.mk₁ f) := by
  subst h
  exact ComposableArrows.ext₂ rfl rfl rfl (by simp; rfl) (by simp; rfl)

variable (F)

/-- **The Beck–Chevalley condition for a functor.** The nerve of a functor is a Beck–Chevalley
fibration for a class of squares, those of the pullback squares of the base, exactly when every
morphism of the base into the image of an object has a Cartesian lift, every morphism out of it has
a coCartesian lift, and over a pullback square with two opposite Cartesian sides and one coCartesian
side the last side is coCartesian too. -/
theorem isBeckChevalleyFibrationFor_nerveMap_iff
    {squares : ∀ ⦃x'' x y'' y : (nerve B) _⦋0⦌⦄ ⦃f'' : Edge x'' y''⦄ ⦃g : Edge y'' y⦄
      ⦃g'' : Edge x'' x⦄ ⦃f : Edge x y⦄ ⦃h : Edge x'' y⦄, Edge.CompStruct f'' g h →
      Edge.CompStruct g'' f h → Prop}
    (hS : ∀ ⦃x'' x y'' y : (nerve B) _⦋0⦌⦄ ⦃f'' : Edge x'' y''⦄ ⦃g : Edge y'' y⦄
      ⦃g'' : Edge x'' x⦄ ⦃f : Edge x y⦄ ⦃h : Edge x'' y⦄ (τ₁ : Edge.CompStruct f'' g h)
      (τ₂ : Edge.CompStruct g'' f h), squares τ₁ τ₂ ↔ IsPullback (nerve.homEquiv g'')
        (nerve.homEquiv f'') (nerve.homEquiv f) (nerve.homEquiv g)) :
    IsBeckChevalleyFibrationFor (nerveMap F) squares ↔
      (∀ (c : E) {x : B} (s : x ⟶ F.obj c), ∃ (e : E) (φ : e ⟶ c) (h : F.obj e = x),
        F.map φ = eqToHom h ≫ s ∧ IsCartesianEdge (nerveMap F) (ComposableArrows.mk₁ φ)) ∧
      (∀ (c : E) {x : B} (s : F.obj c ⟶ x), ∃ (e : E) (φ : c ⟶ e) (h : x = F.obj e),
        F.map φ = s ≫ eqToHom h ∧ IsCocartesianEdge (nerveMap F) (ComposableArrows.mk₁ φ)) ∧
      ∀ ⦃c'' c d e : E⦄ (a : c'' ⟶ c) (b' : c ⟶ d) (b : c'' ⟶ e) (a' : e ⟶ d), a ≫ b' = b ≫ a' →
        IsPullback (F.map a) (F.map b) (F.map b') (F.map a') →
        IsCartesianEdge (nerveMap F) (ComposableArrows.mk₁ a) →
        IsCartesianEdge (nerveMap F) (ComposableArrows.mk₁ a') →
        IsCocartesianEdge (nerveMap F) (ComposableArrows.mk₁ b') →
        IsCocartesianEdge (nerveMap F) (ComposableArrows.mk₁ b) := by
  constructor
  · rintro ⟨-, hc, hc', hF⟩
    refine ⟨fun c x s => ?_, fun c x s => ?_, fun c'' c d e a b' b a' w hp ha ha' hb' => ?_⟩
    · obtain ⟨φ, h₀, hφ, h⟩ := hc (nerveEquiv.symm c) (ComposableArrows.mk₁ s)
        (ComposableArrows.ext₀ rfl)
      obtain ⟨e, c', φ, rfl⟩ := ComposableArrows.mk₁_surjective φ
      obtain rfl : c' = c := congrArg nerveEquiv h₀
      obtain ⟨h₁, h₂, hφ⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1
        ((nerveMap_app_mk₁ F φ).symm.trans hφ)
      exact ⟨e, φ, h₁, hφ.trans (by rw [eqToHom_refl, Category.comp_id]), h⟩
    · obtain ⟨φ, h₀, hφ, h⟩ := hc' (nerveEquiv.symm c) (ComposableArrows.mk₁ s)
        (ComposableArrows.ext₀ rfl)
      obtain ⟨c', e, φ, rfl⟩ := ComposableArrows.mk₁_surjective φ
      obtain rfl : c' = c := congrArg nerveEquiv h₀
      obtain ⟨h₁, h₂, hφ⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1
        ((nerveMap_app_mk₁ F φ).symm.trans hφ)
      exact ⟨e, φ, h₂.symm, hφ.trans (by rw [eqToHom_refl, Category.id_comp]), h⟩
    · obtain ⟨φ, h₀, hφ, h⟩ := hc' (nerveEquiv.symm c'') (ComposableArrows.mk₁ (F.map b))
        (ComposableArrows.ext₀ rfl)
      obtain ⟨c', e', φ, rfl⟩ := ComposableArrows.mk₁_surjective φ
      obtain rfl : c' = c'' := congrArg nerveEquiv h₀
      obtain ⟨h₁, h₂, hφ⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1
        ((nerveMap_app_mk₁ F φ).symm.trans hφ)
      rw [eqToHom_refl, Category.id_comp] at hφ
      obtain ⟨v, ⟨hv, rfl⟩, -⟩ := (isCocartesianEdge_nerveMap_iff F φ).1 h b (eqToHom h₂)
        (by rw [hφ, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
      let T {C : Type u} [Category.{v} C] {x y z : C} (f : x ⟶ y) (g : y ⟶ z) (h : x ⟶ z)
          (w : f ≫ g = h) : Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk g) (nerve.edgeMk h) :=
        .mk (ComposableArrows.mk₂ f g) (nerve.δ₂_mk₂_eq _ _) (nerve.δ₀_mk₂_eq _ _)
          ((nerve.δ₁_mk₂_eq _ _).trans (congrArg ComposableArrows.mk₁ w))
      obtain ⟨I⟩ := hF (T (F.map (φ ≫ v)) (F.map a') (F.map (a ≫ b')) (by rw [← F.map_comp, w]))
        (T (F.map a) (F.map b') (F.map (a ≫ b')) (F.map_comp _ _).symm)
        ((hS _ _).2 (by simp only [nerve.homEquiv_edgeMk]; exact hp)) (T a b' (a ≫ b') rfl)
        (T (φ ≫ v) a' (a ≫ b') w.symm) (T φ v (φ ≫ v) rfl) ha hb' ha' h
        (InfinityCat.nerveMap_app_mk₂ F _ _) (InfinityCat.nerveMap_app_mk₂ F _ _)
        ((InfinityCat.nerveMap_app_mk₂ F _ _).trans (by
          have := mk₂_eqToHom (F.map (φ ≫ v)) h₂.symm
          rwa [← hφ, ← hv] at this))
      have h₁ := nerve.homEquiv_comp I.homInvId
      have h₂ := nerve.homEquiv_comp I.invHomId
      rw [nerve.homEquiv_id, nerve.homEquiv_edgeMk] at h₁ h₂
      have : IsIso v := ⟨nerve.homEquiv I.inv, h₁, h₂⟩
      exact isCocartesianEdge_comp_isIso v h
  · rintro ⟨hc, hc', hF⟩
    refine ⟨InfinityCat.innerFibration_nerveMap F, fun c s hs => ?_, fun c s hs => ?_, ?_⟩
    · obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective c
      obtain ⟨x, y, s, rfl⟩ := ComposableArrows.mk₁_surjective s
      obtain rfl : y = F.obj c := congrArg nerveEquiv hs
      obtain ⟨e, φ, rfl, hφ, h⟩ := hc c s
      refine ⟨ComposableArrows.mk₁ φ, ComposableArrows.ext₀ rfl, ?_, h⟩
      rw [nerveMap_app_mk₁, hφ, eqToHom_refl, Category.id_comp]
    · obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective c
      obtain ⟨x, y, s, rfl⟩ := ComposableArrows.mk₁_surjective s
      obtain rfl : x = F.obj c := congrArg nerveEquiv hs
      obtain ⟨e, φ, rfl, hφ, h⟩ := hc' c s
      refine ⟨ComposableArrows.mk₁ φ, ComposableArrows.ext₀ rfl, ?_, h⟩
      rw [nerveMap_app_mk₁, hφ, eqToHom_refl, Category.comp_id]
    · intro x'' x y'' y f'' g g'' f h τ₁ τ₂ hτ c'' c d e e' a b' a' b v w k T₁ T₂ T₃ ha hb' ha' hb
        h₁ h₂ h₃
      obtain ⟨c'', rfl⟩ := nerveEquiv.symm.surjective c''
      obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective c
      obtain ⟨d, rfl⟩ := nerveEquiv.symm.surjective d
      obtain ⟨e, rfl⟩ := nerveEquiv.symm.surjective e
      obtain ⟨e', rfl⟩ := nerveEquiv.symm.surjective e'
      obtain ⟨a, rfl⟩ := nerve.edgeMk_surjective a
      obtain ⟨b', rfl⟩ := nerve.edgeMk_surjective b'
      obtain ⟨a', rfl⟩ := nerve.edgeMk_surjective a'
      obtain ⟨b, rfl⟩ := nerve.edgeMk_surjective b
      obtain ⟨v, rfl⟩ := nerve.edgeMk_surjective v
      obtain ⟨w, rfl⟩ := nerve.edgeMk_surjective w
      obtain ⟨k, rfl⟩ := nerve.edgeMk_surjective k
      have e₁ := (nerve.nonempty_compStruct_iff _ _ _).1 ⟨T₁⟩
      have e₂ := (nerve.nonempty_compStruct_iff _ _ _).1 ⟨T₂⟩
      obtain rfl := (nerve.nonempty_compStruct_iff _ _ _).1 ⟨T₃⟩
      obtain ⟨k₁, k₂⟩ := mk₁_map_eq_edge F T₁ τ₂ h₁
      obtain ⟨k₃, k₄⟩ := mk₁_map_eq_edge F T₂ τ₁ h₂
      obtain rfl : x'' = nerveEquiv.symm (F.obj c'') :=
        g''.src_eq.symm.trans ((congrArg _ k₁.symm).trans (nerve.edgeMk (F.map a)).src_eq)
      obtain rfl : x = nerveEquiv.symm (F.obj c) :=
        g''.tgt_eq.symm.trans ((congrArg _ k₁.symm).trans (nerve.edgeMk (F.map a)).tgt_eq)
      obtain rfl : y'' = nerveEquiv.symm (F.obj e') :=
        g.src_eq.symm.trans ((congrArg _ k₄.symm).trans (nerve.edgeMk (F.map a')).src_eq)
      obtain rfl : y = nerveEquiv.symm (F.obj d) :=
        g.tgt_eq.symm.trans ((congrArg _ k₄.symm).trans (nerve.edgeMk (F.map a')).tgt_eq)
      obtain rfl : nerve.edgeMk (F.map a) = g'' := Edge.ext k₁
      obtain rfl : nerve.edgeMk (F.map b') = f := Edge.ext k₂
      obtain rfl : nerve.edgeMk (F.map (b ≫ v)) = f'' := Edge.ext k₃
      obtain rfl : nerve.edgeMk (F.map a') = g := Edge.ext k₄
      have hp := (hS τ₁ τ₂).1 hτ
      simp only [nerve.homEquiv_edgeMk] at hp
      have : IsIso (F.map v) := by
        have h := (mk₁_map_eq_edge F T₃ (Edge.CompStruct.compId _) h₃).2
        rw [← nerve.edgeMk_id, nerve.edgeMk_edge, InfinityCat.mk₁_eq_mk₁_iff] at h
        obtain ⟨h₁, h₂, h⟩ := h
        rw [h]
        infer_instance
      have : IsIso v := isIso_of_isCocartesianEdge hb
        (hF a b' (b ≫ v) a' (e₁.trans e₂.symm) hp ha ha' hb')
      refine ⟨⟨nerve.edgeMk (inv v), ?_, ?_⟩⟩
      · rw [← nerve.edgeMk_id]
        exact ((nerve.nonempty_compStruct_iff _ _ _).2 (IsIso.hom_inv_id v)).some
      · rw [← nerve.edgeMk_id]
        exact ((nerve.nonempty_compStruct_iff _ _ _).2 (IsIso.inv_hom_id v)).some

end ComplementaryLemmas
