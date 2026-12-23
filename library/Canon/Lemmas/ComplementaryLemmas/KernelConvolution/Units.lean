import Canon.Lemmas.ComplementaryLemmas.KernelConvolution.Pentagon

/-!
# The unit kernel

The direct image of the structure sheaf along the diagonal of `X` acts trivially.
-/

universe v u v₁ u₁

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal AlgebraicGeometry Limits

noncomputable section

namespace ComplementaryLemmas.KernelConvolution

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {X S : C} (f : X ⟶ S)
  (F : SheafFormalism.{v, u, v₁, u₁} C)

/-- The direct image of the structure sheaf along the diagonal of `X`, with base change along the
morphisms in `P`. -/
structure UnitKernel (P : MorphismProperty C) where
  /-- The direct image of the structure sheaf. -/
  obj : F.D (pullback f f)
  /-- The map to the structure sheaf over the diagonal. -/
  ev {T : C} {u : T ⟶ pullback f f} (h : u ≫ pullback.fst f f = u ≫ pullback.snd f f) :
    (F.pull u).obj obj ⟶ 𝟙_ (F.D T)
  ev_pull {T' T : C} (φ : T' ⟶ T) {u : T ⟶ pullback f f} {u' : T' ⟶ pullback f f} (hu : φ ≫ u = u')
    (h : u ≫ pullback.fst f f = u ≫ pullback.snd f f)
    (h' : u' ≫ pullback.fst f f = u' ≫ pullback.snd f f) :
    ev h' = (pullIso F hu obj).hom ≫ (F.pull φ).map (ev h) ≫ η (F.pull φ)
  isStable {T' T : C} {φ : T' ⟶ T} {y : T' ⟶ X} {u : T ⟶ pullback f f} (hu : P u)
    (sq : IsPullback φ y u (pullback.diagonal f)) {u' : T' ⟶ pullback f f} (h : φ ≫ u = u')
    (h' : u' ≫ pullback.fst f f = u' ≫ pullback.snd f f) (M : F.D T) :
    IsUniversal F φ (δ (F.pull φ) M ((F.pull u).obj obj) ≫
      (𝟙 ((F.pull φ).obj M) ⊗ₘ ((pullIso F h obj).inv ≫ ev h')))

variable {f F} {W Q : C} {a : W ⟶ X} {b : W ⟶ Q} {g : Q ⟶ S}

namespace Action

variable (B : Action f a b F)

/-- The maps to `K ⊗ G` are compatible with a change of `T`. -/
lemma ev_pull' {T' T : C} (φ : T' ⟶ T) {u : T ⟶ pullback f f} {w' w : T ⟶ W}
    (h : IsComposite f a b u w' w) {u₁ : T' ⟶ pullback f f} {w₁' w₁ : T' ⟶ W}
    (h₁ : IsComposite f a b u₁ w₁' w₁) (hu : φ ≫ u = u₁) (hw' : φ ≫ w' = w₁') (hw : φ ≫ w = w₁)
    (K : F.D (pullback f f)) (G : F.D W) :
    B.ev h₁ K G ≫ ((pullIso F hu K).hom ⊗ₘ (pullIso F hw' G).hom) =
      (pullIso F hw _).hom ≫ (F.pull φ).map (B.ev h K G) ≫ δ (F.pull φ) _ _ := by
  subst hu hw' hw
  exact B.ev_pull φ h K G

variable {P : MorphismProperty C} (O : UnitKernel f F P)

/-- The unit acts trivially: the map from left to right. -/
def leftUnitorHom (G : F.D W) : (B.act.obj O.obj).obj G ⟶ G :=
  (F.pullId W).inv.app _ ≫ B.ev (u := a ≫ pullback.diagonal f) (w' := 𝟙 W) (w := 𝟙 W)
    ⟨by simp, by simp, rfl⟩ O.obj G ≫ (O.ev (by simp) ⊗ₘ 𝟙 _) ≫ (λ_ _).hom ≫ (F.pullId W).hom.app G

/-- The map `O · G ⟶ G` over an arbitrary point. -/
@[reassoc]
lemma leftUnitorHom_ev {T : C} {u : T ⟶ pullback f f} {w : T ⟶ W} (h : IsComposite f a b u w w)
    (G : F.D W) : (F.pull w).map (B.leftUnitorHom O G) =
      B.ev h O.obj G ≫ (O.ev (h.fst.trans h.snd.symm) ⊗ₘ 𝟙 _) ≫ (λ_ _).hom := by
  have h₀ : IsComposite f a b (a ≫ pullback.diagonal f) (𝟙 W) (𝟙 W) := ⟨by simp, by simp, rfl⟩
  have hu : w ≫ a ≫ pullback.diagonal f = u :=
    pullback.hom_ext (by simp [h.fst]) (by simp [h.snd])
  have e₁ := B.ev_pull' w h₀ h hu (Category.comp_id w) (Category.comp_id w) O.obj G
  have e₂ := O.ev_pull w hu (h₀.fst.trans h₀.snd.symm) (h.fst.trans h.snd.symm)
  have e₃ := δ_natural (F.pull w) (O.ev (h₀.fst.trans h₀.snd.symm)) (𝟙 ((F.pull (𝟙 W)).obj G))
  have e₄ := left_unitality_hom (F.pull w) ((F.pull (𝟙 W)).obj G)
  rw [CategoryTheory.Functor.map_id] at e₃
  rw [← tensorHom_id] at e₄
  have e₅ : (F.pull w).map ((F.pullId W).hom.app G) ≫ (pullIso F (Category.comp_id w) G).hom =
      𝟙 _ := by
    rw [pullIso_comp_id, ← Functor.map_comp, Iso.hom_inv_id_app]
    exact (F.pull w).map_id _
  rw [leftUnitorHom, ← cancel_mono (pullIso F (Category.comp_id w) G).hom]
  simp only [Functor.map_comp, Category.assoc, e₅]
  have e₆ : ((pullIso F hu O.obj).hom ≫ (F.pull w).map (O.ev (h₀.fst.trans h₀.snd.symm)) ≫
      η (F.pull w) ⊗ₘ (pullIso F (Category.comp_id w) G).hom) =
        ((pullIso F hu O.obj).hom ⊗ₘ (pullIso F (Category.comp_id w) G).hom) ≫
          ((F.pull w).map (O.ev (h₀.fst.trans h₀.snd.symm)) ⊗ₘ 𝟙 _) ≫ (η (F.pull w) ⊗ₘ 𝟙 _) := by
    simp only [tensorHom_comp_tensorHom, Category.comp_id]
  rw [← pullIso_comp_id, ← leftUnitor_naturality, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    e₂]
  simp only [Category.comp_id, Category.id_comp]
  rw [e₆, Category.assoc, Category.assoc, reassoc_of% e₁, reassoc_of% e₃, e₄]

/-- The point with equal first coordinates. -/
lemma _root_.ComplementaryLemmas.KernelConvolution.isComposite_diagonal :
    IsComposite f a b (a ≫ pullback.diagonal f) (𝟙 W) (𝟙 W) :=
  ⟨by simp, by simp, rfl⟩

/-- The unit acts trivially. -/
lemma isIso_leftUnitorHom (hW : IsPullback a b f g)
    (hP : ∀ {T : C} {u : T ⟶ pullback f f} {w' w : T ⟶ W}, IsComposite f a b u w' w →
      IsPullback w (u ≫ pullback.snd f f) (a ≫ f) f → P u) (G : F.D W) :
    IsIso (B.leftUnitorHom O G) := by
  obtain ⟨T, p, v, w, hv, sq⟩ := exists_step hW (𝟙 W)
  obtain ⟨φ, hp, hv', hw'⟩ := exists_lift hW hv sq (𝟙 W)
    (by simpa using isComposite_diagonal (a := a) (b := b))
  rw [Category.comp_id] at hv
  rw [Category.id_comp] at sq
  have sqφ : IsPullback φ a v (pullback.diagonal f) := by
    refine ⟨⟨hv'⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ p) (fun s => ?_) (fun s => ?_)
      fun s m hm _ => ?_⟩⟩
    · have e := s.condition
      have e₁ : s.fst ≫ p ≫ a = s.snd := by
        rw [← hv.fst, reassoc_of% e, pullback.diagonal_fst, Category.comp_id]
      refine sq.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, hp, Category.comp_id]
      · rw [Category.assoc, Category.assoc, reassoc_of% hv', pullback.diagonal_snd,
          Category.comp_id,
          e₁, reassoc_of% e, pullback.diagonal_snd, Category.comp_id]
    · have e := s.condition
      rw [Category.assoc, ← hv.fst, reassoc_of% e, pullback.diagonal_fst, Category.comp_id]
    · rw [← hm, Category.assoc, hp, Category.comp_id]
  have h₀ := isComposite_diagonal (f := f) (a := a) (b := b)
  have h₁ := h₀.fst.trans h₀.snd.symm
  have e₁ := ((B.isUniversal hv sq O.obj G).comp (O.isStable (hP hv sq) sqφ hv' h₁
    ((F.pull w).obj G)).braid hp).isIso
  rw [← reassoc_of% B.ev_pull' φ hv h₀ hv' hw' hp O.obj G, tensorHom_comp_tensorHom,
    Iso.hom_inv_id_assoc, Category.comp_id] at e₁
  have e₂ : B.ev h₀ O.obj G ≫ (O.ev h₁ ⊗ₘ 𝟙 _) =
      (B.ev h₀ O.obj G ≫ (O.ev h₁ ⊗ₘ (pullIso F hw' G).hom)) ≫ (𝟙 _ ⊗ₘ (pullIso F hw' G).inv) := by
    rw [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, Iso.hom_inv_id]
  have e₃ : IsIso (B.ev h₀ O.obj G ≫ (O.ev h₁ ⊗ₘ 𝟙 _)) := by
    rw [e₂]
    infer_instance
  have e₄ : B.leftUnitorHom O G = (F.pullId W).inv.app _ ≫
      (B.ev h₀ O.obj G ≫ (O.ev h₁ ⊗ₘ 𝟙 _)) ≫ (λ_ _).hom ≫ (F.pullId W).hom.app G := by
    simp only [leftUnitorHom, Category.assoc]
  rw [e₄]
  infer_instance

section Right

variable (A : Action f (pullback.fst f f) (pullback.snd f f) F)

/-- Composition with the diagonal on the right. -/
lemma _root_.ComplementaryLemmas.KernelConvolution.isComposite_right : IsComposite f (pullback.fst f f)
    (pullback.snd f f) (𝟙 _) (pullback.snd f f ≫ pullback.diagonal f) (𝟙 _) :=
  ⟨rfl, by simp, by simp⟩

/-- The unit on the right: the map from left to right. -/
def rightUnitorHom (K : F.D (pullback f f)) : (A.act.obj K).obj O.obj ⟶ K :=
  (F.pullId _).inv.app _ ≫ A.ev isComposite_right K O.obj ≫ (𝟙 _ ⊗ₘ O.ev (by simp)) ≫
    (ρ_ _).hom ≫ (F.pullId _).hom.app K

/-- The map `K * O ⟶ K` over an arbitrary point. -/
@[reassoc]
lemma rightUnitorHom_ev {T : C} {u v : T ⟶ pullback f f}
    (h : IsComposite f (pullback.fst f f) (pullback.snd f f) u v u) (h' : v ≫ pullback.fst f f =
      v ≫ pullback.snd f f) (K : F.D (pullback f f)) : (F.pull u).map (A.rightUnitorHom O K) =
      A.ev h K O.obj ≫ (𝟙 _ ⊗ₘ O.ev h') ≫ (ρ_ _).hom := by
  have h₀ := isComposite_right (f := f)
  have h₁ : (pullback.snd f f ≫ pullback.diagonal f) ≫ pullback.fst f f =
    (pullback.snd f f ≫ pullback.diagonal f) ≫ pullback.snd f f := by simp
  have hv : u ≫ pullback.snd f f ≫ pullback.diagonal f = v :=
    pullback.hom_ext (by simp [h.snd]) (by simp [h.rest])
  have e₁ := A.ev_pull' u h₀ h (Category.comp_id u) hv (Category.comp_id u) K O.obj
  have e₂ := O.ev_pull u hv h₁ h'
  have e₃ := δ_natural (F.pull u) (𝟙 ((F.pull (𝟙 (pullback f f))).obj K)) (O.ev h₁)
  have e₄ := right_unitality_hom (F.pull u) ((F.pull (𝟙 (pullback f f))).obj K)
  rw [CategoryTheory.Functor.map_id] at e₃
  rw [← id_tensorHom] at e₄
  have e₅ : (F.pull u).map ((F.pullId _).hom.app K) ≫ (pullIso F (Category.comp_id u) K).hom =
      𝟙 _ := by
    rw [pullIso_comp_id, ← Functor.map_comp, Iso.hom_inv_id_app]
    exact (F.pull u).map_id _
  rw [rightUnitorHom, ← cancel_mono (pullIso F (Category.comp_id u) K).hom]
  simp only [Functor.map_comp, Category.assoc, e₅]
  have e₆ : ((pullIso F (Category.comp_id u) K).hom ⊗ₘ (pullIso F hv O.obj).hom ≫
      (F.pull u).map (O.ev h₁) ≫ η (F.pull u)) =
        ((pullIso F (Category.comp_id u) K).hom ⊗ₘ (pullIso F hv O.obj).hom) ≫
          (𝟙 _ ⊗ₘ (F.pull u).map (O.ev h₁)) ≫ (𝟙 _ ⊗ₘ η (F.pull u)) := by
    simp only [tensorHom_comp_tensorHom, Category.comp_id]
  rw [← pullIso_comp_id, ← rightUnitor_naturality, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    e₂]
  simp only [Category.comp_id, Category.id_comp]
  rw [e₆, Category.assoc, Category.assoc, reassoc_of% e₁, reassoc_of% e₃, e₄]

/-- The unit acts trivially on the right. -/
lemma isIso_rightUnitorHom (hP : ∀ {T : C} {u v w : T ⟶ pullback f f},
    IsComposite f (pullback.fst f f) (pullback.snd f f) u v w →
      IsPullback w (u ≫ pullback.snd f f) (pullback.fst f f ≫ f) f → P v) (K : F.D (pullback f f)) :
    IsIso (A.rightUnitorHom O K) := by
  have h₀ := isComposite_right (f := f)
  have hW := IsPullback.of_hasPullback f f
  obtain ⟨T, p, v, w, hv, sq⟩ := exists_step hW (𝟙 _)
  obtain ⟨φ, hp, hv', hw'⟩ := exists_lift hW hv sq (𝟙 _) (by simpa using h₀)
  rw [Category.comp_id] at hv
  rw [Category.id_comp] at sq
  have sqφ : IsPullback φ (pullback.snd f f) w (pullback.diagonal f) := by
    refine ⟨⟨hw'⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ p) (fun s => ?_) (fun s => ?_)
      fun s m hm _ => ?_⟩⟩
    · have e := s.condition
      refine sq.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, hp, Category.comp_id]
      · rw [Category.assoc, Category.assoc, reassoc_of% hv', hv.snd, reassoc_of% e,
          pullback.diagonal_fst, Category.comp_id, ← hv.rest, reassoc_of% e, pullback.diagonal_snd,
          Category.comp_id]
    · have e := s.condition
      rw [Category.assoc, ← hv.rest, reassoc_of% e, pullback.diagonal_snd, Category.comp_id]
    · rw [← hm, Category.assoc, hp, Category.comp_id]
  have h₁ : (pullback.snd f f ≫ pullback.diagonal f) ≫ pullback.fst f f =
    (pullback.snd f f ≫ pullback.diagonal f) ≫ pullback.snd f f := by simp
  have e₁ := ((A.isUniversal hv sq K O.obj).comp (O.isStable (hP hv sq) sqφ hw' h₁
    ((F.pull v).obj K)) hp).isIso
  rw [← reassoc_of% A.ev_pull' φ hv h₀ hv' hw' hp K O.obj, tensorHom_comp_tensorHom,
    Iso.hom_inv_id_assoc, Category.comp_id] at e₁
  have e₂ : A.ev h₀ K O.obj ≫ (𝟙 _ ⊗ₘ O.ev h₁) =
      (A.ev h₀ K O.obj ≫ ((pullIso F hv' K).hom ⊗ₘ O.ev h₁)) ≫ ((pullIso F hv' K).inv ⊗ₘ 𝟙 _) := by
    rw [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, Iso.hom_inv_id]
  have e₃ : IsIso (A.ev h₀ K O.obj ≫ (𝟙 _ ⊗ₘ O.ev h₁)) := by
    rw [e₂]
    infer_instance
  have e₄ : A.rightUnitorHom O K = (F.pullId _).inv.app _ ≫
      (A.ev h₀ K O.obj ≫ (𝟙 _ ⊗ₘ O.ev h₁)) ≫ (ρ_ _).hom ≫ (F.pullId _).hom.app K := by
    simp only [rightUnitorHom, Category.assoc]
  rw [e₄]
  infer_instance

end Right

end Action

end ComplementaryLemmas.KernelConvolution
