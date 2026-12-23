import Canon.Lemmas.ComplementaryLemmas.KernelConvolution.Action

/-!
# The action of kernels is associative

Both `(K * L) · G` and `K · (L · G)` are direct images of `K(x, y) ⊗ L(y, z) ⊗ G(z, q)`.  This gives
a natural isomorphism between them.
-/

universe v u v₁ u₁

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal AlgebraicGeometry Limits

noncomputable section

namespace ComplementaryLemmas.KernelConvolution

/-- A tensor product of two composites. -/
lemma tensorHom_comp {M : Type*} [Category* M] [MonoidalCategory M] {a a' b b' b'' : M} (f : a ⟶ a')
    (g : b ⟶ b') (h : b' ⟶ b'') : (f ⊗ₘ (g ≫ h)) = (f ⊗ₘ g) ≫ (𝟙 a' ⊗ₘ h) := by
  rw [tensorHom_comp_tensorHom, Category.comp_id]

/-- A tensor product of two composites. -/
lemma comp_tensorHom {M : Type*} [Category* M] [MonoidalCategory M] {a a' b b' b'' : M} (f : a ⟶ a')
    (g : b ⟶ b') (h : b' ⟶ b'') : ((g ≫ h) ⊗ₘ f) = (g ⊗ₘ f) ≫ (h ⊗ₘ 𝟙 a') := by
  rw [tensorHom_comp_tensorHom, Category.comp_id]

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {X S : C} {f : X ⟶ S} {W Q : C}
  {a : W ⟶ X} {b : W ⟶ Q} {g : Q ⟶ S}

/-- Over `T ×_S X` the first coordinate of a point of `W` can be moved to a new point of `X`. -/
lemma exists_step (hW : IsPullback a b f g) {T : C} (w : T ⟶ W) :
    ∃ (T' : C) (φ : T' ⟶ T) (u : T' ⟶ pullback f f) (w' : T' ⟶ W),
      IsComposite f a b u w' (φ ≫ w) ∧ IsPullback φ (u ≫ pullback.snd f f) (w ≫ a ≫ f) f := by
  obtain ⟨T', φ, y, sq⟩ : ∃ (T' : C) (φ : T' ⟶ T) (y : T' ⟶ X), IsPullback φ y (w ≫ a ≫ f) f :=
    ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
  have e : (φ ≫ w ≫ a) ≫ f = y ≫ f := by simpa using sq.w
  have e' : y ≫ f = (φ ≫ w ≫ b) ≫ g := by simp [← e, hW.w]
  refine ⟨T', φ, pullback.lift _ _ e, hW.lift _ _ e', ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (pullback.lift_fst _ _ _).trans (Category.assoc _ _ _).symm
  · exact (pullback.lift_snd _ _ _).trans (hW.lift_fst _ _ _).symm
  · exact (hW.lift_snd _ _ _).trans (Category.assoc _ _ _).symm
  · rwa [pullback.lift_snd]

/-- `T ×_S X` is universal with this property. -/
lemma exists_lift (hW : IsPullback a b f g) {T T' : C} {w : T ⟶ W} {φ : T' ⟶ T}
    {u : T' ⟶ pullback f f} {w' : T' ⟶ W} (h : IsComposite f a b u w' (φ ≫ w))
    (sq : IsPullback φ (u ≫ pullback.snd f f) (w ≫ a ≫ f) f) {T₁ : C} (φ₁ : T₁ ⟶ T)
    {u₁ : T₁ ⟶ pullback f f} {w₁ : T₁ ⟶ W} (h₁ : IsComposite f a b u₁ w₁ (φ₁ ≫ w)) :
    ∃ t : T₁ ⟶ T', t ≫ φ = φ₁ ∧ t ≫ u = u₁ ∧ t ≫ w' = w₁ := by
  have e : φ₁ ≫ w ≫ a ≫ f = (u₁ ≫ pullback.snd f f) ≫ f := by
    rw [← Category.assoc w, ← Category.assoc φ₁, ← Category.assoc φ₁ w, ← h₁.fst]
    simp [pullback.condition]
  have e₁ := sq.lift_fst _ _ e
  have e₂ := sq.lift_snd _ _ e
  refine ⟨sq.lift φ₁ (u₁ ≫ pullback.snd f f) e, e₁, ?_, ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, h.fst, h₁.fst, Category.assoc, reassoc_of% e₁, Category.assoc]
    · rw [Category.assoc, e₂]
  · refine hW.hom_ext ?_ ?_
    · rw [Category.assoc, ← h.snd, e₂, h₁.snd]
    · rw [Category.assoc, h.rest, h₁.rest, Category.assoc, reassoc_of% e₁, Category.assoc]

variable {F : SheafFormalism.{v, u, v₁, u₁} C}

namespace Action

section Extend

variable (B : Action f a b F) {W₀ T T' : C} {w₀ : T ⟶ W₀} {w : T ⟶ W} {φ : T' ⟶ T}
  {u : T' ⟶ pullback f f} {w' : T' ⟶ W} {K : F.D (pullback f f)} {G : F.D W}

include B

/-- The base change of a direct image `K · G`, tensored with `M` on the right. -/
lemma isStable_right (h : IsComposite f a b u w' (φ ≫ w))
    (sq : IsPullback φ (u ≫ pullback.snd f f) (w ≫ a ≫ f) f) (M : F.D T) :
    IsUniversal F φ (δ (F.pull φ) ((F.pull w).obj ((B.act.obj K).obj G)) M ≫
      (((pullIso F rfl _).inv ≫ B.ev h K G) ⊗ₘ 𝟙 ((F.pull φ).obj M))) :=
  (B.isStable h sq M K G).braid

/-- If `E` is the direct image of `M ⊗ (K · G)`, then it is the direct image of `M ⊗ (K ⊗ G)`. -/
lemma extend {E : F.D W₀} {M : F.D T} {M' : F.D T'}
    {e : (F.pull w₀).obj E ⟶ M ⊗ (F.pull w).obj ((B.act.obj K).obj G)} (he : IsUniversal F w₀ e)
    (h : IsComposite f a b u w' (φ ≫ w))
    (sq : IsPullback φ (u ≫ pullback.snd f f) (w ≫ a ≫ f) f) (m : M' ≅ (F.pull φ).obj M)
    {e' : (F.pull (φ ≫ w₀)).obj E ⟶ M' ⊗ (F.pull (φ ≫ w)).obj ((B.act.obj K).obj G)}
    (hm : e' ≫ (m.hom ⊗ₘ (pullIso F rfl _).hom) =
      (pullIso F rfl E).hom ≫ (F.pull φ).map e ≫ δ (F.pull φ) _ _) :
    IsUniversal F (φ ≫ w₀) (e' ≫ (𝟙 M' ⊗ₘ B.ev h K G)) := by
  have e₁ := (he.comp (B.isStable h sq M K G) rfl).comp_iso (m.inv ⊗ₘ 𝟙 _)
  convert e₁ using 1
  rw [← reassoc_of% hm]
  simp only [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, Iso.hom_inv_id,
    Iso.hom_inv_id_assoc]

/-- If `E` is the direct image of `(K · G) ⊗ M`, then it is the direct image of `(K ⊗ G) ⊗ M`. -/
lemma extend_right {E : F.D W₀} {M : F.D T} {M' : F.D T'}
    {e : (F.pull w₀).obj E ⟶ (F.pull w).obj ((B.act.obj K).obj G) ⊗ M} (he : IsUniversal F w₀ e)
    (h : IsComposite f a b u w' (φ ≫ w))
    (sq : IsPullback φ (u ≫ pullback.snd f f) (w ≫ a ≫ f) f) (m : M' ≅ (F.pull φ).obj M)
    {e' : (F.pull (φ ≫ w₀)).obj E ⟶ (F.pull (φ ≫ w)).obj ((B.act.obj K).obj G) ⊗ M'}
    (hm : e' ≫ ((pullIso F rfl _).hom ⊗ₘ m.hom) =
      (pullIso F rfl E).hom ≫ (F.pull φ).map e ≫ δ (F.pull φ) _ _) :
    IsUniversal F (φ ≫ w₀) (e' ≫ (B.ev h K G ⊗ₘ 𝟙 M')) := by
  have e₁ := (he.comp (B.isStable_right h sq M) rfl).comp_iso (𝟙 _ ⊗ₘ m.inv)
  convert e₁ using 1
  rw [← reassoc_of% hm]
  simp only [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, Iso.hom_inv_id,
    Iso.hom_inv_id_assoc]

end Extend

section Threefold

variable (A : Action f (pullback.fst f f) (pullback.snd f f) F) (B : Action f a b F)
  {T : C} {u₁ u₂ u : T ⟶ pullback f f} {w₀ w₁ w₂ : T ⟶ W}

/-- The sheaf `K · (L · G)` as a direct image of `K ⊗ (L ⊗ G)`. -/
def evRight (h₁ : IsComposite f a b u₁ w₁ w₀) (h₂ : IsComposite f a b u₂ w₂ w₁)
    (K L : F.D (pullback f f)) (G : F.D W) :
    (F.pull w₀).obj ((B.act.obj K).obj ((B.act.obj L).obj G)) ⟶
      (F.pull u₁).obj K ⊗ (F.pull u₂).obj L ⊗ (F.pull w₂).obj G :=
  B.ev h₁ K ((B.act.obj L).obj G) ≫ (𝟙 _ ⊗ₘ B.ev h₂ L G)

/-- The sheaf `(K * L) · G` as a direct image of `K ⊗ (L ⊗ G)`. -/
def evLeft (h : IsComposite f (pullback.fst f f) (pullback.snd f f) u₁ u₂ u)
    (h' : IsComposite f a b u w₂ w₀) (K L : F.D (pullback f f)) (G : F.D W) :
    (F.pull w₀).obj ((B.act.obj ((A.act.obj K).obj L)).obj G) ⟶
      (F.pull u₁).obj K ⊗ (F.pull u₂).obj L ⊗ (F.pull w₂).obj G :=
  B.ev h' ((A.act.obj K).obj L) G ≫ (A.ev h K L ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom

variable {T' : C} (φ : T' ⟶ T) (K L : F.D (pullback f f)) (G : F.D W)

/-- The maps from `K · (L · G)` are compatible with a change of `T`. -/
lemma evRight_pull (h₁ : IsComposite f a b u₁ w₁ w₀) (h₂ : IsComposite f a b u₂ w₂ w₁) :
    B.evRight (h₁.pull φ) (h₂.pull φ) K L G ≫ ((pullIso F rfl K).hom ⊗ₘ
        (pullIso F rfl L).hom ⊗ₘ (pullIso F rfl G).hom) =
      (pullIso F rfl _).hom ≫ (F.pull φ).map (B.evRight h₁ h₂ K L G) ≫ δ (F.pull φ) _ _ ≫
        (𝟙 _ ⊗ₘ δ (F.pull φ) _ _) := by
  have e₁ := B.ev_pull φ h₁ K ((B.act.obj L).obj G)
  have e₂ := B.ev_pull φ h₂ L G
  have e₃ := δ_natural (F.pull φ) (𝟙 ((F.pull u₁).obj K)) (B.ev h₂ L G)
  rw [CategoryTheory.Functor.map_id] at e₃
  rw [evRight, evRight, Functor.map_comp, Category.assoc, tensorHom_comp_tensorHom,
    Category.id_comp, e₂, tensorHom_comp, reassoc_of% e₁, tensorHom_comp, reassoc_of% e₃,
    Category.assoc]

/-- The maps from `(K * L) · G` are compatible with a change of `T`. -/
lemma evLeft_pull (h : IsComposite f (pullback.fst f f) (pullback.snd f f) u₁ u₂ u)
    (h' : IsComposite f a b u w₂ w₀) :
    A.evLeft B (h.pull φ) (h'.pull φ) K L G ≫ ((pullIso F rfl K).hom ⊗ₘ
        (pullIso F rfl L).hom ⊗ₘ (pullIso F rfl G).hom) =
      (pullIso F rfl _).hom ≫ (F.pull φ).map (A.evLeft B h h' K L G) ≫ δ (F.pull φ) _ _ ≫
        (𝟙 _ ⊗ₘ δ (F.pull φ) _ _) := by
  have e₁ := B.ev_pull φ h' ((A.act.obj K).obj L) G
  have e₂ := A.ev_pull φ h K L
  have e₃ := δ_natural (F.pull φ) (A.ev h K L) (𝟙 ((F.pull w₂).obj G))
  have e₄ := associativity (F.pull φ) ((F.pull u₁).obj K) ((F.pull u₂).obj L) ((F.pull w₂).obj G)
  rw [CategoryTheory.Functor.map_id] at e₃
  rw [← tensorHom_id, ← id_tensorHom] at e₄
  rw [evLeft, evLeft, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    ← MonoidalCategory.associator_naturality, tensorHom_comp_tensorHom_assoc, Category.id_comp, e₂,
    comp_tensorHom,
    Category.assoc, reassoc_of% e₁, comp_tensorHom, Category.assoc, reassoc_of% e₃, e₄,
    Category.assoc, Category.assoc]

end Threefold

variable (A : Action f (pullback.fst f f) (pullback.snd f f) F) (B : Action f a b F)

/-- The universal way to move the first coordinate of a point of `W` twice.  Over it both threefold
products are direct images of `K ⊗ (L ⊗ G)`. -/
lemma exists_universal_triple (hW : IsPullback a b f g) :
    ∃ (T : C) (u₁ u₂ u : T ⟶ pullback f f) (w₀ w₁ w₂ : T ⟶ W)
      (h : IsComposite f (pullback.fst f f) (pullback.snd f f) u₁ u₂ u)
      (h₁ : IsComposite f a b u₁ w₁ w₀) (h₂ : IsComposite f a b u₂ w₂ w₁),
      (∀ (K L : F.D (pullback f f)) (G : F.D W), IsUniversal F w₀ (B.evRight h₁ h₂ K L G)) ∧
      (∀ (K L : F.D (pullback f f)) (G : F.D W),
        IsUniversal F w₀ (A.evLeft B h (h.trans h₁ h₂) K L G)) ∧
      ∀ {T' : C} {u₁' u₂' u' : T' ⟶ pullback f f} {w₀' w₁' w₂' : T' ⟶ W},
        IsComposite f (pullback.fst f f) (pullback.snd f f) u₁' u₂' u' →
        IsComposite f a b u₁' w₁' w₀' → IsComposite f a b u₂' w₂' w₁' →
        ∃ t : T' ⟶ T, t ≫ u₁ = u₁' ∧ t ≫ u₂ = u₂' ∧ t ≫ u = u' ∧ t ≫ w₀ = w₀' ∧ t ≫ w₁ = w₁' ∧
          t ≫ w₂ = w₂' := by
  obtain ⟨T₃, p, v, w, hv, sq⟩ := exists_step hW (𝟙 W)
  rw [Category.comp_id] at hv
  rw [Category.id_comp] at sq
  obtain ⟨T, q₁, q₂, sqT⟩ : ∃ (T : C) (q₁ q₂ : T ⟶ T₃), IsPullback q₁ q₂ p p :=
    ⟨_, _, _, IsPullback.of_hasPullback p p⟩
  have e₁ : v ≫ pullback.fst f f ≫ f = p ≫ a ≫ f := by rw [reassoc_of% hv.fst]
  have e₂ : w ≫ a ≫ f = p ≫ a ≫ f := by rw [← e₁, pullback.condition, reassoc_of% hv.snd]
  have e : (q₁ ≫ w ≫ a) ≫ f = (q₂ ≫ w ≫ a) ≫ f := by
    simp only [Category.assoc, e₂, sqT.w_assoc]
  obtain ⟨u₂, hu₁, hu₂⟩ : ∃ u₂ : T ⟶ pullback f f,
      u₂ ≫ pullback.fst f f = q₁ ≫ w ≫ a ∧ u₂ ≫ pullback.snd f f = q₂ ≫ w ≫ a :=
    ⟨pullback.lift _ _ e, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have h : IsComposite f (pullback.fst f f) (pullback.snd f f) (q₁ ≫ v) u₂ (q₂ ≫ v) :=
    ⟨by simp only [Category.assoc, hv.fst, sqT.w_assoc], by rw [Category.assoc, hv.snd, hu₁],
      by rw [Category.assoc, hv.snd, hu₂]⟩
  have h₁ : IsComposite f a b (q₁ ≫ v) (q₁ ≫ w) (q₁ ≫ p) := hv.pull q₁
  have h₂ : IsComposite f a b u₂ (q₂ ≫ w) (q₁ ≫ w) :=
    ⟨by rw [Category.assoc, hu₁], by rw [Category.assoc, hu₂],
      by simp only [Category.assoc, hv.rest, sqT.w_assoc]⟩
  refine ⟨T, q₁ ≫ v, u₂, q₂ ≫ v, q₁ ≫ p, q₁ ≫ w, q₂ ≫ w, h, h₁, h₂, fun K L G => ?_,
    fun K L G => ?_, fun {T' u₁' u₂' u' w₀' w₁' w₂'} h' h₁' h₂' => ?_⟩
  · have sq₁ : IsPullback q₁ (u₂ ≫ pullback.snd f f) (w ≫ a ≫ f) f := by
      rw [hu₂, e₂, ← hv.snd]
      exact (sqT.flip.paste_horiz sq.flip).flip
    exact B.extend (B.isUniversal hv sq K _) h₂ sq₁ (pullIso F rfl K) (B.ev_pull q₁ hv K _)
  · have sq₂ : IsPullback q₂ ((q₁ ≫ v) ≫ pullback.snd f f) (v ≫ pullback.fst f f ≫ f) f := by
      rw [e₁, Category.assoc]
      exact (sqT.paste_horiz sq.flip).flip
    have key : ∀ {w₀ : T ⟶ W} (_ : q₂ ≫ p = w₀) (h' : IsComposite f a b (q₂ ≫ v) (q₂ ≫ w) w₀),
        IsUniversal F w₀ (A.evLeft B h h' K L G) := by
      rintro _ rfl h'
      have e₃ := (A.extend_right (B.isUniversal hv sq ((A.act.obj K).obj L) G) h sq₂
        (pullIso F rfl G) (B.ev_pull q₂ hv _ G)).comp_iso (α_ _ _ _).hom
      rwa [Category.assoc] at e₃
    exact key sqT.w.symm _
  · obtain ⟨t₁, hp₁, hv₁, hw₁⟩ := exists_lift (w := 𝟙 W) hW (by simpa using hv) (by simpa using sq)
      w₀' (by simpa using h₁')
    obtain ⟨t₂, hp₂, hv₂, hw₂⟩ := exists_lift (w := 𝟙 W) hW (by simpa using hv) (by simpa using sq)
      w₀' (by simpa using h'.trans h₁' h₂')
    obtain ⟨t, rfl, rfl⟩ : ∃ t : T' ⟶ T, t ≫ q₁ = t₁ ∧ t ≫ q₂ = t₂ :=
      ⟨sqT.lift t₁ t₂ (hp₁.trans hp₂.symm), sqT.lift_fst _ _ _, sqT.lift_snd _ _ _⟩
    simp only [Category.assoc] at hp₁ hv₁ hw₁ hp₂ hv₂ hw₂
    refine ⟨t, hv₁, pullback.hom_ext ?_ ?_, hv₂, hp₁, hw₁, hw₂⟩
    · rw [Category.assoc, hu₁, reassoc_of% hw₁, h₂'.fst]
    · rw [Category.assoc, hu₂, reassoc_of% hw₂, h₂'.snd]

/-- The associativity isomorphism of the action: it is determined by being compatible with the maps
to `K ⊗ (L ⊗ G)`. -/
lemma exists_associator (hW : IsPullback a b f g) (K L : F.D (pullback f f)) (G : F.D W) :
    ∃ i : (B.act.obj ((A.act.obj K).obj L)).obj G ≅ (B.act.obj K).obj ((B.act.obj L).obj G),
      ∀ {T : C} {u₁ u₂ u : T ⟶ pullback f f} {w₀ w₁ w₂ : T ⟶ W}
        (h : IsComposite f (pullback.fst f f) (pullback.snd f f) u₁ u₂ u)
        (h₁ : IsComposite f a b u₁ w₁ w₀) (h₂ : IsComposite f a b u₂ w₂ w₁)
        (h' : IsComposite f a b u w₂ w₀),
        (F.pull w₀).map i.hom ≫ B.evRight h₁ h₂ K L G = A.evLeft B h h' K L G := by
  obtain ⟨T, u₁, u₂, u, w₀, w₁, w₂, h, h₁, h₂, hr, hl, H⟩ := exists_universal_triple A B hW
  obtain ⟨i, hi⟩ := (hl K L G).exists_iso (hr K L G)
  refine ⟨i, fun {T' u₁' u₂' u' w₀' w₁' w₂'} k k₁ k₂ k' => ?_⟩
  obtain ⟨t, rfl, rfl, rfl, rfl, rfl, rfl⟩ := H k k₁ k₂
  rw [← cancel_mono ((pullIso F rfl K).hom ⊗ₘ (pullIso F rfl L).hom ⊗ₘ (pullIso F rfl G).hom),
    Category.assoc, B.evRight_pull t K L G h₁ h₂, A.evLeft_pull B t K L G h (h.trans h₁ h₂), ← hi,
    pullIso_naturality_assoc, Functor.map_comp_assoc]

/-- The associativity isomorphism of the action. -/
def associator (hW : IsPullback a b f g) (K L : F.D (pullback f f)) (G : F.D W) :
    (B.act.obj ((A.act.obj K).obj L)).obj G ≅ (B.act.obj K).obj ((B.act.obj L).obj G) :=
  (exists_associator A B hW K L G).choose

variable {T : C} {u₁ u₂ u : T ⟶ pullback f f} {w₀ w₁ w₂ : T ⟶ W}

/-- The associativity isomorphism is compatible with the maps to `K ⊗ (L ⊗ G)`. -/
@[reassoc]
lemma associator_ev (hW : IsPullback a b f g) (K L : F.D (pullback f f)) (G : F.D W)
    (h : IsComposite f (pullback.fst f f) (pullback.snd f f) u₁ u₂ u)
    (h₁ : IsComposite f a b u₁ w₁ w₀) (h₂ : IsComposite f a b u₂ w₂ w₁)
    (h' : IsComposite f a b u w₂ w₀) :
    (F.pull w₀).map (associator A B hW K L G).hom ≫ B.evRight h₁ h₂ K L G =
      A.evLeft B h h' K L G :=
  (exists_associator A B hW K L G).choose_spec h h₁ h₂ h'

/-- The action on morphisms. -/
def map {K K' : F.D (pullback f f)} {G G' : F.D W} (k : K ⟶ K') (m : G ⟶ G') :
    (B.act.obj K).obj G ⟶ (B.act.obj K').obj G' :=
  (B.act.map k).app G ≫ (B.act.obj K').map m

/-- The maps to `K ⊗ G` are natural. -/
@[reassoc]
lemma map_ev {w w' : T ⟶ W} (h : IsComposite f a b u w' w) {K K' : F.D (pullback f f)}
    {G G' : F.D W} (k : K ⟶ K') (m : G ⟶ G') :
    (F.pull w).map (B.map k m) ≫ B.ev h K' G' =
      B.ev h K G ≫ ((F.pull u).map k ⊗ₘ (F.pull w').map m) :=
  B.ev_natural h k m

section Naturality

variable {K K' L L' : F.D (pullback f f)} {G G' : F.D W} (k : K ⟶ K') (l : L ⟶ L') (m : G ⟶ G')

/-- The maps from `K · (L · G)` are natural. -/
@[reassoc]
lemma map_evRight (h₁ : IsComposite f a b u₁ w₁ w₀) (h₂ : IsComposite f a b u₂ w₂ w₁) :
    (F.pull w₀).map (B.map k (B.map l m)) ≫ B.evRight h₁ h₂ K' L' G' = B.evRight h₁ h₂ K L G ≫
      ((F.pull u₁).map k ⊗ₘ (F.pull u₂).map l ⊗ₘ (F.pull w₂).map m) := by
  rw [evRight, evRight, map_ev_assoc, tensorHom_comp_tensorHom, map_ev, Category.assoc,
    tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]

/-- The maps from `(K * L) · G` are natural. -/
@[reassoc]
lemma map_evLeft (h : IsComposite f (pullback.fst f f) (pullback.snd f f) u₁ u₂ u)
    (h' : IsComposite f a b u w₂ w₀) :
    (F.pull w₀).map (B.map (A.map k l) m) ≫ A.evLeft B h h' K' L' G' = A.evLeft B h h' K L G ≫
      ((F.pull u₁).map k ⊗ₘ (F.pull u₂).map l ⊗ₘ (F.pull w₂).map m) := by
  rw [evLeft, evLeft, map_ev_assoc, tensorHom_comp_tensorHom_assoc, map_ev, Category.assoc,
    Category.assoc, ← MonoidalCategory.associator_naturality, tensorHom_comp_tensorHom_assoc,
    Category.comp_id,
    Category.id_comp]

include A in
/-- Maps to `K · (L · G)` are determined by their composites with the maps to `K ⊗ (L ⊗ G)`. -/
lemma hom_ext_right (hW : IsPullback a b f g) {N : F.D W}
    {x y : N ⟶ (B.act.obj K).obj ((B.act.obj L).obj G)}
    (H : ∀ {T : C} {u₁ u₂ u : T ⟶ pullback f f} {w₀ w₁ w₂ : T ⟶ W}
      (_ : IsComposite f (pullback.fst f f) (pullback.snd f f) u₁ u₂ u)
      (h₁ : IsComposite f a b u₁ w₁ w₀) (h₂ : IsComposite f a b u₂ w₂ w₁),
      (F.pull w₀).map x ≫ B.evRight h₁ h₂ K L G = (F.pull w₀).map y ≫ B.evRight h₁ h₂ K L G) :
    x = y := by
  obtain ⟨T, u₁, u₂, u, w₀, w₁, w₂, h, h₁, h₂, hr, -, -⟩ := exists_universal_triple A B hW
  exact (hr K L G).hom_ext (H h h₁ h₂)

/-- The associativity isomorphism is natural. -/
lemma associator_naturality (hW : IsPullback a b f g) :
    B.map (A.map k l) m ≫ (associator A B hW K' L' G').hom =
      (associator A B hW K L G).hom ≫ B.map k (B.map l m) := by
  refine hom_ext_right A B hW fun h h₁ h₂ => ?_
  rw [Functor.map_comp_assoc, Functor.map_comp_assoc, associator_ev A B hW K' L' G' h h₁ h₂
    (h.trans h₁ h₂), map_evLeft, map_evRight, associator_ev_assoc A B hW K L G h h₁ h₂
    (h.trans h₁ h₂)]

end Naturality

end Action

end ComplementaryLemmas.KernelConvolution
