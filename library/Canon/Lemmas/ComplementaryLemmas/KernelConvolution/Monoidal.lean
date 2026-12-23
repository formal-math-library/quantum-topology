import Canon.Lemmas.ComplementaryLemmas.KernelConvolution.Units

/-!
# The monoidal category of kernels

The sheaves on `X ×_S X` form a monoidal category under composition.
-/

universe v u v₁ u₁

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal AlgebraicGeometry Limits

noncomputable section

namespace ComplementaryLemmas.KernelConvolution

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {X S : C} {f : X ⟶ S}
  {F : SheafFormalism.{v, u, v₁, u₁} C} {W Q : C} {a : W ⟶ X} {b : W ⟶ Q} {g : Q ⟶ S}

namespace Action

variable (A : Action f (pullback.fst f f) (pullback.snd f f) F) (B : Action f a b F)
  {P : MorphismProperty C} (O : UnitKernel f F P)

/-- Maps to `K · G` are determined by their composites with the maps to `K ⊗ G`. -/
lemma hom_ext_left (hW : IsPullback a b f g) {K : F.D (pullback f f)} {G N : F.D W}
    {x y : N ⟶ (B.act.obj K).obj G}
    (H : ∀ {T : C} {u : T ⟶ pullback f f} {w' w : T ⟶ W} (h : IsComposite f a b u w' w),
      (F.pull w).map x ≫ B.ev h K G = (F.pull w).map y ≫ B.ev h K G) : x = y := by
  obtain ⟨T, p, v, w, hv, sq⟩ := exists_step hW (𝟙 W)
  rw [Category.comp_id] at hv
  rw [Category.id_comp] at sq
  exact (B.isUniversal hv sq K G).hom_ext (H hv)

/-- The triangle. -/
theorem triangle (hW : IsPullback a b f g) (K : F.D (pullback f f)) (G : F.D W) :
    (associator A B hW K O.obj G).hom ≫ B.map (𝟙 K) (B.leftUnitorHom O G) =
      B.map (A.rightUnitorHom O K) (𝟙 G) := by
  refine B.hom_ext_left hW fun {T u w' w} h => ?_
  obtain ⟨e, he₁, he₂⟩ : ∃ e : T ⟶ pullback f f, e ≫ pullback.fst f f = w' ≫ a ∧
      e ≫ pullback.snd f f = w' ≫ a := ⟨w' ≫ a ≫ pullback.diagonal f, by simp, by simp⟩
  have h₁ : IsComposite f a b e w' w' := ⟨he₁, he₂, rfl⟩
  have k : IsComposite f (pullback.fst f f) (pullback.snd f f) u e u :=
    ⟨rfl, h.snd.trans he₁.symm, he₂.trans h.snd.symm⟩
  have e₁ := associator_ev A B hW K O.obj G k h h₁ h
  have e₂ := leftUnitorHom_ev B O h₁ G
  have e₃ := rightUnitorHom_ev O A k (he₁.trans he₂.symm) K
  have e₄ := MonoidalCategory.associator_naturality (𝟙 ((F.pull u).obj K))
    (O.ev (he₁.trans he₂.symm)) (𝟙 ((F.pull w').obj G))
  have e₅ := MonoidalCategory.triangle ((F.pull u).obj K) ((F.pull w').obj G)
  rw [← tensorHom_id, ← id_tensorHom] at e₅
  have e₆ : B.ev h K _ ≫ (𝟙 _ ⊗ₘ B.ev h₁ O.obj G ≫ (O.ev (he₁.trans he₂.symm) ⊗ₘ 𝟙 _) ≫
      (λ_ _).hom) = B.evRight h h₁ K O.obj G ≫ (𝟙 _ ⊗ₘ (O.ev (he₁.trans he₂.symm) ⊗ₘ 𝟙 _)) ≫
        (𝟙 _ ⊗ₘ (λ_ _).hom) := by
    simp only [evRight, Category.assoc, tensorHom_comp_tensorHom, Category.comp_id]
  rw [Functor.map_comp_assoc, map_ev, map_ev, e₂, e₃, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, e₆, reassoc_of% e₁, evLeft, Category.assoc, Category.assoc,
    ← reassoc_of% e₄, e₅]
  simp only [tensorHom_comp_tensorHom, Category.comp_id]

/-- The unit on the left is compatible with composition. -/
theorem leftUnitor_map (hW : IsPullback a b f g) (K : F.D (pullback f f)) (G : F.D W) :
    (associator A B hW O.obj K G).hom ≫ B.leftUnitorHom O ((B.act.obj K).obj G) =
      B.map (A.leftUnitorHom O K) (𝟙 G) := by
  refine B.hom_ext_left hW fun {T u w' w} h => ?_
  obtain ⟨e, he₁, he₂⟩ : ∃ e : T ⟶ pullback f f, e ≫ pullback.fst f f = w ≫ a ∧
      e ≫ pullback.snd f f = w ≫ a := ⟨w ≫ a ≫ pullback.diagonal f, by simp, by simp⟩
  have h₁ : IsComposite f a b e w w := ⟨he₁, he₂, rfl⟩
  have k : IsComposite f (pullback.fst f f) (pullback.snd f f) e u u :=
    ⟨he₁.trans h.fst.symm, he₂.trans h.fst.symm, rfl⟩
  have e₁ := associator_ev A B hW O.obj K G k h₁ h h
  have e₂ := leftUnitorHom_ev B O h₁ ((B.act.obj K).obj G)
  have e₃ := leftUnitorHom_ev A O k K
  have e₄ := MonoidalCategory.associator_naturality (O.ev (he₁.trans he₂.symm))
    (𝟙 ((F.pull u).obj K)) (𝟙 ((F.pull w').obj G))
  have e₅ := leftUnitor_tensor_hom ((F.pull u).obj K) ((F.pull w').obj G)
  rw [← tensorHom_id] at e₅
  rw [id_tensorHom_id] at e₄
  have e₆ : B.ev h₁ O.obj _ ≫ (O.ev (he₁.trans he₂.symm) ⊗ₘ 𝟙 _) ≫ (λ_ _).hom ≫ B.ev h K G =
      B.evRight h₁ h O.obj K G ≫ (O.ev (he₁.trans he₂.symm) ⊗ₘ 𝟙 _) ≫ (λ_ _).hom := by
    rw [evRight, ← leftUnitor_naturality, ← id_tensorHom]
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp]
  rw [Functor.map_comp_assoc, map_ev, e₂, e₃, CategoryTheory.Functor.map_id, Category.assoc,
    Category.assoc, e₆, reassoc_of% e₁, evLeft, Category.assoc, Category.assoc, ← reassoc_of% e₄,
    e₅,
    Iso.hom_inv_id_assoc]
  simp only [tensorHom_comp_tensorHom, Category.comp_id]

/-- The unit isomorphism is natural. -/
lemma leftUnitorHom_naturality {G G' : F.D W} (m : G ⟶ G') :
    (B.act.obj O.obj).map m ≫ B.leftUnitorHom O G' = B.leftUnitorHom O G ≫ m := by
  have h₀ := isComposite_diagonal (f := f) (a := a) (b := b)
  have e₁ : (F.pull (𝟙 W)).map ((B.act.obj O.obj).map m) ≫ B.ev h₀ O.obj G' =
      B.ev h₀ O.obj G ≫ (𝟙 _ ⊗ₘ (F.pull (𝟙 W)).map m) := by
    have e := B.ev_natural h₀ (𝟙 O.obj) m
    simpa only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] using e
  have e₂ := (F.pullId W).inv.naturality ((B.act.obj O.obj).map m)
  have e₃ := (F.pullId W).hom.naturality m
  dsimp at e₂ e₃
  rw [leftUnitorHom, leftUnitorHom, reassoc_of% e₂, reassoc_of% e₁]
  simp only [Category.assoc]
  rw [← e₃, ← leftUnitor_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc]
  simp only [Category.comp_id, Category.id_comp]

/-- The unit isomorphism on the right is natural. -/
lemma rightUnitorHom_naturality {K K' : F.D (pullback f f)} (k : K ⟶ K') :
    (A.act.map k).app O.obj ≫ A.rightUnitorHom O K' = A.rightUnitorHom O K ≫ k := by
  have h₀ := isComposite_right (f := f)
  have e₁ : (F.pull (𝟙 _)).map ((A.act.map k).app O.obj) ≫ A.ev h₀ K' O.obj =
      A.ev h₀ K O.obj ≫ ((F.pull (𝟙 _)).map k ⊗ₘ 𝟙 _) := by
    have e := A.ev_natural h₀ k (𝟙 O.obj)
    simpa only [CategoryTheory.Functor.map_id, Category.comp_id] using e
  have e₂ := (F.pullId _).inv.naturality ((A.act.map k).app O.obj)
  have e₃ := (F.pullId _).hom.naturality k
  dsimp at e₂ e₃
  rw [rightUnitorHom, rightUnitorHom, reassoc_of% e₂, reassoc_of% e₁]
  simp only [Category.assoc]
  rw [← e₃, ← rightUnitor_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc]
  simp only [Category.comp_id, Category.id_comp]

/-- The action of a map of kernels. -/
lemma map_id_right {K K' : F.D (pullback f f)} (k : K ⟶ K') (G : F.D W) :
    B.map k (𝟙 G) = (B.act.map k).app G := by
  rw [Action.map, CategoryTheory.Functor.map_id, Category.comp_id]

/-- The action of a kernel on a map. -/
lemma map_id_left (K : F.D (pullback f f)) {G G' : F.D W} (m : G ⟶ G') :
    B.map (𝟙 K) m = (B.act.obj K).map m := by
  rw [Action.map, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]

/-- The pentagon, for the two functors of the action. -/
lemma pentagon_act (hW : IsPullback a b f g) (K L M : F.D (pullback f f)) (G : F.D W) :
    (B.act.map (associator A A (IsPullback.of_hasPullback f f) K L M).hom).app G ≫
        (associator A B hW K ((A.act.obj L).obj M) G).hom ≫
          (B.act.obj K).map (associator A B hW L M G).hom =
      (associator A B hW ((A.act.obj K).obj L) M G).hom ≫
        (associator A B hW K L ((B.act.obj M).obj G)).hom := by
  rw [← pentagon, map_id_right, map_id_left]

/-- The triangle, for the two functors of the action. -/
lemma triangle_act (hW : IsPullback a b f g) (K : F.D (pullback f f)) (G : F.D W) :
    (associator A B hW K O.obj G).hom ≫ (B.act.obj K).map (B.leftUnitorHom O G) =
      (B.act.map (A.rightUnitorHom O K)).app G := by
  rw [← map_id_right, ← triangle A B O hW, map_id_left]

/-- The action on maps respects composition. -/
lemma map_comp_map {K K' K'' : F.D (pullback f f)} {G G' G'' : F.D W} (k : K ⟶ K') (m : G ⟶ G')
    (k' : K' ⟶ K'') (m' : G' ⟶ G'') : B.map k m ≫ B.map k' m' = B.map (k ≫ k') (m ≫ m') := by
  simp [Action.map]

end Action

variable (f F) in
/-- The sheaves on `X ×_S X`, seen as kernels. -/
def Kernel : Type u₁ :=
  F.D (pullback f f)

/-- The maps of kernels are the maps of sheaves. -/
instance : Category.{v₁} (Kernel f F) :=
  F.cat (pullback f f)

/-- The monoidal structure on kernels that is given by their composition. -/
@[implicit_reducible]
def monoidalCategory (A : Action f (pullback.fst f f) (pullback.snd f f) F)
    {P : MorphismProperty C} (O : UnitKernel f F P) (hl : ∀ K, IsIso (A.leftUnitorHom O K))
    (hr : ∀ K, IsIso (A.rightUnitorHom O K)) : MonoidalCategory (Kernel f F) where
  tensorObj K L := (A.act.obj K).obj L
  whiskerLeft K _ _ l := (A.act.obj K).map l
  whiskerRight k L := (A.act.map k).app L
  tensorHom k l := A.map k l
  tensorUnit := O.obj
  associator K L M := A.associator A (IsPullback.of_hasPullback f f) K L M
  leftUnitor K := @asIso _ _ _ _ (A.leftUnitorHom O K) (hl K)
  rightUnitor K := @asIso _ _ _ _ (A.rightUnitorHom O K) (hr K)
  tensorHom_def _ _ := rfl
  id_tensorHom_id K L := (A.map_id_left K (𝟙 L)).trans ((A.act.obj K).map_id L)
  tensorHom_comp_tensorHom k l k' l' := A.map_comp_map k l k' l'
  whiskerLeft_id K L := (A.act.obj K).map_id L
  id_whiskerRight K L := congrArg (fun t => t.app L) (A.act.map_id K)
  associator_naturality k l m := A.associator_naturality A k l m _
  leftUnitor_naturality k := A.leftUnitorHom_naturality O k
  rightUnitor_naturality k := A.rightUnitorHom_naturality O k
  pentagon K L M N := A.pentagon_act A (IsPullback.of_hasPullback f f) K L M N
  triangle K L := A.triangle_act A O (IsPullback.of_hasPullback f f) K L

end ComplementaryLemmas.KernelConvolution
