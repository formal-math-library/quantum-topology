/-
The tensor product extends along an ind-completion.
-/
import Canon.Lemmas.CategoryTheory.IndExtension
import Mathlib.CategoryTheory.Functor.Trifunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Extension of monoidal structures along an ind-completion

Let `ι : C ⥤ D` be a full functor from a monoidal category with finitely presentable values such
that every object of `D` is a small filtered colimit of them.  A functor `T` of two variables on `D`
that is cocontinuous in each variable and restricts to the tensor product of `C` is the tensor
product of a monoidal structure on `D` for which `ι` is monoidal.

## Main results

* `IndExtension.exists_monoidalCategory`
-/

universe v u₁ u₂

namespace IndExtension

open CategoryTheory MonoidalCategory Limits

section Bifunctor

variable {D : Type u₂} [Category.{v} D] (T : D ⥤ D ⥤ D)

/-- The morphism that a functor of two variables attaches to two morphisms. -/
def map₂ {M M' N N' : D} (f : M ⟶ M') (g : N ⟶ N') : (T.obj M).obj N ⟶ (T.obj M').obj N' :=
  (T.obj M).map g ≫ (T.map f).app N'

@[reassoc]
theorem map₂_comp {M M' M'' N N' N'' : D} (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N')
    (g' : N' ⟶ N'') : map₂ T f g ≫ map₂ T f' g' = map₂ T (f ≫ f') (g ≫ g') := by
  simp [map₂]

@[reassoc]
theorem map₂_id_comp (M : D) {N N' N'' : D} (g : N ⟶ N') (g' : N' ⟶ N'') :
    map₂ T (𝟙 M) (g ≫ g') = map₂ T (𝟙 M) g ≫ map₂ T (𝟙 M) g' := by
  simp [map₂]

@[reassoc]
theorem map₂_comp_id {M M' M'' : D} (f : M ⟶ M') (f' : M' ⟶ M'') (N : D) :
    map₂ T (f ≫ f') (𝟙 N) = map₂ T f (𝟙 N) ≫ map₂ T f' (𝟙 N) := by
  simp [map₂]

theorem map₂_id_left (M : D) {N N' : D} (g : N ⟶ N') : map₂ T (𝟙 M) g = (T.obj M).map g := by
  simp [map₂]

theorem map₂_id_right {M M' : D} (f : M ⟶ M') (N : D) : map₂ T f (𝟙 N) = (T.map f).app N := by
  simp [map₂]

instance {M M' N N' : D} (f : M ⟶ M') (g : N ⟶ N') [IsIso f] [IsIso g] : IsIso (map₂ T f g) := by
  unfold map₂
  infer_instance

theorem map₂_id (M N : D) : map₂ T (𝟙 M) (𝟙 N) = 𝟙 ((T.obj M).obj N) := by
  simp [map₂]

end Bifunctor

variable {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D] {ι : C ⥤ D}
  (hd : ∀ M : D, ∃ (J : Type v) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ C)
    (c : Cocone (F ⋙ ι)), c.pt = M ∧ Nonempty (IsColimit c))

include hd

section Ext

variable {T : D ⥤ D ⥤ D} (hT : ∀ M, PreservesColimitsOfSize.{v, v} (T.obj M))
  (hT' : ∀ N, PreservesColimitsOfSize.{v, v} (T.flip.obj N))

include hT hT'

/-- Two morphisms out of a triple product are equal if they agree on the objects of `C` in the first
and in the third variable. -/
theorem hom_ext₃ {M N P Q : D} {a b : (T.obj ((T.obj M).obj N)).obj P ⟶ Q}
    (h : ∀ {X Z : C} (p : ι.obj X ⟶ M) (r : ι.obj Z ⟶ P),
      map₂ T (map₂ T p (𝟙 N)) r ≫ a = map₂ T (map₂ T p (𝟙 N)) r ≫ b) : a = b := by
  refine map_hom_ext hd (T.flip.obj N ⋙ T.flip.obj P) fun X p => ?_
  refine map_hom_ext hd (T.obj ((T.obj (ι.obj X)).obj N)) fun Z r => ?_
  have := h p r
  rw [map₂_id_right] at this
  simp only [map₂, Category.assoc] at this
  exact this

/-- Two morphisms out of a fourfold product are equal if they agree on the objects of `C`. -/
theorem hom_ext₄ {M N P Q R : D} {a b : (T.obj ((T.obj ((T.obj M).obj N)).obj P)).obj Q ⟶ R}
    (h : ∀ {X Y Z W : C} (p : ι.obj X ⟶ M) (q : ι.obj Y ⟶ N) (r : ι.obj Z ⟶ P) (s : ι.obj W ⟶ Q),
      map₂ T (map₂ T (map₂ T p q) r) s ≫ a = map₂ T (map₂ T (map₂ T p q) r) s ≫ b) : a = b := by
  refine map_hom_ext hd (T.flip.obj N ⋙ T.flip.obj P ⋙ T.flip.obj Q) fun X p => ?_
  refine map_hom_ext hd (T.obj (ι.obj X) ⋙ T.flip.obj P ⋙ T.flip.obj Q) fun Y q => ?_
  refine map_hom_ext hd (T.obj ((T.obj (ι.obj X)).obj (ι.obj Y)) ⋙ T.flip.obj Q) fun Z r => ?_
  refine map_hom_ext hd (T.obj ((T.obj ((T.obj (ι.obj X)).obj (ι.obj Y))).obj (ι.obj Z)))
    fun W s => ?_
  have := h p q r s
  simp only [map₂, T.map_comp, NatTrans.comp_app, Category.assoc] at this
  exact this

end Ext

variable [ι.Full] (hp : ∀ X : C, IsFinitelyPresentable.{v} (ι.obj X))

include hp

/-- A natural isomorphism between the restrictions to `C` of two cocontinuous functors extends. -/
theorem exists_natIso {F G : D ⥤ D} [PreservesColimitsOfSize.{v, v} F]
    [PreservesColimitsOfSize.{v, v} G] (φ : ι ⋙ F ≅ ι ⋙ G) :
    ∃ Φ : F ≅ G, ∀ X, Φ.hom.app (ι.obj X) = φ.hom.app X := by
  obtain ⟨Φ, hΦ⟩ := exists_natTrans hd hp φ.hom
  have := isIso_of_isIso_app hd hp Φ fun X => by
    rw [hΦ]
    infer_instance
  exact ⟨asIso Φ, hΦ⟩

variable [MonoidalCategory C] {T : D ⥤ D ⥤ D} (hT : ∀ M, PreservesColimitsOfSize.{v, v} (T.obj M))
  (hT' : ∀ N, PreservesColimitsOfSize.{v, v} (T.flip.obj N))
  {m : ∀ X Y : C, (T.obj (ι.obj X)).obj (ι.obj Y) ≅ ι.obj (X ⊗ Y)}
  (hm : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
    map₂ T (ι.map f) (ι.map g) ≫ (m X' Y').hom = (m X Y).hom ≫ ι.map (f ⊗ₘ g))

include hT hT' hm

/-- The associator of `C` extends. -/
theorem exists_associator :
    ∃ a : ∀ M N P : D, (T.obj ((T.obj M).obj N)).obj P ≅ (T.obj M).obj ((T.obj N).obj P),
      (∀ {M M' N N' P P' : D} (f : M ⟶ M') (g : N ⟶ N') (h : P ⟶ P'),
        map₂ T (map₂ T f g) h ≫ (a M' N' P').hom = (a M N P).hom ≫ map₂ T f (map₂ T g h)) ∧
      ∀ X Y Z : C, map₂ T (m X Y).hom (𝟙 (ι.obj Z)) ≫ (m (X ⊗ Y) Z).hom ≫ ι.map (α_ X Y Z).hom =
        (a (ι.obj X) (ι.obj Y) (ι.obj Z)).hom ≫ map₂ T (𝟙 (ι.obj X)) (m Y Z).hom ≫
          (m X (Y ⊗ Z)).hom := by
  let s (X Y Z : C) : (T.obj ((T.obj (ι.obj X)).obj (ι.obj Y))).obj (ι.obj Z) ≅
      (T.obj (ι.obj X)).obj ((T.obj (ι.obj Y)).obj (ι.obj Z)) :=
    (T.mapIso (m X Y)).app (ι.obj Z) ≪≫ m (X ⊗ Y) Z ≪≫ ι.mapIso (α_ X Y Z) ≪≫
      (m X (Y ⊗ Z)).symm ≪≫ (T.obj (ι.obj X)).mapIso (m Y Z).symm
  have hs (X Y Z : C) : map₂ T (m X Y).hom (𝟙 (ι.obj Z)) ≫ (m (X ⊗ Y) Z).hom ≫
      ι.map (α_ X Y Z).hom = (s X Y Z).hom ≫ map₂ T (𝟙 (ι.obj X)) (m Y Z).hom ≫
          (m X (Y ⊗ Z)).hom := by
    simp [s, map₂_id_left, map₂_id_right, ← Functor.map_comp_assoc]
  have hsn {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
      map₂ T (map₂ T (ι.map f) (ι.map g)) (ι.map h) ≫ (s X' Y' Z').hom =
        (s X Y Z).hom ≫ map₂ T (ι.map f) (map₂ T (ι.map g) (ι.map h)) := by
    rw [← cancel_mono (map₂ T (𝟙 (ι.obj X')) (m Y' Z').hom ≫ (m X' (Y' ⊗ Z')).hom)]
    simp only [Category.assoc]
    rw [← hs, map₂_comp_assoc, map₂_comp_assoc, hm, Category.comp_id, Category.comp_id, hm,
      ← Category.id_comp (ι.map f), ← map₂_comp_assoc, hm, ← reassoc_of% hs,
      ← Category.id_comp (ι.map h), ← map₂_comp_assoc, reassoc_of% hm]
    simp only [← ι.map_comp, associator_naturality]
  choose φ hφ using fun X Y => exists_natIso hd hp
    (F := T.obj ((T.obj (ι.obj X)).obj (ι.obj Y))) (G := T.obj (ι.obj Y) ⋙ T.obj (ι.obj X))
    (NatIso.ofComponents (s X Y) fun {Z Z'} h => by
      simpa [map₂_id_left, map₂_id_right] using hsn (𝟙 X) (𝟙 Y) h)
  have hφn (X Y : C) {Z : C} {P : D} (h : ι.obj Z ⟶ P) :
      (T.obj ((T.obj (ι.obj X)).obj (ι.obj Y))).map h ≫ (φ X Y).hom.app P =
        (s X Y Z).hom ≫ (T.obj (ι.obj X)).map ((T.obj (ι.obj Y)).map h) :=
    ((φ X Y).hom.naturality h).trans (congrArg (· ≫ _) (hφ X Y Z))
  have h1 {X X' : C} (f : X ⟶ X') (Y : C) : T.map ((T.map (ι.map f)).app (ι.obj Y)) ≫ (φ X' Y).hom =
      (φ X Y).hom ≫ Functor.whiskerLeft (T.obj (ι.obj Y)) (T.map (ι.map f)) := by
    ext P
    refine map_hom_ext hd (T.obj _) fun Z h => ?_
    have := hsn f (𝟙 Y) (𝟙 Z)
    simp only [ι.map_id, map₂_id_right, T.map_id, NatTrans.id_app] at this
    dsimp
    rw [NatTrans.naturality_assoc, hφn, reassoc_of% this, reassoc_of% hφn, NatTrans.naturality]
  have h2 (X : C) {Y Y' : C} (g : Y ⟶ Y') : T.map ((T.obj (ι.obj X)).map (ι.map g)) ≫ (φ X Y').hom =
      (φ X Y).hom ≫ Functor.whiskerRight (T.map (ι.map g)) (T.obj (ι.obj X)) := by
    ext P
    refine map_hom_ext hd (T.obj _) fun Z h => ?_
    have := hsn (𝟙 X) g (𝟙 Z)
    simp only [ι.map_id, map₂_id_left, map₂_id_right] at this
    dsimp
    rw [NatTrans.naturality_assoc, hφn, reassoc_of% this, reassoc_of% hφn, ← Functor.map_comp,
      ← Functor.map_comp, NatTrans.naturality]
  have hc : PreservesColimitsOfSize.{v, v} T := preservesColimits_of_evaluation _ hT'
  obtain ⟨Φ, hΦ⟩ := exists_natIso₂ hd hp (F := bifunctorComp₁₂ T T) (G := bifunctorComp₂₃ T T)
    (fun M => inferInstanceAs (PreservesColimitsOfSize.{v, v} (T.obj M ⋙ T)))
    (fun N => inferInstanceAs (PreservesColimitsOfSize.{v, v} (T.flip.obj N ⋙ T)))
    (fun M => preservesColimits_of_evaluation _ fun P =>
      inferInstanceAs (PreservesColimitsOfSize.{v, v} (T.flip.obj P ⋙ T.obj M)))
    (fun N => preservesColimits_of_evaluation _ fun P => hT' ((T.obj N).obj P)) φ h1 h2
  let a (M N P : D) : (T.obj ((T.obj M).obj N)).obj P ≅ (T.obj M).obj ((T.obj N).obj P) :=
    ((Φ.app M).app N).app P
  have ha₁ {M M' : D} (f : M ⟶ M') (N P : D) : (T.map ((T.map f).app N)).app P ≫ (a M' N P).hom =
      (a M N P).hom ≫ (T.map f).app ((T.obj N).obj P) :=
    congr_app (congr_app (Φ.hom.naturality f) N) P
  have ha₂ (M : D) {N N' : D} (g : N ⟶ N') (P : D) : (T.map ((T.obj M).map g)).app P ≫
      (a M N' P).hom = (a M N P).hom ≫ (T.obj M).map ((T.map g).app P) :=
    congr_app ((Φ.hom.app M).naturality g) P
  have ha₃ (M N : D) {P P' : D} (h : P ⟶ P') : (T.obj ((T.obj M).obj N)).map h ≫ (a M N P').hom =
      (a M N P).hom ≫ (T.obj M).map ((T.obj N).map h) :=
    ((Φ.hom.app M).app N).naturality h
  refine ⟨a, fun f g h => ?_, fun X Y Z => ?_⟩
  · simp only [map₂, T.map_comp, NatTrans.comp_app, Functor.map_comp, Category.assoc]
    rw [ha₁, reassoc_of% ha₂, reassoc_of% ha₃]
  · have : (a (ι.obj X) (ι.obj Y) (ι.obj Z)).hom = (s X Y Z).hom :=
      (congr_app (hΦ X Y) (ι.obj Z)).trans (hφ X Y Z)
    rw [this, hs]

omit hT' in
/-- The left unitor of `C` extends. -/
theorem exists_leftUnitor :
    ∃ l : ∀ M : D, (T.obj (ι.obj (𝟙_ C))).obj M ≅ M,
      (∀ {M M' : D} (f : M ⟶ M'), map₂ T (𝟙 _) f ≫ (l M').hom = (l M).hom ≫ f) ∧
      ∀ X : C, (l (ι.obj X)).hom = (m (𝟙_ C) X).hom ≫ ι.map (λ_ X).hom := by
  have := hT (ι.obj (𝟙_ C))
  obtain ⟨Φ, hΦ⟩ := exists_natIso hd hp (F := T.obj (ι.obj (𝟙_ C))) (G := 𝟭 D)
    (NatIso.ofComponents (fun X => m (𝟙_ C) X ≪≫ ι.mapIso (λ_ X)) fun {X Y} f => by
      have := hm (𝟙 (𝟙_ C)) f
      rw [ι.map_id, map₂_id_left] at this
      dsimp
      rw [reassoc_of% this, Category.assoc, ← ι.map_comp, ← ι.map_comp, id_tensorHom,
        leftUnitor_naturality])
  exact ⟨fun M => Φ.app M, fun f => (congrArg (· ≫ _) (map₂_id_left T _ f)).trans
    (Φ.hom.naturality f), hΦ⟩

omit hT in
/-- The right unitor of `C` extends. -/
theorem exists_rightUnitor :
    ∃ r : ∀ M : D, (T.obj M).obj (ι.obj (𝟙_ C)) ≅ M,
      (∀ {M M' : D} (f : M ⟶ M'), map₂ T f (𝟙 _) ≫ (r M').hom = (r M).hom ≫ f) ∧
      ∀ X : C, (r (ι.obj X)).hom = (m X (𝟙_ C)).hom ≫ ι.map (ρ_ X).hom := by
  have := hT' (ι.obj (𝟙_ C))
  obtain ⟨Φ, hΦ⟩ := exists_natIso hd hp (F := T.flip.obj (ι.obj (𝟙_ C))) (G := 𝟭 D)
    (NatIso.ofComponents (fun X => m X (𝟙_ C) ≪≫ ι.mapIso (ρ_ X)) fun {X Y} f => by
      have := hm f (𝟙 (𝟙_ C))
      rw [ι.map_id, map₂_id_right] at this
      dsimp
      rw [reassoc_of% this, Category.assoc, ← ι.map_comp, ← ι.map_comp, tensorHom_id,
        rightUnitor_naturality])
  exact ⟨fun M => Φ.app M, fun f => (congrArg (· ≫ _) (map₂_id_right T f _)).trans
    (Φ.hom.naturality f), hΦ⟩

omit hp [ι.Full]

variable {a : ∀ M N P : D, (T.obj ((T.obj M).obj N)).obj P ≅ (T.obj M).obj ((T.obj N).obj P)}
  (ha : ∀ {M M' N N' P P' : D} (f : M ⟶ M') (g : N ⟶ N') (h : P ⟶ P'),
    map₂ T (map₂ T f g) h ≫ (a M' N' P').hom = (a M N P).hom ≫ map₂ T f (map₂ T g h))
  (haC : ∀ X Y Z : C, map₂ T (m X Y).hom (𝟙 (ι.obj Z)) ≫ (m (X ⊗ Y) Z).hom ≫ ι.map (α_ X Y Z).hom =
    (a (ι.obj X) (ι.obj Y) (ι.obj Z)).hom ≫ map₂ T (𝟙 (ι.obj X)) (m Y Z).hom ≫ (m X (Y ⊗ Z)).hom)

include ha haC

/-- The triangle identity. -/
theorem triangle {l : ∀ M : D, (T.obj (ι.obj (𝟙_ C))).obj M ≅ M}
    (hl : ∀ {M M' : D} (f : M ⟶ M'), map₂ T (𝟙 _) f ≫ (l M').hom = (l M).hom ≫ f)
    (hlC : ∀ X : C, (l (ι.obj X)).hom = (m (𝟙_ C) X).hom ≫ ι.map (λ_ X).hom)
    {r : ∀ M : D, (T.obj M).obj (ι.obj (𝟙_ C)) ≅ M}
    (hr : ∀ {M M' : D} (f : M ⟶ M'), map₂ T f (𝟙 _) ≫ (r M').hom = (r M).hom ≫ f)
    (hrC : ∀ X : C, (r (ι.obj X)).hom = (m X (𝟙_ C)).hom ≫ ι.map (ρ_ X).hom) (M N : D) :
    (a M (ι.obj (𝟙_ C)) N).hom ≫ map₂ T (𝟙 M) (l N).hom = map₂ T (r M).hom (𝟙 N) := by
  have key (X Y : C) : (a (ι.obj X) (ι.obj (𝟙_ C)) (ι.obj Y)).hom ≫
      map₂ T (𝟙 (ι.obj X)) (l (ι.obj Y)).hom = map₂ T (r (ι.obj X)).hom (𝟙 (ι.obj Y)) := by
    have h1 := hm (𝟙 X) (λ_ Y).hom
    have h2 := hm (ρ_ X).hom (𝟙 Y)
    rw [ι.map_id] at h1 h2
    rw [← cancel_mono (m X Y).hom, hlC, hrC, map₂_id_comp, map₂_comp_id]
    simp only [Category.assoc]
    rw [h1, h2, ← reassoc_of% haC, ← ι.map_comp, id_tensorHom, tensorHom_id,
      MonoidalCategory.triangle]
  refine hom_ext₃ hd hT hT' fun p q => ?_
  rw [reassoc_of% ha, map₂_comp, map₂_comp, hl, hr, Category.comp_id, Category.comp_id,
    ← Category.id_comp p, ← map₂_comp, reassoc_of% key, map₂_comp]
  simp

/-- The pentagon identity. -/
theorem pentagon (M N P Q : D) :
    map₂ T (a M N P).hom (𝟙 Q) ≫ (a M ((T.obj N).obj P) Q).hom ≫ map₂ T (𝟙 M) (a N P Q).hom =
      (a ((T.obj M).obj N) P Q).hom ≫ (a M N ((T.obj P).obj Q)).hom := by
  have key (X Y Z W : C) : map₂ T (a (ι.obj X) (ι.obj Y) (ι.obj Z)).hom (𝟙 (ι.obj W)) ≫
      (a (ι.obj X) ((T.obj (ι.obj Y)).obj (ι.obj Z)) (ι.obj W)).hom ≫
        map₂ T (𝟙 (ι.obj X)) (a (ι.obj Y) (ι.obj Z) (ι.obj W)).hom =
      (a ((T.obj (ι.obj X)).obj (ι.obj Y)) (ι.obj Z) (ι.obj W)).hom ≫
        (a (ι.obj X) (ι.obj Y) ((T.obj (ι.obj Z)).obj (ι.obj W))).hom := by
    have h1 := hm (𝟙 X) (α_ Y Z W).hom
    have h2 := hm (α_ X Y Z).hom (𝟙 W)
    have h3 := ha (𝟙 (ι.obj X)) (𝟙 (ι.obj Y)) (m Z W).hom
    have h4 := ha (m X Y).hom (𝟙 (ι.obj Z)) (𝟙 (ι.obj W))
    have h5 := ha (𝟙 (ι.obj X)) (m Y Z).hom (𝟙 (ι.obj W))
    have h6 := congrArg (map₂ T (𝟙 (ι.obj X))) (haC Y Z W)
    have h7 := congrArg (map₂ T · (𝟙 (ι.obj W))) (haC X Y Z)
    have h8 : map₂ T (𝟙 ((T.obj (ι.obj X)).obj (ι.obj Y))) (m Z W).hom ≫
        map₂ T (m X Y).hom (𝟙 (ι.obj (Z ⊗ W))) =
          map₂ T (m X Y).hom (𝟙 _) ≫ map₂ T (𝟙 _) (m Z W).hom := by
      simp [map₂_comp]
    rw [ι.map_id] at h1 h2
    rw [map₂_id] at h3 h4
    simp only [map₂_id_comp, map₂_comp_id] at h6 h7
    rw [← cancel_mono (map₂ T (𝟙 _) (map₂ T (𝟙 _) (m Z W).hom) ≫ map₂ T (𝟙 _) (m Y (Z ⊗ W)).hom ≫
      (m X (Y ⊗ (Z ⊗ W))).hom)]
    simp only [Category.assoc]
    rw [← reassoc_of% h3, ← haC, reassoc_of% h8, ← reassoc_of% h4, ← reassoc_of% haC,
      ← reassoc_of% h6, h1, ← reassoc_of% h5, ← reassoc_of% haC, ← reassoc_of% h7, reassoc_of% h2]
    simp only [← ι.map_comp, id_tensorHom, tensorHom_id, MonoidalCategory.pentagon]
  refine hom_ext₄ hd hT hT' fun {X Y Z W} p q r s => ?_
  rw [map₂_comp_assoc, ha, Category.comp_id, reassoc_of% ha, ha, ← Category.id_comp s,
    ← map₂_comp_assoc, reassoc_of% ha, map₂_comp, ha, Category.comp_id, ← Category.id_comp p,
    ← map₂_comp, reassoc_of% key]
  simp

omit ha haC

variable [ι.Full] (hp : ∀ X : C, IsFinitelyPresentable.{v} (ι.obj X))

include hp

/-- **Extension of monoidal structures**: a functor of two variables on `D` that is cocontinuous in
each variable and restricts to the tensor product of `C` is the tensor product of a monoidal
structure on `D` for which `ι` is monoidal. -/
theorem exists_monoidalCategory :
    ∃ (_ : MonoidalCategory D) (_ : ι.Monoidal), Nonempty (curriedTensor D ≅ T) := by
  obtain ⟨a, ha, haC⟩ := exists_associator hd hp hT hT' hm
  obtain ⟨l, hl, hlC⟩ := exists_leftUnitor hd hp hT hm
  obtain ⟨r, hr, hrC⟩ := exists_rightUnitor hd hp hT' hm
  let S : MonoidalCategoryStruct D :=
    { tensorObj := fun M N => (T.obj M).obj N
      whiskerLeft := fun M _ _ g => (T.obj M).map g
      whiskerRight := fun f N => (T.map f).app N
      tensorHom := map₂ T
      tensorUnit := ι.obj (𝟙_ C)
      associator := a
      leftUnitor := l
      rightUnitor := r }
  let M : MonoidalCategory D := .ofTensorHom
    (id_tensorHom_id := map₂_id T)
    (id_tensorHom := fun M _ _ g => map₂_id_left T M g)
    (tensorHom_id := fun f N => map₂_id_right T f N)
    (tensorHom_comp_tensorHom := fun f g f' g' => map₂_comp T f f' g g')
    (associator_naturality := ha)
    (leftUnitor_naturality := hl)
    (rightUnitor_naturality := hr)
    (pentagon := pentagon hd hT hT' hm ha haC)
    (triangle := triangle hd hT hT' hm ha haC hl hlC hr hrC)
  let F : ι.CoreMonoidal :=
    { εIso := Iso.refl _
      μIso := m
      μIso_hom_natural_left := fun f Y => by
        have := hm f (𝟙 Y)
        rwa [ι.map_id, map₂_id_right, tensorHom_id] at this
      μIso_hom_natural_right := fun X g => by
        have := hm (𝟙 X) g
        rwa [ι.map_id, map₂_id_left, id_tensorHom] at this
      associativity := fun X Y Z => by
        have := haC X Y Z
        rwa [map₂_id_right, map₂_id_left] at this
      left_unitality := fun X => by
        change (l (ι.obj X)).hom = (𝟙 (ι.obj (𝟙_ C))) ▷ ι.obj X ≫ _
        rw [hlC, id_whiskerRight, Category.id_comp]
      right_unitality := fun X => by
        change (r (ι.obj X)).hom = ι.obj X ◁ (𝟙 (ι.obj (𝟙_ C))) ≫ _
        rw [hrC, MonoidalCategory.whiskerLeft_id, Category.id_comp] }
  exact ⟨M, F.toMonoidal, ⟨Iso.refl _⟩⟩

end IndExtension
