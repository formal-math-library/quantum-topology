/-
Natural transformations extend along an ind-completion.
-/
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Presentable.Finite

/-!
# Extension of natural transformations along an ind-completion

Let `ι : C ⥤ D` be a full functor with finitely presentable values such that every object of `D` is
a small filtered colimit of them.  A natural transformation between the restrictions to `C` of
cocontinuous functors of one or two variables on `D` extends uniquely to `D`.

## Main results

* `IndExtension.map_hom_ext`: morphisms out of a value of a cocontinuous functor are determined on
  `C`.
* `IndExtension.exists_natTrans`, `IndExtension.exists_natIso₂`: the extension for functors of one
  and of two variables.
-/

universe w v u₁ u₂ u₃

namespace IndExtension

open CategoryTheory Limits

variable {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D] {A : Type u₃}
  [Category.{w} A] {ι : C ⥤ D}
  (hd : ∀ M : D, ∃ (J : Type v) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ C)
    (c : Cocone (F ⋙ ι)), c.pt = M ∧ Nonempty (IsColimit c))

include hd

/-- Two morphisms out of the value of a cocontinuous functor are equal if they agree on the values
at the objects of `C`. -/
theorem map_hom_ext (G : D ⥤ A) [PreservesColimitsOfSize.{v, v} G] {M : D} {T : A}
    {a b : G.obj M ⟶ T} (hab : ∀ (X : C) (p : ι.obj X ⟶ M), G.map p ≫ a = G.map p ≫ b) :
    a = b := by
  obtain ⟨J, _, _, F, c, rfl, ⟨hc⟩⟩ := hd M
  exact (isColimitOfPreserves G hc).hom_ext fun j => hab (F.obj j) (c.ι.app j)

variable [ι.Full] (hp : ∀ X : C, IsFinitelyPresentable.{v} (ι.obj X))

include hp

/-- A natural transformation between the restrictions to `C` of two functors extends to `D` if the
first functor is cocontinuous. -/
theorem exists_natTrans {F G : D ⥤ A} [PreservesColimitsOfSize.{v, v} F] (φ : ι ⋙ F ⟶ ι ⋙ G) :
    ∃ Φ : F ⟶ G, ∀ X, Φ.app (ι.obj X) = φ.app X := by
  have key : ∀ M, ∃ u : F.obj M ⟶ G.obj M, ∀ X (p : ι.obj X ⟶ M),
      F.map p ≫ u = φ.app X ≫ G.map p := fun M => by
    obtain ⟨J, _, _, K, c, rfl, ⟨hc⟩⟩ := hd M
    let t : Cocone ((K ⋙ ι) ⋙ F) :=
      { pt := G.obj c.pt
        ι :=
          { app := fun j => φ.app (K.obj j) ≫ G.map (c.ι.app j)
            naturality := fun i j f => by
              have h1 := φ.naturality (K.map f)
              have h2 := c.w f
              dsimp at h1 h2 ⊢
              rw [Category.comp_id, reassoc_of% h1, ← G.map_comp, h2] } }
    refine ⟨(isColimitOfPreserves F hc).desc t, fun X p => ?_⟩
    have := hp X
    obtain ⟨j, q, rfl⟩ := IsFinitelyPresentable.exists_hom_of_isColimit (X := ι.obj X) hc p
    obtain ⟨f, rfl⟩ := ι.map_surjective q
    have h1 := φ.naturality f
    have h2 := (isColimitOfPreserves F hc).fac t j
    dsimp [t] at h1 h2 ⊢
    rw [F.map_comp, Category.assoc, h2, reassoc_of% h1, G.map_comp]
  choose u hu using key
  refine ⟨{ app := u, naturality := fun M N f => map_hom_ext hd F fun X p => ?_ }, fun X => ?_⟩
  · rw [← F.map_comp_assoc, hu, reassoc_of% hu, G.map_comp]
  · simpa using hu _ X (𝟙 _)

/-- A natural transformation between cocontinuous functors that is invertible on the objects of `C`
is invertible. -/
theorem isIso_of_isIso_app {F G : D ⥤ A} [PreservesColimitsOfSize.{v, v} F]
    [PreservesColimitsOfSize.{v, v} G] (Φ : F ⟶ G) (hΦ : ∀ X, IsIso (Φ.app (ι.obj X))) :
    IsIso Φ := by
  have : ∀ X, IsIso ((Functor.whiskerLeft ι Φ).app X) := hΦ
  have : IsIso (Functor.whiskerLeft ι Φ) := NatIso.isIso_of_isIso_app _
  obtain ⟨Ψ, hΨ⟩ := exists_natTrans hd hp (inv (Functor.whiskerLeft ι Φ))
  have h1 : ∀ X, Φ.app (ι.obj X) ≫ Ψ.app (ι.obj X) = 𝟙 _ := fun X => by
    rw [hΨ, NatIso.isIso_inv_app]
    exact IsIso.hom_inv_id _
  have h2 : ∀ X, Ψ.app (ι.obj X) ≫ Φ.app (ι.obj X) = 𝟙 _ := fun X => by
    rw [hΨ, NatIso.isIso_inv_app]
    exact IsIso.inv_hom_id _
  refine ⟨Ψ, ?_, ?_⟩
  · ext M
    exact map_hom_ext hd F fun X p => by simp [reassoc_of% h1]
  · ext M
    exact map_hom_ext hd G fun X p => by simp [reassoc_of% h2]

/-- Two functors of two variables on `D` that are cocontinuous in each variable and isomorphic on
`C` are isomorphic. -/
theorem exists_natIso₂ {F G : D ⥤ D ⥤ A} (hF : ∀ M, PreservesColimitsOfSize.{v, v} (F.obj M))
    (hF' : ∀ N, PreservesColimitsOfSize.{v, v} (F.flip.obj N))
    (hG : ∀ M, PreservesColimitsOfSize.{v, v} (G.obj M))
    (hG' : ∀ N, PreservesColimitsOfSize.{v, v} (G.flip.obj N))
    (φ : ∀ X Y : C, (F.obj (ι.obj X)).obj (ι.obj Y) ≅ (G.obj (ι.obj X)).obj (ι.obj Y))
    (hφ : ∀ {X X' : C} (f : X ⟶ X') (Y : C), (F.map (ι.map f)).app (ι.obj Y) ≫ (φ X' Y).hom =
      (φ X Y).hom ≫ (G.map (ι.map f)).app (ι.obj Y))
    (hφ' : ∀ (X : C) {Y Y' : C} (g : Y ⟶ Y'), (F.obj (ι.obj X)).map (ι.map g) ≫ (φ X Y').hom =
      (φ X Y).hom ≫ (G.obj (ι.obj X)).map (ι.map g)) :
    ∃ Φ : F ≅ G, ∀ X Y : C, (Φ.hom.app (ι.obj X)).app (ι.obj Y) = (φ X Y).hom := by
  have h1 (Y : C) : ∃ Φ : F.flip.obj (ι.obj Y) ⟶ G.flip.obj (ι.obj Y),
      ∀ X, Φ.app (ι.obj X) = (φ X Y).hom := exists_natTrans hd hp
    (F := F.flip.obj (ι.obj Y)) (G := G.flip.obj (ι.obj Y))
    { app := fun X => (φ X Y).hom, naturality := fun _ _ f => hφ f Y }
  choose Φ hΦ using h1
  have hΦn (Y : C) {M M' : D} (p : M ⟶ M') : (F.map p).app (ι.obj Y) ≫ (Φ Y).app M' =
      (Φ Y).app M ≫ (G.map p).app (ι.obj Y) := (Φ Y).naturality p
  have h2 (M : D) : ∃ Ψ : F.obj M ⟶ G.obj M, ∀ Y, Ψ.app (ι.obj Y) = (Φ Y).app M :=
    exists_natTrans hd hp (F := F.obj M) (G := G.obj M)
    { app := fun Y => (Φ Y).app M
      naturality := fun Y Y' f => by
        refine map_hom_ext hd (F.flip.obj (ι.obj Y)) fun X p => ?_
        dsimp
        rw [← NatTrans.naturality_assoc, hΦn, hΦ, reassoc_of% hφ', reassoc_of% (hΦn Y p), hΦ,
          NatTrans.naturality] }
  choose Ψ hΨ using h2
  have hn {M M' : D} (f : M ⟶ M') : F.map f ≫ Ψ M' = Ψ M ≫ G.map f := by
    ext N
    refine map_hom_ext hd (F.obj M) fun Y q => ?_
    dsimp
    rw [NatTrans.naturality_assoc, NatTrans.naturality, hΨ, reassoc_of% (hΦn Y f),
      NatTrans.naturality_assoc, hΨ, NatTrans.naturality]
  have h3 (M : D) : IsIso (Ψ M) := isIso_of_isIso_app hd hp _ fun Y => by
    have : IsIso (Φ Y) := isIso_of_isIso_app hd hp _ fun X => by
      rw [hΦ]
      infer_instance
    rw [hΨ]
    infer_instance
  exact ⟨NatIso.ofComponents (fun M => asIso (Ψ M)) hn, fun X Y => (hΨ _ _).trans (hΦ _ _)⟩

end IndExtension
