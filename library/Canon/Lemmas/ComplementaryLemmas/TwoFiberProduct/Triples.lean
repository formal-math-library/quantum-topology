/-
2-fibre products of stacks, over every test object.
-/
import Canon.AlgebraicGeometry.Perfectoid.Diamond.LocalAcyclicity
import Mathlib.CategoryTheory.Category.Cat.Limit

/-!
# 2-fibre products of stacks, over every test object

A square of functors is a 2-pullback when its corner is the category of triples `(a, c, F a ≅ G c)`.
This is said here in terms of objects and morphisms (`IsCatPullback`), so that such squares can be
pasted and cancelled. The 2-fibre product `X ×_S Y` of stacks is one over every `T`
(`isCatPullback_fiberProduct`).
-/

universe v u v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

open CategoryTheory Limits Opposite
open Limits.CategoricalPullback

namespace ComplementaryLemmas.TwoFiberProduct

section Categories

variable {𝒜 : Type u₁} {ℬ : Type u₂} {𝒞 : Type u₃} {𝒲 : Type u₄} {ℰ : Type u₅} {𝒱 : Type u₆}
  [Category.{v₁} 𝒜] [Category.{v₂} ℬ] [Category.{v₃} 𝒞] [Category.{v₄} 𝒲] [Category.{v₅} ℰ]
  [Category.{v₆} 𝒱]

/-- The square of functors `F ∘ P ≅ G ∘ R` is a 2-pullback, in terms of objects and morphisms. -/
structure IsCatPullback (P : 𝒲 ⥤ 𝒜) (R : 𝒲 ⥤ 𝒞) (F : 𝒜 ⥤ ℬ) (G : 𝒞 ⥤ ℬ)
    (i : ∀ w, F.obj (P.obj w) ≅ G.obj (R.obj w)) : Prop where
  nat {w w' : 𝒲} (m : w ⟶ w') : F.map (P.map m) ≫ (i w').hom = (i w).hom ≫ G.map (R.map m)
  ext {w w' : 𝒲} (m m' : w ⟶ w') : P.map m = P.map m' → R.map m = R.map m' → m = m'
  lift {w w' : 𝒲} (φ : P.obj w ⟶ P.obj w') (ψ : R.obj w ⟶ R.obj w') :
    F.map φ ≫ (i w').hom = (i w).hom ≫ G.map ψ → ∃ m : w ⟶ w', P.map m = φ ∧ R.map m = ψ
  surj (a : 𝒜) (c : 𝒞) (α : F.obj a ≅ G.obj c) : ∃ (w : 𝒲) (φ : P.obj w ≅ a) (ψ : R.obj w ≅ c),
    F.map φ.hom ≫ α.hom = (i w).hom ≫ G.map ψ.hom

namespace IsCatPullback

variable {P : 𝒲 ⥤ 𝒜} {R : 𝒲 ⥤ 𝒞} {F : 𝒜 ⥤ ℬ} {G : 𝒞 ⥤ ℬ}
  {i : ∀ w, F.obj (P.obj w) ≅ G.obj (R.obj w)}

/-- Compatible isomorphisms lift to an isomorphism. -/
theorem exists_iso (h : IsCatPullback P R F G i) {w w' : 𝒲} (φ : P.obj w ≅ P.obj w')
    (ψ : R.obj w ≅ R.obj w') (e : F.map φ.hom ≫ (i w').hom = (i w).hom ≫ G.map ψ.hom) :
    ∃ m : w ≅ w', P.map m.hom = φ.hom ∧ R.map m.hom = ψ.hom := by
  obtain ⟨m, h₁, h₂⟩ := h.lift φ.hom ψ.hom e
  obtain ⟨m', h₁', h₂'⟩ := h.lift φ.inv ψ.inv (by
    rw [← cancel_epi (F.map φ.hom), ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, Category.id_comp,
      reassoc_of% e, ← G.map_comp, Iso.hom_inv_id, G.map_id, Category.comp_id])
  exact ⟨⟨m, m', h.ext _ _ (by simp [h₁, h₁']) (by simp [h₂, h₂']),
    h.ext _ _ (by simp [h₁, h₁']) (by simp [h₂, h₂'])⟩, h₁, h₂⟩

/-- When `F` is surjective on automorphisms, objects with isomorphic images are isomorphic. -/
theorem nonempty_iso (h : IsCatPullback P R F G i) {w w' : 𝒲} (φ : P.obj w ≅ P.obj w')
    (ψ : R.obj w ≅ R.obj w') (hF : ∀ β : F.obj (P.obj w') ≅ F.obj (P.obj w'),
      ∃ α : P.obj w' ≅ P.obj w', F.map α.hom = β.hom) : Nonempty (w ≅ w') := by
  obtain ⟨ε, hε⟩ := hF (F.mapIso φ.symm ≪≫ i w ≪≫ G.mapIso ψ ≪≫ (i w').symm)
  obtain ⟨m, -⟩ := h.exists_iso (φ ≪≫ ε) ψ (by
    rw [Iso.trans_hom, Functor.map_comp, hε]
    simp [← Functor.map_comp_assoc])
  exact ⟨m⟩

/-- The base change of a faithful functor is faithful. -/
theorem faithful (h : IsCatPullback P R F G i) [F.Faithful] : R.Faithful :=
  ⟨fun {_ w'} _ _ e => h.ext _ _ (F.map_injective (by
    rw [← cancel_mono (i w').hom, h.nat, h.nat, e])) e⟩

/-- A 2-pullback, with its two sides exchanged. -/
theorem flip (h : IsCatPullback P R F G i) : IsCatPullback R P G F fun w => (i w).symm where
  nat {w w'} m := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, h.nat, Iso.inv_hom_id_assoc]
  ext m m' h₁ h₂ := h.ext m m' h₂ h₁
  lift {w w'} φ ψ e := by
    obtain ⟨m, h₁, h₂⟩ := h.lift ψ φ (by
      rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp] at e
      exact e.symm)
    exact ⟨m, h₂, h₁⟩
  surj a c α := by
    obtain ⟨w, φ, ψ, e⟩ := h.surj c a α.symm
    refine ⟨w, ψ, φ, ?_⟩
    rw [Iso.symm_hom, Iso.comp_inv_eq] at e
    rw [Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← e]

/-- A square with two opposite sides equivalences is a 2-pullback. -/
theorem of_isEquivalence [F.IsEquivalence] [R.IsEquivalence]
    (nat : ∀ {w w' : 𝒲} (m : w ⟶ w'), F.map (P.map m) ≫ (i w').hom = (i w).hom ≫ G.map (R.map m)) :
    IsCatPullback P R F G i where
  nat := nat
  ext m m' _ h := R.map_injective h
  lift {w w'} φ ψ e := by
    obtain ⟨m, rfl⟩ := R.map_surjective ψ
    refine ⟨m, F.map_injective ?_, rfl⟩
    rw [← cancel_mono (i w').hom, nat, e]
  surj a c α := by
    refine ⟨R.objPreimage c, F.preimageIso (i _ ≪≫ G.mapIso (R.objObjPreimageIso c) ≪≫ α.symm),
      R.objObjPreimageIso c, ?_⟩
    simp

variable {E : ℰ ⥤ 𝒜} {A : 𝒱 ⥤ ℰ} {B : 𝒱 ⥤ 𝒲} {j : ∀ v, E.obj (A.obj v) ≅ P.obj (B.obj v)}

/-- The isomorphisms of two squares side by side are natural. -/
theorem nat_comp (h : IsCatPullback P R F G i) {v v' : 𝒱} (m : v ⟶ v')
    (nat : E.map (A.map m) ≫ (j v').hom = (j v).hom ≫ P.map (B.map m)) :
    (E ⋙ F).map (A.map m) ≫ (F.mapIso (j v') ≪≫ i (B.obj v')).hom =
      (F.mapIso (j v) ≪≫ i (B.obj v)).hom ≫ G.map ((B ⋙ R).map m) := by
  simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← F.map_comp_assoc, nat, F.map_comp_assoc, h.nat]

/-- Pasting two 2-pullbacks gives a 2-pullback. -/
theorem paste (h : IsCatPullback P R F G i) (h' : IsCatPullback A B E P j) :
    IsCatPullback A (B ⋙ R) (E ⋙ F) G fun v => F.mapIso (j v) ≪≫ i (B.obj v) where
  nat m := h.nat_comp m (h'.nat m)
  ext {v v'} m m' h₁ h₂ := by
    refine h'.ext m m' h₁ (h.ext _ _ ?_ h₂)
    rw [← cancel_epi (j v).hom, ← h'.nat, ← h'.nat, h₁]
  lift {v v'} φ ψ e := by
    obtain ⟨μ, h₁, h₂⟩ := h.lift ((j v).inv ≫ E.map φ ≫ (j v').hom) ψ (by
      simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc] at e
      simp only [F.map_comp, Category.assoc, e]
      rw [← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp])
    obtain ⟨m, h₃, h₄⟩ := h'.lift φ μ (by rw [h₁, Iso.hom_inv_id_assoc])
    exact ⟨m, h₃, (congrArg R.map h₄).trans h₂⟩
  surj e c α := by
    obtain ⟨w, φ, ψ, h₁⟩ := h.surj (E.obj e) c α
    obtain ⟨v, φ', μ, h₂⟩ := h'.surj e w φ.symm
    refine ⟨v, φ', R.mapIso μ ≪≫ ψ, ?_⟩
    rw [Iso.symm_hom, Iso.comp_inv_eq] at h₂
    simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc, G.map_comp]
    rw [h₂, F.map_comp, F.map_comp, Category.assoc, Category.assoc, h₁, ← reassoc_of% h.nat]

/-- If the outer square and the right square are 2-pullbacks, so is the left one. -/
theorem cancel (h : IsCatPullback P R F G i)
    (h' : IsCatPullback A (B ⋙ R) (E ⋙ F) G fun v => F.mapIso (j v) ≪≫ i (B.obj v))
    (nat : ∀ {v v' : 𝒱} (m : v ⟶ v'), E.map (A.map m) ≫ (j v').hom = (j v).hom ≫ P.map (B.map m)) :
    IsCatPullback A B E P j where
  nat := nat
  ext m m' h₁ h₂ := h'.ext m m' h₁ (congrArg R.map h₂)
  lift {v v'} φ μ e := by
    obtain ⟨m, h₁, h₂⟩ := h'.lift φ (R.map μ) (by
      simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
      rw [← F.map_comp_assoc, e, F.map_comp_assoc, h.nat])
    refine ⟨m, h₁, h.ext _ _ ?_ h₂⟩
    rw [← cancel_epi (j v).hom, ← nat, h₁, e]
  surj e w β := by
    obtain ⟨v, φ, ψ, h₁⟩ := h'.surj e (R.obj w) (F.mapIso β ≪≫ i w)
    obtain ⟨μ, h₂, h₃⟩ := h.exists_iso ((j v).symm ≪≫ E.mapIso φ ≪≫ β) ψ (by
      simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
        Iso.symm_hom, F.map_comp] at h₁ ⊢
      rw [h₁, ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp])
    exact ⟨v, φ, μ, by simp [h₂]⟩

end IsCatPullback

/-- A functor into the category of triples is an equivalence when its square is a 2-pullback. -/
theorem isEquivalence_iff {F : 𝒜 ⥤ ℬ} {G : 𝒞 ⥤ ℬ} (H : 𝒲 ⥤ F ⊡ G) :
    H.IsEquivalence ↔ IsCatPullback (H ⋙ π₁ F G) (H ⋙ π₂ F G) F G fun w => (H.obj w).iso := by
  constructor
  · intro _
    exact
      { nat := fun m => (H.map m).w
        ext := fun m m' h₁ h₂ => H.map_injective (CategoricalPullback.hom_ext h₁ h₂)
        lift := fun φ ψ e => ⟨H.preimage ⟨φ, ψ, e⟩, congrArg Hom.fst (H.map_preimage _),
          congrArg Hom.snd (H.map_preimage _)⟩
        surj := fun a c α => ⟨H.objPreimage ⟨a, c, α⟩,
          (π₁ F G).mapIso (H.objObjPreimageIso ⟨a, c, α⟩),
          (π₂ F G).mapIso (H.objObjPreimageIso ⟨a, c, α⟩),
          (H.objObjPreimageIso ⟨a, c, α⟩).hom.w⟩ }
  · intro h
    exact
      { faithful := ⟨fun {_ _ m m'} e => h.ext m m' (congrArg Hom.fst e) (congrArg Hom.snd e)⟩
        full := ⟨fun n => (h.lift n.fst n.snd n.w).imp fun m e => CategoricalPullback.hom_ext e.1 e.2⟩
        essSurj := ⟨fun x => by
          obtain ⟨w, φ, ψ, e⟩ := h.surj x.fst x.snd x.iso
          exact ⟨w, ⟨CategoricalPullback.mkIso φ ψ e⟩⟩⟩ }

section Lift

variable {F : 𝒜 ⥤ ℬ} {G : 𝒞 ⥤ ℬ}

/-- Morphisms of triples are determined by their components. -/
theorem heq_of_components {x x' y y' : F ⊡ G} (hx : x = x') (hy : y = y') {m : x ⟶ y} {m' : x' ⟶ y'}
    (h₁ : HEq m.fst m'.fst) (h₂ : HEq m.snd m'.snd) : HEq m m' := by
  subst hx hy
  exact heq_of_eq (CategoricalPullback.hom_ext (eq_of_heq h₁) (eq_of_heq h₂))

/-- Triples are determined by their components. -/
theorem eq_of_components {x y : F ⊡ G} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd)
    (h : HEq x.iso y.iso) : x = y := by
  obtain ⟨a, c, i⟩ := x
  obtain ⟨a', c', i'⟩ := y
  dsimp only at h₁ h₂ h
  subst h₁ h₂
  rw [eq_of_heq h]

variable (F G) in
/-- The isomorphism of a triple. -/
def toIsos : F ⊡ G ⥤ (𝟭 ℬ) ⊡ (𝟭 ℬ) where
  obj x := ⟨F.obj x.fst, G.obj x.snd, x.iso⟩
  map m := ⟨F.map m.fst, G.map m.snd, m.w⟩

/-- Functors into the category of triples are determined by their components. -/
theorem functor_ext {H K : 𝒲 ⥤ F ⊡ G} (h₁ : H ⋙ π₁ F G = K ⋙ π₁ F G)
    (h₂ : H ⋙ π₂ F G = K ⋙ π₂ F G) (h : H ⋙ toIsos F G = K ⋙ toIsos F G) : H = K := by
  have e (w : 𝒲) : H.obj w = K.obj w := by
    refine eq_of_components (Functor.congr_obj h₁ w) (Functor.congr_obj h₂ w) ?_
    have := Functor.congr_obj h w
    change (⟨_, _, (H.obj w).iso⟩ : (𝟭 ℬ) ⊡ (𝟭 ℬ)) = ⟨_, _, (K.obj w).iso⟩ at this
    exact (CategoricalPullback.mk.inj this).2.2
  refine Functor.hext e fun w w' m => heq_of_components (e w) (e w') ?_ ?_
  · exact Functor.hcongr_hom h₁ m
  · exact Functor.hcongr_hom h₂ m

/-- A commutative square with its corners replaced by equal objects. -/
theorem comm_of_eq {s s' t t' a a' b b' : ℬ} (hs : s = a) (hs' : s' = a') (ht : t = b)
    (ht' : t' = b') (i : s ≅ t) (i' : s' ≅ t') {α : a ⟶ a'} {β : b ⟶ b'}
    (h : (eqToHom hs ≫ α ≫ eqToHom hs'.symm) ≫ i'.hom =
      i.hom ≫ eqToHom ht ≫ β ≫ eqToHom ht'.symm) :
    α ≫ (eqToIso hs'.symm ≪≫ i' ≪≫ eqToIso ht').hom =
      (eqToIso hs.symm ≪≫ i ≪≫ eqToIso ht).hom ≫ β := by
  subst hs hs' ht ht'
  simpa using h

/-- The functor into the category of triples with given components. -/
def lift (c : 𝒲 ⥤ (𝟭 ℬ) ⊡ (𝟭 ℬ)) (p : 𝒲 ⥤ 𝒜) (q : 𝒲 ⥤ 𝒞) (h₁ : c ⋙ π₁ _ _ = p ⋙ F)
    (h₂ : c ⋙ π₂ _ _ = q ⋙ G) : 𝒲 ⥤ F ⊡ G where
  obj w := ⟨p.obj w, q.obj w, eqToIso (Functor.congr_obj h₁ w).symm ≪≫ (c.obj w).iso ≪≫
    eqToIso (Functor.congr_obj h₂ w)⟩
  map {w w'} m := ⟨p.map m, q.map m, comm_of_eq _ _ _ _ _ _ (by
    exact (congrArg (· ≫ (c.obj w').iso.hom) (Functor.congr_hom h₁ m).symm).trans
      ((c.map m).w.trans (congrArg ((c.obj w).iso.hom ≫ ·) (Functor.congr_hom h₂ m))))⟩

theorem lift_toIsos (c : 𝒲 ⥤ (𝟭 ℬ) ⊡ (𝟭 ℬ)) (p : 𝒲 ⥤ 𝒜) (q : 𝒲 ⥤ 𝒞) (h₁ : c ⋙ π₁ _ _ = p ⋙ F)
    (h₂ : c ⋙ π₂ _ _ = q ⋙ G) : lift c p q h₁ h₂ ⋙ toIsos F G = c := by
  have key {s s' t t' : ℬ} (i : s ≅ t) (hs : s' = s) (ht : t = t') :
      HEq (eqToIso hs ≪≫ i ≪≫ eqToIso ht) i := by
    subst hs ht
    simp
  have e (w : 𝒲) : (lift c p q h₁ h₂ ⋙ toIsos F G).obj w = c.obj w :=
    eq_of_components (Functor.congr_obj h₁ w).symm (Functor.congr_obj h₂ w).symm (key _ _ _)
  exact Functor.hext e fun w w' m => heq_of_components (e w) (e w')
    (Functor.hcongr_hom h₁ m).symm (Functor.hcongr_hom h₂ m).symm

end Lift

end Categories

section Stacks

open CategoryTheory.Functor (fiberProduct fiberProductFst fiberProductSnd isosCat isosCatEnds)

variable {C : Type u} [Category.{v} C] {W X Y S : Cᵒᵖ ⥤ Cat.{v, v}}

/-- The sources of the isomorphisms of `S`. -/
noncomputable def isosSrc (S : Cᵒᵖ ⥤ Cat.{v, v}) : S.isosCat ⟶ S where app _ := (π₁ _ _).toCatHom

/-- The targets of the isomorphisms of `S`. -/
noncomputable def isosTgt (S : Cᵒᵖ ⥤ Cat.{v, v}) : S.isosCat ⟶ S where app _ := (π₂ _ _).toCatHom

theorem isosCatEnds_fst (S : Cᵒᵖ ⥤ Cat.{v, v}) : S.isosCatEnds ≫ prod.fst = isosSrc S :=
  prod.lift_fst _ _

theorem isosCatEnds_snd (S : Cᵒᵖ ⥤ Cat.{v, v}) : S.isosCatEnds ≫ prod.snd = isosTgt S :=
  prod.lift_snd _ _

/-- Maps into the value of a product at `T` are determined by their components. -/
theorem prod_app_hom_ext (T : Cᵒᵖ) {A : Cat.{v, v}} {r r' : A ⟶ (X ⨯ Y).obj T}
    (h₁ : r ≫ (prod.fst : X ⨯ Y ⟶ X).app T = r' ≫ (prod.fst : X ⨯ Y ⟶ X).app T)
    (h₂ : r ≫ (prod.snd : X ⨯ Y ⟶ Y).app T = r' ≫ (prod.snd : X ⨯ Y ⟶ Y).app T) : r = r' :=
  BinaryFan.IsLimit.hom_ext (mapIsLimitOfPreservesOfIsLimit ((evaluation Cᵒᵖ Cat.{v, v}).obj T)
    _ _ (prodIsProd X Y)) h₁ h₂

theorem exists_prod_lift (T : Cᵒᵖ) {A : Cat.{v, v}} (p : A ⟶ X.obj T) (q : A ⟶ Y.obj T) :
    ∃ r : A ⟶ (X ⨯ Y).obj T, r ≫ (prod.fst : X ⨯ Y ⟶ X).app T = p ∧
      r ≫ (prod.snd : X ⨯ Y ⟶ Y).app T = q := by
  obtain ⟨r, h₁, h₂⟩ := BinaryFan.IsLimit.lift' (mapIsLimitOfPreservesOfIsLimit
    ((evaluation Cᵒᵖ Cat.{v, v}).obj T) _ _ (prodIsProd X Y)) p q
  exact ⟨r, h₁, h₂⟩

variable (f : X ⟶ S) (g : Y ⟶ S)

/-- The isomorphism `f x ≅ g y` of a point `(x, y, f x ≅ g y)` of the 2-fibre product. -/
noncomputable abbrev isoPart : fiberProduct f g ⟶ S.isosCat := pullback.fst _ _

theorem isoPart_src : isoPart f g ≫ isosSrc S = fiberProductFst f g ≫ f := by
  rw [← isosCatEnds_fst, ← Category.assoc, pullback.condition, Category.assoc, prod.map_fst,
    fiberProductFst, Category.assoc]

theorem isoPart_tgt : isoPart f g ≫ isosTgt S = fiberProductSnd f g ≫ g := by
  rw [← isosCatEnds_snd, ← Category.assoc, pullback.condition, Category.assoc, prod.map_snd,
    fiberProductSnd, Category.assoc]

theorem isPullback_app (T : Cᵒᵖ) : IsPullback ((isoPart f g).app T)
    ((pullback.snd S.isosCatEnds (prod.map f g)).app T) (S.isosCatEnds.app T)
    ((prod.map f g).app T) :=
  (IsPullback.of_hasPullback S.isosCatEnds (prod.map f g)).map ((evaluation Cᵒᵖ Cat.{v, v}).obj T)

theorem app_hom_ext (T : Cᵒᵖ) {A : Cat.{v, v}} {r r' : A ⟶ (fiberProduct f g).obj T}
    (h : r ≫ (isoPart f g).app T = r' ≫ (isoPart f g).app T)
    (h₁ : r ≫ (fiberProductFst f g).app T = r' ≫ (fiberProductFst f g).app T)
    (h₂ : r ≫ (fiberProductSnd f g).app T = r' ≫ (fiberProductSnd f g).app T) : r = r' := by
  refine (isPullback_app f g T).hom_ext h (prod_app_hom_ext T ?_ ?_)
  · simpa only [fiberProductFst, NatTrans.comp_app, Category.assoc] using h₁
  · simpa only [fiberProductSnd, NatTrans.comp_app, Category.assoc] using h₂

theorem exists_app_lift (T : Cᵒᵖ) {A : Cat.{v, v}} (c : A ⟶ S.isosCat.obj T) (p : A ⟶ X.obj T)
    (q : A ⟶ Y.obj T) (h₁ : c ≫ (isosSrc S).app T = p ≫ f.app T)
    (h₂ : c ≫ (isosTgt S).app T = q ≫ g.app T) :
    ∃ r : A ⟶ (fiberProduct f g).obj T, r ≫ (isoPart f g).app T = c ∧
      r ≫ (fiberProductFst f g).app T = p ∧ r ≫ (fiberProductSnd f g).app T = q := by
  obtain ⟨r, hr₁, hr₂⟩ := exists_prod_lift T p q
  have e : c ≫ S.isosCatEnds.app T = r ≫ (prod.map f g).app T := by
    refine prod_app_hom_ext T ?_ ?_
    · rw [Category.assoc, Category.assoc, ← NatTrans.comp_app, ← NatTrans.comp_app, isosCatEnds_fst,
        prod.map_fst, NatTrans.comp_app, reassoc_of% hr₁, h₁]
    · rw [Category.assoc, Category.assoc, ← NatTrans.comp_app, ← NatTrans.comp_app, isosCatEnds_snd,
        prod.map_snd, NatTrans.comp_app, reassoc_of% hr₂, h₂]
  refine ⟨(isPullback_app f g T).lift _ _ e, (isPullback_app f g T).lift_fst _ _ e, ?_, ?_⟩
  · rw [fiberProductFst, NatTrans.comp_app, ← Category.assoc, (isPullback_app f g T).lift_snd, hr₁]
  · rw [fiberProductSnd, NatTrans.comp_app, ← Category.assoc, (isPullback_app f g T).lift_snd, hr₂]

/-- The triple of a point. -/
noncomputable def toTriples (T : Cᵒᵖ) : (fiberProduct f g).obj T ⥤
    (f.app T).toFunctor ⊡ (g.app T).toFunctor :=
  lift ((isoPart f g).app T).toFunctor ((fiberProductFst f g).app T).toFunctor
    ((fiberProductSnd f g).app T).toFunctor
    (congrArg (fun k => (k.app T).toFunctor) (isoPart_src f g))
    (congrArg (fun k => (k.app T).toFunctor) (isoPart_tgt f g))

theorem toTriples_toIsos (T : Cᵒᵖ) : toTriples f g T ⋙ toIsos (f.app T).toFunctor (g.app T).toFunctor =
    ((isoPart f g).app T).toFunctor :=
  lift_toIsos _ _ _ _ _

theorem isEquivalence_toTriples (T : Cᵒᵖ) : (toTriples f g T).IsEquivalence := by
  obtain ⟨r, h, h₁, h₂⟩ := exists_app_lift f g T
    (toIsos (f.app T).toFunctor (g.app T).toFunctor).toCatHom
    (π₁ (f.app T).toFunctor (g.app T).toFunctor).toCatHom
    (π₂ (f.app T).toFunctor (g.app T).toFunctor).toCatHom rfl rfl
  have e : (toTriples f g T).toCatHom ≫ r = 𝟙 _ := app_hom_ext f g T
    ((Category.assoc _ _ _).trans ((congrArg ((toTriples f g T).toCatHom ≫ ·) h).trans
      ((Cat.Hom.ext (toTriples_toIsos f g T)).trans (Category.id_comp _).symm)))
    ((Category.assoc _ _ _).trans ((congrArg ((toTriples f g T).toCatHom ≫ ·) h₁).trans
      (Category.id_comp ((fiberProductFst f g).app T)).symm))
    ((Category.assoc _ _ _).trans ((congrArg ((toTriples f g T).toCatHom ≫ ·) h₂).trans
      (Category.id_comp ((fiberProductSnd f g).app T)).symm))
  have e' : r.toFunctor ⋙ toTriples f g T = 𝟭 _ := functor_ext (congrArg Cat.Hom.toFunctor h₁)
    (congrArg Cat.Hom.toFunctor h₂)
    ((congrArg (r.toFunctor ⋙ ·) (toTriples_toIsos f g T)).trans (congrArg Cat.Hom.toFunctor h))
  exact (CategoryTheory.Equivalence.mk (toTriples f g T) r.toFunctor
    (eqToIso (congrArg Cat.Hom.toFunctor e).symm) (eqToIso e')).isEquivalence_functor

/-- The square of the 2-fibre product over every `T`. -/
theorem isCatPullback_fiberProduct (T : Cᵒᵖ) :
    IsCatPullback ((fiberProductFst f g).app T).toFunctor ((fiberProductSnd f g).app T).toFunctor
      (f.app T).toFunctor (g.app T).toFunctor fun w => ((toTriples f g T).obj w).iso :=
  (isEquivalence_iff (toTriples f g T)).1 (isEquivalence_toTriples f g T)

end Stacks

end ComplementaryLemmas.TwoFiberProduct
