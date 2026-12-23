import Canon.AlgebraicGeometry.IndCoh.Pushforward
import Canon.Lemmas.ComplementaryLemmas.Bicategory.InvertibleMates
import Canon.Lemmas.ComplementaryLemmas.IndCoh.OriginOfLine
import Canon.Lemmas.CategoryTheory.Bicategory.MateUnique
import Canon.Lemmas.InfinityCat.AdjunctionComposition

/-!
# Tests for the push-forward of ind-coherent sheaves and its base change
-/

namespace ComplementaryLemmas.IndCohTheory

open CategoryTheory Bicategory Opposite SSet AlgebraicGeometry

universe w u v₁ u₁ u₂

section TorIndependence

variable {S : Type u₁} [Category.{v₁} S] (P : IndCohTheory.{w, u} S)

/-- `id^* = id`. -/
theorem pullback_id (X : S) : P.pullback (𝟙 X) = 𝟙 _ :=
  congrArg ObjectProperty.homMk (P.qcoh.map_id (op X))

/-- `(g ∘ f)^* = f^* ∘ g^*`. -/
theorem pullback_comp {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.pullback (f ≫ g) = P.pullback g ≫ P.pullback f :=
  congrArg ObjectProperty.homMk (P.qcoh.map_comp g.op f.op)

/-- The square of `f` and two identities is Tor-independent.
Catalogue: ht-con-indcoh-pushforward-and-its-base-change-datum-introductory-pr. -/
theorem isTorIndependent_id_horiz {X Y : S} (f : X ⟶ Y) :
    IsTorIndependent P (IsPullback.id_horiz f) := by
  obtain ⟨g, hg, -⟩ := P.push_Ψ f
  obtain ⟨adj⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 hg
  exact ⟨g, g, adj, adj, isIso_mateEquiv_of_id_sides adj (pullback_id P Y) (pullback_id P X) _⟩

/-- The square of `g` and two identities, the other way round, is Tor-independent.
Catalogue: ht-con-indcoh-pushforward-and-its-base-change-datum-introductory-pr. -/
theorem isTorIndependent_id_vert {X Y : S} (g : X ⟶ Y) :
    IsTorIndependent P (IsPullback.id_vert g) :=
  exists_isIso_mateEquiv (pullback_id P Y) (pullback_id P X) _

/-- Tor-independent squares compose along `f'`.
Catalogue: ht-con-indcoh-pushforward-and-its-base-change-datum-introductory-pr. -/
theorem IsTorIndependent.paste_horiz {X'' X' X Y'' Y' Y : S} {hX : X'' ⟶ X'} {gX : X' ⟶ X}
    {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y} {hY : Y'' ⟶ Y'} {gY : Y' ⟶ Y}
    {sq₂ : IsPullback hX f'' f' hY} {sq₁ : IsPullback gX f' f gY} (h₂ : IsTorIndependent P sq₂)
    (h₁ : IsTorIndependent P sq₁) : IsTorIndependent P (sq₂.paste_horiz sq₁) := by
  obtain ⟨r, r', a, a', i₁⟩ := h₁
  obtain ⟨s', s'', b', b'', i₂⟩ := h₂
  have i := isIso_mateRight_of_isIso b' a' b'' b'' (pullbackSquare P sq₂).inv
  exact ⟨r, s'', a, b'', isIso_mateEquiv_vcomp a a' b'' (pullback_comp P hY gY)
    (pullback_comp P hX gX) _ _ _ i₁ i⟩

/-- Tor-independent squares compose along `g_Y`.
Catalogue: ht-con-indcoh-pushforward-and-its-base-change-datum-introductory-pr. -/
theorem IsTorIndependent.paste_vert {X' X Y' Y Z' Z : S} {gX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    {gY : Y' ⟶ Y} {k' : Y' ⟶ Z'} {k : Y ⟶ Z} {gZ : Z' ⟶ Z} {sq₁ : IsPullback gX f' f gY}
    {sq₂ : IsPullback gY k' k gZ} (h₁ : IsTorIndependent P sq₁) (h₂ : IsTorIndependent P sq₂) :
    IsTorIndependent P (sq₁.paste_vert sq₂) := by
  obtain ⟨r, r', a, a', i₁⟩ := h₁
  obtain ⟨s, s', b, b', i₂⟩ := h₂
  exact isIso_mateEquiv_hcomp b b' a a' (pullback_comp P f k) (pullback_comp P f' k') _ _ _ i₂ i₁

/-- Identities are open embeddings.
Catalogue: ht-con-indcoh-pushforward-and-its-base-change-datum-introductory-pr. -/
theorem openEmbeddingAlong_id (cl : S ⥤ Scheme.{u₂}) (X : S) : P.openEmbeddingAlong cl (𝟙 X) := by
  refine ⟨by rw [cl.map_id]; infer_instance, fun n x hx => ?_⟩
  rw [op_id, P.qcoh.map_id]
  exact hx

/-- Open embeddings compose.
Catalogue: ht-con-indcoh-pushforward-and-its-base-change-datum-introductory-pr. -/
theorem openEmbeddingAlong_comp {cl : S ⥤ Scheme.{u₂}} {X Y Z : S} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : P.openEmbeddingAlong cl f) (hg : P.openEmbeddingAlong cl g) :
    P.openEmbeddingAlong cl (f ≫ g) := by
  have := hf.1
  have := hg.1
  refine ⟨by rw [cl.map_comp]; infer_instance, fun n x hx => ?_⟩
  rw [op_comp, P.qcoh.map_comp]
  exact hf.2 n _ (hg.2 n x hx)

end TorIndependence

/-! ### Base change on identity squares -/

section Identities

/-- A 1-morphism composes with identities on either side. -/
theorem comp_eq_comp {C : Type*} [Category C] {a b : C} {p : a ⟶ a} {q : b ⟶ b} {g g' : a ⟶ b}
    (hp : p = 𝟙 a) (hq : q = 𝟙 b) (h : g = g') : g ≫ q = p ≫ g' := by
  rw [hp, hq, h, Category.comp_id, Category.id_comp]

section Strict

variable {B : Type*} [Bicategory B] [Bicategory.Strict B] {a b : B} {p : a ⟶ b} {s : a ⟶ a}
  {t : b ⟶ b} {u v : a ⟶ b} (hs : s = 𝟙 a) (ht : t = 𝟙 b)

include hs ht

/-- An isomorphism that is its own composite, in the form of `bc_paste_horiz`. -/
theorem eq_eqToHom_of_paste_horiz {e : p ≫ t ⟶ s ≫ p} [IsIso e] {h₁ : u = p ≫ t} {h₂ : s ≫ p = v}
    {h₃ : u = (p ≫ t) ≫ t} {h₄ : (s ≫ s) ≫ p = v} (h : eqToHom h₁ ≫ e ≫ eqToHom h₂ =
      eqToHom h₃ ≫ e ▷ t ≫ (α_ _ _ _).hom ≫ s ◁ e ≫ (α_ _ _ _).inv ≫ eqToHom h₄) :
    e = eqToHom (comp_eq_comp hs ht rfl) := by
  subst hs ht h₁ h₂
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, whiskerRight_id, id_whiskerLeft,
    Strict.associator_eqToIso, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at h
  rw [← cancel_epi (eqToHom (comp_eq_comp rfl rfl rfl).symm), eqToHom_trans, eqToHom_refl]
  exact ((cancel_epi e).1 ((Category.comp_id e).trans h)).symm

/-- An isomorphism that is its own composite, in the form of `bc_paste_vert`. -/
theorem eq_eqToHom_of_paste_vert {e : s ≫ p ⟶ p ≫ t} [IsIso e] {h₁ : u = s ≫ p} {h₂ : p ≫ t = v}
    {h₃ : u = (s ≫ s) ≫ p} {h₄ : p ≫ t ≫ t = v} (h : eqToHom h₁ ≫ e ≫ eqToHom h₂ = eqToHom h₃ ≫
      (α_ _ _ _).hom ≫ s ◁ e ≫ (α_ _ _ _).inv ≫ e ▷ t ≫ (α_ _ _ _).hom ≫ eqToHom h₄) :
    e = eqToHom (comp_eq_comp hs ht rfl).symm := by
  subst hs ht h₁ h₂
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, whiskerRight_id, id_whiskerLeft,
    Strict.associator_eqToIso, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at h
  rw [← cancel_epi (eqToHom (comp_eq_comp rfl rfl rfl)), eqToHom_trans, eqToHom_refl]
  exact ((cancel_epi e).1 ((Category.comp_id e).trans h)).symm

end Strict

variable {S : Type u₁} [Category.{v₁} S] {P : IndCohTheory.{w, u} S} {cl : S ⥤ Scheme.{u₂}}

/-- `id^! = id`. -/
theorem shriek_id (X : S) : P.shriek (𝟙 X) = 𝟙 _ :=
  congrArg ObjectProperty.homMk (P.indCoh.map_id (op X))

/-- `id_* = id`. -/
theorem push_id (X : S) : P.push (𝟙 X) = 𝟙 _ :=
  congrArg ObjectProperty.homMk (show eqToHom _ ≫ P.indCohPush.map (𝟙 X) ≫ eqToHom _ = 𝟙 _ by
    rw [P.indCohPush.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl])

variable (D : P.PushforwardBaseChange cl)

/-- Base change on equal squares. -/
theorem bc_congr {X' X Y' Y : S} {gX hX : X' ⟶ X} {f' h' : X' ⟶ Y'} {f h : X ⟶ Y} {gY hY : Y' ⟶ Y}
    (sq : IsPullback gX f' f gY) (e₁ : gX = hX) (e₂ : f' = h') (e₃ : f = h) (e₄ : gY = hY)
    (ht : IsTorIndependent P sq) (sq' : IsPullback hX h' h hY) (ht' : IsTorIndependent P sq') :
    (D.bc sq ht).hom =
      eqToHom (by rw [e₃, e₄]) ≫ (D.bc sq' ht').hom ≫ eqToHom (by rw [e₁, e₂]) := by
  subst e₁ e₂ e₃ e₄
  simp

/-- Base change along an identity is the identity.
Catalogue: ht-con-indcoh-pushforward-and-its-base-change-datum-introductory-pr. -/
theorem bc_id_horiz {X Y : S} (f : X ⟶ Y) (h : IsTorIndependent P (IsPullback.id_horiz f)) :
    (D.bc (IsPullback.id_horiz f) h).hom =
      eqToHom (show P.push f ≫ P.shriek (𝟙 Y) = P.shriek (𝟙 X) ≫ P.push f from
        comp_eq_comp (shriek_id X) (shriek_id Y) rfl) :=
  have h' : IsTorIndependent P ((IsPullback.id_horiz f).paste_horiz (IsPullback.id_horiz f)) :=
    h.paste_horiz P h
  eq_eqToHom_of_paste_horiz (shriek_id X) (shriek_id Y)
    ((bc_congr D _ (Category.comp_id _) rfl rfl (Category.comp_id _) h' _ h).symm.trans
      (D.bc_paste_horiz (IsPullback.id_horiz f) (IsPullback.id_horiz f) h h h'))

/-- Base change for the push-forward along an identity is the identity.
Catalogue: ht-con-indcoh-pushforward-and-its-base-change-datum-introductory-pr. -/
theorem bc_id_vert {X Y : S} (g : X ⟶ Y) (h : IsTorIndependent P (IsPullback.id_vert g)) :
    (D.bc (IsPullback.id_vert g) h).hom =
      eqToHom (show P.push (𝟙 Y) ≫ P.shriek g = P.shriek g ≫ P.push (𝟙 X) from
        (comp_eq_comp (push_id Y) (push_id X) rfl).symm) :=
  have h' : IsTorIndependent P ((IsPullback.id_vert g).paste_vert (IsPullback.id_vert g)) :=
    h.paste_vert P h
  eq_eqToHom_of_paste_vert (push_id Y) (push_id X)
    ((bc_congr D _ rfl (Category.comp_id _) (Category.comp_id _) rfl h' _ h).symm.trans
      (D.bc_paste_vert (IsPullback.id_vert g) (IsPullback.id_vert g) h h h'))

end Identities

/-! ### Examples -/

section Equalities

/-- Pasting of equalities, in the form of `bc_paste_horiz`. -/
theorem eqToHom_paste_horiz {B : Type*} [Bicategory B] [Bicategory.Strict B] {a b c d e f : B}
    {p : a ⟶ b} {s : b ⟶ c} {t : c ⟶ d} {s' : a ⟶ e} {p' : e ⟶ c} {t' : e ⟶ f} {p'' : f ⟶ d}
    {u : a ⟶ d} {v : a ⟶ d} (h₁ : u = (p ≫ s) ≫ t) (h₂ : p ≫ s = s' ≫ p') (h₃ : p' ≫ t = t' ≫ p'')
    (h₄ : (s' ≫ t') ≫ p'' = v) (h : u = v) : eqToHom h = eqToHom h₁ ≫ eqToHom h₂ ▷ t ≫
      (α_ _ _ _).hom ≫ s' ◁ eqToHom h₃ ≫ (α_ _ _ _).inv ≫ eqToHom h₄ := by
  simp [Strict.associator_eqToIso]

/-- Pasting of equalities, in the form of `bc_paste_vert`. -/
theorem eqToHom_paste_vert {B : Type*} [Bicategory B] [Bicategory.Strict B] {a b c d e f : B}
    {p : a ⟶ b} {q : b ⟶ c} {s : c ⟶ d} {s' : b ⟶ e} {q' : e ⟶ d} {s'' : a ⟶ f} {p' : f ⟶ e}
    {u : a ⟶ d} {v : a ⟶ d} (h₁ : u = (p ≫ q) ≫ s) (h₂ : q ≫ s = s' ≫ q') (h₃ : p ≫ s' = s'' ≫ p')
    (h₄ : s'' ≫ p' ≫ q' = v) (h : u = v) : eqToHom h = eqToHom h₁ ≫ (α_ _ _ _).hom ≫
      p ◁ eqToHom h₂ ≫ (α_ _ _ _).inv ≫ eqToHom h₃ ▷ q' ≫ (α_ _ _ _).hom ≫ eqToHom h₄ := by
  simp [Strict.associator_eqToIso]

variable {S : Type u₁} [Category.{v₁} S] (P : IndCohTheory.{w, u} S) (cl : S ⥤ Scheme.{u₂})

/-- `f^!` is a functor. -/
theorem shriek_shriek {X' X Y' Y : S} {gX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {gY : Y' ⟶ Y}
    (sq : IsPullback gX f' f gY) : P.shriek gY ≫ P.shriek f' = P.shriek f ≫ P.shriek gX :=
  congrArg ObjectProperty.homMk (show P.indCoh.map gY.op ≫ P.indCoh.map f'.op =
    P.indCoh.map f.op ≫ P.indCoh.map gX.op by simp only [← Functor.map_comp, ← op_comp, sq.w])

variable [Quiver.IsThin S]

/-- `f^! = id` for a map from an object to itself. -/
theorem shriek_self {X : S} (f : X ⟶ X) : P.shriek f = 𝟙 _ := by
  rw [Subsingleton.elim f (𝟙 X), shriek_id]

/-- `f_* = id` for a map from an object to itself. -/
theorem push_self {X : S} (f : X ⟶ X) : P.push f = 𝟙 _ := by
  rw [Subsingleton.elim f (𝟙 X), push_id]

/-- Base change on a square with identities for two opposite sides. -/
theorem push_shriek {X' X Y' Y : S} (gX : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (gY : Y' ⟶ Y)
    (h : X' = X ∧ Y' = Y ∨ X' = Y' ∧ X = Y) :
    P.push f ≫ P.shriek gY = P.shriek gX ≫ P.push f' := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  · exact comp_eq_comp (shriek_self P gX) (shriek_self P gY)
      (congrArg P.push (Subsingleton.elim f f'))
  · exact (comp_eq_comp (push_self P f) (push_self P f')
      (congrArg P.shriek (Subsingleton.elim gX gY))).symm

/-- The adjunction `f^! ⊣ f_*` for a map from an object to itself. -/
def shriekAdj {X Y : S} (f : X ⟶ Y) (h : X = Y) : P.shriek f ⊣ P.push f := by
  subst h
  exact adjunctionOfEqId (a := P.indCohQCat X) (shriek_self P f) (push_self P f)

open Classical in
/-- The adjunctions `f_* ⊣ f^!`, from those for maps between different objects. -/
noncomputable def pushAdj (a : ∀ {X Y : S} (f : X ⟶ Y), X ≠ Y → (P.push f ⊣ P.shriek f))
    {X Y : S} (f : X ⟶ Y) : P.push f ⊣ P.shriek f :=
  if h : X = Y then by
    subst h
    exact adjunctionOfEqId (a := P.indCohQCat X) (push_self P f) (shriek_self P f)
  else a f h

/-- The adjunction of a map from an object to itself. -/
theorem pushAdj_self (a : ∀ {X Y : S} (f : X ⟶ Y), X ≠ Y → (P.push f ⊣ P.shriek f)) {X : S}
    (f : X ⟶ X) : pushAdj P a f =
      adjunctionOfEqId (a := P.indCohQCat X) (push_self P f) (shriek_self P f) :=
  dif_pos rfl

/-- If all Tor-independent squares have identities for two opposite sides, the isomorphisms
of base change are equalities. -/
noncomputable def pushforwardOfSides
    (hS : ∀ {X' X Y' Y : S} {gX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {gY : Y' ⟶ Y}
      (sq : IsPullback gX f' f gY), IsTorIndependent P sq → X' = X ∧ Y' = Y ∨ X' = Y' ∧ X = Y)
    (ho : ∀ {X Y : S} (f : X ⟶ Y), P.openEmbeddingAlong cl f → X = Y)
    (a : ∀ {X Y : S} (f : X ⟶ Y), X ≠ Y → (P.push f ⊣ P.shriek f)) :
    P.PushforwardBaseChange cl where
  adjOpen f hf := shriekAdj P f (ho f hf)
  adjProper f _ := pushAdj P a f
  bc sq ht := eqToIso (push_shriek P _ _ _ _ (hS sq ht))
  bc_open {X' X Y' Y gX f' f gY} sq ht hf hf' := by
    obtain rfl := ho f hf
    obtain rfl := ho f' hf'
    exact (mateEquiv_adjunctionOfEqId (a := P.indCohQCat X) (b := P.indCohQCat X')
      (shriek_self P f) (push_self P f) (shriek_self P f') (push_self P f') (shriek_shriek P sq)
      (push_shriek P _ _ _ _ (hS sq ht))).symm
  bc_proper {X' X Y' Y gX f' f gY} sq ht _ _ := by
    refine (Equiv.eq_symm_apply _).2 ?_
    have e := push_shriek P gX f' f gY (hS sq ht)
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hS sq ht
    · obtain rfl := Subsingleton.elim f f'
      exact mateEquiv_eqToHom_of_id_sides (pushAdj P a f) (shriek_self P gX) (shriek_self P gY)
        e.symm (shriek_shriek P sq).symm
    · exact (congrArg₂ (fun x y => Bicategory.mateEquiv x y _) (pushAdj_self P a f)
        (pushAdj_self P a f')).trans (mateEquiv_adjunctionOfEqId (a := P.indCohQCat X)
          (b := P.indCohQCat X') (push_self P f) (shriek_self P f) (push_self P f')
          (shriek_self P f') e.symm (shriek_shriek P sq).symm)
  bc_paste_horiz sq₂ sq₁ h₂ h₁ h₀ := eqToHom_paste_horiz _ (push_shriek P _ _ _ _ (hS sq₁ h₁))
    (push_shriek P _ _ _ _ (hS sq₂ h₂)) _ (push_shriek P _ _ _ _ (hS _ h₀))
  bc_paste_vert sq₁ sq₂ h₁ h₂ h₀ := eqToHom_paste_vert _ (push_shriek P _ _ _ _ (hS sq₂ h₂))
    (push_shriek P _ _ _ _ (hS sq₁ h₁)) _ (push_shriek P _ _ _ _ (hS _ h₀))

end Equalities

/-- On a point every theory of ind-coherent sheaves has its push-forward, the identity, with the
identities for base change.
Catalogue: ht-con-indcoh-pushforward-and-its-base-change-datum-introductory-pr. -/
noncomputable def pointPushforward (P : IndCohTheory.{w, u} PUnit.{u₁ + 1})
    (cl : PUnit.{u₁ + 1} ⥤ Scheme.{u₂}) : P.PushforwardBaseChange cl :=
  pushforwardOfSides P cl (fun _ _ => .inl ⟨rfl, rfl⟩) (fun _ _ => rfl) fun _ h => absurd rfl h

namespace OriginOfLine

/-- The self-intersection of the origin in the line is not Tor-independent: its derived fibre
product is not the origin.
Catalogue: ht-con-indcoh-pushforward-and-its-base-change-datum-introductory-pr. -/
theorem not_isTorIndependent_incl : ¬ IsTorIndependent theory isPullback_incl := by
  rintro ⟨r, r', a, a', i⟩
  obtain ⟨e⟩ := nonempty_iso_id_of_exchange (pullback_id _ _) a' (@asIso _ _ _ _ _ i)
  exact (isEmpty_comp_pull a).false e

/-- The inclusion of the origin is not flat. So it is not an open embedding, whatever the classical
truncations are.
Catalogue: ht-con-indcoh-pushforward-and-its-base-change-datum-introductory-pr. -/
theorem not_openEmbeddingAlong_incl (cl : Fin 2 ⥤ Scheme.{u₂}) :
    ¬ theory.openEmbeddingAlong cl incl := fun h => not_ge_pull h.2

/-- The Cartesian squares of `0` and `1`. -/
theorem cases_of_isPullback {X' X Y' Y : Fin 2} {gX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    {gY : Y' ⟶ Y} (sq : IsPullback gX f' f gY) :
    (X' = X ∧ Y' = Y ∨ X' = Y' ∧ X = Y) ∨ X' = 0 ∧ X = 0 ∧ Y' = 0 ∧ Y = 1 := by
  have h (hX : 1 ≤ X) (hY : 1 ≤ Y') : 1 ≤ X' :=
    leOfHom (sq.lift (homOfLE hX) (homOfLE hY) (Subsingleton.elim _ _))
  have h₁ := leOfHom gX
  have h₂ := leOfHom f'
  have h₃ := leOfHom f
  have h₄ := leOfHom gY
  clear sq gX f' f gY
  revert X' X Y' Y
  decide

/-- The ind-coherent sheaves on the origin and on the line have their push-forward with base change.
Catalogue: ht-con-indcoh-pushforward-and-its-base-change-datum-introductory-pr. -/
theorem nonempty_pushforwardBaseChange : Nonempty (theory.PushforwardBaseChange schemes) := by
  obtain ⟨a⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 exists_push.choose_spec.1
  refine ⟨pushforwardOfSides _ _ (fun sq h => (cases_of_isPullback sq).resolve_right ?_)
    (fun {X Y} f hf => match X, Y, f, hf with
      | 0, 0, _, _ => rfl
      | 0, 1, _, hf => absurd hf (not_openEmbeddingAlong_incl _)
      | 1, 1, _, _ => rfl
      | 1, 0, f, _ => absurd (leOfHom f) (by decide))
    (fun {X Y} f h => match X, Y, f with
      | 0, 0, _ => absurd rfl h
      | 0, 1, _ => a
      | 1, 1, _ => absurd rfl h
      | 1, 0, f => absurd (leOfHom f) (by decide))⟩
  rintro ⟨rfl, rfl, rfl, rfl⟩
  exact not_isTorIndependent_incl h

end OriginOfLine

end ComplementaryLemmas.IndCohTheory
