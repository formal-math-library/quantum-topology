/-
Differential graded symmetric monoidal categories with classes of morphisms, and roofs between them.
-/
import Canon.Lemmas.CategoryTheory.Twisted.PathSpanHomology
import Canon.Lemmas.CategoryTheory.Twisted.SelfUnits
import Canon.Lemmas.ChainFactorization.QuasiIsomorphic

/-!
# Marked categories

A marked category is a differential graded symmetric monoidal category with objects `obj s` for the
elements `s` of a set `S`, and classes of morphisms between them. If marked categories over a field
of characteristic `0` are joined by a chain of quasi-isomorphisms, they are joined by one roof.

## Main definitions

* `CategoryTheory.MarkedCategory`
* `CategoryTheory.MarkedCategory.Joined`: marked categories joined by a chain of quasi-isomorphisms.

## Main results

* `CategoryTheory.MarkedCategory.Joined.exists_roof`
-/

universe u

noncomputable section

namespace CategoryTheory

open ChainDGCategory ChainFactorization DerivedExtension DGSymmetricMonoidalCategory
  FurtherNotions.OpenCategory StatementNotions.OpenModuli

theorem ChainDGCategory.d_homCongr {R : Type*} [CommRing R] {C : Type*} [Category C] [Preadditive C]
    [Linear R C] [ChainDGCategory R C] {X X' Y Y' : C} {e : X ≅ X'} {e' : Y ≅ Y'}
    (he : closedDegZero C e.hom) (he' : closedDegZero C e'.hom) (f : X ⟶ Y) :
    d X' Y' (e.homCongr e' f) = e.homCongr e' (d X Y f) := by
  rw [Iso.homCongr_apply, Iso.homCongr_apply, d_comp_of_left (closedDegZero_iso_inv e he),
    d_comp_of_right _ he']

/-- A differential graded symmetric monoidal category with objects `obj s` for `s : S`, among them a
unit `obj o`, and classes of morphisms between these objects. The classes are stable under adding
boundaries and under composition with closed automorphisms of the objects. -/
structure MarkedCategory (K : Type u) [CommRing K] {S : Type u} (o : S) (I : Type u) :
    Type (u + 1) where
  /-- The category. -/
  cat : DGCat K
  /-- The objects. -/
  obj : S → cat.carrier
  isSelfUnit : IsSelfUnit (R := K) (obj o)
  /-- The classes of morphisms. -/
  part : ∀ (_ : I) (s t : S), Set (obj s ⟶ obj t)
  add_d_mem : ∀ {i s t} {f : obj s ⟶ obj t}, f ∈ part i s t → ∀ h, f + d _ _ h ∈ part i s t
  homCongr_mem : ∀ {i s t} {f : obj s ⟶ obj t}, f ∈ part i s t →
    ∀ (a : obj s ≅ obj s) (b : obj t ≅ obj t), closedDegZero cat.carrier a.hom →
      closedDegZero cat.carrier b.hom → a.homCongr b f ∈ part i s t

namespace MarkedCategory

variable {K : Type u} [Field K] {S : Type u} {o : S} {I : Type u}

/-- A monoidal functor with invertible comparison maps is a quasi-isomorphism of marked categories
if it is one on complexes of morphisms and takes the objects of the first to those of the second, up
to closed isomorphisms that respect the classes of closed morphisms. -/
def IsQuasiIsomorphism (A B : MarkedCategory K o I)
    (F : DGSymmetricMonoidalFunctor K A.cat.carrier B.cat.carrier) : Prop :=
  (∀ X Y, IsIso (F.μ X Y)) ∧ IsQuasiFullyFaithful F ∧ ∃ e : ∀ s, F.obj (A.obj s) ≅ B.obj s,
    (∀ s, closedDegZero B.cat.carrier (e s).hom) ∧ ∀ i s t (f : A.obj s ⟶ A.obj t), d _ _ f = 0 →
      (f ∈ A.part i s t ↔ (e s).homCongr (e t) (F.map f) ∈ B.part i s t)

/-- Two marked categories are joined by a finite chain of quasi-isomorphisms, in either direction,
that are bijective on objects and take the objects `obj s` of one to those of the other. -/
def Joined : MarkedCategory K o I → MarkedCategory K o I → Prop :=
  Relation.EqvGen fun A B => ∃ F, IsQuasiIsomorphism A B F ∧ Function.Bijective F.obj ∧
    ∀ s, F.obj (A.obj s) = B.obj s

variable {A B C : MarkedCategory K o I}

theorem IsQuasiIsomorphism.id (A : MarkedCategory K o I) :
    IsQuasiIsomorphism A A (.id K A.cat.carrier) :=
  ⟨fun X Y => inferInstanceAs (IsIso (𝟙 (tensorObj X Y))),
    fun _ _ => .of_bijective rfl Function.bijective_id, fun s => Iso.refl _,
    fun s => (closedDegZero A.cat.carrier).id_mem (A.obj s), fun i s t f _ => by
      show f ∈ A.part i s t ↔ 𝟙 _ ≫ f ≫ 𝟙 _ ∈ A.part i s t
      rw [Category.id_comp, Category.comp_id]⟩

theorem IsQuasiIsomorphism.comp {F : DGSymmetricMonoidalFunctor K A.cat.carrier B.cat.carrier}
    {G : DGSymmetricMonoidalFunctor K B.cat.carrier C.cat.carrier} (hF : IsQuasiIsomorphism A B F)
    (hG : IsQuasiIsomorphism B C G) : IsQuasiIsomorphism A C (F.comp G) := by
  obtain ⟨hF, hF', e, he, h⟩ := hF
  obtain ⟨hG, hG', e', he', h'⟩ := hG
  refine ⟨fun X Y => ?_, fun X Y => (hF' X Y).comp (hG' _ _), fun s => G.mapIso (e s) ≪≫ e' s,
    fun s => (closedDegZero C.cat.carrier).comp_mem _ _ (G.closedDegZero_map (he s)) (he' s),
    fun i s t f hf => (h i s t f hf).trans ((h' i s t _ ?_).trans ?_)⟩
  · exact inferInstanceAs (IsIso (G.μ (F.obj X) (F.obj Y) ≫ G.map (F.μ X Y)))
  · rw [d_homCongr (he s) (he t), ← F.map_d, hf]
    exact (congrArg _ (map_zero (mapLinear F _ _))).trans (by simp)
  · refine iff_of_eq (congrArg (· ∈ C.part i s t) ?_)
    show (e' s).inv ≫ G.map ((e s).inv ≫ F.map f ≫ (e t).hom) ≫ (e' t).hom =
      ((e' s).inv ≫ G.map (e s).inv) ≫ G.map (F.map f) ≫ G.map (e t).hom ≫ (e' t).hom
    simp only [G.map_comp, Category.assoc]

theorem Joined.quasiIsomorphicOver (h : Joined A B) :
    QuasiIsomorphicOver ⟨A.cat, A.obj⟩ ⟨B.cat, B.obj⟩ := by
  induction h with
  | rel A B h =>
    obtain ⟨F, ⟨hF, hF', -⟩, h, h'⟩ := h
    exact .rel _ _ ⟨F, ⟨h, hF', ⟨fun X Y => inv (F.μ X Y),
      fun X Y => closedDegZero_inv _ (F.μ_mem X Y), fun _ _ => IsIso.hom_inv_id _,
        fun _ _ => IsIso.inv_hom_id _⟩⟩, h'⟩
  | refl A => exact .refl _
  | symm A B _ h => exact .symm _ _ h
  | trans A B C _ _ h h' => exact .trans _ _ _ h h'

/-- Classes of morphisms contain with a morphism all that are homologous to it, up to closed
automorphisms of the objects. -/
theorem mem_part_iff {i : I} {s t : S} {f g h : A.obj s ⟶ A.obj t} {a : A.obj s ≅ A.obj s}
    {b : A.obj t ≅ A.obj t} (ha : closedDegZero A.cat.carrier a.hom)
    (hb : closedDegZero A.cat.carrier b.hom) (hfg : d _ _ h = g - a.homCongr b f) :
    f ∈ A.part i s t ↔ g ∈ A.part i s t := by
  refine ⟨fun hf => ?_, fun hg => ?_⟩
  · have := A.add_d_mem (A.homCongr_mem hf a b ha hb) h
    rwa [hfg, add_sub_cancel] at this
  · have := A.homCongr_mem (A.add_d_mem hg (-h)) a.symm b.symm (closedDegZero_iso_inv _ ha)
      (closedDegZero_iso_inv _ hb)
    rw [map_neg, hfg, neg_sub, add_sub_cancel] at this
    simpa [Iso.homCongr_apply] using this

section Pullback

variable [CharZero K] {F : DGSymmetricMonoidalFunctor K A.cat.carrier C.cat.carrier}
  {G : DGSymmetricMonoidalFunctor K B.cat.carrier C.cat.carrier}

open PathSpan in
/-- A homotopy pullback of marked categories. -/
theorem exists_pullback (hF : IsQuasiIsomorphism A C F) (hG : IsQuasiIsomorphism B C G) :
    ∃ (P : MarkedCategory K o I) (p : DGSymmetricMonoidalFunctor K P.cat.carrier A.cat.carrier)
      (q : DGSymmetricMonoidalFunctor K P.cat.carrier B.cat.carrier), IsQuasiIsomorphism P A p ∧
        IsQuasiIsomorphism P B q ∧ ∀ X Y (f : p.obj X ⟶ p.obj Y), ∃ g, p.map g = f := by
  obtain ⟨_, hF', e, he, h⟩ := hF
  obtain ⟨_, hG', e', he', h'⟩ := hG
  have hE (s : S) : ∃ (E : F.obj (A.obj s) ≅ G.obj (B.obj s))
      (hE : closedDegZero C.cat.carrier E.hom), s = o →
        IsSelfUnit (R := K) (ofIso E hE : PathSpan F G) := by
    by_cases hs : s = o
    · subst hs
      obtain ⟨E, hE, h⟩ := exists_isSelfUnit (F := F) (G := G) A.isSelfUnit B.isSelfUnit
        (ClosedIso.trans ⟨e s, he s⟩ (ClosedIso.symm ⟨e' s, he' s⟩))
        (C.isSelfUnit.of_closedIso (ClosedIso.symm ⟨e' s, he' s⟩))
      exact ⟨E, hE, fun _ => h⟩
    · exact ⟨e s ≪≫ (e' s).symm, (closedDegZero C.cat.carrier).comp_mem _ _ (he s)
        (closedDegZero_iso_inv _ (he' s)), fun h => absurd h hs⟩
  choose E hE hE' using hE
  let P : MarkedCategory K o I :=
    { cat := ⟨PathSpan F G⟩
      obj s := ofIso (E s) (hE s)
      isSelfUnit := hE' o rfl
      part i s t := {f | leftHom _ _ f ∈ A.part i s t}
      add_d_mem := fun {i s t f} hf h => A.add_d_mem hf (leftHom _ _ h)
      homCongr_mem := fun {i s t f} hf a b ha hb => A.homCongr_mem hf ((fst F G).mapIso a)
        ((fst F G).mapIso b) ((fst F G).closedDegZero_map ha) ((fst F G).closedDegZero_map hb) }
  refine ⟨P, fst F G, snd F G, ⟨inferInstance, fun X Y => isHomologyIso_leftHom (hG' _ _),
    fun s => Iso.refl _, fun s => (closedDegZero _).id_mem _, fun i s t f _ => ?_⟩,
    ⟨inferInstance, fun X Y => isHomologyIso_rightHom (hF' _ _) (hG' _ _), fun s => Iso.refl _,
      fun s => (closedDegZero _).id_mem _, fun i s t f hf => ?_⟩, fun X Y f => exists_leftHom_eq f⟩
  · show leftHom _ _ f ∈ A.part i s t ↔ 𝟙 _ ≫ leftHom _ _ f ≫ 𝟙 _ ∈ A.part i s t
    rw [Category.id_comp, Category.comp_id]
  · let x : A.obj s ⟶ A.obj t := leftHom _ _ f
    let y : B.obj s ⟶ B.obj t := rightHom _ _ f
    have hx : d _ _ x = 0 := congrArg (leftHom _ _) hf
    have hy : d _ _ y = 0 := congrArg (rightHom _ _) hf
    obtain ⟨k, hk⟩ : ∃ k, d _ _ k = (E s).hom ≫ G.map y ≫ (E t).inv - F.map x :=
      exists_d_eq_of_ofIso hf
    have hE (s : S) := (closedDegZero C.cat.carrier).comp_mem _ _ (hE s) (he' s)
    have key : (e s).homCongr (e t) (F.map x) ∈ C.part i s t ↔
        (e' s).homCongr (e' t) (G.map y) ∈ C.part i s t := by
      refine mem_part_iff (a := (e s).symm ≪≫ E s ≪≫ e' s) (b := (e t).symm ≪≫ E t ≪≫ e' t)
        (h := (E s ≪≫ e' s).homCongr (E t ≪≫ e' t) k)
        ((closedDegZero _).comp_mem _ _ (closedDegZero_iso_inv _ (he s)) (hE s))
        ((closedDegZero _).comp_mem _ _ (closedDegZero_iso_inv _ (he t)) (hE t)) ?_
      rw [d_homCongr (hE s) (hE t), hk]
      simp [Iso.homCongr_apply]
    refine (h i s t x hx).trans (key.trans ((h' i s t y hy).symm.trans ?_))
    show y ∈ B.part i s t ↔ 𝟙 _ ≫ y ≫ 𝟙 _ ∈ B.part i s t
    rw [Category.id_comp, Category.comp_id]

end Pullback

/-- **One roof for a chain.** Marked categories joined by a chain of quasi-isomorphisms have
quasi-isomorphisms from one marked category, the first of them onto on morphisms. -/
theorem Joined.exists_roof [CharZero K] (h : Joined A B) :
    ∃ (P : MarkedCategory K o I) (p : DGSymmetricMonoidalFunctor K P.cat.carrier A.cat.carrier)
      (q : DGSymmetricMonoidalFunctor K P.cat.carrier B.cat.carrier), IsQuasiIsomorphism P A p ∧
        IsQuasiIsomorphism P B q ∧ ∀ X Y (f : p.obj X ⟶ p.obj Y), ∃ g, p.map g = f := by
  have key : ∃ P p q, IsQuasiIsomorphism P A p ∧ IsQuasiIsomorphism P B q := by
    induction h with
    | rel A B h =>
      obtain ⟨F, hF, -⟩ := h
      exact ⟨A, _, F, .id A, hF⟩
    | refl A => exact ⟨A, _, _, .id A, .id A⟩
    | symm A B _ h =>
      obtain ⟨P, p, q, hp, hq⟩ := h
      exact ⟨P, q, p, hq, hp⟩
    | trans A B C _ _ h h' =>
      obtain ⟨P, p, q, hp, hq⟩ := h
      obtain ⟨P', p', q', hp', hq'⟩ := h'
      obtain ⟨P'', r, r', hr, hr', -⟩ := exists_pullback hq hp'
      exact ⟨P'', r.comp p, r'.comp q', hr.comp hp, hr'.comp hq'⟩
  obtain ⟨P, p, q, hp, hq⟩ := key
  obtain ⟨P', r, r', hr, hr', h⟩ := exists_pullback (.id A) hp
  exact ⟨P', r, r'.comp q, hr, hr'.comp hq, h⟩

end MarkedCategory

end CategoryTheory
