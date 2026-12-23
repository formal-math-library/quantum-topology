import Canon.Lemmas.CobordismLurie.HomotopyBicategory.BarFourCells
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.TwistedLines
import Canon.FurtherNotions.CoherentPresentation
import Canon.PrTensor.CompactCentered
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Tests of coherent presentations

* Labels that form a pseudofunctor: the cells of a homotopy 2-category as their own labels
  (`isPseudofunctor_self`) and identities (`isPseudofunctor_identities`).
* Labels that do not, although composites label composites: those of a 2-category with a twisted
  associator in the twofold bar construction of a group (`isPseudofunctor_twistedLines_iff`).
* In a fourfold bar construction one 4-morphism labels all transformations coherently only if it is
  an identity (`eq_idHom_of_isCoherentLabelling`).
* Under coherent labels composites, identities and adjoints are respected.

No presentation is constructed here: that the Morita 4-category of braided tensor categories has a
model is a theorem of Brochier, Jordan and Snyder.
-/

namespace Supplements.CoherentPresentation

universe w' w v u' u

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor CobordismLurie

section Cells

variable {n : ℕ} {V : NUpleSimplicialSpace.{v} (n + 2)} {hV : IsNFoldSegal V}
  {a b : HomotopyBicategory V hV}

/-- Every 2-morphism of a homotopy 2-category is given by an arrow. -/
theorem exists_twoMorphism_eq {f g : a ⟶ b} (η : f ⟶ g) :
    ∃ p : ((V.homSpace a.obj b.obj).homSpace (HomotopyBicategory.Hom.arrow f)
      (HomotopyBicategory.Hom.arrow g)).Obj, twoMorphism (hV := hV) p = η := by
  obtain ⟨p, hp⟩ := SSet.π₀.mk_surjective (X := mapSpace (V.homSpace a.obj b.obj).zeroSlice
    (objZero _ (HomotopyBicategory.Hom.arrow f)) (objZero _ (HomotopyBicategory.Hom.arrow g))) η
  exact ⟨p, hp⟩

/-- The identity arrow of an object gives the identity 1-morphism. -/
theorem homMk_idHom (a : HomotopyBicategory V hV) :
    HomotopyBicategory.homMk (V.idHom a.obj) = 𝟙 a :=
  congrArg HomotopyBicategory.homMk (HomotopyBicategory.arrow_id a).symm

/-- The identity arrow of an arrow gives the identity 2-morphism. -/
theorem twoMorphism_idHom (f : (V.homSpace a.obj b.obj).Obj) :
    twoMorphism (hV := hV) (a := a) (b := b) ((V.homSpace a.obj b.obj).idHom f) = 𝟙 _ :=
  congrArg (SSet.π₀.mk (X := mapSpace (V.homSpace a.obj b.obj).zeroSlice (objZero _ f)
    (objZero _ f))) ((V.homSpace a.obj b.obj).idHom_eq_idPoint f)

end Cells

section Examples

variable {𝓑 : Type u'} [Bicategory.{w', w} 𝓑] {𝓒 : Type*} [Bicategory 𝓒]
  {V : NUpleSimplicialSpace.{v} 2}

/-- Two data of a pseudofunctor with equal values on objects and 1-morphisms are equal if they have
equal values on 2-morphisms. -/
theorem prelaxFunctorStruct_ext {P : Prefunctor 𝓑 𝓒}
    {m m' : ∀ {a b : 𝓑} {f g : a ⟶ b}, (f ⟶ g) → (P.map f ⟶ P.map g)}
    (h : ∀ {a b : 𝓑} {f g : a ⟶ b} (η : f ⟶ g), m η = m' η) :
    (PrelaxFunctorStruct.mk P m : PrelaxFunctorStruct 𝓑 𝓒) = PrelaxFunctorStruct.mk P m' := by
  have : @m = @m' := by
    funext a b f g η
    exact h η
  rw [this]

/-- All data of a pseudofunctor to the homotopy 2-category are given by labels. -/
theorem exists_labels_eq (hV : IsNFoldSegal V)
    (P : PrelaxFunctorStruct 𝓑 (HomotopyBicategory (n := 0) V hV)) :
    ∃ (obj : 𝓑 → V.Obj) (map : ∀ {a b : 𝓑}, (a ⟶ b) → (V.homSpace (obj a) (obj b)).Obj)
      (map₂ : ∀ {a b : 𝓑} {f g : a ⟶ b},
        (f ⟶ g) → ((V.homSpace (obj a) (obj b)).homSpace (map f) (map g)).Obj),
      labels hV obj map map₂ = P := by
  refine ⟨fun a => (P.obj a).obj,
    fun f => by with_reducible_and_instances exact HomotopyBicategory.Hom.arrow (P.map f),
    fun η => by with_reducible_and_instances exact (exists_twoMorphism_eq (P.map₂ η)).choose, ?_⟩
  exact prelaxFunctorStruct_ext (P := P.toPrefunctor)
    fun η => (exists_twoMorphism_eq (P.map₂ η)).choose_spec

/-- The cells of a 2-fold Segal space, labelled by the cells of its own homotopy 2-category, form a
pseudofunctor. -/
theorem isPseudofunctor_self (hV : IsNFoldSegal V) :
    IsPseudofunctor (𝓑 := HomotopyBicategory (n := 0) V hV) hV (fun a => a.obj)
      (fun f => by with_reducible_and_instances exact HomotopyBicategory.Hom.arrow f)
      (fun η => by with_reducible_and_instances exact (exists_twoMorphism_eq η).choose) :=
  ⟨Pseudofunctor.id _, prelaxFunctorStruct_ext
    (P := (Pseudofunctor.id (HomotopyBicategory (n := 0) V hV)).toPrefunctor)
    fun η => (exists_twoMorphism_eq η).choose_spec.symm⟩

/-- The constant pseudofunctor at an object. -/
def constant (c : 𝓒) : 𝓑 ⥤ᵖ 𝓒 where
  obj _ := c
  map _ := 𝟙 c
  map₂ _ := 𝟙 (𝟙 c)
  mapId _ := Iso.refl _
  mapComp _ _ := (λ_ (𝟙 c)).symm
  map₂_whisker_left := by simp
  map₂_whisker_right := by simp [unitors_equal]
  map₂_associator := by simp [unitors_inv_equal]
  map₂_left_unitor := by simp
  map₂_right_unitor := by simp [unitors_inv_equal]

/-- An object, a 1-morphism equal to its identity and the identity of that are the values of a
constant pseudofunctor. -/
theorem exists_constant (c : 𝓒) {t : c ⟶ c} (ht : t = 𝟙 c) {m : t ⟶ t} (hm : m = 𝟙 t) :
    ∃ F : 𝓑 ⥤ᵖ 𝓒, F.toPrelaxFunctorStruct =
      { obj := fun _ => c, map := fun _ => t, map₂ := fun _ => m } := by
  subst ht hm
  exact ⟨constant c, rfl⟩

/-- An object and its identities, as the labels of all cells, form a pseudofunctor. -/
theorem isPseudofunctor_identities (hV : IsNFoldSegal V) (x : V.Obj) :
    IsPseudofunctor (𝓑 := 𝓑) hV (fun _ => x) (fun _ => V.idHom x)
      (fun _ => (V.homSpace x x).idHom (V.idHom x)) := by
  have h := exists_constant (𝓑 := 𝓑) (⟨x⟩ : HomotopyBicategory (n := 0) V hV)
    (homMk_idHom (hV := hV) ⟨x⟩) (twoMorphism_idHom (hV := hV) _)
  exact h

end Examples

section TwistedLines

variable {A : Type u} [AddCommGroup A] {a : A} {ha : a + a = 0} {hX : IsNFoldSegal (bar 2 A)}

/-- Data of a pseudofunctor to the twofold bar construction are given by the elements of the images
of the 2-morphisms. -/
theorem prelaxFunctorStruct_bar_ext {𝓑 : Type u'} [Bicategory.{w', w} 𝓑]
    {F G : PrelaxFunctorStruct 𝓑 (HomotopyBicategory (n := 0) (bar 2 A) hX)}
    (h : ∀ {x y : 𝓑} {f g : x ⟶ y} (u : f ⟶ g), barLabel (F.map₂ u) = barLabel (G.map₂ u)) :
    F = G := by
  obtain ⟨⟨obj, map⟩, map₂⟩ := F
  obtain ⟨⟨obj', map'⟩, map₂'⟩ := G
  obtain rfl : obj = obj' := funext fun _ => Subsingleton.elim _ _
  obtain rfl : @map = @map' := by
    funext x y f
    exact Subsingleton.elim _ _
  obtain rfl : @map₂ = @map₂' := by
    funext x y f g u
    exact (barLabel_bijective _ _).1 (h u)
  rfl

/-- The cells of the twofold bar construction of `A` are labelled by the 2-category with the twisted
associator `a`, so that every 2-morphism is labelled by its element of `A`. Composites, vertical and
horizontal, then label composites. -/
theorem exists_labels_twistedLines :
    ∃ (obj : TwistedLines ha → (bar 2 A).Obj)
      (map : ∀ {x y : TwistedLines ha}, (x ⟶ y) → ((bar 2 A).homSpace (obj x) (obj y)).Obj)
      (map₂ : ∀ {x y : TwistedLines ha} {f g : x ⟶ y},
        (f ⟶ g) → (((bar 2 A).homSpace (obj x) (obj y)).homSpace (map f) (map g)).Obj),
      ∀ {x y : TwistedLines ha} {f g : x ⟶ y} (u : f ⟶ g),
        barLabel ((labels hX obj map map₂).map₂ u) = u.label := by
  let o : HomotopyBicategory (n := 0) (bar 2 A) hX := ⟨barSet.zero A _⟩
  choose φ hφ using fun b : A => (barLabel_bijective (𝟙 o) (𝟙 o)).2 b
  obtain ⟨obj, map, map₂, h⟩ := exists_labels_eq hX
    { obj := fun _ : TwistedLines ha => o
      map := fun _ => 𝟙 o
      map₂ := fun u => φ (TwistedLines.TwoHom.label u) }
  refine ⟨obj, map, map₂, ?_⟩
  rw [h]
  exact fun u => hφ _

/-- These labels form a pseudofunctor only if the associator `a` is zero. -/
theorem isPseudofunctor_twistedLines_iff {obj : TwistedLines ha → (bar 2 A).Obj}
    {map : ∀ {x y : TwistedLines ha}, (x ⟶ y) → ((bar 2 A).homSpace (obj x) (obj y)).Obj}
    {map₂ : ∀ {x y : TwistedLines ha} {f g : x ⟶ y},
      (f ⟶ g) → (((bar 2 A).homSpace (obj x) (obj y)).homSpace (map f) (map g)).Obj}
    (h : ∀ {x y : TwistedLines ha} {f g : x ⟶ y} (u : f ⟶ g),
      barLabel ((labels hX obj map map₂).map₂ u) = u.label) :
    IsPseudofunctor hX obj map map₂ ↔ a = 0 := by
  rw [← TwistedLines.exists_pseudofunctor_iff (ha := ha) (hX := hX)]
  constructor
  · rintro ⟨F, hF⟩
    rw [← hF] at h
    exact ⟨F, h⟩
  · rintro ⟨F, hF⟩
    exact ⟨F, prelaxFunctorStruct_bar_ext fun u => (hF u).trans (h u).symm⟩

end TwistedLines

section Constant

variable {𝓑 : Type u'} [Bicategory.{w', w} 𝓑] {A : Type v} [AddCommMonoid A]

/-- The 2-morphism of a constant pseudofunctor is an identity. -/
theorem eq_id_of_constant {𝓒 : Type*} [Bicategory 𝓒] (a : 𝓑) {c : 𝓒} {t : c ⟶ c} {m : t ⟶ t}
    {F : 𝓑 ⥤ᵖ 𝓒} (h : F.toPrelaxFunctorStruct =
      { obj := fun _ => c, map := fun _ => t, map₂ := fun _ => m }) : m = 𝟙 t := by
  have key : ∀ L : PrelaxFunctorStruct 𝓑 𝓒, F.toPrelaxFunctorStruct = L →
      L.map₂ (𝟙 (𝟙 a)) = 𝟙 _ := by
    rintro _ rfl
    exact F.map₂_id _
  exact key _ h

/-- In a bar construction the arrow of a constant pseudofunctor is an identity. -/
theorem eq_idHom_of_constant {n : ℕ} {V : NUpleSimplicialSpace.{v} (n + 2)}
    (e : V ≅ bar (n + 2) A) {hV : IsNFoldSegal V} (a : 𝓑) {x : V.Obj} {f : (V.homSpace x x).Obj}
    {p : ((V.homSpace x x).homSpace f f).Obj} {F : 𝓑 ⥤ᵖ HomotopyBicategory V hV}
    (h : F.toPrelaxFunctorStruct =
      { obj := fun _ => ⟨x⟩
        map := fun _ => HomotopyBicategory.homMk f
        map₂ := fun _ => twoMorphism p }) : p = (V.homSpace x x).idHom f :=
  (twoCells_mk_eq_mk_iff e).1 ((eq_id_of_constant a h).trans (twoMorphism_idHom f).symm)

/-- In a twofold bar construction one arrow labels all 2-morphisms of a pseudofunctor only if it is
an identity. -/
theorem IsPseudofunctor.eq_idHom {V : NUpleSimplicialSpace.{v} 2} (e : V ≅ bar 2 A)
    {hV : IsNFoldSegal V} (a : 𝓑) {x : V.Obj} {f : (V.homSpace x x).Obj}
    {p : ((V.homSpace x x).homSpace f f).Obj}
    (h : IsPseudofunctor (𝓑 := 𝓑) hV (fun _ => x) (fun _ => f) (fun _ => p)) :
    p = (V.homSpace x x).idHom f := by
  obtain ⟨F, hF⟩ := h
  unfold labels at hF
  with_reducible_and_instances exact eq_idHom_of_constant (n := 0) e a hF

end Constant

section Properties

variable {𝓑 : Type u'} [Bicategory.{w', w} 𝓑] {V : NUpleSimplicialSpace.{v} 2} {hV : IsNFoldSegal V}
  {obj : 𝓑 → V.Obj} {map : ∀ {a b : 𝓑}, (a ⟶ b) → (V.homSpace (obj a) (obj b)).Obj}
  {map₂ : ∀ {a b : 𝓑} {f g : a ⟶ b},
    (f ⟶ g) → ((V.homSpace (obj a) (obj b)).homSpace (map f) (map g)).Obj}

/-- Labels that form a pseudofunctor do so when they are pulled back along a pseudofunctor. -/
theorem IsPseudofunctor.comp (h : IsPseudofunctor hV obj map map₂) {𝓐 : Type*} [Bicategory 𝓐]
    (G : 𝓐 ⥤ᵖ 𝓑) :
    IsPseudofunctor hV (fun a => obj (G.obj a)) (fun f => map (G.map f))
      (fun η => map₂ (G.map₂ η)) := by
  obtain ⟨F, hF⟩ := h
  refine ⟨G.comp F, ?_⟩
  have key : ∀ L, F.toPrelaxFunctorStruct = L → (G.comp F).toPrelaxFunctorStruct =
      { obj := fun a => L.obj (G.obj a)
        map := fun f => L.map (G.map f)
        map₂ := fun η => L.map₂ (G.map₂ η) } := by
    rintro _ rfl
    rfl
  exact key _ hF

/-- The label of a composite is isomorphic to the composite of the labels. -/
theorem IsPseudofunctor.nonempty_iso_comp (h : IsPseudofunctor hV obj map map₂) {a b c : 𝓑}
    (f : a ⟶ b) (g : b ⟶ c) :
    Nonempty ((labels hV obj map map₂).map (f ≫ g) ≅
      (labels hV obj map map₂).map f ≫ (labels hV obj map map₂).map g) := by
  obtain ⟨F, hF⟩ := h
  rw [← hF]
  exact ⟨F.mapComp f g⟩

/-- The label of an identity is isomorphic to the identity. -/
theorem IsPseudofunctor.nonempty_iso_id (h : IsPseudofunctor hV obj map map₂) (a : 𝓑) :
    Nonempty ((labels hV obj map map₂).map (𝟙 a) ≅ 𝟙 _) := by
  obtain ⟨F, hF⟩ := h
  rw [← hF]
  exact ⟨F.mapId a⟩

/-- The labels of adjoint 1-morphisms are adjoint. -/
theorem IsPseudofunctor.nonempty_adjunction (h : IsPseudofunctor hV obj map map₂) {a b : 𝓑}
    {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    Nonempty ((labels hV obj map map₂).map f ⊣ (labels hV obj map map₂).map g) := by
  obtain ⟨F, hF⟩ := h
  rw [← hF]
  exact ⟨F.mapAdjunction adj⟩

/-- The label of a vertical composite of 2-morphisms is the composite of their labels. -/
theorem IsPseudofunctor.map₂_comp (h : IsPseudofunctor hV obj map map₂) {a b : 𝓑}
    {f g k : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ k) :
    (labels hV obj map map₂).map₂ (η ≫ θ) =
      (labels hV obj map map₂).map₂ η ≫ (labels hV obj map map₂).map₂ θ := by
  obtain ⟨F, hF⟩ := h
  rw [← hF]
  exact F.map₂_comp η θ

/-- The label of an identity 2-morphism is an identity. -/
theorem IsPseudofunctor.map₂_id (h : IsPseudofunctor hV obj map map₂) {a b : 𝓑} (f : a ⟶ b) :
    (labels hV obj map map₂).map₂ (𝟙 f) = 𝟙 _ := by
  obtain ⟨F, hF⟩ := h
  rw [← hF]
  exact F.map₂_id f

end Properties

section SubBrTens

variable {k : Type u} [Field k] {S : SubBrTens k} {X Y : S.Obj} {C D : S.One X Y}

/-- For the 4-category of braided fusion categories the 1-morphisms of `Hom(C, D)` are the centered
bimodule functors that preserve compact objects, as in `PrTensor.CompactCenteredBimod`. -/
theorem mem_threeMorphisms_iff (hS : S.IsBrFus)
    {M N : InducedBicategory (CenteredBimod C.1 D.1) fun M : S.Two C D => M.1} (F : M ⟶ N) :
    (threeMorphisms C D).mem F ↔
      CompactCenteredBimod.preservesCompact (CompactCenteredBimod.of (Subtype.val M))
        (CompactCenteredBimod.of (Subtype.val N)) F.hom :=
  hS.2.2.2.2 F.hom

/-- In every 4-fold Segal space, the labels of all cells by an arrow between arrows and its
identities are coherent. -/
theorem isCoherentLabelling_identities {W : NUpleSimplicialSpace.{v} 4} (hW : IsNFoldSegal W)
    (x : W.Obj) (f : (W.homSpace x x).Obj) (g : ((W.homSpace x x).homSpace f f).Obj) :
    IsCoherentLabelling (S := S) hW (fun _ => x) (fun _ => f) (fun _ => g)
      (fun _ => ((W.homSpace x x).homSpace f f).idHom g)
      (fun _ => (((W.homSpace x x).homSpace f f).homSpace g g).idHom _) :=
  fun _ _ => isPseudofunctor_identities _ g

/-- In a fourfold bar construction one 4-morphism `p` labels all transformations coherently only if
it is an identity. -/
theorem eq_idHom_of_isCoherentLabelling {A : Type v} [AddCommMonoid A]
    {W : NUpleSimplicialSpace.{v} 4} (e : W ≅ bar 4 A) {hW : IsNFoldSegal W} {x : W.Obj}
    {f : (W.homSpace x x).Obj} {g : ((W.homSpace x x).homSpace f f).Obj}
    {h : (((W.homSpace x x).homSpace f f).homSpace g g).Obj}
    {p : ((((W.homSpace x x).homSpace f f).homSpace g g).homSpace h h).Obj} (M : S.Two C D)
    (hp : IsCoherentLabelling (S := S) hW (fun _ => x) (fun _ => f) (fun _ => g) (fun _ => h)
      (fun _ => p)) :
    p = (((W.homSpace x x).homSpace f f).homSpace g g).idHom h :=
  (hp C D).eq_idHom (homSpaceIsoBar (homSpaceIsoBar e x x) f f) (⟨M⟩ : HomTwoCategory C D)

/-- In the fourfold bar construction of a monoid with several elements some 4-morphism does not label
all transformations coherently: there is one for every element of the monoid. -/
theorem exists_not_isCoherentLabelling {A : Type v} [AddCommMonoid A] [Nontrivial A]
    {W : NUpleSimplicialSpace.{v} 4} (e : W ≅ bar 4 A) (hW : IsNFoldSegal W) {x : W.Obj}
    {f : (W.homSpace x x).Obj} {g : ((W.homSpace x x).homSpace f f).Obj}
    (h : (((W.homSpace x x).homSpace f f).homSpace g g).Obj) (M : S.Two C D) :
    ∃ p : ((((W.homSpace x x).homSpace f f).homSpace g g).homSpace h h).Obj,
      ¬ IsCoherentLabelling (S := S) hW (fun _ => x) (fun _ => f) (fun _ => g) (fun _ => h)
        (fun _ => p) := by
  obtain ⟨φ⟩ := nonempty_fourCells_equiv e h h
  obtain ⟨a, ha⟩ := exists_ne (φ ((((W.homSpace x x).homSpace f f).homSpace g g).idHom h))
  exact ⟨φ.symm a, fun hp =>
    ha (φ.symm_apply_eq.1 (eq_idHom_of_isCoherentLabelling e (hW := hW) M hp))⟩

end SubBrTens

section Presentation

variable {k : Type u} [Field k] {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : CoherentPresentation S A) {X Y : S.Obj} {C D : S.One X Y}

/-- In a coherent presentation adjoint centered bimodule functors label adjoint 3-morphisms. -/
theorem nonempty_adjunction {M N : HomTwoCategory C D} {F : M ⟶ N} {G : N ⟶ M} (adj : F ⊣ G) :
    letI V : NUpleSimplicialSpace.{v} 2 :=
      ((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one C) (P.one D)
    letI hV : IsNFoldSegal V :=
      IsNFoldSegal.homSpace (n := 2) (P.complete.1.homSpace _ _) (P.one C) (P.one D)
    letI a : HomotopyBicategory (n := 0) V hV := ⟨P.two M.as⟩
    letI b : HomotopyBicategory (n := 0) V hV := ⟨P.two N.as⟩
    letI f : a ⟶ b := HomotopyBicategory.homMk (n := 0) (by
      with_reducible_and_instances exact P.three (.map InducedBicategory.Hom.hom (fun _ h => h) F))
    letI g : b ⟶ a := HomotopyBicategory.homMk (n := 0) (by
      with_reducible_and_instances exact P.three (.map InducedBicategory.Hom.hom (fun _ h => h) G))
    Nonempty (Bicategory.Adjunction f g) :=
  (P.isPseudofunctor C D).nonempty_adjunction adj

end Presentation

end Supplements.CoherentPresentation
