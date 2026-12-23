import Canon.Lemmas.ComplementaryLemmas.PullPush.Comparison

/-!
# Insertions along a functor to correspondences

A functor to correspondences takes an object `i` to an object, a map `f : i ⟶ j` to a correspondence
from the object of `i` to that of `j`, and a composite to the composite of the correspondences. For
a pseudofunctor `F` of direct images with inverse images along the first legs, the pull-pushes along
these correspondences are the insertions. They form a lax functor without any condition, and a
pseudofunctor if base change holds in the composition squares.

## Main definitions

* `ComplementaryLemmas.PullPush.insertion`: the pseudofunctor of insertions.

## Main results

* `ComplementaryLemmas.PullPush.insertionComp_assoc`, `ComplementaryLemmas.PullPush.insertionId_comp`,
  `ComplementaryLemmas.PullPush.comp_insertionId`: the laws of a lax functor.
* `ComplementaryLemmas.PullPush.isIso_insertionComp`: invertibility under base change.
-/

open CategoryTheory Bicategory

namespace ComplementaryLemmas.PullPush

variable {J C B : Type*} [Category* J] [Category* C] [Bicategory B] (F : LocallyDiscrete C ⥤ᵖ B)
  {obj : J → C} {corr : ∀ {i j : J}, (i ⟶ j) → C} {small : ∀ {i j : J} (f : i ⟶ j), corr f ⟶ obj i}
  {big : ∀ {i j : J} (f : i ⟶ j), corr f ⟶ obj j}
  {l : ∀ {i j : J} (f : i ⟶ j), F.obj ⟨obj i⟩ ⟶ F.obj ⟨corr f⟩}
  (adj : ∀ {i j : J} (f : i ⟶ j), l f ⊣ F.map (small f).toLoc)
  {fst : ∀ {i j k : J} (f : i ⟶ j) (g : j ⟶ k), corr (f ≫ g) ⟶ corr f}
  {snd : ∀ {i j k : J} (f : i ⟶ j) (g : j ⟶ k), corr (f ≫ g) ⟶ corr g}
  (hs : ∀ {i j k : J} (f : i ⟶ j) (g : j ⟶ k), fst f g ≫ small f = small (f ≫ g))
  (hm : ∀ {i j k : J} (f : i ⟶ j) (g : j ⟶ k), fst f g ≫ big f = snd f g ≫ small g)
  (hb : ∀ {i j k : J} (f : i ⟶ j) (g : j ⟶ k), snd f g ≫ big g = big (f ≫ g))

/-- The comparison of two insertions in succession with the insertion along the composite. -/
def insertionComp {i j k : J} (f : i ⟶ j) (g : j ⟶ k) :
    (l f ≫ F.map (big f).toLoc) ≫ l g ≫ F.map (big g).toLoc ⟶
      l (f ≫ g) ≫ F.map (big (f ≫ g)).toLoc :=
  compMap F (adj f) (adj g) (adj (f ≫ g)) (congrArg Quiver.Hom.toLoc (hs f g))
    (congrArg Quiver.Hom.toLoc (hm f g)) (congrArg Quiver.Hom.toLoc (hb f g))

/-- The comparison of two pull-pushes in a family of correspondences, for equal indices. -/
theorem compMap_eqToHom {ι : Type*} {X V : C} {Y Z₁ Z₂ : LocallyDiscrete C} {corr : ι → C}
    {small : ∀ f, corr f ⟶ X} {big : ∀ f, corr f ⟶ V} {l : ∀ f, F.obj ⟨X⟩ ⟶ F.obj ⟨corr f⟩}
    (adj : ∀ f, l f ⊣ F.map (small f).toLoc) {p₁ : Z₁ ⟶ ⟨X⟩} {q₁ : Z₁ ⟶ Y} {p₂ : Z₂ ⟶ Y}
    {q₂ : Z₂ ⟶ ⟨V⟩} {l₁ : F.obj ⟨X⟩ ⟶ F.obj Z₁} {l₂ : F.obj Y ⟶ F.obj Z₂} (adj₁ : l₁ ⊣ F.map p₁)
    (adj₂ : l₂ ⊣ F.map p₂) {f g : ι} (e : f = g) {u : ⟨corr f⟩ ⟶ Z₁} {v : ⟨corr f⟩ ⟶ Z₂}
    {u' : ⟨corr g⟩ ⟶ Z₁} {v' : ⟨corr g⟩ ⟶ Z₂} (hp : u ≫ p₁ = (small f).toLoc)
    (hm : u ≫ q₁ = v ≫ p₂) (hq : v ≫ q₂ = (big f).toLoc) (hp' : u' ≫ p₁ = (small g).toLoc)
    (hm' : u' ≫ q₁ = v' ≫ p₂) (hq' : v' ≫ q₂ = (big g).toLoc)
    (hu : u = (eqToHom (congrArg corr e)).toLoc ≫ u')
    (hv : v = (eqToHom (congrArg corr e)).toLoc ≫ v') :
    compMap F adj₁ adj₂ (adj f) hp hm hq ≫ eqToHom (by rw [e]) =
      compMap F adj₁ adj₂ (adj g) hp' hm' hq' := by
  subst e
  obtain rfl : u = u' := hu.trans (Category.id_comp _)
  obtain rfl : v = v' := hv.trans (Category.id_comp _)
  exact Category.comp_id _

variable
  (h₁ : ∀ {i₀ i₁ i₂ i₃ : J} (f : i₀ ⟶ i₁) (g : i₁ ⟶ i₂) (h : i₂ ⟶ i₃), fst (f ≫ g) h ≫ fst f g =
    eqToHom (congrArg corr (Category.assoc f g h)) ≫ fst f (g ≫ h))
  (h₂ : ∀ {i₀ i₁ i₂ i₃ : J} (f : i₀ ⟶ i₁) (g : i₁ ⟶ i₂) (h : i₂ ⟶ i₃), fst (f ≫ g) h ≫ snd f g =
    eqToHom (congrArg corr (Category.assoc f g h)) ≫ snd f (g ≫ h) ≫ fst g h)
  (h₃ : ∀ {i₀ i₁ i₂ i₃ : J} (f : i₀ ⟶ i₁) (g : i₁ ⟶ i₂) (h : i₂ ⟶ i₃), snd (f ≫ g) h =
    eqToHom (congrArg corr (Category.assoc f g h)) ≫ snd f (g ≫ h) ≫ snd g h)

include h₁ h₂ h₃ in
/-- Three insertions in succession are compared with the insertion along the composite independently
of the bracketing. -/
theorem insertionComp_assoc {i₀ i₁ i₂ i₃ : J} (f : i₀ ⟶ i₁) (g : i₁ ⟶ i₂) (h : i₂ ⟶ i₃) :
    insertionComp F adj hs hm hb f g ▷ (l h ≫ F.map (big h).toLoc) ≫
        insertionComp F adj hs hm hb (f ≫ g) h ≫ eqToHom (by rw [Category.assoc]) =
      (α_ _ _ _).hom ≫ (l f ≫ F.map (big f).toLoc) ◁ insertionComp F adj hs hm hb g h ≫
        insertionComp F adj hs hm hb f (g ≫ h) := by
  let t := eqToHom (congrArg corr (Category.assoc f g h))
  have ht {X : C} (a : ∀ k : i₀ ⟶ i₃, corr k ⟶ X) : t ≫ a (f ≫ g ≫ h) = a ((f ≫ g) ≫ h) := by
    have (k : i₀ ⟶ i₃) (e : k = f ≫ g ≫ h) :
        eqToHom (congrArg corr e) ≫ a (f ≫ g ≫ h) = a k := by
      subst e
      exact Category.id_comp _
    exact this _ (Category.assoc f g h)
  have hp : (t ≫ fst f (g ≫ h)) ≫ small f = small ((f ≫ g) ≫ h) :=
    (Category.assoc t _ _).trans ((congrArg (t ≫ ·) (hs f (g ≫ h))).trans (ht small))
  have hm' : (t ≫ fst f (g ≫ h)) ≫ big f = (t ≫ snd f (g ≫ h)) ≫ small (g ≫ h) :=
    (Category.assoc t _ _).trans ((congrArg (t ≫ ·) (hm f (g ≫ h))).trans
      (Category.assoc t _ _).symm)
  have hq : (t ≫ snd f (g ≫ h)) ≫ big (g ≫ h) = big ((f ≫ g) ≫ h) :=
    (Category.assoc t _ _).trans ((congrArg (t ≫ ·) (hb f (g ≫ h))).trans (ht big))
  have e₁ := compMap_assoc F (adj f) (adj g) (adj h) (adj (f ≫ g)) (adj (g ≫ h))
    (adj ((f ≫ g) ≫ h)) (congrArg Quiver.Hom.toLoc (hs f g)) (congrArg Quiver.Hom.toLoc (hm f g))
    (congrArg Quiver.Hom.toLoc (hb f g)) (congrArg Quiver.Hom.toLoc (hs g h))
    (congrArg Quiver.Hom.toLoc (hm g h)) (congrArg Quiver.Hom.toLoc (hb g h))
    (congrArg Quiver.Hom.toLoc (hs (f ≫ g) h)) (congrArg Quiver.Hom.toLoc (hm (f ≫ g) h))
    (congrArg Quiver.Hom.toLoc (hb (f ≫ g) h)) (congrArg Quiver.Hom.toLoc hp)
    (congrArg Quiver.Hom.toLoc hm') (congrArg Quiver.Hom.toLoc hq)
    (congrArg Quiver.Hom.toLoc (h₁ f g h))
    (congrArg Quiver.Hom.toLoc ((h₂ f g h).trans (Category.assoc _ _ _).symm))
    (congrArg Quiver.Hom.toLoc ((Category.assoc _ _ _).trans (h₃ f g h).symm))
  have e₂ := compMap_eqToHom F (fun k : i₀ ⟶ i₃ => adj k) (adj f) (adj (g ≫ h))
    (Category.assoc f g h) (congrArg Quiver.Hom.toLoc hp) (congrArg Quiver.Hom.toLoc hm')
    (congrArg Quiver.Hom.toLoc hq) (congrArg Quiver.Hom.toLoc (hs f (g ≫ h)))
    (congrArg Quiver.Hom.toLoc (hm f (g ≫ h))) (congrArg Quiver.Hom.toLoc (hb f (g ≫ h))) rfl rfl
  calc
    _ = (insertionComp F adj hs hm hb f g ▷ (l h ≫ F.map (big h).toLoc) ≫
        insertionComp F adj hs hm hb (f ≫ g) h) ≫ eqToHom (by rw [Category.assoc]) :=
      (Category.assoc _ _ _).symm
    _ = _ := by
      refine (congrArg (· ≫ _) e₁).trans ?_
      simp only [Category.assoc]
      exact congrArg (_ ≫ _ ≫ ·) e₂

variable (h₀ : ∀ i : J, small (𝟙 i) = big (𝟙 i))

/-- The comparison of the identity with the insertion along an identity. -/
def insertionId (i : J) : 𝟙 (F.obj ⟨obj i⟩) ⟶ l (𝟙 i) ≫ F.map (big (𝟙 i)).toLoc :=
  unitMap F (adj (𝟙 i)) (congrArg Quiver.Hom.toLoc (h₀ i))

/-- The insertion along an identity is the identity. -/
theorem isIso_insertionId (i : J) (h : IsIso (small (𝟙 i))) : IsIso (insertionId F adj h₀ i) :=
  isIso_unitMap F (adj (𝟙 i)) _ (e := (inv (small (𝟙 i))).toLoc)
    (congrArg Quiver.Hom.toLoc (IsIso.inv_hom_id (small (𝟙 i))))
    (congrArg Quiver.Hom.toLoc (IsIso.hom_inv_id (small (𝟙 i))))

/-- The identity followed by an insertion is the insertion. -/
theorem insertionId_comp (hl : ∀ {i j : J} (f : i ⟶ j), snd (𝟙 i) f =
    eqToHom (congrArg corr (Category.id_comp f))) {i j : J} (f : i ⟶ j) :
    insertionId F adj h₀ i ▷ (l f ≫ F.map (big f).toLoc) ≫ insertionComp F adj hs hm hb (𝟙 i) f ≫
      eqToHom (by rw [Category.id_comp]) = (λ_ _).hom := by
  let t : corr f ⟶ corr (𝟙 i ≫ f) := eqToHom (congrArg corr (Category.id_comp f).symm)
  have ht : eqToHom (congrArg corr (Category.id_comp f)) ≫ t = 𝟙 _ :=
    (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  have hp : (t ≫ fst (𝟙 i) f) ≫ small (𝟙 i) = small f := by
    have (k : i ⟶ j) (e : f = k) : eqToHom (congrArg corr e) ≫ small k = small f := by
      subst e
      exact Category.id_comp _
    exact (Category.assoc t _ _).trans ((congrArg (t ≫ ·) (hs (𝟙 i) f)).trans
      (this _ (Category.id_comp f).symm))
  have hm' : (t ≫ fst (𝟙 i) f) ≫ big (𝟙 i) = 𝟙 _ ≫ small f :=
    (congrArg (_ ≫ ·) (h₀ i).symm).trans (hp.trans (Category.id_comp _).symm)
  have e₁ := unitMap_whiskerRight_compMap F (adj (𝟙 i)) (congrArg Quiver.Hom.toLoc (h₀ i)) (adj f)
    (q := (big f).toLoc) (congrArg Quiver.Hom.toLoc hp) (congrArg Quiver.Hom.toLoc hm')
  have e₂ := compMap_eqToHom F (fun k : i ⟶ j => adj k) (adj (𝟙 i)) (adj f) (Category.id_comp f)
    (congrArg Quiver.Hom.toLoc (hs (𝟙 i) f)) (congrArg Quiver.Hom.toLoc (hm (𝟙 i) f))
    (congrArg Quiver.Hom.toLoc (hb (𝟙 i) f)) (congrArg Quiver.Hom.toLoc hp)
    (congrArg Quiver.Hom.toLoc hm') (Strict.id_comp (big f).toLoc)
    (congrArg Quiver.Hom.toLoc ((Category.id_comp (fst (𝟙 i) f)).symm.trans
      ((congrArg (· ≫ _) ht.symm).trans (Category.assoc _ t _))))
    (congrArg Quiver.Hom.toLoc ((hl f).trans (Category.comp_id _).symm))
  exact (congrArg (_ ≫ ·) e₂).trans e₁

/-- An insertion followed by the identity is the insertion. -/
theorem comp_insertionId (hr : ∀ {i j : J} (f : i ⟶ j), fst f (𝟙 j) =
    eqToHom (congrArg corr (Category.comp_id f))) {i j : J} (f : i ⟶ j) :
    (l f ≫ F.map (big f).toLoc) ◁ insertionId F adj h₀ j ≫ insertionComp F adj hs hm hb f (𝟙 j) ≫
      eqToHom (by rw [Category.comp_id]) = (ρ_ _).hom := by
  let t : corr f ⟶ corr (f ≫ 𝟙 j) := eqToHom (congrArg corr (Category.comp_id f).symm)
  have ht : eqToHom (congrArg corr (Category.comp_id f)) ≫ t = 𝟙 _ :=
    (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  have hq : (t ≫ snd f (𝟙 j)) ≫ big (𝟙 j) = big f := by
    have (k : i ⟶ j) (e : f = k) : eqToHom (congrArg corr e) ≫ big k = big f := by
      subst e
      exact Category.id_comp _
    exact (Category.assoc t _ _).trans ((congrArg (t ≫ ·) (hb f (𝟙 j))).trans
      (this _ (Category.comp_id f).symm))
  have hm' : 𝟙 _ ≫ big f = (t ≫ snd f (𝟙 j)) ≫ small (𝟙 j) :=
    (Category.id_comp _).trans (hq.symm.trans (congrArg (_ ≫ ·) (h₀ j).symm))
  have e₁ := whiskerLeft_unitMap_compMap F (adj f) (adj (𝟙 j)) (congrArg Quiver.Hom.toLoc (h₀ j))
    (q := (big f).toLoc) (congrArg Quiver.Hom.toLoc hm') (congrArg Quiver.Hom.toLoc hq)
  have e₂ := compMap_eqToHom F (fun k : i ⟶ j => adj k) (adj f) (adj (𝟙 j)) (Category.comp_id f)
    (congrArg Quiver.Hom.toLoc (hs f (𝟙 j))) (congrArg Quiver.Hom.toLoc (hm f (𝟙 j)))
    (congrArg Quiver.Hom.toLoc (hb f (𝟙 j))) (Strict.id_comp (small f).toLoc)
    (congrArg Quiver.Hom.toLoc hm') (congrArg Quiver.Hom.toLoc hq)
    (congrArg Quiver.Hom.toLoc ((hr f).trans (Category.comp_id _).symm))
    (congrArg Quiver.Hom.toLoc ((Category.id_comp (snd f (𝟙 j))).symm.trans
      ((congrArg (· ≫ _) ht.symm).trans (Category.assoc _ t _))))
  exact (congrArg (_ ≫ ·) e₂).trans e₁

/-- If base change holds in the composition square, two insertions in succession are the insertion
along the composite. -/
theorem isIso_insertionComp {i j k : J} (f : i ⟶ j) (g : j ⟶ k)
    {lf : F.obj ⟨corr f⟩ ⟶ F.obj ⟨corr (f ≫ g)⟩} (adjf : lf ⊣ F.map (fst f g).toLoc)
    (h : IsIso ((mateEquiv adjf (adj g)).symm
      (F.isoMapOfCommSq (CommSq.toLoc ⟨hm f g⟩)).hom)) :
    IsIso (insertionComp F adj hs hm hb f g) :=
  isIso_compMap F (adj f) (adj g) (adj (f ≫ g)) _ _ _ adjf h

/-- **Insertions along a functor to correspondences**: if base change holds in the composition
squares, the pull-pushes along the correspondences form a pseudofunctor. -/
noncomputable def insertion
    (hl : ∀ {i j : J} (f : i ⟶ j), snd (𝟙 i) f = eqToHom (congrArg corr (Category.id_comp f)))
    (hr : ∀ {i j : J} (f : i ⟶ j), fst f (𝟙 j) = eqToHom (congrArg corr (Category.comp_id f)))
    (hi : ∀ i : J, IsIso (small (𝟙 i)))
    (hc : ∀ {i j k : J} (f : i ⟶ j) (g : j ⟶ k), IsIso (insertionComp F adj hs hm hb f g)) :
    LocallyDiscrete J ⥤ᵖ B :=
  LocallyDiscrete.mkPseudofunctor (fun i => F.obj ⟨obj i⟩) (fun f => l f ≫ F.map (big f).toLoc)
    (fun i => (@asIso _ _ _ _ _ (isIso_insertionId F adj h₀ i (hi i))).symm)
    (fun f g => (@asIso _ _ _ _ _ (hc f g)).symm)
    (fun f g h => by
      have := hc f g
      have := hc (f ≫ g) h
      have e := insertionComp_assoc F adj hs hm hb h₁ h₂ h₃ f g h
      change inv (insertionComp F adj hs hm hb (f ≫ g) h) ≫
        inv (insertionComp F adj hs hm hb f g) ▷ _ ≫ (α_ _ _ _).hom ≫
          _ ◁ insertionComp F adj hs hm hb g h ≫ insertionComp F adj hs hm hb f (g ≫ h) = _
      rw [← e, IsIso.inv_comp_eq, ← inv_whiskerRight, IsIso.inv_comp_eq])
    (fun {i _} f => by
      have := hc (𝟙 i) f
      have := isIso_insertionId F adj h₀ i (hi i)
      have e := insertionId_comp F adj hs hm hb h₀ hl f
      change inv (insertionComp F adj hs hm hb (𝟙 i) f) ≫
        inv (insertionId F adj h₀ i) ▷ _ ≫ (λ_ _).hom = _
      rw [← e, IsIso.inv_comp_eq, ← inv_whiskerRight, IsIso.inv_comp_eq])
    (fun {_ j} f => by
      have := hc f (𝟙 j)
      have := isIso_insertionId F adj h₀ j (hi j)
      have e := comp_insertionId F adj hs hm hb h₀ hr f
      change inv (insertionComp F adj hs hm hb f (𝟙 j)) ≫
        _ ◁ inv (insertionId F adj h₀ j) ≫ (ρ_ _).hom = _
      rw [← e, IsIso.inv_comp_eq, ← inv_whiskerLeft, IsIso.inv_comp_eq])

end ComplementaryLemmas.PullPush
