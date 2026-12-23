/-
The presheaves of maps out of a bilinear functor.
-/
import Canon.Lemmas.FieldTheoryResults.TVRT.FiniteKelly.BilexPresheaf
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# Maps out of a bilinear functor

For a functor of two variables `T : A ⥤ B ⥤ E` into a linear category, an object `e` of `E`
gives the presheaf `(a, b) ↦ (T a b ⟶ e)`.  It is bi-left-exact when `T` is linear and right
exact in each variable, and it depends linearly on `e`.

* `FieldTheoryResults.TVRT.homPresheaf`: the presheaves, as a functor on `E`.
* `FieldTheoryResults.TVRT.isBilex_homPresheaf`: they are bi-left-exact for right exact bilinear `T`.
* `FieldTheoryResults.TVRT.homFunctor`: the functor into bi-left-exact presheaves.
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe u w

noncomputable section

namespace FieldTheoryResults.TVRT

variable {k : Type u} [Field k] {A B : Type u} [SmallCategory A] [SmallCategory B]
  {E : Type w} [Category.{u} E] [Preadditive E] [Linear k E]

variable (k) in
/-- The presheaves of maps out of a functor of two variables, as a functor of the target. -/
def homPresheaf (T : A ⥤ B ⥤ E) : E ⥤ PairPresheaf k A B :=
  linearYoneda k E ⋙ (Functor.whiskeringLeft _ _ _).obj (Functor.uncurry.obj T).op

/-- Restriction of maps along a morphism of pairs. -/
theorem homPresheaf_map_apply (T : A ⥤ B ⥤ E) {p q : A × B} (g : p ⟶ q) (e : E)
    (x : (T.obj q.1).obj q.2 ⟶ e) :
    ((homPresheaf k T).obj e).map g.op x =
      (T.map g.1).app p.2 ≫ (T.obj q.1).map g.2 ≫ x :=
  Category.assoc _ _ _

/-- Restriction of maps along a morphism of the first variable. -/
theorem homPresheaf_map_fst (T : A ⥤ B ⥤ E) {a a' : A} (f : a ⟶ a') (b : B) (e : E)
    (x : (T.obj a').obj b ⟶ e) :
    ((homPresheaf k T).obj e).map (fstHom f b).op x = (T.map f).app b ≫ x := by
  rw [homPresheaf_map_apply]
  simp
  rfl

/-- Restriction of maps along a morphism of the second variable. -/
theorem homPresheaf_map_snd (T : A ⥤ B ⥤ E) (a : A) {b b' : B} (f : b ⟶ b') (e : E)
    (x : (T.obj a).obj b' ⟶ e) :
    ((homPresheaf k T).obj e).map (sndHom a f).op x = (T.obj a).map f ≫ x := by
  rw [homPresheaf_map_apply]
  simp
  rfl

variable [Preadditive A] [Linear k A] [HasFiniteColimits A]
  [Preadditive B] [Linear k B] [HasFiniteColimits B]

omit [Linear k E] in
/-- A functor that preserves finite colimits factors what a morphism kills through its
cokernel. -/
theorem existsUnique_map_cokernel_π_comp {C : Type u} [SmallCategory C] [Preadditive C]
    [HasFiniteColimits C] (G : C ⥤ E) [G.Additive] [PreservesFiniteColimits G] {c c' : C}
    (f : c ⟶ c') {e : E} (x : G.obj c' ⟶ e) (hx : G.map f ≫ x = 0) :
    ∃! y, G.map (cokernel.π f) ≫ y = x := by
  have h : IsColimit (CokernelCofork.map (CokernelCofork.ofπ (cokernel.π f)
      (cokernel.condition f)) G) :=
    CokernelCofork.mapIsColimit _ (cokernelIsCokernel f) G
  obtain ⟨y, hy⟩ := CokernelCofork.IsColimit.desc' h x hx
  exact ⟨y, hy, fun z hz => Cofork.IsColimit.hom_ext h (hz.trans hy.symm)⟩

/-- The maps out of a right exact bilinear functor form bi-left-exact presheaves. -/
theorem isBilex_homPresheaf (T : A ⥤ B ⥤ E) [∀ a, (T.obj a).Additive]
    [∀ b, (T.flip.obj b).Additive] [∀ a, (T.obj a).Linear k] [∀ b, (T.flip.obj b).Linear k]
    [∀ a, PreservesFiniteColimits (T.obj a)] [∀ b, PreservesFiniteColimits (T.flip.obj b)]
    (e : E) : IsBilex ((homPresheaf k T).obj e) where
  add_fst f g b x := by
    erw [homPresheaf_map_fst, homPresheaf_map_fst, homPresheaf_map_fst]
    exact (congrArg (· ≫ x) ((T.flip.obj b).map_add (f := f) (g := g))).trans
      (Preadditive.add_comp _ _ _ _ _ _)
  add_snd a _ _ f g x := by
    erw [homPresheaf_map_snd, homPresheaf_map_snd, homPresheaf_map_snd, Functor.map_add]
    exact Preadditive.add_comp _ _ _ _ _ _
  smul_fst r _ _ f b x := by
    erw [homPresheaf_map_fst, homPresheaf_map_fst]
    exact (congrArg (· ≫ x) ((T.flip.obj b).map_smul r f)).trans (Linear.smul_comp _ _ _ _ _ _)
  smul_snd r a _ _ f x := by
    erw [homPresheaf_map_snd, homPresheaf_map_snd, Functor.map_smul]
    exact Linear.smul_comp _ _ _ _ _ _
  coker_fst f b x hx := by
    erw [homPresheaf_map_fst] at hx
    obtain ⟨y, hy, hu⟩ := existsUnique_map_cokernel_π_comp (T.flip.obj b) f x hx
    exact ⟨y, (homPresheaf_map_fst T _ b e y).trans hy,
      fun z hz => hu z ((homPresheaf_map_fst T _ b e z).symm.trans hz)⟩
  coker_snd a _ _ f x hx := by
    erw [homPresheaf_map_snd] at hx
    obtain ⟨y, hy, hu⟩ := existsUnique_map_cokernel_π_comp (T.obj a) f x hx
    exact ⟨y, (homPresheaf_map_snd T a _ e y).trans hy,
      fun z hz => hu z ((homPresheaf_map_snd T a _ e z).symm.trans hz)⟩

/-- The maps out of a functor of two variables, as a functor into bi-left-exact presheaves. -/
def homFunctor (T : A ⥤ B ⥤ E) (hT : ∀ e, IsBilex ((homPresheaf k T).obj e)) :
    E ⥤ (bilex k A B).FullSubcategory :=
  (bilex k A B).lift (homPresheaf k T) hT

instance additive_homFunctor (T : A ⥤ B ⥤ E) (hT : ∀ e, IsBilex ((homPresheaf k T).obj e)) :
    (homFunctor T hT).Additive :=
  ⟨fun {_ _} f g => ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => Preadditive.comp_add _ _ _ x f g⟩

instance linear_homFunctor (T : A ⥤ B ⥤ E) (hT : ∀ e, IsBilex ((homPresheaf k T).obj e)) :
    (homFunctor T hT).Linear k :=
  ⟨fun {_ _} f r => ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => Linear.comp_smul _ _ _ x r f⟩

end FieldTheoryResults.TVRT

end
