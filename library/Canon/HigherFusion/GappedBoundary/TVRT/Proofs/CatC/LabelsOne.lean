import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StringClasses
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StringLabels

/-!
# Labels of strings: 1-morphisms and their products

Labels on the strings of a diagram of categories make functors the 1-morphisms between the objects
labelled by categories, with the identity functors as identities, and the products of the labelling
those of objects and 1-morphisms.

* `FurtherProofs.CatC.IsStringLabelling.homMk_oneLabel_id`
* `FurtherProofs.CatC.IsStringLabelling.isProductFamily`
-/

open CategoryTheory Bicategory HigherCat Simplicial Opposite HigherCat.NUpleSimplicialSpace
open HigherFusion
open TensorCat (foldMorphism swapMorphism)

universe w

noncomputable section

namespace FurtherProofs.CatC

section Products

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)} {T : Type*}
  {S : T → T → Type*} {B : Type*} {l r : B → T} {F G K : T → (A.obj (1 : ℕ)).Obj}
  {Fm : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (F τ) (F τ')).Obj}
  {Gm : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (G τ) (G τ')).Obj}
  {Km : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (K τ) (K τ')).Obj}
  {Fb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (G (l β)) (F (r β))).Obj}
  {Gb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (F (l β)) (G (r β))).Obj}
  {Kb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (K (l β)) (K (r β))).Obj}

theorem eqToHom_comp_eqToIso {V : Type*} [Category V] {a b c d : V} (h : a = b) (h' : c = d)
    (m : b ⟶ d) : (eqToHom h ≫ m ≫ eqToHom h'.symm) ≫ (eqToIso h').hom = (eqToIso h).hom ≫ m := by
  subst h h'
  simp

/-- Objects and arrows over `⟨2⟩` whose three images are the given ones make these products. -/
theorem isProductFamily_of_eq (t : T → (A.obj (2 : ℕ)).Obj)
    (h₁ : ∀ τ, objMap (A.map (SegalGamma.segalMorphism 2 0)) (t τ) = F τ)
    (h₂ : ∀ τ, objMap (A.map (SegalGamma.segalMorphism 2 1)) (t τ) = G τ)
    (h₃ : ∀ τ, objMap (A.map foldMorphism) (t τ) = K τ)
    (hm : ∀ {τ τ' : T} (s : S τ τ'), ∃ u : hoCat.mk (t τ) ⟶ hoCat.mk (t τ'),
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).map u =
          eqToHom (congrArg hoCat.mk (h₁ τ)) ≫ hoCat.homMk (Fm s) ≫
            eqToHom (congrArg hoCat.mk (h₁ τ').symm) ∧
        (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).map u =
            eqToHom (congrArg hoCat.mk (h₂ τ)) ≫
              hoCat.homMk (Gm s) ≫ eqToHom (congrArg hoCat.mk (h₂ τ').symm) ∧
          (hoCat.map (A.map foldMorphism)).map u = eqToHom (congrArg hoCat.mk (h₃ τ)) ≫
              hoCat.homMk (Km s) ≫ eqToHom (congrArg hoCat.mk (h₃ τ').symm))
    (hb : ∀ β, ∃ (y : (A.obj (2 : ℕ)).Obj) (_ : objMap (A.map swapMorphism) (t (l β)) = y)
      (k₁ : objMap (A.map (SegalGamma.segalMorphism 2 0)) y = G (l β))
      (k₂ : objMap (A.map (SegalGamma.segalMorphism 2 1)) y = F (l β))
      (k₃ : objMap (A.map foldMorphism) y = K (l β)) (u : hoCat.mk y ⟶ hoCat.mk (t (r β))),
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).map u = eqToHom (congrArg hoCat.mk k₁) ≫
          hoCat.homMk (Fb β) ≫ eqToHom (congrArg hoCat.mk (h₁ (r β)).symm) ∧
        (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).map u =
            eqToHom (congrArg hoCat.mk k₂) ≫
              hoCat.homMk (Gb β) ≫ eqToHom (congrArg hoCat.mk (h₂ (r β)).symm) ∧
          (hoCat.map (A.map foldMorphism)).map u = eqToHom (congrArg hoCat.mk k₃) ≫
              hoCat.homMk (Kb β) ≫ eqToHom (congrArg hoCat.mk (h₃ (r β)).symm)) :
    IsProductFamily A l r F G K Fm Gm Km Fb Gb Kb := by
  refine ⟨fun τ => hoCat.mk (t τ), fun τ => eqToIso (congrArg hoCat.mk (h₁ τ)),
    fun τ => eqToIso (congrArg hoCat.mk (h₂ τ)), fun τ => eqToIso (congrArg hoCat.mk (h₃ τ)),
    fun s => ?_, fun β => ?_⟩
  · obtain ⟨u, e₁, e₂, e₃⟩ := hm s
    exact ⟨u, (congrArg (· ≫ _) e₁).trans (eqToHom_comp_eqToIso _ _ _),
      (congrArg (· ≫ _) e₂).trans (eqToHom_comp_eqToIso _ _ _),
      (congrArg (· ≫ _) e₃).trans (eqToHom_comp_eqToIso _ _ _)⟩
  · obtain ⟨_, rfl, k₁, k₂, k₃, u, e₁, e₂, e₃⟩ := hb β
    have key {V : Type _} [Category V] {a b c : V} (p : a = b) (q : b = c) {d : V} (m : c ⟶ d) :
        (eqToIso (p.trans q)).hom ≫ m = eqToHom p ≫ (eqToIso q).hom ≫ m := by
      subst p q
      simp
    exact ⟨u, ((congrArg (· ≫ _) e₁).trans (eqToHom_comp_eqToIso _ _ _)).trans (key _ _ _),
      ((congrArg (· ≫ _) e₂).trans (eqToHom_comp_eqToIso _ _ _)).trans (key _ _ _),
      ((congrArg (· ≫ _) e₃).trans (eqToHom_comp_eqToIso _ _ _)).trans (key _ _ _)⟩

end Products

variable {Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{1, 1}}
    {o : CatCObj → (column Q (1 : ℕ)).obj (op ⦋0⦌)}
    {L : ∀ A B : CatCObj, (A ⟶ B) ⥤ Strings ![o A, o B]}
    {t : CatCProducts → (column Q (2 : ℕ)).obj (op ⦋0⦌)}

/-- The object over a finite pointed set given by a point. -/
def gammaPoint {m : SegalGamma} (x : (column Q m).obj (op ⦋0⦌)) : ((nerveGamma Q).obj m).Obj :=
  point (column Q m) x

/-- The class of a string over a finite pointed set. -/
def gammaClass {m : SegalGamma} {x y : (column Q m).obj (op ⦋0⦌)} (f : Strings ![x, y]) :
    hoCat.mk (gammaPoint x) ⟶ hoCat.mk (gammaPoint y) :=
  stringClass f

theorem objMap_gammaPoint {m : SegalGamma} (f : m ⟶ (1 : ℕ)) {x : (column Q m).obj (op ⦋0⦌)}
    {A : CatCObj} (h : (columnMap Q f _).obj x = o A) :
    objMap ((nerveGamma Q).map f) (gammaPoint x) = objLabel o A :=
  objMap_point _ h

theorem columnMap_swap {f g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)} (h : swapMorphism ≫ f = g)
    {x : (column Q (2 : ℕ)).obj (op ⦋0⦌)} {y : (column Q (1 : ℕ)).obj (op ⦋0⦌)}
    (hx : (columnMap Q g _).obj x = y) :
    (columnMap Q f _).obj ((columnMap Q swapMorphism _).obj x) = y := by
  subst h
  exact (congrArg (fun F => (F.app _).toFunctor.obj x)
    ((Functor.curry.obj Q).map_comp swapMorphism f).symm).trans hx

/-- The product with its factors exchanged. -/
abbrev exchanged (β : CatCExchanges) : CatCProducts :=
  ⟨β.1.2.1, β.1.1, β.1.2.2.1, β.2.1⟩

variable [Quiver.IsThin ((column Q (1 : ℕ)).obj (op ⦋0⦌))]

/-- The identity functor labels the identity 1-morphism. -/
theorem IsStringLabelling.homMk_oneLabel_id (h : IsStringLabelling Q o L t) (A : CatCObj) :
    hoCat.homMk (oneLabel L (𝟙 A)) = 𝟙 (hoCat.mk (objLabel o A)) := by
  obtain ⟨i⟩ := h.one_id A
  exact (homMk_edgesMap ((L A A).obj (𝟙 A))).trans (stringClass_eq_id _ i)

theorem map_gammaClass {m : SegalGamma} (f : m ⟶ (1 : ℕ)) {x y : (column Q m).obj (op ⦋0⦌)}
    {A B : CatCObj} (hx : (columnMap Q f _).obj x = o A) (hy : (columnMap Q f _).obj y = o B)
    {s : Strings ![x, y]} {F : A ⟶ B} (i : (columnMap Q f _).obj s.obj ≅ ((L A B).obj F).obj) :
    (hoCat.map ((nerveGamma Q).map f)).map (gammaClass s) =
      eqToHom (congrArg hoCat.mk (objMap_gammaPoint f hx)) ≫ hoCat.homMk (oneLabel L F) ≫
        eqToHom (congrArg hoCat.mk (objMap_gammaPoint f hy).symm) :=
  (map_stringClass _ hx hy i).trans (congrArg (eqToHom _ ≫ · ≫ eqToHom _) (homMk_edgesMap _).symm)

theorem IsStringLabelling.exists_hom (h : IsStringLabelling Q o L t) {τ τ' : CatCProducts}
    (s : CatCProductHom τ τ') :
    ∃ u : hoCat.mk (gammaPoint (t τ)) ⟶ hoCat.mk (gammaPoint (t τ')),
      (hoCat.map ((nerveGamma Q).map (SegalGamma.segalMorphism 2 0))).map u =
          eqToHom (congrArg hoCat.mk (objMap_gammaPoint _ (h.first τ))) ≫
            hoCat.homMk (oneLabel L s.1) ≫
              eqToHom (congrArg hoCat.mk (objMap_gammaPoint _ (h.first τ')).symm) ∧
        (hoCat.map ((nerveGamma Q).map (SegalGamma.segalMorphism 2 1))).map u =
            eqToHom (congrArg hoCat.mk (objMap_gammaPoint _ (h.second τ))) ≫
              hoCat.homMk (oneLabel L s.2.1) ≫
                eqToHom (congrArg hoCat.mk (objMap_gammaPoint _ (h.second τ')).symm) ∧
          (hoCat.map ((nerveGamma Q).map foldMorphism)).map u =
            eqToHom (congrArg hoCat.mk (objMap_gammaPoint _ (h.total τ))) ≫
              hoCat.homMk (oneLabel L s.2.2.1) ≫
                eqToHom (congrArg hoCat.mk (objMap_gammaPoint _ (h.total τ')).symm) :=
  (h.product τ τ').elim fun U h' => h'.elim fun a h' => h'.elim fun b h' => h'.elim fun c _ =>
    ⟨gammaClass (U s), map_gammaClass _ (h.first τ) (h.first τ') (a s),
      map_gammaClass _ (h.second τ) (h.second τ') (b s),
      map_gammaClass _ (h.total τ) (h.total τ') (c s)⟩

theorem IsStringLabelling.exists_exchange (h : IsStringLabelling Q o L t) (β : CatCExchanges) :
    ∃ (y : ((nerveGamma Q).obj (2 : ℕ)).Obj)
      (_ : objMap ((nerveGamma Q).map swapMorphism) (gammaPoint (t β.1)) = y)
      (k₁ : objMap ((nerveGamma Q).map (SegalGamma.segalMorphism 2 0)) y = objLabel o β.1.2.1)
      (k₂ : objMap ((nerveGamma Q).map (SegalGamma.segalMorphism 2 1)) y = objLabel o β.1.1)
      (k₃ : objMap ((nerveGamma Q).map foldMorphism) y = objLabel o β.1.2.2.1)
      (u : hoCat.mk y ⟶ hoCat.mk (gammaPoint (t (exchanged β)))),
      (hoCat.map ((nerveGamma Q).map (SegalGamma.segalMorphism 2 0))).map u =
          eqToHom (congrArg hoCat.mk k₁) ≫ hoCat.homMk (oneLabel L (𝟙 β.1.2.1)) ≫
            eqToHom (congrArg hoCat.mk (objMap_gammaPoint _ (h.first (exchanged β))).symm) ∧
        (hoCat.map ((nerveGamma Q).map (SegalGamma.segalMorphism 2 1))).map u =
            eqToHom (congrArg hoCat.mk k₂) ≫ hoCat.homMk (oneLabel L (𝟙 β.1.1)) ≫
              eqToHom (congrArg hoCat.mk (objMap_gammaPoint _ (h.second (exchanged β))).symm) ∧
          (hoCat.map ((nerveGamma Q).map foldMorphism)).map u =
            eqToHom (congrArg hoCat.mk k₃) ≫ hoCat.homMk (oneLabel L (𝟙 β.1.2.2.1)) ≫
              eqToHom (congrArg hoCat.mk (objMap_gammaPoint _ (h.total (exchanged β))).symm) :=
  have k₁ := columnMap_swap TensorCat.swapMorphism_comp_segalMorphism_zero (h.second β.1)
  have k₂ := columnMap_swap TensorCat.swapMorphism_comp_segalMorphism_one (h.first β.1)
  have k₃ := columnMap_swap TensorCat.swapMorphism_comp_foldMorphism (h.total β.1)
  (h.exchange β).elim fun e h' => h'.1.elim fun a => h'.2.1.elim fun b => h'.2.2.elim fun c =>
    ⟨gammaPoint ((columnMap Q swapMorphism _).obj (t β.1)), objMap_point _ rfl,
      objMap_gammaPoint _ k₁, objMap_gammaPoint _ k₂, objMap_gammaPoint _ k₃, gammaClass e,
      map_gammaClass _ k₁ (h.first _) a, map_gammaClass _ k₂ (h.second _) b,
      map_gammaClass _ k₃ (h.total _) c⟩

/-- The product of objects and 1-morphisms is that of the labels. -/
theorem IsStringLabelling.isProductFamily (h : IsStringLabelling Q o L t) :
    IsProductFamily (nerveGamma Q) (T := CatCProducts) (S := CatCProductHom) (B := CatCExchanges)
      (fun β => β.1) (fun β => ⟨β.1.2.1, β.1.1, β.1.2.2.1, β.2.1⟩)
      (fun τ => objLabel o τ.1) (fun τ => objLabel o τ.2.1) (fun τ => objLabel o τ.2.2.1)
      (fun s => oneLabel L s.1) (fun s => oneLabel L s.2.1) (fun s => oneLabel L s.2.2.1)
      (fun β => oneLabel L (𝟙 β.1.2.1)) (fun β => oneLabel L (𝟙 β.1.1))
      (fun β => oneLabel L (𝟙 β.1.2.2.1)) :=
  isProductFamily_of_eq (A := nerveGamma Q) (fun τ => gammaPoint (t τ))
    (fun τ => objMap_gammaPoint _ (h.first τ)) (fun τ => objMap_gammaPoint _ (h.second τ))
    (fun τ => objMap_gammaPoint _ (h.total τ)) h.exists_hom h.exists_exchange

end FurtherProofs.CatC
