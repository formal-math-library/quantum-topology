/-
Diagrams of chains of icons of normal strings of level diagrams over a simplicial set of places.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ChainCurry
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.LevelDiagram
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.StringDiagram

/-!
# The diagrams of strings of length one

A chain of icons of normal strings of level diagrams has a diagram over every simplicial set with a
map to the nerve of the places. For strings of length one it is the chain of the modifications of
the icons, between the diagrams of the two level diagrams.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.Points.stringDiagramOver`: the diagram of a chain of icons.
* `ComparisonTheorems.TCPresentation.Points.curry_obj`: its restriction to a vertex of the strings.
* `ComparisonTheorems.TCPresentation.Points.curry_stringDiagramOver`: the case of strings of length one.
-/

universe w u

noncomputable section

open CategoryTheory Bicategory Simplicial SSet Canon Published2.DuskinNerve
open MonoidalCategoryStruct (tensorObj)
open SSet.stdSimplex (obj₀Equiv)

namespace ComparisonTheorems.TCPresentation.Points

variable {k : Type w} [Field k] {m a b : ℕ} {K : SSet.{u}} (P : K ⟶ nerve (Place.{u} m a))

variable (b) in
/-- The map to the nerve of the places and the positions in a string. -/
def placeProd : tensorObj K Δ[b] ⟶ nerve (Fin (b + 1) × Place.{u} m a) where
  app n := ↾fun s => Functor.prod' (stdSimplex.objEquiv s.2).toOrderHom.monotone.functor
    (P.app n s.1)
  naturality n n' f := by
    ext s
    exact congrArg (Functor.prod'
      (stdSimplex.objEquiv (Δ[b].map f s.2)).toOrderHom.monotone.functor)
        (NatTrans.naturality_apply P f s.1)

/-- The morphism of places of an edge of the product. -/
theorem snd_homEquiv {p q : (tensorObj K Δ[b]) _⦋0⦌} (E : Edge p q) :
    (nerve.homEquiv (E.map (placeProd b P))).2 = placeHom P (fstEdge E) := by
  let F := CategoryTheory.Prod.snd (Fin (b + 1)) (Place.{u} m a)
  have key : ∀ {x y z t : Fin (b + 1) × Place.{u} m a} (h : x = y) (f : y ⟶ z) (h' : z = t),
      F.map (eqToHom h ≫ f ≫ eqToHom h') =
        eqToHom (congrArg Prod.snd h) ≫ f.2 ≫ eqToHom (congrArg Prod.snd h') := by
    rintro x _ z _ rfl f rfl
    simp [F]
  exact key _ _ _

section Strings

variable {L M O : LevelData k m (Fin (a + 1))}

/-- The 2-cells of equal composites are equal. -/
theorem arrowComp_heq {p q r : Place.{u} m a} {F F' : LevelHom L M}
    (hF : F = F') {G G' : LevelHom M O} (hG : G = G') {H H' : LevelHom L O} (hH : H = H')
    {c : F.comp G ≅ H} {c' : F'.comp G' ≅ H'} (hc : c ≍ c') {v v' : p ⟶ q} (hv : v = v')
    {w w' : q ⟶ r} (hw : w = w') {vw vw' : p ⟶ r} (e : v ≫ w = vw) (e' : v' ≫ w' = vw') :
    Place.arrowComp c e ≍ Place.arrowComp c' e' := by
  subst hF hG hH hc hv hw e e'
  rfl

/-- The comparison of a composite with an identity on the left. -/
theorem heq_idCompIso {F : LevelHom L L} (hF : LevelHom.id L = F) {G : LevelHom L M}
    (c : F.comp G ≅ G)
    (hc : ∀ (S : Fin m → Bool) {i j : Fin (a + 1)} (e : i ≤ j) (X : (L.collage S).Cell i j e),
      ((G.hom S).app i j e).map (LevelHom.Icon.cellApp (eqToIso hF).hom S e X) ≫
        LevelHom.Icon.cellApp c.hom S e X = 𝟙 (((G.hom S).app i j e).obj X)) :
    c ≍ LevelHom.idCompIso G := by
  subst hF
  refine heq_of_eq (Iso.ext (LevelHom.hom_ext_cell fun S i j e X => ?_))
  refine Eq.trans ?_ (hc S e X)
  exact ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)).symm

/-- The comparison of a composite with an identity on the right. -/
theorem heq_compIdIso {F : LevelHom M M} (hF : LevelHom.id M = F) {G : LevelHom L M}
    (c : G.comp F ≅ G)
    (hc : ∀ (S : Fin m → Bool) {i j : Fin (a + 1)} (e : i ≤ j) (X : (L.collage S).Cell i j e),
      LevelHom.Icon.cellApp (eqToIso hF).hom S e (((G.hom S).app i j e).obj X) ≫
        LevelHom.Icon.cellApp c.hom S e X = 𝟙 (((G.hom S).app i j e).obj X)) :
    c ≍ LevelHom.compIdIso G := by
  subst hF
  refine heq_of_eq (Iso.ext (LevelHom.hom_ext_cell fun S i j e X => ?_))
  exact (Category.id_comp _).symm.trans (hc S e X)

end Strings

variable {c : SimplexCategory} {V : Fin (b + 1) → LevelData k m (Fin (a + 1))}
  (X : Fin (c.len + 1) ⥤ LevelString V) (hX : ∀ i, IsNormal (X.obj i))

/-- The diagram of a chain of icons of normal strings over a simplicial set of places. -/
abbrev stringDiagramOver : Diagram (tensorObj K Δ[b]) (Chains (RexOp.{w} k) c) :=
  (stringDiagram X hX).comap (placeProd b P)

include hX in
/-- The edges from a vertex to itself of normal strings are identities, as are their icons. -/
theorem comp_edges_eq_const (β : Fin (b + 1)) :
    X ⋙ edges (le_refl β) = (Functor.const _).obj (LevelHom.id (V β)) := by
  refine CategoryTheory.Functor.ext (fun i => ((hX i) β).choose.symm) fun i j t => ?_
  obtain ⟨h, h'⟩ := app_le_refl_of_isNormal (hX i) (hX j) (X.map t) β
  exact h'.trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm

/-- The comparisons of a normal string with an edge from a vertex to itself first. -/
theorem compIso_refl_left {x : LevelString V} (hx : IsNormal x) {β γ : Fin (b + 1)} (h : β ≤ γ) :
    x.compIso (le_refl β) h ≍ LevelHom.idCompIso (x.map h) := by
  obtain ⟨e, e'⟩ := hx β
  exact heq_idCompIso e _ fun S _ _ h' X => e' ▸ x.id_comp h S h' X

/-- The comparisons of a normal string with an edge from a vertex to itself last. -/
theorem compIso_refl_right {x : LevelString V} (hx : IsNormal x) {β γ : Fin (b + 1)} (h : β ≤ γ) :
    x.compIso h (le_refl γ) ≍ LevelHom.compIdIso (x.map h) := by
  obtain ⟨e, e'⟩ := hx γ
  exact heq_compIdIso e _ fun S _ _ h' X => e' ▸ x.comp_id h S h' X

/-- A constant functor followed by a functor is constant. -/
theorem const_comp_eq {J C D : Type*} [Category J] [Category C] [Category D] (A : C) (F : C ⥤ D) :
    (Functor.const J).obj A ⋙ F = (Functor.const J).obj (F.obj A) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (F.map_id A)

include hX in
/-- The 1-cells of a chain of icons of normal strings at an edge from a vertex to itself are
constant. -/
theorem chainArrow_refl (β : Fin (b + 1)) {p q : Place.{u} m a} {f f' : p ⟶ q} (hf : f = f') :
    chainArrow X (le_refl β) f =
      (Functor.const _).obj (Place.arrow (LevelHom.id (V β)) f') := by
  subst hf
  exact (congrArg (· ⋙ Place.arrows f) (comp_edges_eq_const X hX β)).trans (const_comp_eq _ _)

/-- The 1-cells of the diagram of a chain of icons of normal strings at an edge from a vertex to
itself. -/
theorem map_prodEdge_id (β : Fin (b + 1)) {x y : K _⦋0⦌} (e : Edge x y) :
    (stringDiagramOver P X hX).map (prodEdge e (.id (obj₀Equiv.symm β))) =
      (Functor.const _).obj (Place.arrow (LevelHom.id (V β)) (placeHom P e)) :=
  chainArrow_refl X hX β (snd_homEquiv P (prodEdge e (.id (obj₀Equiv.symm β))))

/-- The 2-cells of composites of a chain of icons at a place of the chain. -/
theorem chainComp_app {β γ δ : Fin (b + 1)} (h : β ≤ γ) (h' : γ ≤ δ) {p q r : Place.{u} m a}
    {f : p ⟶ q} {g : q ⟶ r} {fg : p ⟶ r} (e : f ≫ g = fg) (i : Fin (c.len + 1)) :
    (chainComp X h h' e).app i = Place.arrowComp ((X.obj i).compIso h h') e :=
  Iso.ext rfl

/-- The 2-cells of the diagram of a chain of icons of normal strings at an edge from a vertex to
itself. -/
theorem comp_prodTriangle_id (β : Fin (b + 1)) {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z}
    {g : Edge x z} (t : Edge.CompStruct e f g) (i : Fin (c.len + 1)) :
    ((stringDiagramOver P X hX).comp (prodTriangle t (.idComp (.id (obj₀Equiv.symm β))))).app i ≍
      Place.arrowComp (LevelHom.idCompIso (LevelHom.id (V β))) (placeHom_comp P t) := by
  obtain ⟨h, h'⟩ := hX i β
  refine (heq_of_eq (chainComp_app X (le_refl β) (le_refl β) _ i)).trans ?_
  refine arrowComp_heq h.symm h.symm h.symm ?_
    (snd_homEquiv P (prodEdge e (.id (obj₀Equiv.symm β))))
    (snd_homEquiv P (prodEdge f (.id (obj₀Equiv.symm β)))) _ _
  refine (compIso_refl_left (hX i) (le_refl β)).trans ?_
  rw [← h]

/-- The diagram of strings at a vertex. -/
theorem curry_obj (β : Fin (b + 1)) : Curry.obj (stringDiagramOver P X hX) (obj₀Equiv.symm β) =
    Chains.constObj c (levelDiagram P (V β)) := by
  refine congrArg Diagrams.mk (Diagram.ext_heq (fun x => rfl)
    (fun e => heq_of_eq (map_prodEdge_id P X hX β e)) fun {x y z e f g} t => ?_)
  exact Chains.comp_heq_of_app rfl rfl rfl (heq_of_eq (map_prodEdge_id P X hX β e))
    (heq_of_eq (map_prodEdge_id P X hX β f)) (heq_of_eq (map_prodEdge_id P X hX β g))
      fun i => comp_prodTriangle_id P X hX β t i

/-- The 1-cells of the diagram of a chain of icons of normal strings at the edges of a string. -/
theorem map_id_prodEdge {β γ : Fin (b + 1)} (h : β ≤ γ) (x : K _⦋0⦌) :
    (stringDiagramOver P X hX).map (prodEdge (.id x) (stdEdge h)) =
      (X ⋙ edges h) ⋙ Place.arrows (𝟙 (placeAt P x)) :=
  congrArg (chainArrow X h)
    ((snd_homEquiv P (prodEdge (.id x) (stdEdge h))).trans (placeHom_id P x))

/-- The 2-cells of the diagram of a chain of icons of normal strings at an edge of the places and an
edge of the strings. -/
theorem comp_compId_idComp_heq {β γ : Fin (b + 1)} (h : β ≤ γ) {x y : K _⦋0⦌} (e : Edge x y)
    (i : Fin (c.len + 1)) :
    ((stringDiagramOver P X hX).comp (prodTriangle (.compId e) (.idComp (stdEdge h)))).app i ≍
      Place.arrowComp (LevelHom.idCompIso ((X.obj i).map h)) (Category.comp_id (placeHom P e)) := by
  obtain ⟨h', -⟩ := hX i β
  refine (heq_of_eq (chainComp_app X (le_refl β) h _ i)).trans ?_
  exact arrowComp_heq h'.symm rfl rfl (compIso_refl_left (hX i) h)
    (snd_homEquiv P (prodEdge e (.id (obj₀Equiv.symm β))))
    ((snd_homEquiv P (prodEdge (.id y) (stdEdge h))).trans (placeHom_id P y)) _ _

/-- The 2-cells of the diagram of a chain of icons of normal strings at an edge of the strings and
an edge of the places. -/
theorem comp_idComp_compId_heq {β γ : Fin (b + 1)} (h : β ≤ γ) {x y : K _⦋0⦌} (e : Edge x y)
    (i : Fin (c.len + 1)) :
    ((stringDiagramOver P X hX).comp (prodTriangle (.idComp e) (.compId (stdEdge h)))).app i ≍
      Place.arrowComp (LevelHom.compIdIso ((X.obj i).map h)) (Category.id_comp (placeHom P e)) := by
  obtain ⟨h', -⟩ := hX i γ
  refine (heq_of_eq (chainComp_app X h (le_refl γ) _ i)).trans ?_
  exact arrowComp_heq rfl h'.symm rfl (compIso_refl_right (hX i) h)
    ((snd_homEquiv P (prodEdge (.id x) (stdEdge h))).trans (placeHom_id P x))
    (snd_homEquiv P (prodEdge e (.id (obj₀Equiv.symm γ)))) _ _

/-- The diagram of a chain of icons of normal strings of length one is the chain of their
modifications. -/
theorem curry_stringDiagramOver {V : Fin 2 → LevelData k m (Fin (a + 1))}
    (X : Fin (c.len + 1) ⥤ LevelString V) (hX : ∀ i, IsNormal (X.obj i)) :
    curry (stringDiagramOver P X hX) =
      arrowDiagram (Chains.ofChain (X ⋙ edges zero_le_one ⋙ levelTrans P (V 0) (V 1))) :=
  Chains.curry_eq_ofChain (X ⋙ edges zero_le_one ⋙ levelTrans P (V 0) (V 1)) (fun _ _ => rfl)
    (curry_obj P X hX 0) (curry_obj P X hX 1)
    (fun x => heq_of_eq (map_id_prodEdge P X hX zero_le_one x))
    (fun e i => heq_of_eq (congrArg (fun f => (chainArrow X zero_le_one f).obj i)
      (snd_homEquiv P (prodEdge e (stdEdge zero_le_one)))))
    (fun e i => comp_compId_idComp_heq P X hX zero_le_one e i)
    fun e i => comp_idComp_compId_heq P X hX zero_le_one e i

end ComparisonTheorems.TCPresentation.Points
