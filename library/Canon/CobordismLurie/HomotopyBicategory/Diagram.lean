import Canon.CobordismLurie.FirstHoCat
import Canon.CobordismLurie.SegalDiagram
import Canon.CobordismLurie.SimplexSpace
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.Spine
import Canon.Lemmas.HigherCat.HoCatSegalFunctor

/-!
# Hom categories of the homotopy bicategory and their horizontal composition

For an n-fold Segal space `X`, `n ≥ 2`, a tuple of objects gives the category of objects and path
components of arrows of the space of simplices over it. These categories form a diagram over
labelled simplices whose spine functors are equivalences; inverting them at the 2-simplices gives
horizontal composition.

## Main definitions and results

* `CobordismLurie.FirstHoCat.map φ`: the functor of homotopy categories of a map.
* `CobordismLurie.simplexDiagram hX`: the diagram of categories with horizontal composition.
* `CobordismLurie.DiagramWithComposition O`: Segal diagrams with composition functors.
* `CobordismLurie.isSegalDiagram_simplexDiagram`: its spine functors are equivalences.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace Limits

namespace CobordismLurie

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}

/-- The first direction of an (n+1)-fold Segal space is a Segal space. -/
theorem isSegalSpace_zeroSlice {Y : NUpleSimplicialSpace.{u} (n + 1)} (h : IsNFoldSegal Y) :
    IsSegalSpace Y.zeroSlice := by
  rw [← slice_first_eq_zeroSlice]
  exact h.1 0 _

/-- The first direction of a space of simplices over given objects is a Segal space. -/
theorem isSegalSpace_simplexSpace (hX : IsNFoldSegal X) {N : ℕ} (v : Fin (N + 1) → X.Obj) :
    IsSegalSpace (simplexSpace X v).zeroSlice :=
  isSegalSpace_zeroSlice (isNFoldSegal_simplexSpace hX v)

namespace FirstHoCat

variable {m : ℕ} {Y Y' Y'' : NUpleSimplicialSpace.{u} (m + 1)} {h : IsSegalSpace Y.zeroSlice}
  {h' : IsSegalSpace Y'.zeroSlice} {h'' : IsSegalSpace Y''.zeroSlice}

/-- The functor of a map of (n+1)-uple simplicial spaces. -/
noncomputable def map (φ : Y ⟶ Y') : FirstHoCat Y h ⥤ FirstHoCat Y' h' where
  obj a := ⟨objMap φ a.obj⟩
  map {a b} u := SSet.mapπ₀ (arrowMap φ a.obj b.obj) u
  map_id a := by
    rw [id_eq, id_eq]
    exact (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk (objMap_homSpaceMap_idHom φ a.obj))
  map_comp {a b c} u v := (comp_eq (h := h') (a := ⟨objMap φ a.obj⟩) (b := ⟨objMap φ b.obj⟩)
    (c := ⟨objMap φ c.obj⟩) (isComposite_arrowMap φ (isComposite_comp u v))).symm

/-- The functor of the identity is the identity. -/
theorem map_id : map (h := h) (h' := h) (𝟙 Y) = 𝟭 (FirstHoCat Y h) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun a b u => heq_of_eq ?_
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective u
  exact (SSet.mapπ₀_mk _ _).trans (congrArg (fun f => SSet.π₀.mk (objMap f p))
    (homSpaceMap_id Y a.obj b.obj))

/-- The functor of a composite is the composite. -/
theorem map_comp (φ : Y ⟶ Y') (ψ : Y' ⟶ Y'') :
    map (h := h) (h' := h'') (φ ≫ ψ) = map (h := h) (h' := h') φ ⋙ map (h' := h'') ψ := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun a b u => heq_of_eq ?_
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective u
  refine (SSet.mapπ₀_mk _ _).trans ?_
  refine Eq.trans ?_ ((congrArg (SSet.mapπ₀ _) (SSet.mapπ₀_mk _ _)).trans
    (SSet.mapπ₀_mk _ _)).symm
  exact congrArg (fun f => SSet.π₀.mk (objMap f p)) (homSpaceMap_comp φ ψ a.obj b.obj)

end FirstHoCat

/-- The functor of homotopy categories of the spaces of simplices over given objects. A map of
labelled simplices acts by the operator of the first direction. -/
noncomputable def simplexFunctor (hX : IsNFoldSegal X) :
    (LabelledSimplex X.Obj)ᵒᵖ ⥤ Cat.{u, u} where
  obj s := Cat.of (FirstHoCat (simplexSpace X s.unop.vert)
    (isSegalSpace_simplexSpace hX s.unop.vert))
  map f := (FirstHoCat.map (simplexMap X f.unop)).toCatHom
  map_id s := by
    rw [show simplexMap X (𝟙 s : s ⟶ s).unop = 𝟙 (simplexSpace X s.unop.vert) from
      simplexMap_id X s.unop, FirstHoCat.map_id]
    rfl
  map_comp f g := by
    rw [show simplexMap X (f ≫ g).unop = simplexMap X f.unop ≫ simplexMap X g.unop from
      simplexMap_comp X g.unop f.unop,
      FirstHoCat.map_comp (h' := isSegalSpace_simplexSpace hX _)]
    rfl

/-- Objects in one path component are isomorphic. -/
theorem FirstHoCat.nonempty_iso_of_π₀_eq {Y : NUpleSimplicialSpace.{u} (n + 1)}
    {h : IsSegalSpace Y.zeroSlice} {a b : FirstHoCat Y h}
    [SSet.KanComplex (Y.obj (op (zeroIndex (n + 1))))]
    (e : (SSet.π₀.mk a.obj : SSet.π₀ (Y.obj (op (zeroIndex (n + 1))))) = SSet.π₀.mk b.obj) :
    Nonempty (a ≅ b) := by
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ e
  obtain ⟨f, g, t, t', h1, h2, h3, h4, h5, ⟨e'⟩⟩ := exists_inverse_arrows_of_edge Y.zeroSlice
    (γ.map (Y.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op))
  refine ⟨⟨SSet.π₀.mk f, SSet.π₀.mk g, ?_, ?_⟩⟩
  · exact FirstHoCat.comp_eq (a := a) (b := b) (c := a)
      ⟨t, congrArg SSet.π₀.mk h1, congrArg SSet.π₀.mk h2, congrArg SSet.π₀.mk h3⟩
  · exact FirstHoCat.comp_eq (a := b) (b := a) (c := b)
      ⟨t', congrArg SSet.π₀.mk h4, congrArg SSet.π₀.mk h5, SSet.π₀.sound e'⟩

/-- The spine functors of the diagram are equivalences. -/
theorem isSegalDiagram_simplexFunctor (hX : IsNFoldSegal X) :
    IsSegalDiagram (simplexFunctor hX) := by
  intro s
  let γ : ∀ i : Fin s.len, simplexSpace X s.vert ⟶
      simplexSpace X (LabelledSimplex.pair (s.vert i.castSucc) (s.vert i.succ)).vert :=
    fun i => simplexMap X (s.spineEdge i)
  have kA : ∀ {N : ℕ} (v : Fin (N + 1) → X.Obj) K, SSet.KanComplex ((simplexSpace X v).obj K) :=
    fun v K => kanComplex_simplexSpace hX v K
  have hbij : ∀ x y : (simplexSpace X s.vert).Obj, Function.Bijective
      fun (c : SSet.π₀ (((simplexSpace X s.vert).homSpace x y).obj (op (zeroIndex n)))) i =>
        SSet.mapπ₀ ((homSpaceMap (γ i) x y).app (op (zeroIndex n))) c := fun x y =>
    bijective_π₀_of_pi_lift _ (isWeakEquivalence_pi_lift_homSpaceMapOfEq_app γ (fun _ => rfl)
      (fun _ => rfl) (kA s.vert) (fun i => kA _) (isWeakEquivalence_spine hX s.len s.vert) _)
  refine { faithful := ⟨fun {p q} g₁ g₂ hg => ?_⟩, full := ⟨fun {p q} φ => ?_⟩,
           essSurj := ⟨fun v => ?_⟩ }
  · exact (hbij p.obj q.obj).1 (funext fun i => congrFun hg i)
  · obtain ⟨c, hc⟩ := (hbij p.obj q.obj).2 φ
    exact ⟨c, funext fun i => congrFun hc i⟩
  · obtain ⟨c, hc⟩ := (bijective_π₀_of_pi_lift (fun i => (γ i).app (op (zeroIndex (n + 1))))
      (isWeakEquivalence_spine hX s.len s.vert _)).2 fun i => SSet.π₀.mk (v i).obj
    obtain ⟨W, rfl⟩ := SSet.π₀.mk_surjective c
    refine ⟨⟨W⟩, ⟨Pi.isoMk fun i => Classical.choice ?_⟩⟩
    have := kA (LabelledSimplex.pair (s.vert i.castSucc) (s.vert i.succ)).vert
      (op (zeroIndex (n + 1)))
    exact FirstHoCat.nonempty_iso_of_π₀_eq ((SSet.mapπ₀_mk _ _).symm.trans (congrFun hc i))

open LabelledSimplex

/-- Diagrams of categories over labelled simplices with the Segal condition and a composition
functor at every three labels. -/
abbrev DiagramWithComposition (O : Type u) : Type (u + 1) :=
  Σ P : {P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{u, u} // IsSegalDiagram P},
    ∀ a b c : O, level P.1 (pair a b) × level P.1 (pair b c) ⥤ level P.1 (pair a c)

namespace DiagramWithComposition

/-- The diagram of categories. -/
abbrev toFunctor {O : Type u} (S : DiagramWithComposition O) :
    (LabelledSimplex O)ᵒᵖ ⥤ Cat.{u, u} :=
  S.1.1

/-- The composition functor at three labels. -/
abbrev comp {O : Type u} (S : DiagramWithComposition O) (a b c : O) :
    level S.toFunctor (pair a b) × level S.toFunctor (pair b c) ⥤
      level S.toFunctor (pair a c) :=
  S.2 a b c

end DiagramWithComposition

/-- The homotopy bicategory h₂ of an n-fold Segal space in Tamsamani's form: a diagram of
categories over simplices with labels in the objects, with the Segal condition, together with the
horizontal composition that this condition induces. For objects `x₀, …, x_N` the category is the
homotopy category h₁ of the homotopy fibre of `X_{N, •}` over them: its objects are the objects of
that fibre and its morphisms the path components of the spaces of arrows between them. For two
objects this is h₁ of the mapping object `X.homSpace`, the category of 1-morphisms of the homotopy
2-category, and for three h₁ of the witnesses `X.compSpace`. A map of labelled simplices acts by
the operator of the first direction. The composition of `a`, `b`, `c` inverts the restriction of
the witnesses to their two short sides, an equivalence by the Segal condition, and takes the long
side. The identities are the images of the degeneracies, the associators compare the readings of
the 3-simplices and the coherence laws come from the 4-simplices; they make the bicategory
`IsSegalDiagram.bicategory`. In a complete `X` two 2-morphisms are equal exactly when an invertible
3-morphism joins them. For other `X` this is h₂ of the 2-fold Segal space `X_{•, •, 0, …, 0}`, in
which two such 2-morphisms can differ.

See more: calaque-scheimbauer-infinity-n-cobordisms p.14
See more: calaque-scheimbauer-infinity-n-cobordisms p.5
See more: lurie-classification-tft-cobordism-hypothesis p.30
Convention: h₂ in Tamsamani's form: a Segal diagram, units its degeneracies, associators and coherence its higher simplices; composition fixes the middle object and one chosen quasi-inverse, `(f, g)` is `f` then `g`; morphisms are path components, in a complete X the isomorphism classes. -/
noncomputable def simplexDiagram (hX : IsNFoldSegal X) : DiagramWithComposition X.Obj :=
  ⟨⟨simplexFunctor hX, isSegalDiagram_simplexFunctor hX⟩,
    (isSegalDiagram_simplexFunctor hX).compFunctor⟩

/-- The spine functors of the diagram are equivalences. -/
theorem isSegalDiagram_simplexDiagram (hX : IsNFoldSegal X) :
    IsSegalDiagram (simplexDiagram hX).toFunctor :=
  (simplexDiagram hX).1.2

end CobordismLurie
