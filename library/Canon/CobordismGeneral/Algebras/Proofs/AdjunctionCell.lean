import Canon.CobordismGeneral.Algebras.Proofs.Pulls
import Canon.HigherCat.Gamma.Witnesses.IsoNerveArrow
import Canon.Lemmas.HigherCat.AdjunctionUnit

/-!
# Adjunction cells in the levelwise classification diagram of a simplicial category

A simplicial category `G` gives a bisimplicial space whose level `a` is the classification
diagram of `G ⦋a⦌`. An object `W` of `G ⦋4⦌` is a chain of four 1-morphisms with its composites,
and morphisms between its triangles are pairs of 2-morphisms with their horizontal composite.
Six such morphisms that satisfy, as morphisms of categories, the conditions of an adjunction
make the point of `W` an adjunction cell of the bisimplicial space.

## Main definitions and results

* `CobordismGeneral.Algebras.ChainAdjunction`: the six morphisms on an object of `G ⦋4⦌`.
* `CobordismGeneral.Algebras.ChainAdjunction.isAdjunctionCell`: the adjunction cell.
* `CobordismGeneral.Algebras.ChainAdjunction.isAdjointPair`: the adjoint pair that it presents.
-/

universe v u

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismGeneral.Algebras

variable (G : SimplexCategoryᵒᵖ ⥤ Cat.{v, u})

/-- The bisimplicial space of a simplicial category: at level `a` the classification diagram of
the category of that level. -/
abbrev levelNerves : SimplicialObject (SimplicialObject SSet.{max u v}) :=
  G ⋙ isoNerveFunctor

/-- The 1-morphism of a chain from the vertex `a` to the vertex `b`. -/
abbrev chainEdge {n : ℕ} (W : G.obj (op ⦋n⦌)) (a b : Fin (n + 1)) : G.obj (op ⦋1⦌) :=
  (chainPull G (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left)).obj W

/-- The triangle of a chain on the vertices `a`, `b`, `c`. -/
abbrev chainTriangle {n : ℕ} (W : G.obj (op ⦋n⦌)) (a b c : Fin (n + 1)) : G.obj (op ⦋2⦌) :=
  (chainPull G (SimplexCategory.mkOfLeComp a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left le_sup_left)).obj W

/-- The vertices of the triangle on three vertices. -/
theorem triangle_vertex (a b c : Fin 5) (y : Fin 3) :
    (SimplexCategory.mkOfLeComp (n := 4) a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left
      le_sup_left).toOrderHom y = ![a, a ⊔ b, a ⊔ b ⊔ c] y := by
  fin_cases y <;> rfl

/-- The vertices of the edge on two vertices. -/
theorem edge_vertex (a b : Fin 5) (y : Fin 2) :
    (SimplexCategory.mkOfLe (n := 4) a (a ⊔ b) le_sup_left).toOrderHom y = ![a, a ⊔ b] y := by
  fin_cases y <;> rfl

/-- Two faces of triangles of a chain on the same vertices are equal. -/
theorem face_eq_face (W : G.obj (op ⦋4⦌)) (i j : Fin 3) (a b c a' b' c' : Fin 5)
    (h : ∀ x : Fin 2, ![a, a ⊔ b, a ⊔ b ⊔ c] (i.succAbove x) =
      ![a', a' ⊔ b', a' ⊔ b' ⊔ c'] (j.succAbove x)) :
    (chainPull G (SimplexCategory.δ i)).obj (chainTriangle G W a b c) =
      (chainPull G (SimplexCategory.δ j)).obj (chainTriangle G W a' b' c') := by
  rw [chainPull_obj_obj, chainPull_obj_obj]
  refine congrArg (fun θ : ⦋1⦌ ⟶ ⦋4⦌ => (chainPull G θ).obj W) ?_
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
  exact (triangle_vertex _ _ _ _).trans ((h x).trans (triangle_vertex _ _ _ _).symm)

/-- A face of a triangle of a chain is the edge on its two vertices. -/
theorem face_eq_edge (W : G.obj (op ⦋4⦌)) (i : Fin 3) (a b c p q : Fin 5)
    (h : ∀ x : Fin 2, ![a, a ⊔ b, a ⊔ b ⊔ c] (i.succAbove x) = ![p, p ⊔ q] x) :
    (chainPull G (SimplexCategory.δ i)).obj (chainTriangle G W a b c) = chainEdge G W p q := by
  rw [chainPull_obj_obj]
  refine congrArg (fun θ : ⦋1⦌ ⟶ ⦋4⦌ => (chainPull G θ).obj W) ?_
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
  exact (triangle_vertex _ _ _ _).trans ((h x).trans (edge_vertex _ _ _).symm)

/-- The degenerate 1-morphism at the image in `⦋0⦌` of the long side of the last face of a
triangle is the first side of the triangle when that side is degenerate. -/
theorem degenerate_eq_face (W : G.obj (op ⦋4⦌)) (a b c : Fin 5) (i : Fin 3)
    (p q r : Fin 5) (h : ∀ x : Fin 2, ![p, p ⊔ q, p ⊔ q ⊔ r] (i.succAbove x) = a ⊔ b) :
    (chainPull G (SimplexCategory.σ (0 : Fin 1))).obj
        ((chainPull G (SimplexCategory.δ (1 : Fin 2))).obj
          ((chainPull G (SimplexCategory.δ (0 : Fin 3))).obj (chainTriangle G W a b c))) =
      (chainPull G (SimplexCategory.δ i)).obj (chainTriangle G W p q r) := by
  rw [chainPull_obj_obj, chainPull_obj_obj, chainPull_obj_obj, chainPull_obj_obj]
  refine congrArg (fun θ : ⦋1⦌ ⟶ ⦋4⦌ => (chainPull G θ).obj W) ?_
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
  refine Eq.trans ?_ ((h x).symm.trans (triangle_vertex _ _ _ _).symm)
  fin_cases x <;> rfl

/-- The six morphisms of an adjunction on a chain of four 1-morphisms `r'`, `l`, `r`, `l'`: an
identification `T` of the pairs `r', l` and `r, l'`, and the whiskerings `A`, `B`, `C`, `D` of
the copy of the unit, of the copy of the counit, of the unit and of the counit, the two composites
of the triangle identities being identities up to the identifications of equal objects. -/
structure ChainAdjunction (W : G.obj (op ⦋4⦌)) where
  /-- The identification of the two pairs. -/
  T : chainTriangle G W 0 1 2 ≅ chainTriangle G W 2 3 4
  /-- The whiskered copy of the unit. -/
  A : chainTriangle G W 3 3 4 ⟶ chainTriangle G W 1 3 4
  /-- The whiskered copy of the counit. -/
  B : chainTriangle G W 1 2 4 ⟶ chainTriangle G W 1 2 2
  /-- The whiskered unit. -/
  C : chainTriangle G W 0 1 1 ⟶ chainTriangle G W 0 1 3
  /-- The whiskered counit. -/
  D : chainTriangle G W 0 2 3 ⟶ chainTriangle G W 2 2 3
  face_A : (chainPull G (SimplexCategory.δ 0)).map A =
    eqToHom (face_eq_face G W 0 0 3 3 4 1 3 4 (by decide))
  face_B : (chainPull G (SimplexCategory.δ 2)).map B =
    eqToHom (face_eq_face G W 2 2 1 2 4 1 2 2 (by decide))
  face_C : (chainPull G (SimplexCategory.δ 2)).map C =
    eqToHom (face_eq_face G W 2 2 0 1 1 0 1 3 (by decide))
  face_D : (chainPull G (SimplexCategory.δ 0)).map D =
    eqToHom (face_eq_face G W 0 0 0 2 3 2 2 3 (by decide))
  unit_copy : (chainPull G (SimplexCategory.σ (0 : Fin 1))).map
        ((chainPull G (SimplexCategory.δ (1 : Fin 2))).map
          ((chainPull G (SimplexCategory.δ (0 : Fin 3))).map T.inv)) ≫
      eqToHom (degenerate_eq_face G W 0 1 2 0 0 1 1 (by decide)) ≫
      (chainPull G (SimplexCategory.δ 0)).map C =
    eqToHom (degenerate_eq_face G W 2 3 4 2 3 3 4 (by decide)) ≫
      (chainPull G (SimplexCategory.δ 2)).map A ≫
      eqToHom (face_eq_face G W 2 0 1 3 4 0 1 3 (by decide))
  counit_copy : (chainPull G (SimplexCategory.δ 1)).map T.inv ≫
      eqToHom (face_eq_face G W 1 2 0 1 2 0 2 3 (by decide)) ≫
      (chainPull G (SimplexCategory.δ 2)).map D =
    eqToHom (face_eq_face G W 1 0 2 3 4 1 2 4 (by decide)) ≫
      (chainPull G (SimplexCategory.δ 0)).map B ≫
      eqToHom (face_eq_face G W 0 2 1 2 2 2 2 3 (by decide))
  left_triangle : (chainPull G (SimplexCategory.δ 0)).map T.hom ≫
      eqToHom (face_eq_face G W 0 1 2 3 4 3 3 4 (by decide)) ≫
      (chainPull G (SimplexCategory.δ 1)).map A ≫
      eqToHom (face_eq_face G W 1 1 1 3 4 1 2 4 (by decide)) ≫
      (chainPull G (SimplexCategory.δ 1)).map B =
    eqToHom (face_eq_face G W 0 1 0 1 2 1 2 2 (by decide))
  right_triangle : (chainPull G (SimplexCategory.δ 1)).map C ≫
      eqToHom (face_eq_face G W 1 1 0 1 3 0 2 3 (by decide)) ≫
      (chainPull G (SimplexCategory.δ 1)).map D ≫
      eqToHom (face_eq_face G W 1 2 2 2 3 2 3 4 (by decide)) ≫
      (chainPull G (SimplexCategory.δ 2)).map T.inv =
    eqToHom (face_eq_face G W 1 2 0 1 1 0 1 2 (by decide))

variable {G}

/-- An identification of equal objects before or after does not change the arrow. -/
theorem isoNerveArrow_eqToHom {C : Type u} [Category.{v} C] {a a' b b' : C} (p : a' = a)
    (q : b = b') (f : a ⟶ b) :
    isoNerveArrow (eqToHom p ≫ f ≫ eqToHom q) = isoNerveArrow f := by
  subst p q
  simp

/-- Arrows of morphisms that meet at equal objects compose. -/
theorem isComposite_isoNerveArrow_eqToHom {C : Type u} [Category.{v} C] {a b b' c : C}
    (f : a ⟶ b) (h : b = b') (g : b' ⟶ c) :
    HoArrow.IsComposite (isoNerveArrow f) (isoNerveArrow g)
      (isoNerveArrow (f ≫ eqToHom h ≫ g)) := by
  subst h
  simpa using isComposite_isoNerveArrow f g

/-- The arrow of an identification of equal objects is an identity. -/
theorem isoNerveArrow_eqToHom_eq_id {C : Type u} [Category.{v} C] {a b c : C} (p : a = b)
    (q : a = c) : isoNerveArrow (eqToHom p) = HoArrow.id (isoNervePoint c) := by
  subst p q
  exact (isoNerveArrow_id a).symm

/-- The arrows of an isomorphism and of its inverse compose to an identity. -/
theorem isComposite_isoNerveArrow_inv {C : Type u} [Category.{v} C] {a b : C} (e : a ≅ b) :
    HoArrow.IsComposite (isoNerveArrow e.hom) (isoNerveArrow e.inv)
      (HoArrow.id (isoNerveArrow e.hom).src) := by
  have h := isComposite_isoNerveArrow e.hom e.inv
  rw [e.hom_inv_id, ← isoNerveArrow_id] at h
  exact (congrArg (fun x => HoArrow.IsComposite (isoNerveArrow e.hom)
    (isoNerveArrow e.inv) (HoArrow.id x)) (isoNerveArrow_src e.hom)).mpr h

/-- An operator acts on the points of chains by restriction. -/
theorem map_isoNervePoint {a b : ℕ} (θ : ⦋b⦌ ⟶ ⦋a⦌) (W : G.obj (op ⦋a⦌)) :
    (((levelNerves G).map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌) (isoNervePoint W) =
      isoNervePoint ((chainPull G θ).obj W) :=
  isoNerveMap_app_isoNervePoint _ W

/-- An operator acts on the arrows of morphisms of chains by restriction. -/
theorem map_isoNerveArrow {a b : ℕ} (θ : ⦋b⦌ ⟶ ⦋a⦌) {W W' : G.obj (op ⦋a⦌)} (f : W ⟶ W') :
    HoArrow.map ((levelNerves G).map θ.op) (isoNerveArrow f) =
      isoNerveArrow ((chainPull G θ).map f) :=
  map_isoNerveMap_isoNerveArrow _ f

namespace ChainAdjunction

variable {W : G.obj (op ⦋4⦌)}

/-- **The adjunction cell of six morphisms of chains.** -/
theorem isAdjunctionCell (d : ChainAdjunction G W) :
    AdmitsAdjoints.IsAdjunctionCell (levelNerves G) (isoNervePoint W) := by
  have hedge : ∀ a b : Fin 5, edgeOf (levelNerves G) (isoNervePoint W) a b =
      isoNervePoint (chainEdge G W a b) := fun a b => map_isoNervePoint _ W
  have htri : ∀ a b c : Fin 5, triangleOf (levelNerves G) (isoNervePoint W) a b c =
      isoNervePoint (chainTriangle G W a b c) := fun a b c => map_isoNervePoint _ W
  have hface : ∀ (i : Fin 3) {X X' : G.obj (op ⦋2⦌)} (f : X ⟶ X'),
      HoArrow.map ((levelNerves G).δ i) (isoNerveArrow f) =
        isoNerveArrow ((chainPull G (SimplexCategory.δ i)).map f) :=
    fun i _ _ f => map_isoNerveArrow _ f
  have hid : ∀ {X X' : G.obj (op ⦋1⦌)} (a b : Fin 5) (p : X = X') (_ : X = chainEdge G W a b),
      isoNerveArrow (eqToHom p) = HoArrow.id (edgeOf (levelNerves G) (isoNervePoint W) a b) :=
    fun a b p q => (isoNerveArrow_eqToHom_eq_id p q).trans (congrArg HoArrow.id (hedge a b).symm)
  refine (unitCounitCell_iff_adjunctionArrows (Y := levelNerves G) (isoNervePoint W)).2
    ⟨isoNerveArrow d.A, isoNerveArrow d.B, isoNerveArrow d.C, isoNerveArrow d.D,
      isoNerveArrow d.T.hom, isoNerveArrow d.T.inv, ?_⟩
  refine ⟨(isoNerveArrow_src _).trans (htri 3 3 4).symm,
    (isoNerveArrow_tgt _).trans (htri 1 3 4).symm, (isoNerveArrow_src _).trans (htri 1 2 4).symm,
    (isoNerveArrow_tgt _).trans (htri 1 2 2).symm, (isoNerveArrow_src _).trans (htri 0 1 1).symm,
    (isoNerveArrow_tgt _).trans (htri 0 1 3).symm, (isoNerveArrow_src _).trans (htri 0 2 3).symm,
    (isoNerveArrow_tgt _).trans (htri 2 2 3).symm, (isoNerveArrow_src _).trans (htri 0 1 2).symm,
    (isoNerveArrow_tgt _).trans (htri 2 3 4).symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isComposite_isoNerveArrow_inv d.T
  · exact (congrArg (fun x => HoArrow.IsComposite (isoNerveArrow d.T.inv)
      (isoNerveArrow d.T.hom) (HoArrow.id x))
      ((isoNerveArrow_tgt d.T.hom).trans (isoNerveArrow_src d.T.inv).symm)).mpr
      (isComposite_isoNerveArrow_inv d.T.symm)
  · rw [hface, d.face_A]
    exact hid 3 4 _ (face_eq_edge G W 0 3 3 4 3 4 (by decide))
  · rw [hface, d.face_B]
    exact hid 1 2 _ (face_eq_edge G W 2 1 2 4 1 2 (by decide))
  · rw [hface, d.face_C]
    exact hid 0 1 _ (face_eq_edge G W 2 0 1 1 0 1 (by decide))
  · rw [hface, d.face_D]
    exact hid 2 3 _ (face_eq_edge G W 0 0 2 3 2 3 (by decide))
  · have h := isComposite_isoNerveArrow_eqToHom
      ((chainPull G (SimplexCategory.σ (0 : Fin 1))).map
        ((chainPull G (SimplexCategory.δ (1 : Fin 2))).map
          ((chainPull G (SimplexCategory.δ (0 : Fin 3))).map d.T.inv)))
      (degenerate_eq_face G W 0 1 2 0 0 1 1 (by decide))
      ((chainPull G (SimplexCategory.δ 0)).map d.C)
    rw [d.unit_copy, isoNerveArrow_eqToHom] at h
    rw [hface, hface, hface, show HoArrow.map ((levelNerves G).δ (1 : Fin 2))
      (isoNerveArrow ((chainPull G (SimplexCategory.δ (0 : Fin 3))).map d.T.inv)) = _ from
        map_isoNerveArrow (SimplexCategory.δ (1 : Fin 2)) _,
      show HoArrow.map ((levelNerves G).σ (0 : Fin 1)) (isoNerveArrow _) = _ from
        map_isoNerveArrow (SimplexCategory.σ (0 : Fin 1)) _]
    exact h
  · have h := isComposite_isoNerveArrow_eqToHom ((chainPull G (SimplexCategory.δ 1)).map d.T.inv)
      (face_eq_face G W 1 2 0 1 2 0 2 3 (by decide))
      ((chainPull G (SimplexCategory.δ 2)).map d.D)
    rw [d.counit_copy, isoNerveArrow_eqToHom] at h
    rw [hface, hface, hface]
    exact h
  · refine ⟨isoNerveArrow ((chainPull G (SimplexCategory.δ 1)).map d.A ≫
      eqToHom (face_eq_face G W 1 1 1 3 4 1 2 4 (by decide)) ≫
      (chainPull G (SimplexCategory.δ 1)).map d.B), ?_, ?_⟩
    · rw [hface, hface]
      exact isComposite_isoNerveArrow_eqToHom _ _ _
    · have h := isComposite_isoNerveArrow_eqToHom
        ((chainPull G (SimplexCategory.δ 0)).map d.T.hom)
        (face_eq_face G W 0 1 2 3 4 3 3 4 (by decide))
        ((chainPull G (SimplexCategory.δ 1)).map d.A ≫
          eqToHom (face_eq_face G W 1 1 1 3 4 1 2 4 (by decide)) ≫
          (chainPull G (SimplexCategory.δ 1)).map d.B)
      rw [d.left_triangle, hid 1 2 _ (face_eq_edge G W 0 0 1 2 1 2 (by decide))] at h
      rw [hface]
      exact h
  · refine ⟨isoNerveArrow ((chainPull G (SimplexCategory.δ 1)).map d.C ≫
      eqToHom (face_eq_face G W 1 1 0 1 3 0 2 3 (by decide)) ≫
      (chainPull G (SimplexCategory.δ 1)).map d.D), ?_, ?_⟩
    · rw [hface, hface]
      exact isComposite_isoNerveArrow_eqToHom _ _ _
    · have h := isComposite_isoNerveArrow_eqToHom
        ((chainPull G (SimplexCategory.δ 1)).map d.C ≫
          eqToHom (face_eq_face G W 1 1 0 1 3 0 2 3 (by decide)) ≫
          (chainPull G (SimplexCategory.δ 1)).map d.D)
        (face_eq_face G W 1 2 2 2 3 2 3 4 (by decide))
        ((chainPull G (SimplexCategory.δ 2)).map d.T.inv)
      simp only [Category.assoc] at h
      rw [d.right_triangle, hid 0 1 _ (face_eq_edge G W 1 0 1 1 0 1 (by decide))] at h
      rw [hface]
      exact h

/-- The adjoint pair of six morphisms of chains: 1-morphisms isomorphic to the middle edges. -/
theorem isAdjointPair (d : ChainAdjunction G W) {l r : G.obj (op ⦋1⦌)}
    (el : l ≅ chainEdge G W 1 2) (er : r ≅ chainEdge G W 2 3) :
    AdmitsAdjoints.IsAdjointPair (levelNerves G) (isoNervePoint l) (isoNervePoint r) :=
  ⟨_, d.isAdjunctionCell,
    ⟨isoNerveArrow el.hom, (isIso_isoNerveArrow_iff _).2 inferInstance, isoNerveArrow_src _,
      (isoNerveArrow_tgt _).trans (map_isoNervePoint _ W).symm⟩,
    ⟨isoNerveArrow er.hom, (isIso_isoNerveArrow_iff _).2 inferInstance, isoNerveArrow_src _,
      (isoNerveArrow_tgt _).trans (map_isoNervePoint _ W).symm⟩⟩

end ChainAdjunction

end CobordismGeneral.Algebras
