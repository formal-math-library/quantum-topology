import Canon.CobordismGeneral.Algebras.Proofs.AdjunctionCell
import Canon.CobordismGeneral.Algebras.Proofs.Nerve
import Canon.CobordismGeneral.Algebras.Proofs.Pulls
import Canon.Bridge.Proofs.HigherCat.Looping.HomotopyIso
import Canon.HigherCat.Gamma.Witnesses.IsoNerveHoCat
import Canon.Lemmas.HigherCat.EdgeClass
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.LoopActionUnit

/-!
# Composition witnesses and homotopy categories of spaces of arrows

When the vertices of the triangles of a simplicial space form a Kan fibration, every composition
witness has the classes of the sides of a triangle with exactly the given vertices.  For the
2-uple simplicial space of a simplicial category whose vertices lift isomorphisms, identities are
degenerate chains and composites are the long sides of chains of two steps with the given
objects.  A levelwise weak homotopy equivalence from the classification diagram of a category
identifies that category with the homotopy category of its target.

## Main results

* `CobordismGeneral.Algebras.exists_chain_sides_of_compSpace`: witnesses come from chains.
* `CobordismGeneral.Algebras.idHom_eq_chainArrow`: identities are degenerate chains.
* `CobordismGeneral.Algebras.isEquivalence_isoNerveHo_comp_map`: the homotopy category.
-/

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen Limits

noncomputable section

namespace CobordismGeneral.Algebras

open HigherCat HigherCat.NUpleSimplicialSpace

/-- Over a point, a vertex of the homotopy fibre of a Kan fibration lies in the path component of
a vertex of the strict fibre with the constant path. -/
theorem exists_π₀_mk_lift_eq {X Z : SSet.{u}} (f : X ⟶ Z) [Fibration f] (g : Δ[0] ⟶ Z)
    (t : (hoPullback f g) _⦋0⦌) :
    ∃ (e : X _⦋0⦌) (h : (SSet.const e : Δ[0] ⟶ X) ≫ f = 𝟙 Δ[0] ≫ g),
      SSet.π₀.mk (SSet.yonedaEquiv (hoPullback.lift h)) = SSet.π₀.mk t := by
  have sq := IsPullback.of_hasPullback f g
  obtain ⟨c, hc⟩ :=
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq).bijective_mapπ₀.surjective
      (SSet.π₀.mk t)
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  have hs : (SSet.const w : Δ[0] ⟶ pullback f g) ≫ pullback.fst f g ≫ f = 𝟙 Δ[0] ≫ g := by
    rw [sq.w]
    rw [← Category.assoc]
    congr 1
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨(pullback.fst f g).app (op ⦋0⦌) w, ?_, ?_⟩
  · rw [← SSet.const_comp]; simpa using hs
  · rw [← hc]
    congr 1
    refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _)
    congr 1
    have e : SSet.yonedaEquiv.symm ((hoPullback.lift sq.w).app (op ⦋0⦌) w) =
        (SSet.const w : Δ[0] ⟶ pullback f g) ≫ hoPullback.lift sq.w := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      congr 1
      exact (SSet.yonedaEquiv_const _).symm
    rw [e]
    refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · rw [hoPullback.lift_fst, Category.assoc, hoPullback.lift_fst, SSet.const_comp]
    · rw [hoPullback.lift_path, Category.assoc, hoPullback.lift_path, ← Category.assoc,
        ← Category.assoc]
      simp [SSet.const_comp]

/-- When the three vertex maps of the triangles form a Kan fibration, every composition witness
of a simplicial space is in the path component of a triangle with exactly the given vertices. -/
theorem exists_triangle_of_compSpace (Y : SimplicialObject SSet.{u})
    [Fibration (lift (Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
      (lift (Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
        (Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)))]
    {x y z : (Y _⦋0⦌) _⦋0⦌} (t : (HigherCat.compSpace Y x y z) _⦋0⦌) :
    ∃ (s : (Y _⦋2⦌) _⦋0⦌) (hx : triangleVertex Y s 0 = x)
      (hy : triangleVertex Y s 1 = y) (hz : triangleVertex Y s 2 = z),
      SSet.π₀.mk (compSpace.point Y s hx hy hz) = SSet.π₀.mk t := by
  obtain ⟨s, h, hs⟩ := exists_π₀_mk_lift_eq _ _ t
  have h' : (Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op).app (op ⦋0⦌) s = x ∧
      (Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op).app (op ⦋0⦌) s = y ∧
      (Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op).app (op ⦋0⦌) s = z := by
    have e := congrArg SSet.yonedaEquiv h
    rw [Category.id_comp, SSet.const_comp, SSet.yonedaEquiv_const] at e
    exact ⟨(congrArg Prod.fst e).trans (SSet.yonedaEquiv_const x),
      (congrArg (fun p => p.2.1) e).trans (SSet.yonedaEquiv_const y),
      (congrArg (fun p => p.2.2) e).trans (SSet.yonedaEquiv_const z)⟩
  exact ⟨s, h'.1, h'.2.1, h'.2.2, hs⟩

section Witness

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))

/-- The sides of a composition witness have the classes of the faces of a triangle with exactly
the given vertices. -/
theorem exists_triangle_sides_of_compSpace
    [Fibration (lift (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
      (lift (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
        (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)))]
    {x y z : X.Obj} (t : (X.compSpace x y z).Obj) :
    ∃ (s : (X.zeroSlice _⦋2⦌) _⦋0⦌) (hx : triangleVertex X.zeroSlice s 0 = X.objZero x)
      (hy : triangleVertex X.zeroSlice s 1 = X.objZero y)
      (hz : triangleVertex X.zeroSlice s 2 = X.objZero z),
      Quot.mk (IsEquivalentObj (X.homSpace x y)) (objMap (X.compFirst x y z) t) =
        Quot.mk _ (hoCat.edgeArrow X ((X.zeroSlice.δ 2).app (op ⦋0⦌) s)
          ((edgeSource_δ X.zeroSlice s 2).trans hx) ((edgeTarget_δ X.zeroSlice s 2).trans hy)) ∧
      Quot.mk (IsEquivalentObj (X.homSpace y z)) (objMap (X.compSecond x y z) t) =
        Quot.mk _ (hoCat.edgeArrow X ((X.zeroSlice.δ 0).app (op ⦋0⦌) s)
          ((edgeSource_δ X.zeroSlice s 0).trans hy) ((edgeTarget_δ X.zeroSlice s 0).trans hz)) ∧
      Quot.mk (IsEquivalentObj (X.homSpace x z)) (objMap (X.compComposite x y z) t) =
        Quot.mk _ (hoCat.edgeArrow X ((X.zeroSlice.δ 1).app (op ⦋0⦌) s)
          ((edgeSource_δ X.zeroSlice s 1).trans hx) ((edgeTarget_δ X.zeroSlice s 1).trans hz)) := by
  obtain ⟨s, hx, hy, hz, hs⟩ := exists_triangle_of_compSpace X.zeroSlice
    (x := X.objZero x) (y := X.objZero y) (z := X.objZero z) t
  refine ⟨s, hx, hy, hz, ?_, ?_, ?_⟩
  · rw [← hoCat.compFirst_triangleWitness X s hx hy hz]
    exact hoCat.class_eq_of_π₀_mk_eq
      (congrArg (SSet.mapπ₀ (compSpace.first X.zeroSlice _ _ _)) hs).symm
  · rw [← hoCat.compSecond_triangleWitness X s hx hy hz]
    exact hoCat.class_eq_of_π₀_mk_eq
      (congrArg (SSet.mapπ₀ (compSpace.second X.zeroSlice _ _ _)) hs).symm
  · rw [← hoCat.compComposite_triangleWitness X s hx hy hz]
    exact hoCat.class_eq_of_π₀_mk_eq
      (congrArg (SSet.mapπ₀ (compSpace.composite X.zeroSlice _ _ _)) hs).symm

/-- The identity arrow is the arrow of the degenerate edge. -/
theorem idHom_eq_edgeArrow (x : X.Obj) :
    X.idHom x = hoCat.edgeArrow X ((X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero x))
      (mapSpace.edgeSource_σ _ _) (mapSpace.edgeTarget_σ _ _) :=
  (idHom_eq_idPoint (X := X) x).trans rfl

/-- Equivalent arrows, and arrows with the same class, are isomorphic in the homotopy category of
the space of arrows. -/
theorem nonempty_iso_of_quot_mk_eq {X : NUpleSimplicialSpace.{u} (n + 1)} {a b : X.Obj}
    (h : Quot.mk (IsEquivalentObj X) a = Quot.mk _ b) :
    Nonempty (hoCat.mk a ≅ hoCat.mk b) := by
  have key : Relation.EqvGen (IsEquivalentObj X) a b := Quot.eqvGen_exact h
  clear h
  induction key with
  | rel _ _ h => exact hoCat.nonempty_iso_of_isEquivalentObj h
  | refl => exact ⟨Iso.refl _⟩
  | symm _ _ _ h => exact ⟨h.some.symm⟩
  | trans _ _ _ _ _ h h' => exact ⟨h.some ≪≫ h'.some⟩

end Witness

/-- A levelwise weak homotopy equivalence from the classification diagram of a category makes that
category equivalent to the homotopy category of the target. -/
theorem isEquivalence_isoNerveHo_comp_map {C : Type u} [Category.{v} C]
    {Z : NUpleSimplicialSpace.{max u v} 1} (j : ofSimplicial.obj (isoNerve C) ⟶ Z)
    (kZ : ∀ K, SSet.KanComplex (Z.obj K)) (hj : ∀ K, IsWeakEquivalence (j.app K)) :
    (isoNerveHo C ⋙ hoCat.map j).IsEquivalence := by
  obtain ⟨h, h'⟩ := isEquivalence_hoCat_map_of_levelwise j
    (fun K => kanComplex_isoNerve_obj C _) kZ hj
  have hS : IsSegalSpace (ofSimplicial.obj (isoNerve C)).zeroSlice := by
    rw [ofSimplicial_zeroSlice]
    exact isSegalSpace_isoNerve C
  have : (isoNerveHo C).IsEquivalence :=
    { essSurj := ⟨fun p => ⟨(isoNerveHo_obj_surjective p).choose,
        ⟨eqToIso (isoNerveHo_obj_surjective p).choose_spec⟩⟩⟩ }
  have := h' (h.1 hS)
  infer_instance

section DoubleNerve

variable {G : SimplexCategoryᵒᵖ ⥤ Cat.{v, u}}

/-- Restriction sends the point of a chain to the point of the restricted chain. -/
theorem zeroSlice_map_isoNervePoint {p q : ℕ} (θ : ⦋q⦌ ⟶ ⦋p⦌) (τ : G.obj (op ⦋p⦌)) :
    (((doubleNerve G).zeroSlice).map θ.op).app (op ⦋0⦌) (isoNervePoint τ) =
      isoNervePoint ((G.map θ.op).toFunctor.obj τ) :=
  isoNerveMap_app_isoNervePoint _ τ

/-- The degenerate images of an object in the levels of chains of length zero are its point. -/
theorem objZero_doubleNervePoint (a : G.obj (op ⦋0⦌)) :
    (doubleNerve G).objZero (doubleNervePoint G a) = isoNervePoint a := by
  change ((doubleNerve G).map (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))).op).app (op ⦋0⦌)
    (doubleNervePoint G a) = _
  change ((doubleNerve G).map (toZero (zeroIndex 2)).op).app (op ⦋0⦌) _ = _
  rw [show toZero (zeroIndex 2) = 𝟙 _ from hom_zeroIndex_ext _ _, op_id,
    CategoryTheory.Functor.map_id]
  rfl

/-- A chain of one step with given ends, as an arrow between the objects of its ends. -/
def chainArrow {a b : G.obj (op ⦋0⦌)} (f : G.obj (op ⦋1⦌))
    (hs : (vertexPull G _ (0 : Fin 2)).obj f = a)
    (ht : (vertexPull G _ (1 : Fin 2)).obj f = b) :
    ((doubleNerve G).homSpace (doubleNervePoint G a) (doubleNervePoint G b)).Obj :=
  hoCat.edgeArrow _ (isoNervePoint f)
    ((zeroSlice_map_isoNervePoint _ f).trans
      ((congrArg isoNervePoint hs).trans (objZero_doubleNervePoint a).symm))
    ((zeroSlice_map_isoNervePoint _ f).trans
      ((congrArg isoNervePoint ht).trans (objZero_doubleNervePoint b).symm))

/-- The ends of a face of a chain of two steps are vertices of the chain. -/
theorem vertex_face (τ : G.obj (op ⦋2⦌)) (j : Fin 3) (i : Fin 2) :
    (vertexPull G _ i).obj ((G.map (SimplexCategory.δ j).op).toFunctor.obj τ) =
      (vertexPull G _ (j.succAbove i)).obj τ :=
  Functor.congr_obj (face_vertexPull j i) τ

/-- Identity arrows are the arrows of degenerate chains. -/
theorem idHom_eq_chainArrow (a : G.obj (op ⦋0⦌))
    (hs : (vertexPull G _ (0 : Fin 2)).obj
      ((chainPull G (SimplexCategory.σ (0 : Fin 1))).obj a) = a)
    (ht : (vertexPull G _ (1 : Fin 2)).obj
      ((chainPull G (SimplexCategory.σ (0 : Fin 1))).obj a) = a) :
    (doubleNerve G).idHom (doubleNervePoint G a) =
      chainArrow ((G.map (SimplexCategory.σ (0 : Fin 1)).op).toFunctor.obj a) hs ht := by
  rw [idHom_eq_edgeArrow]
  unfold chainArrow
  have h : ((doubleNerve G).zeroSlice.σ 0).app (op ⦋0⦌)
      ((doubleNerve G).objZero (doubleNervePoint G a)) =
        isoNervePoint ((G.map (SimplexCategory.σ (0 : Fin 1)).op).toFunctor.obj a) := by
    rw [objZero_doubleNervePoint]
    exact zeroSlice_map_isoNervePoint _ a
  congr 1

/-- When the vertices of chains of two steps lift isomorphisms, the vertex maps of the triangles
form a Kan fibration. -/
theorem fibration_doubleNerve_vertices
    (hG : LiftsVertices G 2) :
    Fibration (lift ((doubleNerve G).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
      (lift ((doubleNerve G).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
        ((doubleNerve G).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))) := by
  let P : Fin 3 → (Core (Fin 1 ⥤ G.obj (op ⦋2⦌)) ⥤ Core (Fin 1 ⥤ G.obj (op ⦋0⦌))) := fun i =>
    ((Functor.whiskeringRight (Fin 1) _ _).obj (vertexPull G _ i)).core
  have : Fibration (lift (nerveMap (P 0)) (nerveMap ((P 1).prod' (P 2)))) := by
    refine fibration_lift_nerveMap_of_exists_lift _ _ fun e b₁ b₂ β₁ β₂ => ?_
    let c : Fin 3 → Core (Fin 1 ⥤ G.obj (op ⦋0⦌)) := ![b₁, b₂.1, b₂.2]
    let γ : ∀ i, (P i).obj e ⟶ c i := fun i => match i with
      | 0 => β₁
      | 1 => β₂.1
      | 2 => β₂.2
    obtain ⟨y, ε, h, hε⟩ := hG (e.of.obj 0) (fun i => (c i).of.obj 0) fun i => (γ i).iso.app 0
    let e' : Core (Fin 1 ⥤ G.obj (op ⦋2⦌)) := Core.mk (ComposableArrows.mk₀ y)
    have key : ∀ i, ∃ hi : (P i).obj e' = c i,
        (P i).map (⟨ComposableArrows.isoMk₀ ε⟩ : e ⟶ e') = γ i ≫ eqToHom hi.symm := fun i => by
      have hi : (P i).obj e' = c i := congrArg Core.mk (ComposableArrows.ext₀ (h i))
      refine ⟨hi, Core.hom_ext (NatTrans.ext (funext fun j => ?_))⟩
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rw [coreCategory_comp_iso, Iso.trans_hom, NatTrans.comp_app, core_eqToHom_iso_hom,
        eqToHom_app]
      exact hε i
    obtain ⟨⟨h₀, e₀⟩, ⟨h₁, e₁⟩, ⟨h₂, e₂⟩⟩ := key 0, key 1, key 2
    exact ⟨e', _, h₀, Prod.ext h₁ h₂, e₀, Prod.hom_ext
      (by rw [prod_comp_fst, CategoryTheory.eqToHom_fst]; exact e₁)
      (by rw [prod_comp_snd, CategoryTheory.eqToHom_snd]; exact e₂)⟩
  have hz : ∀ i, (doubleNerve G).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op =
      nerveMap (P i) := fun i => rfl
  rw [hz, hz, hz]
  have e : lift (nerveMap (P 0)) (lift (nerveMap (P 1)) (nerveMap (P 2))) =
      lift (nerveMap (P 0)) (nerveMap ((P 1).prod' (P 2))) ≫
        ((_ : SSet) ◁ (nerveProdIso _ _).hom) := by
    rw [lift_whiskerLeft]
    rfl
  have : Fibration (lift (nerveMap (P 0)) (lift (nerveMap (P 1)) (nerveMap (P 2)))) := by
    rw [e]
    infer_instance
  exact this

/-- When the vertices of chains of two steps lift isomorphisms, the sides of a composition witness
between objects are isomorphic, in the homotopy categories of the spaces of arrows, to the sides of
a chain of two steps on exactly these objects. -/
theorem exists_chain_sides_of_compSpace
    (hG : LiftsVertices G 2)
    {a b c : G.obj (op ⦋0⦌)}
    (t : ((doubleNerve G).compSpace (doubleNervePoint G a) (doubleNervePoint G b)
      (doubleNervePoint G c)).Obj) :
    ∃ (τ : G.obj (op ⦋2⦌)) (ha : (vertexPull G _ (0 : Fin 3)).obj τ = a)
      (hb : (vertexPull G _ (1 : Fin 3)).obj τ = b)
      (hc : (vertexPull G _ (2 : Fin 3)).obj τ = c),
      Nonempty (hoCat.mk (objMap ((doubleNerve G).compFirst _ _ _) t) ≅
        hoCat.mk (chainArrow ((chainPull G (SimplexCategory.δ (2 : Fin 3))).obj τ)
          ((vertex_face τ 2 0).trans ha) ((vertex_face τ 2 1).trans hb))) ∧
      Nonempty (hoCat.mk (objMap ((doubleNerve G).compSecond _ _ _) t) ≅
        hoCat.mk (chainArrow ((chainPull G (SimplexCategory.δ (0 : Fin 3))).obj τ)
          ((vertex_face τ 0 0).trans hb) ((vertex_face τ 0 1).trans hc))) ∧
      Nonempty (hoCat.mk (objMap ((doubleNerve G).compComposite _ _ _) t) ≅
        hoCat.mk (chainArrow ((chainPull G (SimplexCategory.δ (1 : Fin 3))).obj τ)
          ((vertex_face τ 1 0).trans ha) ((vertex_face τ 1 1).trans hc))) := by
  have := fibration_doubleNerve_vertices hG
  obtain ⟨s, hx, hy, hz, h₁, h₂, h₃⟩ := exists_triangle_sides_of_compSpace (doubleNerve G) t
  obtain ⟨τ, rfl⟩ : ∃ τ, isoNervePoint τ = s := ⟨isoNerveObj s, isoNervePoint_isoNerveObj s⟩
  have hv : ∀ (i : Fin 3) (a : G.obj (op ⦋0⦌)), triangleVertex (doubleNerve G).zeroSlice
      (isoNervePoint τ) i = (doubleNerve G).objZero (doubleNervePoint G a) →
        (vertexPull G _ i).obj τ = a := fun i a h => isoNervePoint_injective
    (((zeroSlice_map_isoNervePoint _ τ).symm.trans h).trans (objZero_doubleNervePoint a))
  refine ⟨τ, hv 0 a hx, hv 1 b hy, hv 2 c hz, nonempty_iso_of_quot_mk_eq (h₁.trans ?_),
    nonempty_iso_of_quot_mk_eq (h₂.trans ?_), nonempty_iso_of_quot_mk_eq (h₃.trans ?_)⟩
  all_goals
    congr 1
    unfold chainArrow
    congr 1
    exact zeroSlice_map_isoNervePoint _ τ

end DoubleNerve

end CobordismGeneral.Algebras
