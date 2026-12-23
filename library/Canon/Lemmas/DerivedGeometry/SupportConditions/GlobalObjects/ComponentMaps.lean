import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelScalars
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelsOfPoints
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.InfinityCat.MapEdges

/-!
# The natural maps of transformations on algebras of components

A transformation of diagrams of animated algebras gives a natural map of their algebras of
components, which depends only on the classes of its components, respects their composites and is
an isomorphism when they are invertible.  For diagrams of dg algebras the algebras of components
are the homology in degree zero, and the map is that of any map of dg algebras with the edge of
the component.

## Main definitions and results

* `DerivedGeometry.SupportConditions.componentMap_comp`, `isIso_componentMap`.
* `DerivedGeometry.SupportConditions.componentsValue`: components as homology in degree zero,
  with `componentsValue_map`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MapEdge (component)
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry.SupportConditions

section

variable {k : Type u} [Field k] {J : Type (u + 1)} [SmallCategory J]

/-- The algebras of components of a restricted diagram are restricted. -/
theorem componentAlgebras_nerveMap {J' : Type (u + 1)} [SmallCategory J'] (I : J' ⥤ J)
    (θ : nerve J ⟶ animatedAlgebras k) :
    componentAlgebras (nerveMap I ≫ θ) = I ⋙ componentAlgebras θ := by
  have h : functorOfNerveMap ((nerveMap I ≫ θ) ≫ liftedPiZero k) =
      I ⋙ functorOfNerveMap (θ ≫ liftedPiZero k) := by
    refine InfinityCat.NerveCone.nerveMap_injective ?_
    rw [nerveMap_functorOfNerveMap, Category.assoc]
    exact congrArg (nerveMap I ≫ ·) (nerveMap_functorOfNerveMap (θ ≫ liftedPiZero k)).symm
  exact congrArg (· ⋙ ULiftHom.down) h

variable [Quasicategory (animatedAlgebras k)] {θ θ' θ'' : nerve J ⟶ animatedAlgebras k}
  {a : componentAlgebras θ ⟶ componentAlgebras θ'} {H : nerve J ⊗ Δ[1] ⟶ animatedAlgebras k}
  {h₀ : ι₀ ≫ H = θ} {h₁ : ι₁ ≫ H = θ'}
  (ha : InfinityCat.nerveHomotopy (Functor.whiskerRight a ULiftHom.up.{u, u + 1, u + 1}) =
    H ≫ liftedPiZero k)

omit [Quasicategory (animatedAlgebras k)] in
include ha in
/-- The map at an object is the value of any edge with the class of the component. -/
theorem componentMap_edge (j : J)
    {e : Edge (θ.app (op ⦋0⦌) (nerveEquiv.symm j)) (θ'.app (op ⦋0⦌) (nerveEquiv.symm j))}
    (he : homMk (component H h₀ h₁ (nerveEquiv.symm j)).toTruncated = homMk e.toTruncated) :
    (liftedPiZero k).app (op ⦋1⦌) e.edge =
      ComposableArrows.mk₁ (ULiftHom.up.{u, u + 1, u + 1}.map (a.app j)) :=
  (InfinityCat.app_edge_eq_of_homMk_eq _ he).symm.trans (app_component_componentMap ha j)

include ha in
/-- **Composable classes of components give composable maps.** -/
theorem componentMap_comp {b : componentAlgebras θ' ⟶ componentAlgebras θ''}
    {c : componentAlgebras θ ⟶ componentAlgebras θ''}
    {H' H'' : nerve J ⊗ Δ[1] ⟶ animatedAlgebras k} {g₀ : ι₀ ≫ H' = θ'} {g₁ : ι₁ ≫ H' = θ''}
    {f₀ : ι₀ ≫ H'' = θ} {f₁ : ι₁ ≫ H'' = θ''}
    (hb : InfinityCat.nerveHomotopy (Functor.whiskerRight b ULiftHom.up.{u, u + 1, u + 1}) =
      H' ≫ liftedPiZero k)
    (hc : InfinityCat.nerveHomotopy (Functor.whiskerRight c ULiftHom.up.{u, u + 1, u + 1}) =
      H'' ≫ liftedPiZero k) (j : J)
    (h : homMk (component H h₀ h₁ (nerveEquiv.symm j)).toTruncated ≫
        homMk (component H' g₀ g₁ (nerveEquiv.symm j)).toTruncated =
      homMk (component H'' f₀ f₁ (nerveEquiv.symm j)).toTruncated) :
    a.app j ≫ b.app j = c.app j := by
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 h
  exact congrArg ULift.down (InfinityCat.comp_eq_of_map_compStruct (liftedPiZero k) t
    (componentMap_edge ha j rfl) (componentMap_edge hb j rfl) (componentMap_edge hc j rfl))

include h₀ h₁ ha in
/-- **Invertible components give isomorphisms.** -/
theorem isIso_componentMap (hH : InfinityCat.IsInvertibleTransformation H) : IsIso a := by
  suffices h : ∀ j, IsIso (a.app j) from NatIso.isIso_of_isIso_app a
  intro j
  have hi := (MapEdge.isInvertibleTransformation_iff H h₀ h₁).1 hH (nerveEquiv.symm j)
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk _ hi
  obtain ⟨g, hg⟩ : ∃ g : (componentAlgebras θ' ⋙ ULiftHom.up.{u, u + 1, u + 1}).obj j ⟶
      (componentAlgebras θ ⋙ ULiftHom.up.{u, u + 1, u + 1}).obj j,
      (liftedPiZero k).app (op ⦋1⦌) I.inv.edge = ComposableArrows.mk₁ g :=
    InfinityCat.exists_eq_mk₁ _
      ((I.inv.map (liftedPiZero k)).src_eq.trans (ComposableArrows.ext₀ rfl))
      ((I.inv.map (liftedPiZero k)).tgt_eq.trans (ComposableArrows.ext₀ rfl))
  have hone : ∀ (ψ : nerve J ⟶ animatedAlgebras k), (liftedPiZero k).app (op ⦋1⦌)
      (Edge.id (ψ.app (op ⦋0⦌) (nerveEquiv.symm j))).edge = ComposableArrows.mk₁
        (𝟙 ((componentAlgebras ψ ⋙ ULiftHom.up.{u, u + 1, u + 1}).obj j)) := fun ψ => by
    rw [Edge.id_edge, σ_naturality_apply]
    refine Eq.trans ?_ ((congrArg Edge.edge (nerve.edgeMk_id _)).trans (Edge.id_edge _)).symm
    exact congrArg ((nerve _).σ 0) (ComposableArrows.ext₀ rfl)
  have e := componentMap_edge ha j (e := component H h₀ h₁ (nerveEquiv.symm j)) rfl
  refine ⟨ULift.down g, congrArg ULift.down ?_, congrArg ULift.down ?_⟩
  · exact InfinityCat.comp_eq_of_map_compStruct (liftedPiZero k) I.homInvId e hg (hone θ)
  · exact InfinityCat.comp_eq_of_map_compStruct (liftedPiZero k) I.invHomId hg e (hone θ')

end

section

variable {k : Type u} [Field k]

/-- The map of components of an edge with lifted map `f` is `f`. -/
theorem piZero_edge_of_lifted {E : (animatedAlgebras k) _⦋1⦌} {P Q : CommAlgCat.{u} k}
    {f : P ⟶ Q} (h : (liftedPiZero k).app (op ⦋1⦌) E =
      ComposableArrows.mk₁ (ULiftHom.up.{u, u + 1, u + 1}.map f)) :
    (animatedAlgebras.piZero k).app (op ⦋1⦌) E = ComposableArrows.mk₁ f :=
  (congrArg ((RelativeLocalization.nerveDownIso (CommAlgCat.{u} k)).hom.app (op ⦋1⦌)) h).trans
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

variable {J : Type (u + 1)} [SmallCategory J]

/-- The algebra of components at an object is that of the value there. -/
theorem componentAlgebras_obj (θ : nerve J ⟶ animatedAlgebras k) (j : J) :
    (componentAlgebras θ).obj j = InfinityCat.NerveEdge.obj
      ((animatedAlgebras.piZero k).app _ (θ.app (op ⦋0⦌) (nerveEquiv.symm j))) :=
  rfl

/-- Maps with one simplex differ by identifications of their ends. -/
theorem comp_eqToHom_of_mk₁_eq {C : Type (u + 1)} [Category.{u} C] {A B A' B' : C}
    {f : A ⟶ B} {g : A' ⟶ B'} (p : A = A') (q : B = B')
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) :
    f ≫ eqToHom q = eqToHom p ≫ g := by
  subst p q
  obtain rfl := InfinityCat.mk₁_injective h
  simp

/-- A square of values along an edge of the nerve is one along a map with its simplex. -/
private theorem map_of_edge {x y : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌}
    (E : Edge x y) {A B : CommAlgCat.{u} k} (p : A = InfinityCat.NerveEdge.obj x)
    (q : B = InfinityCat.NerveEdge.obj y) {f : A ⟶ B} (h : E.edge = ComposableArrows.mk₁ f)
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (EA : (InfinityCat.NerveEdge.obj x : CommAlgCat.{u} k) ≃ₐ[k] R)
    (EB : (InfinityCat.NerveEdge.obj y : CommAlgCat.{u} k) ≃ₐ[k] S) (φ : R →ₐ[k] S)
    (hg : ∀ a, EB ((InfinityCat.NerveEdge.hom E).hom a) = φ (EA a)) (a : A) :
    (CommAlgCat.algEquivOfIso (eqToIso q)).trans EB (f.hom a) =
      φ ((CommAlgCat.algEquivOfIso (eqToIso p)).trans EA a) :=
  (congrArg EB (ConcreteCategory.congr_hom (comp_eqToHom_of_mk₁_eq p q
    (h.symm.trans ((nerve.mk₁_homEquiv_apply E).trans (ComposableArrows.mk₁_hom _)).symm))
      a)).trans (hg _)

end

section

variable {k : Type u} [Field k] [CharZero k] {J : Type (u + 1)} [SmallCategory J]

omit [CharZero k] in
/-- The algebra of components of a diagram of dg algebras at an object. -/
theorem componentAlgebras_comp_obj (a : nerve J ⟶ DGAlgebra k) (j : J) :
    (componentAlgebras (a ≫ toAnimated k)).obj j = InfinityCat.NerveEdge.obj
      ((animatedAlgebras.piZero k).app _
        ((toAnimated k).app _ (a.app (op ⦋0⦌) (nerveEquiv.symm j)))) :=
  componentAlgebras_obj (a ≫ toAnimated k) j

/-- The algebras of components of a diagram of dg algebras are homology in degree zero. -/
def componentsValue (a : nerve J ⟶ DGAlgebra k) (j : J) :
    (componentAlgebras (a ≫ toAnimated k)).obj j ≃ₐ[k]
      (algebraOf (a.app (op ⦋0⦌) (nerveEquiv.symm j))).1.zeroHomology :=
  (CommAlgCat.algEquivOfIso (eqToIso (componentAlgebras_comp_obj a j))).trans
    (Prestack.componentsEquiv (a.app (op ⦋0⦌) (nerveEquiv.symm j)))

/-- **Maps of components of dg algebras** are the maps on homology in degree zero. -/
theorem componentsValue_map {a b : nerve J ⟶ DGAlgebra k} {i j : J}
    (e : Edge (a.app (op ⦋0⦌) (nerveEquiv.symm i)) (b.app (op ⦋0⦌) (nerveEquiv.symm j)))
    {f : (componentAlgebras (a ≫ toAnimated k)).obj i ⟶
      (componentAlgebras (b ≫ toAnimated k)).obj j}
    (hf : (liftedPiZero k).app (op ⦋1⦌) ((toAnimated k).app (op ⦋1⦌) e.edge) =
      ComposableArrows.mk₁ (ULiftHom.up.{u, u + 1, u + 1}.map f))
    (ψ : (algebraOf (a.app (op ⦋0⦌) (nerveEquiv.symm i))).1 ⟶
      (algebraOf (b.app (op ⦋0⦌) (nerveEquiv.symm j))).1)
    (hψ : (algebraEdge ψ).edge = e.edge) (x : (componentAlgebras (a ≫ toAnimated k)).obj i) :
    componentsValue b j (f.hom x) = CommDGAlgCat.zeroHomologyMap ψ (componentsValue a i x) := by
  have hg := Prestack.componentsEquiv_map e ψ hψ
  have h := map_of_edge ((e.map (toAnimated k)).map (animatedAlgebras.piZero k))
    (componentAlgebras_comp_obj a i) (componentAlgebras_comp_obj b j)
    (piZero_edge_of_lifted hf) (Prestack.componentsEquiv (a.app (op ⦋0⦌) (nerveEquiv.symm i)))
    (Prestack.componentsEquiv (b.app (op ⦋0⦌) (nerveEquiv.symm j)))
    (CommDGAlgCat.zeroHomologyMap ψ)
  unfold componentsValue
  have h2 := h hg x
  with_reducible exact h2

end

end DerivedGeometry.SupportConditions
