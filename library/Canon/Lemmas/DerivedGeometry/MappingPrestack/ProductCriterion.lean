import Canon.DerivedGeometry.HomotopyClasses
import Canon.Lemmas.DerivedGeometry.AnimatedDG.Conservative
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductDiagrams
import Canon.Lemmas.FurtherTheory.AnimatedColimits.Limits
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# Products of animated algebras are detected on classes of maps from spheres

Let `k` be a `ℚ`-algebra over which dg algebras model all animated algebras.  An edge of animated
algebras that is bijective on the classes of maps from every sphere is invertible.  Animated
algebras have products, formed value by value, so a diagram of the shape of a finite product is a
product exactly when, in every degree, the classes at its vertex are the families of classes at
its factors.

## Main results

* `DerivedGeometry.animatedAlgebras.isInvertibleEdge_of_bijective_classes`: conservativity.
* `DerivedGeometry.animatedAlgebras.exists_isLimit_fan`: finite products in the homotopy category.
* `DerivedGeometry.isProductDiagram_iff_bijective_classes`: the criterion.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits Opposite SSet
  InfinityCat

noncomputable section

namespace InfinityCat

/-- A map to the nerve of a category takes composites of classes to composites. -/
theorem homEquiv_map_comp_of_homotopyHom_comp {X : SSet.{u + 1}} [Quasicategory X]
    {E : Type (u + 1)} [Category.{u} E] (Φ : X ⟶ nerve E) {x y z : X _⦋0⦌} (a : SSet.Edge x y)
    (b : SSet.Edge y z) (c : SSet.Edge x z)
    (h : homotopyHom a ≫ homotopyHom b = homotopyHom c) :
    nerve.homEquiv (a.map Φ) ≫ nerve.homEquiv (b.map Φ) = nerve.homEquiv (c.map Φ) := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff a b c).2 h
  exact nerve.homEquiv_comp (s.map Φ)

/-- The morphism of the image of an edge along a composite is that of the image of its image. -/
theorem isIso_homEquiv_map_map {X Y Z : SSet.{u + 1}} {E : Type (u + 1)} [Category.{u} E]
    (G : X ⟶ Y) (T : Y ⟶ Z) (Φ : Z ⟶ nerve E) {x y : X _⦋0⦌} (e : SSet.Edge x y)
    (h : IsIso (nerve.homEquiv ((e.map (G ≫ T)).map Φ))) :
    IsIso (nerve.homEquiv (((e.map G).map T).map Φ)) :=
  h

end InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace animatedAlgebras

/-- The map to algebras of classes of maps from the sphere of dimension `m`. -/
abbrev classesMap (k : Type u) [CommRing k] (m : ℕ) :
    animatedAlgebras k ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) :=
  invariantAlgebra (k := k) (isProductInvariant_homotopyClassesFunctor (sphere.{u} m))

/-- An edge whose classes of maps from a sphere map isomorphically is bijective on the homotopy
group. -/
theorem bijective_homotopyGroupMap_of_isIso_classes (N : ℕ) {v w : (animatedAlgebras k) _⦋0⦌}
    (ε : SSet.Edge v w) (he : IsIso (nerve.homEquiv (ε.map (classesMap k N))))
    {τ : (animatedAlgebras k).obj (op ⦋1⦌)} (hτ : ε.edge = τ) (h : (0 : Fin 2) ≤ 1) :
    Function.Bijective (homotopyGroupMap N τ h) := by
  subst hτ
  have hS : IsIso ((sphereClasses N (ε.edge : (animatedAlgebras k).obj (op ⦋1⦌))).map
      (homOfLE h)) :=
    isIso_map'_of_isInvertibleEdge (ε.map (classesMap k N))
      ((isInvertibleEdge_iff_isIso_homEquiv _).2 he)
  exact bijective_homotopyGroupMap_of_bijective_sphereClasses N _ h
    (CategoryTheory.ConcreteCategory.bijective_of_isIso
      ((sphereClasses N (ε.edge : (animatedAlgebras k).obj (op ⦋1⦌))).map (homOfLE h)))

section Lift

variable {n : ℕ} {Φ Ψ : animatedAlgebras k ⟶ nerve (CommAlgCat.{u} k)} (hΨ : Φ = Ψ)
  {A : (animatedAlgebras k) _⦋0⦌} {x : ULift.{u + 1} (Fin n) → (animatedAlgebras k) _⦋0⦌}
  (e : ∀ i, SSet.Edge A (x i))

include hΨ

/-- Edges indexed by a finite set and by its lift to a larger universe are bijective on classes
together. -/
private theorem bijective_pi_ulift
    (hb : Function.Bijective fun a (i : Fin n) => (nerve.homEquiv ((e ⟨i⟩).map Φ)).hom a) :
    Function.Bijective fun a i => (nerve.homEquiv ((e i).map Ψ)).hom a := by
  subst hΨ
  exact ⟨fun _ _ h => hb.1 (funext fun i => congrFun h ⟨i⟩),
    fun g => (hb.2 fun i => g ⟨i⟩).imp fun _ ha => funext fun i => congrFun ha i.down⟩

/-- The same for a family of edges that is equal to the family indexed by the finite set. -/
private theorem bijective_pi_ulift_of_heq {x' : Fin n → (animatedAlgebras k) _⦋0⦌}
    {e' : ∀ i, SSet.Edge A (x' i)} (hx : x' = fun i => x ⟨i⟩) (he : e' ≍ fun i => e ⟨i⟩)
    (hb : Function.Bijective fun a i => (nerve.homEquiv ((e' i).map Φ)).hom a) :
    Function.Bijective fun a i => (nerve.homEquiv ((e i).map Ψ)).hom a := by
  subst hx
  obtain rfl := eq_of_heq he
  exact bijective_pi_ulift hΨ e hb

end Lift

/-- An edge of dg algebras whose classes of maps from the spheres map isomorphically is
invertible. -/
theorem isInvertibleEdge_of_isIso_classes [Algebra ℚ k] {x y : (DGAlgebra k) _⦋0⦌}
    (e : SSet.Edge x y)
    (he : ∀ N, IsIso (nerve.homEquiv ((e.map (toAnimated k)).map (classesMap k N)))) :
    InfinityCat.IsInvertibleEdge e := by
  refine isInvertibleEdge_of_bijective_homotopyGroupMap e (σ := e.edge) rfl fun N => ?_
  have h₁ := he N
  have h₂ := SSet.Edge.map_edge e (toAnimated k)
  exact bijective_homotopyGroupMap_of_isIso_classes (τ := (toAnimated k).app (op ⦋1⦌) e.edge) N
    (e.map (toAnimated k)) h₁ h₂ _

/-- **An edge of animated algebras that is bijective on the classes of maps from every sphere is
invertible**, when dg algebras model all animated algebras. -/
theorem isInvertibleEdge_of_bijective_classes [Algebra ℚ k]
    (hE : InfinityCat.IsEquivalence (toAnimated k)) {v w : (animatedAlgebras k) _⦋0⦌}
    (ε : SSet.Edge v w)
    (h : ∀ m, Function.Bijective (nerve.homEquiv (ε.map (classesMap k m))).hom) :
    InfinityCat.IsInvertibleEdge ε := by
  obtain ⟨hD, hA, G, -, H, H₀, H₁, hH⟩ := id hE
  have hHk := fun z => (InfinityCat.isInvertibleEdge_iff_isIso_class _).2
    ((MapEdge.isInvertibleTransformation_iff H H₀ H₁).1 hH z)
  have sq := homMk_component_square H H₀ H₁ ε
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq
    (homotopyHom (MapEdge.component H H₀ H₁ v) ≫ homotopyHom (ε.map (𝟙 (animatedAlgebras k))))
  -- the classes of the dg edge that models `ε`
  have hG : ∀ m, IsIso (nerve.homEquiv ((ε.map (G ≫ toAnimated k)).map (classesMap k m))) := by
    intro m
    have e₁ := homEquiv_map_comp_of_homotopyHom_comp (classesMap k m) _ _ d hd.symm
    have e₂ := homEquiv_map_comp_of_homotopyHom_comp (classesMap k m) _ _ d
      (sq.symm.trans hd.symm)
    have := (isInvertibleEdge_iff_isIso_homEquiv _).1 ((hHk v).map (classesMap k m))
    have := (isInvertibleEdge_iff_isIso_homEquiv _).1 ((hHk w).map (classesMap k m))
    have : IsIso (nerve.homEquiv ((ε.map (𝟙 (animatedAlgebras k))).map (classesMap k m))) :=
      (ConcreteCategory.isIso_iff_bijective _).2 (h m)
    have : IsIso (nerve.homEquiv ((ε.map (G ≫ toAnimated k)).map (classesMap k m)) ≫
        nerve.homEquiv ((MapEdge.component H H₀ H₁ w).map (classesMap k m))) := by
      rw [e₂, ← e₁]
      infer_instance
    exact IsIso.of_isIso_comp_right _
      (nerve.homEquiv ((MapEdge.component H H₀ H₁ w).map (classesMap k m)))
  have hinv : InfinityCat.IsInvertibleEdge (ε.map G) :=
    isInvertibleEdge_of_isIso_classes (ε.map G) fun N =>
      isIso_homEquiv_map_map G (toAnimated k) (classesMap k N) ε (hG N)
  have hiso : IsIso (homotopyHom (ε.map (G ≫ toAnimated k))) :=
    (InfinityCat.isInvertibleEdge_iff_isIso_class _).1
      (isInvertibleEdge_of_edge_eq (f' := ε.map (G ≫ toAnimated k)) rfl (hinv.map (toAnimated k)))
  have := (InfinityCat.isInvertibleEdge_iff_isIso_class _).1 (hHk v)
  have := (InfinityCat.isInvertibleEdge_iff_isIso_class _).1 (hHk w)
  refine (InfinityCat.isInvertibleEdge_iff_isIso_class _).2 ?_
  change IsIso (homotopyHom (ε.map (𝟙 (animatedAlgebras k))))
  have : IsIso (homotopyHom (MapEdge.component H H₀ H₁ v) ≫
      homotopyHom (ε.map (𝟙 (animatedAlgebras k)))) := by
    refine (congrArg (fun f => IsIso f) sq).mpr ?_
    infer_instance
  exact IsIso.of_isIso_comp_left (homotopyHom (MapEdge.component H H₀ H₁ v)) _

/-- **Finite families of animated algebras have products in the homotopy category.** -/
theorem exists_isLimit_fan {n : ℕ} (x : ULift.{u + 1} (Fin n) → (animatedAlgebras k) _⦋0⦌) :
    ∃ (y : (animatedAlgebras k) _⦋0⦌) (e : ∀ i, SSet.Edge y (x i)),
      Nonempty (IsLimit (Fan.mk _ fun i => homotopyHom (e i))) := by
  have := DerivedGeometry.animatedAlgebras.quasicategory k
  obtain ⟨c, hc⟩ := FurtherTheory.AnimatedColimits.hasSmallLimits k _
    (fun _ => inferInstanceAs (Small.{u} (ULift.{u + 1} (Fin n)))) (DiscreteDiagram.hom x)
  let e' : ∀ i, SSet.Edge (coneApex c) (x i) := fun i => DiscreteDiagram.edgeAt (coneCylinder c) i
    (by rw [ι₀_coneCylinder, SSet.const_app_vertex])
    (by rw [ι₁_coneCylinder]; exact DiscreteDiagram.hom_app_zero x i)
  have hp : DiscreteDiagram.IsHomotopyProduct e' :=
    DiscreteDiagram.isHomotopyProduct_of_isFinalCone (h₀ := ι₀_coneCylinder c)
      (h₁ := ι₁_coneCylinder c) (fun _ => rfl) ((isLimitCone_iff_isFinalCone c).1 hc)
  have key : ∀ t : Fan fun i => homotopyObj (x i),
      ∃! m, ∀ i, m ≫ homotopyHom (e' i) = t.proj i := by
    rintro ⟨pt, g⟩
    obtain ⟨w, rfl⟩ := Truncated.HomotopyCategory.mk_surjective pt
    obtain ⟨v, hv⟩ := (hp w).2 fun i => g.app ⟨i⟩
    exact ⟨v, fun i => congrFun hv i,
      fun m hm => (hp w).1 (funext fun i => (hm i).trans (congrFun hv i).symm)⟩
  exact ⟨coneApex c, e', ⟨Fan.IsLimit.mk _ (fun t => (key t).choose)
    (fun t i => (key t).choose_spec.1 i) (fun t m hm => (key t).choose_spec.2 m hm)⟩⟩

/-- Edges out of a vertex that are a product on classes of maps from every sphere form a product
in the homotopy category. -/
theorem nonempty_isLimit_fan_of_bijective_classes [Algebra ℚ k]
    (hE : InfinityCat.IsEquivalence (toAnimated k)) {n : ℕ} {A : (animatedAlgebras k) _⦋0⦌}
    {x : ULift.{u + 1} (Fin n) → (animatedAlgebras k) _⦋0⦌} (e : ∀ i, SSet.Edge A (x i))
    (h : ∀ m, Function.Bijective fun a i =>
      (nerve.homEquiv ((e i).map (classesMap k m))).hom a) :
    Nonempty (IsLimit (Fan.mk _ fun i => homotopyHom (e i))) := by
  have := DerivedGeometry.animatedAlgebras.quasicategory k
  obtain ⟨y, e', ⟨L⟩⟩ := exists_isLimit_fan x
  obtain ⟨u, hu⟩ := TwoCells.exists_homMk_eq (L.lift (Fan.mk _ fun i => homotopyHom (e i)))
  have hui : ∀ i, homotopyHom u ≫ homotopyHom (e' i) = homotopyHom (e i) := fun i =>
    (congrArg (· ≫ _) hu).trans (L.fac _ ⟨i⟩)
  have hu' : InfinityCat.IsInvertibleEdge u := by
    refine isInvertibleEdge_of_bijective_classes hE u fun m => ?_
    have L' : IsLimit (Fan.mk _ fun i : Fin n => homotopyHom (e' ⟨i⟩)) :=
      L.whiskerEquivalence (Discrete.equivalence Equiv.ulift.symm) |>.ofIsoLimit
        (Cone.ext (Iso.refl _) fun _ => (Category.id_comp _).symm)
    have hb' : Function.Bijective fun a (i : ULift.{u + 1} (Fin n)) =>
        (nerve.homEquiv ((e' i).map (classesMap k m))).hom a :=
      bijective_pi_ulift_of_heq rfl e' rfl HEq.rfl (bijective_invariantAlgebra_of_isLimit_fan
        (isProductInvariant_homotopyClassesFunctor (sphere.{u} m)) (fun i => e' ⟨i⟩) ⟨L'⟩)
    refine (Function.Bijective.of_comp_iff' hb' _).1 ?_
    refine (iff_of_eq (congrArg Function.Bijective (funext fun a => funext fun i => ?_))).1 (h m)
    exact (ConcreteCategory.congr_hom
      (homEquiv_map_comp_of_homotopyHom_comp (classesMap k m) u (e' i) (e i) (hui i)) a).symm
  have : IsIso (homotopyHom u) := (InfinityCat.isInvertibleEdge_iff_isIso_class _).1 hu'
  exact ⟨L.ofIsoLimit (Cone.ext (@asIso _ _ _ _ (homotopyHom u) this)
    fun ⟨i⟩ => (hui i).symm).symm⟩

end animatedAlgebras

open animatedAlgebras (classesMap)

section Legs

variable {n : ℕ} (F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k)
  {Φ Ψ : animatedAlgebras k ⟶ nerve (CommAlgCat.{u} k)} (h : Φ = Ψ)

include h

/-- If the legs of a diagram are bijective on classes, so are the images of the morphisms of the
shape. -/
private theorem bijective_of_productLeg (hb : Function.Bijective fun x (i : Fin n) =>
      (nerve.homEquiv ((productLeg F ⟨i⟩).map Φ)).hom x) :
    Function.Bijective fun x (i : ULift.{u + 1} (Fin n)) =>
      (nerve.homEquiv ((nerve.edgeMk (WithTerminal.starTerminal.from
        (WithTerminal.incl.obj (Discrete.mk i) : ProductShape.{u} n)).op).map (F ≫ Ψ))).hom x := by
  subst h
  exact animatedAlgebras.bijective_pi_ulift rfl (productLeg F) hb

/-- If the images of the morphisms of the shape are bijective on classes, so are the legs of the
diagram. -/
private theorem bijective_leg (hb : Function.Bijective fun x (i : ULift.{u + 1} (Fin n)) =>
      (nerve.homEquiv ((nerve.edgeMk (WithTerminal.starTerminal.from
        (WithTerminal.incl.obj (Discrete.mk i) : ProductShape.{u} n)).op).map (F ≫ Φ))).hom x)
    {x : ULift.{u + 1} (Fin n) → (animatedAlgebras k) _⦋0⦌}
    (e : ∀ i, SSet.Edge (F.app _ (nerveEquiv.symm (op (WithTerminal.star : ProductShape n)))) (x i))
    (he : ∀ i, (e i).edge = (productLeg F i).edge) :
    Function.Bijective fun a i => (nerve.homEquiv ((e i).map Ψ)).hom a := by
  subst h
  obtain rfl := funext fun i => (productLeg F i).tgt_eq.symm.trans
    ((congrArg ((animatedAlgebras k).δ 0) (he i).symm).trans (e i).tgt_eq)
  obtain rfl : e = productLeg F := funext fun i => SSet.Edge.ext (he i)
  exact hb

end Legs

/-- **Finite products of animated algebras are detected on classes of maps from spheres**, when dg
algebras model all animated algebras. -/
theorem isProductDiagram_iff_bijective_classes [Algebra ℚ k]
    (hE : InfinityCat.IsEquivalence (toAnimated k)) {n : ℕ}
    (F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k) :
    IsProductDiagram F ↔ ∀ m : ℕ, Function.Bijective fun x (i : ULift.{u + 1} (Fin n)) =>
      (nerve.homEquiv ((nerve.edgeMk (WithTerminal.starTerminal.from
        (WithTerminal.incl.obj (Discrete.mk i) : ProductShape.{u} n)).op).map (F ≫ invariantAlgebra
        (k := k) (isProductInvariant_homotopyClassesFunctor
          (animatedAlgebras.sphere.{u} m))))).hom x := by
  have := animatedAlgebras.quasicategory k
  refine ⟨fun hF m => ?_, fun h => ?_⟩
  · exact bijective_of_productLeg F rfl (animatedAlgebras.bijective_invariantAlgebra_productLeg
      (isProductInvariant_homotopyClassesFunctor (animatedAlgebras.sphere.{u} m)) hF)
  · refine isProductDiagram_of_isLimit_fan (fun q => ?_)
      (animatedAlgebras.nonempty_isLimit_fan_of_bijective_classes hE (productLeg F) fun m =>
        bijective_leg F rfl (h m) (productLeg F) fun _ => rfl)
    obtain ⟨c, hc⟩ := FurtherTheory.AnimatedColimits.hasSmallLimits k _
      (fun _ => inferInstanceAs (Small.{u} (ULift.{u + 1} (Fin n)))) q
    exact ⟨_, _, ι₁_coneCylinder c, ι₀_coneCylinder c, (isLimitCone_iff_isFinalCone c).1 hc⟩

end DerivedGeometry

end
