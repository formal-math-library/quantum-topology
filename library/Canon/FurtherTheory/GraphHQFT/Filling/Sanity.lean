import Canon.Lemmas.DefectTQFT.SurgeryHQFT.SurfaceModel
import Canon.Lemmas.FurtherTheory.GraphHQFT.OfFilling
import Canon.Lemmas.FurtherTheory.GraphHQFT.WithoutGraph
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.LoopExample
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Elbows

/-!
# Tests for cobordisms as coloured `G`-graphs

* The manifold of the graph of a cobordism is that cobordism.
* The cylinder over a torus with both ends outgoing gives a graph over a manifold without incoming
  surface, whose outgoing surface is two tori.
* The coloured graphs of this form are those without arcs and coupons, and each has one colouring.
* Two maps of a manifold give the same graph exactly when they are homotopic relative to the base
  points.
* Gluing and disjoint unions of cobordisms become those of coloured cobordisms.
* The round loop through one coupon is upright, and a coupon alone is not.
-/

noncomputable section

namespace FurtherTheory.GraphHQFT.FillingSanity

open Set CategoryTheory MonoidalCategory TensorCat HQFT Topology
open ColouredXGraph (ofXCobordism)
open scoped Manifold ContDiff

universe w w' v' v u

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **Value.**  Without its map to the target, the manifold of the graph of a cobordism is the
cobordism without its map. -/
theorem bare_ofXCobordism (W : XCobordism.{0} X x 2) :
    (ofXCobordism S φ W).bare = W.map (.const X PUnit.unit) rfl :=
  rfl

/-- **Incoming and outgoing surface.**  The cylinder over a torus with both ends outgoing gives a
graph over a manifold without incoming surface, whose outgoing surface is two tori. -/
theorem ofXCobordism_elbow :
    let P := ofXCobordism S φ
      (FieldTheoryResults.HQFTUnique.cup (DefectTQFT.SurfaceModel.torusX x).cylinderCobordism)
    IsEmpty P.space.base₀.M ∧
      Nonempty (P.space.base₁.M ≃ₜ Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2) :=
  ⟨inferInstanceAs (IsEmpty (Model.emptyX X x 2).M), ⟨.refl _⟩⟩

/-- **The colouring is void**: a graph without strata has one colouring. -/
theorem eq_ofXCobordism (P : ColouredXGraph S φ) (W : XCobordism.{0} X x 2)
    (h : P.toXGraph = .ofXCobordism W) : P = ofXCobordism S φ W := by
  obtain ⟨P, ⟨⟨u, _, i, _, _⟩, v, _⟩⟩ := P
  subst h
  obtain rfl : @u = fun {_ r} _ => r.elim0 := by
    funext p r
    exact r.elim0
  obtain rfl : @i = fun {_ _ r} _ _ _ _ _ _ => r.elim0 := by
    funext p q r
    exact r.elim0
  obtain rfl : @v = fun {_ c} _ => c.elim0 := by
    funext p c
    exact c.elim0
  rfl

theorem eq_empty {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (hr : IsEmpty (Fin Γ.arcs))
    (hc : IsEmpty (Fin Γ.coupons)) : Γ = .empty W := by
  obtain ⟨m, n, l, a, b, _, _, _, _, _, _, _⟩ := Γ
  obtain rfl : m = 0 := Nat.eq_zero_of_not_pos fun h => hr.elim ⟨0, h⟩
  obtain rfl : n = 0 := Nat.eq_zero_of_not_pos fun h => hc.elim ⟨0, h⟩
  obtain rfl : l = fun c => c.elim0 := funext fun c => c.elim0
  obtain rfl : a = fun c => c.elim0 := funext fun c => c.elim0
  obtain rfl : b = fun c => c.elim0 := funext fun c => c.elim0
  rfl

theorem exists_eq_gGraph (P : GGraph X x) (hr : IsEmpty (Fin P.graph.arcs))
    (hc : IsEmpty (Fin P.graph.coupons)) : ∃ W, P = .ofXCobordism W := by
  obtain ⟨W, Γ, A, hA, hA', ⟨f⟩⟩ := P
  obtain rfl : Γ = .empty W := eq_empty Γ hr hc
  have hs := RibbonGraph.support_empty W
  obtain rfl : A = ∅ := eq_empty_of_forall_notMem fun p hp => by
    simpa [hs] using (hA p hp).2.2
  have hn : ∀ w, w ∈ (RibbonGraph.empty W).supportᶜ := fun w hw => (hs ▸ hw : w ∈ (∅ : Set _)).elim
  exact ⟨{ toCobordism := W
           charMap := f.1.comp ⟨fun w => ⟨w, hn w⟩, continuous_id.subtype_mk _⟩
           charMap_basepoint₀ := fun m hm => f.2 _ (.inl (.inl ⟨m, hm, rfl⟩))
           charMap_basepoint₁ := fun m hm => f.2 _ (.inl (.inr ⟨m, hm, rfl⟩)) }, rfl⟩

/-- **The graphs of this form** are those without strata. -/
theorem exists_eq_ofXCobordism_iff (P : ColouredXGraph S φ) :
    (∃ W, P = ofXCobordism S φ W) ↔ IsEmpty P.graph.Stratum := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨W, rfl⟩
    exact ⟨Sum.rec (fun r => r.elim0) fun c => c.elim0⟩
  obtain ⟨W, hW⟩ := exists_eq_gGraph P.toXGraph (isEmpty_sum.1 h).1 (isEmpty_sum.1 h).2
  exact ⟨W, eq_ofXCobordism P W hW⟩

/-- **Homotopic maps** of a manifold, relative to the base points, and only those, give the same
graph. -/
theorem ofXCobordism_eq_iff (W : XCobordism.{0} X x 2) (g : C(W.W, X))
    (h₀ : ∀ m ∈ W.base₀.basepoints, g (W.incl₀ m) = x)
    (h₁ : ∀ m ∈ W.base₁.basepoints, g (W.incl₁ m) = x) :
    ofXCobordism S φ { W with charMap := g, charMap_basepoint₀ := h₀, charMap_basepoint₁ := h₁ } =
      ofXCobordism S φ W ↔ g.HomotopicRel W.charMap (boundaryPoints W.toCobordism) := by
  have hn : ∀ w, w ∈ (RibbonGraph.empty W.toCobordism).supportᶜ := fun w hw =>
    ((RibbonGraph.support_empty W.toCobordism).subset hw).elim
  let V : XCobordism.{0} X x 2 :=
    { W with charMap := g, charMap_basepoint₀ := h₀, charMap_basepoint₁ := h₁ }
  constructor
  · intro h
    have h' : GGraph.ofXCobordism V = GGraph.ofXCobordism W := congrArg ColouredXGraph.toXGraph h
    let j : C(W.W, ↥(RibbonGraph.empty W.toCobordism).supportᶜ) :=
      ⟨fun w => ⟨w, hn w⟩, continuous_id.subtype_mk _⟩
    exact Quotient.exact (congrArg (BasedMap.HomotopyClass.comap j fun w hw => .inl hw)
      (eq_of_heq (GGraph.mk.inj h').2.2.2))
  · intro h
    exact eq_ofXCobordism _ W (congrArg (fun m => { GGraph.ofXCobordism V with mapClass := m })
      (congrArg (BasedMap.HomotopyClass.comap ⟨Subtype.val, continuous_subtype_val⟩
        fun w hw => hw.resolve_right id) (Quotient.sound (s := BasedMap.setoid X x W.W
          (boundaryPoints W.toCobordism)) (a := ⟨g, fun p hp => by
            rcases hp with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
            exacts [h₀ m hm, h₁ m hm]⟩) (b := ⟨W.charMap, fun p hp => by
            rcases hp with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
            exacts [W.charMap_basepoint₀ m hm, W.charMap_basepoint₁ m hm]⟩) h)))

/-- **Composition.**  Cobordisms without graph are glued as coloured cobordisms are. -/
theorem exists_composite {W₀ W₁ W : XCobordism.{0} X x 2} {f : W₀.xBase₁.XHomeomorph W₁.xBase₀}
    (g : XCobordism.Gluing W₀ W₁ W f) :
    ∃ D : ColouredCobordism.Composite (.ofXCobordism S φ W₀ (.refl _) (.refl _))
      (.ofXCobordism S φ W₁ f (.refl _)) (.ofXCobordism S φ W g.base₀ g.base₁),
        D.j₀ = g.j₀ ∧ D.j₁ = g.j₁ :=
  ⟨ColouredCobordism.compositeOfXCobordism S φ g _ _ _ _ (fun _ => rfl) _ _ (fun _ => rfl)
    fun _ => rfl, rfl, rfl⟩

/-- **Tensor product.**  The disjoint union of cobordisms without graph is that of the coloured
cobordisms. -/
theorem exists_disjointUnion {W W' V : XCobordism.{0} X x 2} (D : W.DisjointUnion W' V) :
    ∃ E : ColouredCobordism.DisjointUnion (.ofXManifold D.base₀) (.ofXManifold D.base₁)
      (.ofXCobordism S φ W (.refl _) (.refl _)) (.ofXCobordism S φ W' (.refl _) (.refl _))
      (.ofXCobordism S φ V (.refl _) (.refl _)), E.i = D.i ∧ E.j = D.j :=
  ⟨ColouredCobordism.disjointUnionOfXCobordism S φ D _ _ _ _ _ _ _ _ (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) fun _ => rfl, rfl, rfl⟩

/-! ### Upright graphs -/

/-- **Example.**  The round loop through one coupon in the sphere, which runs down from the input
to the output, is upright. -/
theorem isUpright_loop :
    (RibbonGraph.ofInputs FieldTheoryResults.SurgeryHQFT.loopGraph).IsUpright :=
  RibbonGraph.isUpright_ofInputs _

/-- **Non-example.**  A coupon alone is not upright: upright graphs without arcs are empty. -/
theorem coupons_eq_zero_of_isUpright {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)
    (h : Γ.IsUpright) (ha : Γ.arcs = 0) : Γ.coupons = 0 := by
  by_contra hc
  have hl := (h.2 ⟨0, Nat.pos_of_ne_zero hc⟩).2
  exact absurd ((Γ.legs _ false).get ⟨0, hl⟩).1.isLt (by omega)

end FurtherTheory.GraphHQFT.FillingSanity

end
