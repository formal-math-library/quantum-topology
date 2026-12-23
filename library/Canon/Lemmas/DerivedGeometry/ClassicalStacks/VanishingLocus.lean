import Canon.Lemmas.DerivedGeometry.ClassicalStacks.ZeroOnHomotopy
import Canon.Lemmas.DerivedGeometry.EtaleLift.CoverBaseChange
import Canon.Lemmas.DerivedGeometry.Sieves.ProductBaseChange
import Canon.Lemmas.InfinityCat.Filtered.LeftKan

/-!
# The part of a prestack where maps from a point are zero on homotopy groups

For a point `y` of a prestack and a set `Q` of points, the points under which all maps from `y` to
points of `Q` are zero on higher homotopy groups form a part that is local for étale coverings and
for products, as these pull back along maps of points.  So a cone of a descent condition lies in it
as soon as its diagram does.

## Main definitions and results

* `DerivedGeometry.Prestack.higherVanishing Y Q y`: this part.
* `DerivedGeometry.DescentCone.exists_covering`: a vertex of the cone of a descent condition is
  covered by its diagram.
* `DerivedGeometry.Prestack.mem_higherVanishing_of_descentCone`: locality.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

noncomputable section

/-- Two edges out of a point of a left fibration, with triangles below them that end in one edge,
continue to a common point. -/
theorem SSet.leftFibrations.exists_common_target {X B : SSet.{u}} {q : X ⟶ B}
    (hq : leftFibrations q) {w w₁ z : X _⦋0⦌} (a : Edge w w₁) (d : Edge w z) {b : B _⦋0⦌}
    {f : Edge (q.app _ z) b} {h : Edge (q.app _ w₁) b} {c : Edge (q.app _ w) b}
    (s : Edge.CompStruct (a.map q) h c) (t : Edge.CompStruct (d.map q) f c) :
    ∃ (z' : X _⦋0⦌) (δ : Edge z z'), q.app _ δ.edge = f.edge ∧ Nonempty (Edge w₁ z') := by
  obtain ⟨e, he, hec⟩ := hq.exists_lift_edge w c.edge c.src_eq
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := hq.exists_triangle d.edge e t.simplex (d.src_eq.trans he.symm)
    t.d₂ (t.d₁.trans hec.symm)
  obtain ⟨ρ, hρ₂, hρ₁, -⟩ := hq.exists_triangle a.edge e s.simplex (a.src_eq.trans he.symm)
    s.d₂ (s.d₁.trans hec.symm)
  refine ⟨X.δ 0 e, Edge.mk (X.δ 0 τ) ?_ ?_, ?_, ⟨Edge.mk (X.δ 0 ρ) ?_ ?_⟩⟩
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (X.δ 0) hτ₂).trans d.tgt_eq)
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans (congrArg (X.δ 0) hτ₁)
  · exact (δ_naturality_apply q 0 τ).trans ((congrArg (B.δ 0) hτ).trans t.d₀)
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) ρ).symm.trans
      ((congrArg (X.δ 0) hρ₂).trans a.tgt_eq)
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl ρ).symm.trans (congrArg (X.δ 0) hρ₁)

namespace DerivedGeometry

open animatedAlgebras (IsZeroOnHomotopy)

variable {k : Type u} [CommRing k]

section BaseChange

variable [Algebra ℚ k] {X : SSet.{u + 1}} {q : X ⟶ animatedAlgebras k}

/-- Étale coverings of a point pull back along the edges out of it. -/
theorem exists_etaleCovering_of_edge (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hq : leftFibrations q) {w v z : X _⦋0⦌} (e : Edge w v)
    (he : (e.map q).edge ∈ etaleCoverings k) (d : Edge w z) :
    ∃ (z' : X _⦋0⦌) (δ : Edge z z'), (δ.map q).edge ∈ etaleCoverings k ∧ Nonempty (Edge v z') := by
  obtain ⟨b, f, h, c, hf, ⟨s⟩, ⟨t⟩⟩ := exists_baseChange_etaleCoverings hT _ (d.map q) he
  obtain ⟨z', δ, hδ, hz'⟩ := hq.exists_common_target e d s t
  exact ⟨z', δ, (congrArg (· ∈ etaleCoverings k) hδ).mpr hf, hz'⟩

/-- Products over a point pull back along the edges out of it. -/
theorem exists_isLimit_fan_of_edge (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hq : leftFibrations q) {n : ℕ} {w z : X _⦋0⦌} {v : Fin n → X _⦋0⦌} (e : ∀ i, Edge w (v i))
    (he : Nonempty (IsLimit (Fan.mk _ fun i => edgeClass ((e i).map q)))) (d : Edge w z) :
    ∃ (z' : Fin n → X _⦋0⦌) (δ : ∀ i, Edge z (z' i)),
      Nonempty (IsLimit (Fan.mk _ fun i => edgeClass ((δ i).map q))) ∧
        ∀ i, Nonempty (Edge (v i) (z' i)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨b, f, hf, hβ, -⟩ := exists_isLimit_fan_cobaseChange hT _ he (d.map q)
  have key : ∀ i, ∃ (z' : X _⦋0⦌) (δ : Edge z z'), q.app _ δ.edge = (f i).edge ∧
      Nonempty (Edge (v i) z') := fun i => by
    obtain ⟨β, hβ⟩ := hβ i
    obtain ⟨h, rfl⟩ := TwoCells.exists_homMk_eq β
    obtain ⟨c, ⟨s⟩⟩ := InfinityCat.exists_compStruct (d.map q) (f i)
    obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff ((e i).map q) h c).2
      (hβ.trans ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s⟩))
    exact hq.exists_common_target (e i) d t s
  choose z' δ hδ hz' using key
  exact ⟨z', δ, nonempty_isLimit_fan_of_edge_eq f _ rfl (fun i => (hδ i).symm) hf, hz'⟩

end BaseChange

/-- **Cones are covered by their diagrams.**  A vertex of the cone of a descent condition is one of
its diagram, or an étale covering or the legs of a product lead from it to the diagram. -/
theorem DescentCone.exists_covering (c : DescentCone k) (t : c.cone.left _⦋0⦌) :
    (∃ t', t = c.inclusion.left.app _ t') ∨
      (∃ (t' : _) (e : Edge t (c.inclusion.left.app (op ⦋0⦌) t')),
        (e.map c.cone.hom).edge ∈ etaleCoverings k) ∨
      ∃ (n : ℕ) (t' : Fin n → _) (e : ∀ i, Edge t (c.inclusion.left.app (op ⦋0⦌) (t' i))),
        Nonempty (IsLimit (Fan.mk _ fun i => edgeClass ((e i).map c.cone.hom))) := by
  have := animatedAlgebras.quasicategory k
  rcases c with ⟨n, F, hF⟩ | ⟨A, B, f, Z, hZ⟩
  · obtain ⟨⟨v⟩, rfl⟩ := nerveEquiv.symm.surjective t
    cases v with
    | of i => exact Or.inl ⟨nerveEquiv.symm (op i), nerveEquiv.injective rfl⟩
    | star =>
      have leg : ∀ i : ULift.{u + 1} (Fin n),
          nerveEquiv.symm (op (WithTerminal.incl.obj (Discrete.mk i) : ProductShape.{u} n)) =
            (nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin n)))).op).app
              (op ⦋0⦌) (nerveEquiv.symm (op (Discrete.mk i))) :=
        fun i => nerveEquiv.injective rfl
      obtain ⟨L⟩ := nonempty_isLimit_fan_productLeg hF
      refine Or.inr (Or.inr ⟨n, fun i => nerveEquiv.symm (op (Discrete.mk ⟨i⟩)),
        fun i => (nerve.edgeMk (Quiver.Hom.op ((productShapeCofan.{u} n).inj ⟨i⟩))).ofEq rfl
          (leg ⟨i⟩), ?_⟩)
      exact nonempty_isLimit_fan_of_edge_eq (fun i : Fin n => productLeg F ⟨i⟩) _ rfl
        (fun _ => rfl) ⟨L.whiskerEquivalence (Discrete.equivalence Equiv.ulift.symm) |>.ofIsoLimit
          (Cone.ext (Iso.refl _) fun _ => (Category.id_comp _).symm)⟩
  · obtain ⟨⟨v⟩, rfl⟩ := nerveEquiv.symm.surjective t
    cases v with
    | of m => exact Or.inl ⟨nerveEquiv.symm (AsSmall.up.obj m), nerveEquiv.injective rfl⟩
    | star =>
      refine Or.inr (Or.inl ⟨nerveEquiv.symm (AsSmall.up.obj ⦋0⦌),
        (augmentationEdge (AsSmall.up.{0, 0, u + 1}.obj (WithInitial.of ⦋0⦌))).ofEq rfl
          (nerveEquiv.injective rfl), ?_⟩)
      exact augmentationEdge_mem_etaleCoverings f.1 ⟨f.2.1, f.2.2⟩ Z hZ

namespace Prestack

/-- The points of `Y` under which every map from `y` to a point of `Q` is zero on higher homotopy
groups. -/
def higherVanishing (Y : Prestack k) (Q : Set (Y.points _⦋0⦌)) (y : Y.points _⦋0⦌) :
    Set (Y.points _⦋0⦌) :=
  {w | ∀ z, Edge w z → z ∈ Q → ∀ g : Edge y z, IsZeroOnHomotopy (g.map Y.proj)}

variable [Algebra ℚ k] {Y : Prestack k} {Q : Set (Y.points _⦋0⦌)} {y : Y.points _⦋0⦌}
  (hT : InfinityCat.IsEquivalence (toAnimated k)) (hQ : ∀ a b, Edge a b → a ∈ Q → b ∈ Q)
include hT hQ

/-- A point is in the vanishing locus when an étale covering leads from it there. -/
theorem mem_higherVanishing_of_etaleCovering {w v : Y.points _⦋0⦌} (e : Edge w v)
    (he : (e.map Y.proj).edge ∈ etaleCoverings k) (hv : v ∈ Y.higherVanishing Q y) :
    w ∈ Y.higherVanishing Q y := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  intro z d hz g
  obtain ⟨z', δ, hδ, ⟨d'⟩⟩ := exists_etaleCovering_of_edge hT Y.property e he d
  obtain ⟨g', ⟨r⟩⟩ := InfinityCat.exists_compStruct g δ
  exact .of_isFaithfullyFlat (r.map Y.proj) hδ.2 (hv z' d' (hQ _ _ δ hz) g')

/-- A point is in the vanishing locus when the legs of a product lead from it there. -/
theorem mem_higherVanishing_of_isLimit_fan {n : ℕ} {w : Y.points _⦋0⦌} {v : Fin n → Y.points _⦋0⦌}
    (e : ∀ i, Edge w (v i))
    (he : Nonempty (IsLimit (Fan.mk _ fun i => edgeClass ((e i).map Y.proj))))
    (hv : ∀ i, v i ∈ Y.higherVanishing Q y) : w ∈ Y.higherVanishing Q y := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  intro z d hz g
  obtain ⟨z', δ, hδ, hd⟩ := exists_isLimit_fan_of_edge hT Y.property e he d
  choose g' hg' using fun i => InfinityCat.exists_compStruct g (δ i)
  exact .of_isLimit_fan (fun i => (hg' i).some.map Y.proj) hδ fun i =>
    hv i _ (hd i).some (hQ _ _ (δ i) hz) (g' i)

/-- **The vanishing locus is local.**  A cone of a descent condition lies in it as soon as its
diagram does. -/
theorem mem_higherVanishing_of_descentCone (c : DescentCone k) (f : c.cone ⟶ Y.obj)
    (h : ∀ t, f.left.app _ (c.inclusion.left.app _ t) ∈ Y.higherVanishing Q y)
    (t : c.cone.left _⦋0⦌) : f.left.app (op ⦋0⦌) t ∈ Y.higherVanishing Q y := by
  have main : ∀ (g : c.cone.left ⟶ animatedAlgebras k), f.left ≫ Y.proj = g →
      ((∃ t', t = c.inclusion.left.app _ t') ∨
        (∃ (t' : _) (e : Edge t (c.inclusion.left.app (op ⦋0⦌) t')),
          (e.map g).edge ∈ etaleCoverings k) ∨
        ∃ (n : ℕ) (t' : Fin n → _) (e : ∀ i, Edge t (c.inclusion.left.app (op ⦋0⦌) (t' i))),
          Nonempty (IsLimit (Fan.mk _ fun i => edgeClass ((e i).map g)))) →
      f.left.app (op ⦋0⦌) t ∈ Y.higherVanishing Q y := by
    rintro _ rfl (⟨t', rfl⟩ | ⟨t', e, he⟩ | ⟨n, t', e, he⟩)
    · exact h t'
    · exact mem_higherVanishing_of_etaleCovering hT hQ (e.map f.left) he (h t')
    · exact mem_higherVanishing_of_isLimit_fan hT hQ (fun i => (e i).map f.left) he
        fun i => h (t' i)
  exact main _ (Over.w f) (c.exists_covering t)

end Prestack

end DerivedGeometry

end
