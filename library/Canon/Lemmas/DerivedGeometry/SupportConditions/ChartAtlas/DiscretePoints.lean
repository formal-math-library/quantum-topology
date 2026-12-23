import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.ClassicalPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.Localisation
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.UnitLocus
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant

/-!
# Points over discrete algebras

In a left fibration over animated algebras the edges between points over discrete algebras are
governed by the maps of these algebras: an edge can be moved to lie over the map itself, factors
as the maps do, and is invertible as soon as its map is an isomorphism.  Every point has an edge
to a point over any algebra that receives a map from its `π₀`.

## Main definitions and results

* `DerivedGeometry.DiscretePoint`, with `DiscretePoint.hom`: the map of an edge.
* `DerivedGeometry.DiscretePoint.exists_factor`: factorisation.
* `DerivedGeometry.DiscretePoint.isStronglyInitial`: detection of initial points.
* `DerivedGeometry.exists_edge_discretePoint`: pushing a point to a discrete algebra.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A point over the discrete animated algebra of an algebra. -/
structure DiscretePoint {P : SSet.{u + 1}} (p : P ⟶ animatedAlgebras k) where
  /-- the point -/
  pt : P _⦋0⦌
  /-- its algebra -/
  R : CommAlgCat.{u} k
  over : p.app _ pt = discreteVertex R

namespace DiscretePoint

variable {P P' : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k} {p' : P' ⟶ animatedAlgebras k}

/-- `π₀` of the algebra of a point over a discrete algebra. -/
def ringIso (x : DiscretePoint p) : pointRing (animatedAlgebras.piZero k) p x.pt ≅ x.R :=
  eqToIso (congrArg (fun a ↦ pointRing (animatedAlgebras.piZero k) (𝟙 _) a) x.over) ≪≫
    discreteRingIso x.R

/-- The map of algebras of an edge between points over discrete algebras. -/
def hom {x y : DiscretePoint p} (e : Edge x.pt y.pt) : x.R ⟶ y.R :=
  x.ringIso.inv ≫ pointMap (animatedAlgebras.piZero k) p e ≫ y.ringIso.hom

/-- The map of an edge with given image. -/
theorem hom_eq_of_edge {x y : DiscretePoint p} {e : Edge x.pt y.pt} {φ : x.R ⟶ y.R}
    (h : p.app _ e.edge = (discreteEdge φ).edge) : hom e = φ := by
  have key : ∀ {a b : (animatedAlgebras k) _⦋0⦌} (ha : a = discreteVertex x.R)
      (hb : b = discreteVertex y.R) (f : Edge a b), f.edge = (discreteEdge φ).edge →
      edgeMap (animatedAlgebras.piZero k) f ≫
          eqToHom (congrArg (fun a ↦ pointRing (animatedAlgebras.piZero k) (𝟙 _) a) hb) ≫
          (discreteRingIso y.R).hom =
        eqToHom (congrArg (fun a ↦ pointRing (animatedAlgebras.piZero k) (𝟙 _) a) ha) ≫
          (discreteRingIso x.R).hom ≫ φ := by
    intro a b ha hb f hf
    subst ha hb
    obtain rfl : f = discreteEdge φ := Edge.ext hf
    simp only [eqToHom_refl, Category.id_comp]
    exact edgeMap_discreteEdge φ
  rw [hom, Iso.inv_comp_eq]
  exact (key x.over y.over (e.map p) h).trans (Category.assoc _ _ _).symm

/-- The image of an edge between points over discrete algebras, in the homotopy category, is the
edge of its map. -/
theorem homMk_ofEq {x y : DiscretePoint p} (e : Edge x.pt y.pt) :
    Truncated.HomotopyCategory.homMk (V := (truncation 2).obj (animatedAlgebras k))
        ((e.map p).ofEq x.over y.over).toTruncated =
      Truncated.HomotopyCategory.homMk (discreteEdge (hom e)).toTruncated := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨φ, hφ⟩ := exists_homMk_eq_discreteEdge ((e.map p).ofEq x.over y.over)
  suffices h : hom e = φ by rw [h, hφ]
  have key : ∀ {a b : (animatedAlgebras k) _⦋0⦌} (ha : a = discreteVertex x.R)
      (hb : b = discreteVertex y.R) (f : Edge a b),
      edgeMap (animatedAlgebras.piZero k) (f.ofEq ha hb) =
        eqToHom (congrArg (fun a ↦ pointRing (animatedAlgebras.piZero k) (𝟙 _) a) ha.symm) ≫
          edgeMap (animatedAlgebras.piZero k) f ≫
          eqToHom (congrArg (fun a ↦ pointRing (animatedAlgebras.piZero k) (𝟙 _) a) hb) := by
    intro a b ha hb f
    subst ha hb
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact congrArg (edgeMap (animatedAlgebras.piZero k)) (Edge.ext rfl)
  have h := (key x.over y.over (e.map p)).symm.trans
    (edgeMap_eq_of_homMk_eq (animatedAlgebras.piZero k) hφ).symm
  rw [← cancel_mono (discreteRingIso y.R).inv, ← cancel_epi (discreteRingIso x.R).hom,
    ← Category.assoc (discreteRingIso x.R).hom φ, ← edgeMap_discreteEdge φ, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, ← h]
  simp only [hom, ringIso, Iso.trans_hom, Iso.trans_inv, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  rfl

/-- Composable edges have composable maps. -/
theorem hom_comp {x y z : DiscretePoint p} {a : Edge x.pt y.pt} {b : Edge y.pt z.pt}
    {c : Edge x.pt z.pt} (t : Edge.CompStruct a b c) : hom a ≫ hom b = hom c := by
  have h : pointMap (animatedAlgebras.piZero k) p a ≫ pointMap (animatedAlgebras.piZero k) p b =
      pointMap (animatedAlgebras.piZero k) p c :=
    nerve.homEquiv_comp (t.map (p ≫ animatedAlgebras.piZero k))
  simp only [hom, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% h]

/-- The identity has identity map. -/
@[simp]
theorem hom_id (x : DiscretePoint p) : hom (Edge.id x.pt) = 𝟙 x.R := by
  rw [hom, show pointMap (animatedAlgebras.piZero k) p (Edge.id x.pt) = 𝟙 _ from
    (congrArg nerve.homEquiv (Edge.map_id _ _)).trans (nerve.homEquiv_id _), Category.id_comp,
    Iso.inv_hom_id]

/-- The image of a point under a map over animated algebras. -/
@[simps]
def map (x : DiscretePoint p) (r : P ⟶ P') (hr : r ≫ p' = p) : DiscretePoint p' where
  pt := r.app _ x.pt
  R := x.R
  over := by subst hr; exact x.over

/-- Maps over animated algebras keep the maps of edges. -/
theorem hom_map {x y : DiscretePoint p} (e : Edge x.pt y.pt) (r : P ⟶ P') (hr : r ≫ p' = p) :
    hom (x := x.map r hr) (y := y.map r hr) (e.map r) = hom e := by
  subst hr
  rfl

/-- Edges out of an initial point to one point have one map. -/
theorem hom_eq_of_isStronglyInitial [Quasicategory P] {x y : DiscretePoint p}
    (hx : IsStronglyInitial x.pt) (e e' : Edge x.pt y.pt) : hom e = hom e' :=
  congrArg (fun f ↦ x.ringIso.inv ≫ f ≫ y.ringIso.hom)
    (pointMap_eq_of_isStronglyInitial _ hx e e')

variable (hp : leftFibrations p)
include hp

/-- **Factorisation.**  An edge factors through another one with the same source as soon as the
maps do, by an edge over the factor. -/
theorem exists_factor {x y z : DiscretePoint p} (a : Edge x.pt y.pt) (a' : Edge x.pt z.pt)
    {φ : y.R ⟶ z.R} (h : hom a ≫ φ = hom a') :
    ∃ w : Edge y.pt z.pt, p.app _ w.edge = (discreteEdge φ).edge ∧
      Nonempty (Edge.CompStruct a w a') := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨τ⟩ := (TwoCells.nonempty_compStruct_iff ((a.map p).ofEq x.over y.over)
    (discreteEdge φ) ((a'.map p).ofEq x.over z.over)).2 (by
      rw [homMk_ofEq, homMk_ofEq, ← h]
      exact (TwoCells.nonempty_compStruct_iff _ _ _).1
        ⟨(nerve.nonempty_compStruct_iff (hom a) φ (hom a ≫ φ)).2 rfl |>.some.map
          (animatedAlgebras.ofAlgebraFunctor k)⟩)
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hp.exists_triangle a.edge a'.edge τ.simplex
    (a.src_eq.trans a'.src_eq.symm) τ.d₂ τ.d₁
  refine ⟨Edge.mk (P.δ 0 σ) ?_ ?_, ?_, ⟨Edge.CompStruct.mk σ hσ₂ rfl hσ₁⟩⟩
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm.trans
      ((congrArg (P.δ 0) hσ₂).trans a.tgt_eq)
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).symm.trans
      ((congrArg (P.δ 0) hσ₁).trans a'.tgt_eq)
  · change p.app _ (P.δ 0 σ) = _
    rw [δ_naturality_apply, hσ, τ.d₀]

/-- An edge can be moved to lie over its map. -/
theorem exists_edge_over {x y : DiscretePoint p} (e : Edge x.pt y.pt) :
    ∃ e' : Edge x.pt y.pt, p.app _ e'.edge = (discreteEdge (hom e)).edge ∧
      Nonempty (Edge.CompStruct (Edge.id x.pt) e' e) :=
  exists_factor hp (Edge.id x.pt) e (by rw [hom_id, Category.id_comp])

/-- Edges compose. -/
theorem exists_comp {x y z : DiscretePoint p} (a : Edge x.pt y.pt) (b : Edge y.pt z.pt) :
    ∃ c : Edge x.pt z.pt, hom c = hom a ≫ hom b := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj P) a.toTruncated ≫
      Truncated.HomotopyCategory.homMk b.toTruncated)
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff a b c).2 hc.symm
  exact ⟨c, (hom_comp t).symm⟩

/-- A point pushes forward along every map of its algebra. -/
theorem exists_lift (x : DiscretePoint p) {S : CommAlgCat.{u} k} (φ : x.R ⟶ S) :
    ∃ (y : P _⦋0⦌) (hy : p.app _ y = discreteVertex S) (e : Edge x.pt y),
      p.app _ e.edge = (discreteEdge φ).edge ∧ hom (y := ⟨y, S, hy⟩) e = φ := by
  obtain ⟨y, e, hy, he⟩ := hp.exists_edge_lift x.pt ((discreteEdge φ).ofEq x.over.symm rfl)
  exact ⟨y, hy, e, he, hom_eq_of_edge (y := ⟨y, S, hy⟩) he⟩

/-- An edge whose map is an isomorphism is invertible. -/
theorem isInvertibleEdge {x y : DiscretePoint p} (e : Edge x.pt y.pt) [IsIso (hom e)] :
    InfinityCat.IsInvertibleEdge e := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  have h : InfinityCat.IsInvertibleEdge ((e.map p).ofEq x.over y.over) :=
    (CoreKan.isInvertibleEdge_iff_isIso _).2 (homMk_ofEq e ▸
      (CoreKan.isInvertibleEdge_iff_isIso _).1
        ((isInvertibleEdge_edgeMk_of_isIso (hom e)).map (animatedAlgebras.ofAlgebraFunctor k)))
  exact (isInvertibleEdge_iff_edge e).2
    (hp.isInvertibleEdge_of_map ((isInvertibleEdge_iff_edge _).1 h))

/-- A point reached from an initial point by an edge whose map is an isomorphism is initial. -/
theorem isStronglyInitial {x y : DiscretePoint p} (hx : IsStronglyInitial x.pt)
    (e : Edge x.pt y.pt) [IsIso (hom e)] : IsStronglyInitial y.pt := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct (isInvertibleEdge hp e)
  exact hx.of_invStruct (I.ofEq rfl)

end DiscretePoint

/-- The map of rings of an edge with other names for its ends. -/
theorem eqToHom_comp_edgeMap_ofEq {D : SSet.{u + 1}} (F : D ⟶ nerve (CommAlgCat.{u} k))
    {z A w B : D _⦋0⦌} (h₁ : z = A) (h₂ : w = B) (g : Edge z w) :
    eqToHom (congrArg (fun z ↦ pointRing F (𝟙 _) z) h₁) ≫ edgeMap F (g.ofEq h₁ h₂) =
      InfinityCat.NerveEdge.hom ((g.map F).ofEq rfl (congrArg (F.app _) h₂)) := by
  subst h₁ h₂
  rw [eqToHom_refl, Category.id_comp]
  exact congrArg nerve.homEquiv (Edge.ext rfl)

/-- The map of rings of an edge, with another name for its end. -/
theorem edgeMap_comp_eqToHom {D : SSet.{u + 1}} (F : D ⟶ nerve (CommAlgCat.{u} k))
    {x y y' : D _⦋0⦌} (h : y = y') (g : Edge x y) :
    edgeMap F g ≫ eqToHom (congrArg (fun z ↦ pointRing F (𝟙 _) z) h) =
      InfinityCat.NerveEdge.hom ((g.map F).ofEq rfl (congrArg (F.app _) h)) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact congrArg nerve.homEquiv (Edge.ext rfl)

/-- An edge from an animated algebra to a discrete one realises each map out of its `π₀`. -/
theorem exists_edge_discreteVertex (A : (animatedAlgebras k) _⦋0⦌) {R : CommAlgCat.{u} k}
    (φ : pointRing (animatedAlgebras.piZero k) (𝟙 _) A ⟶ R) :
    ∃ e : Edge A (discreteVertex R),
      edgeMap (animatedAlgebras.piZero k) e ≫ (discreteRingIso R).hom = φ := by
  obtain ⟨hA, hN, ⟨adj⟩⟩ := exists_adjunction_piZero (k := k)
  have := animatedAlgebras.quasicategory k
  have hq : leftFibrations (altSlice.forget (SSet.const A : Δ[0] ⟶ animatedAlgebras k)) :=
    altSlice.leftFibrations_forget _
  obtain ⟨c, hc, hcA⟩ := exists_slice_vertex A
  let χ : R ⟶ R := (discreteRingIso R).inv ≫ adj.counitHom (nerveEquiv.symm R)
  obtain ⟨y, hy, a, ha⟩ := adj.exists_pointHom_eq hq hc (b := nerveEquiv.symm R)
    (eqToHom (congrArg (fun z ↦ pointRing (animatedAlgebras.piZero k) (𝟙 _) z) hcA) ≫ φ)
  let e₀ : Edge A (discreteVertex R) := (a.map (altSlice.forget _)).ofEq hcA hy
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj (animatedAlgebras k))
      e₀.toTruncated ≫ Truncated.HomotopyCategory.homMk (discreteEdge χ).toTruncated)
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff e₀ (discreteEdge χ) e).2 he.symm
  refine ⟨e, ?_⟩
  rw [← edgeMap_comp _ t, Category.assoc, edgeMap_discreteEdge]
  refine (congrArg (edgeMap (animatedAlgebras.piZero k) e₀ ≫ ·)
    (Iso.hom_inv_id_assoc (discreteRingIso R) _)).trans ?_
  refine (cancel_epi (eqToHom
    (congrArg (fun z ↦ pointRing (animatedAlgebras.piZero k) (𝟙 _) z) hcA))).1
      (Eq.trans ?_ ha)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ adj.counitHom _)
    (eqToHom_comp_edgeMap_ofEq (animatedAlgebras.piZero k) hcA hy _))

/-- Every point has an edge to a point over a given algebra realising a given map out of `π₀`. -/
theorem exists_edge_discretePoint {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k}
    (hp : leftFibrations p) (y : P _⦋0⦌) {R : CommAlgCat.{u} k}
    (φ : pointRing (animatedAlgebras.piZero k) p y ⟶ R) :
    ∃ (z : P _⦋0⦌) (hz : p.app _ z = discreteVertex R) (e : Edge y z),
      pointMap (animatedAlgebras.piZero k) p e ≫
        (DiscretePoint.ringIso ⟨z, R, hz⟩).hom = φ := by
  obtain ⟨d, hd⟩ := exists_edge_discreteVertex (p.app _ y) φ
  obtain ⟨z, e, hz, he⟩ := hp.exists_edge_lift y d
  refine ⟨z, hz, e, ?_⟩
  have key : ∀ {b : (animatedAlgebras k) _⦋0⦌} (hb : b = discreteVertex R)
      (f : Edge (p.app _ y) b), f.edge = d.edge →
      edgeMap (animatedAlgebras.piZero k) f ≫
        eqToHom (congrArg (fun a ↦ pointRing (animatedAlgebras.piZero k) (𝟙 _) a) hb) ≫
          (discreteRingIso R).hom = φ := by
    intro b hb f hf
    subst hb
    obtain rfl : f = d := Edge.ext hf
    rw [eqToHom_refl, Category.id_comp, hd]
  exact key hz (e.map p) he

end DerivedGeometry
