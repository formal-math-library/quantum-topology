/-
The vectors of bundles at the objects of the stabilised surfaces.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.TransportClause
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.SurfaceValue

/-!
# Vectors at the objects of surfaces

A planar closed surface stabilises to an object of the closed cells of the bordisms of dimension
three, which a further isomorphism may shift to a chosen object.  The vectors of the classes of
bundles on the surface, read in a category by a functor, then live at the value of the chosen
object, and the value of the shifted stabilisation of a path of structured surfaces carries them
to those of the pull-backs.  This gives the isomorphism between two surfaces along a homeomorphism
and the clause of transport.

## Main definitions and results

* `FusionFieldTheory.surfaceVector`: the vectors.
* `FusionFieldTheory.shiftIso`: the object of a planar surface at a chosen object.
* `FusionFieldTheory.map_shift_pathHom`: the value of the shifted stabilised path.
* `FusionFieldTheory.surfaceVector_comp_shift`, `FusionFieldTheory.exists_surfaceIso`: **along
  paths of surfaces.**
* `FusionFieldTheory.exists_transport_stabilised`: **the transport clause** in closed cells.
-/

open CategoryTheory Opposite Simplicial Bundle MonoidalCategory BordismB HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace FiniteGauge FiniteGauge.PrincipalBundleB Topology Set
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

open Stabilise

/-- An object equal to the image of one, shifted to the image of a chosen object. -/
def imageShiftIso {W V : NUpleSimplicialSpace.{0} 1} (F : W ⟶ V) {c : V.Obj} {b : W.Obj}
    (h : c = objMap F b) {y : hoCat W} (s : hoCat.mk b ≅ y) :
    hoCat.mk c ≅ (hoCat.map F).obj y :=
  eqToIso (congrArg hoCat.mk h) ≪≫ (hoCat.map F).mapIso s

/-- The morphism of a path between two such objects, read at the shifts. -/
theorem map_imageShift {W V : NUpleSimplicialSpace.{0} 1} (F : W ⟶ V) {c c' : V.Obj}
    {b b' : W.Obj} (h : c = objMap F b) (h' : c' = objMap F b') {y y' : hoCat W}
    (s : hoCat.mk b ≅ y) (s' : hoCat.mk b' ≅ y') (f : hoCat.mk b ⟶ hoCat.mk b')
    (g : hoCat.mk c ⟶ hoCat.mk c') {k : hoCat.mk (objMap F b) ⟶ hoCat.mk (objMap F b')}
    (hk : (hoCat.map F).map f = k)
    (e : eqToHom (congrArg hoCat.mk h) ≫ k = g ≫ eqToHom (congrArg hoCat.mk h')) :
    (hoCat.map F).map (s.inv ≫ f ≫ s'.hom) =
      (imageShiftIso F h s).inv ≫ g ≫ (imageShiftIso F h' s').hom := by
  subst h h'
  have e' : k = g := (Category.id_comp k).symm.trans (e.trans (Category.comp_id g))
  subst e'
  exact ((Functor.map_comp _ _ _).trans
      (congrArg (CategoryStruct.comp _) (Functor.map_comp _ _ _))).trans
    (congrArg₂ CategoryStruct.comp (Category.comp_id _).symm
      (congrArg₂ CategoryStruct.comp hk (Category.id_comp _).symm))

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  (hΦ : IsStabilisingIso Φ)
  {D : NUpleSimplicialSpace.{0} 1} (Z : closedCells 2 (n := 1) (oriented E') ⟶ D)

/-- The objects of the closed planar surfaces under a map out of the closed cells of the bordisms
of dimension three. -/
abbrev stabilisedObj : (closedCells 2 (n := 0) (planar E)).obj (op (zeroIndex 0)) ⟶
    D.obj (op (zeroIndex 1)) :=
  stabilisedCells hΦ ≫ Z.app (op (zeroIndex 1))

variable {p p' : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
  (hp : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) p)
  (hp' : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) p')
  {q q' : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
  (hpq : (stabiliseLevel hΦ).app (op ⦋0⦌) p = q) (hpq' : (stabiliseLevel hΦ).app (op ⦋0⦌) p' = q')
  (hq : closedCells.HasUnitFaces 2 (n := 1) (oriented E') (zeroIndex 1) q)
  (hq' : closedCells.HasUnitFaces 2 (n := 1) (oriented E') (zeroIndex 1) q')
  {x x' : hoCat (closedCells 2 (n := 1) (oriented E'))}

include hpq in
/-- The object of a planar surface is the image of that of its stabilisation. -/
theorem stabilisedObj_app_ofCell :
    (stabilisedObj hΦ Z).app (op ⦋0⦌)
        (closedCells.ofCell 2 (n := 0) (planar E) (zeroIndex 0) p hp) =
      objMap Z (surfaceObj q hq) :=
  congrArg ((Z.app (op (zeroIndex 1))).app (op ⦋0⦌)) (stabilisedCells_app_ofCell hΦ hp hpq hq)

/-- The object of a planar surface, shifted from that of its stabilisation to a chosen object. -/
def shiftIso (s : hoCat.mk (surfaceObj q hq) ≅ x) :
    hoCat.mk (X := D) ((stabilisedObj hΦ Z).app (op ⦋0⦌)
        (closedCells.ofCell 2 (n := 0) (planar E) (zeroIndex 0) p hp)) ≅ (hoCat.map Z).obj x :=
  imageShiftIso Z (stabilisedObj_app_ofCell hΦ Z hp hpq hq) s

variable (σ : Δ[1] ⟶ ((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0))))
  (hσ : HasUnitFaceFamily 2 (planar E) (zeroIndex 0) σ)

include hp hpq in
/-- The end of the stabilised closed cells of a path of surfaces. -/
theorem intervalVertex_comp_stabilisedLift (i : Fin 2)
    (hi : StableStrTuple.spatial (fun _ : Fin 1 => i) (SSet.yonedaEquiv σ) = p) :
    intervalVertex i ≫ familyLift 2 (n := 1) (oriented E') (zeroIndex 1) (σ ≫ stabiliseLevel hΦ)
        (hasUnitFaceFamily_stabiliseLevel hΦ hσ) = SSet.const (surfaceObj q hq) := by
  rw [← familyLift_comp_stabilisedCells hΦ σ hσ]
  exact (intervalVertex_comp_familyLift_comp (stabilisedCells hΦ) hp σ hσ i hi).trans
    (congrArg SSet.const (stabilisedCells_app_ofCell hΦ hp hpq hq))

/-- The shifted stabilisation of a path of surfaces. -/
def shiftedPathHom (s : hoCat.mk (surfaceObj q hq) ≅ x) (s' : hoCat.mk (surfaceObj q' hq') ≅ x')
    (h₀ : StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) (SSet.yonedaEquiv σ) = p)
    (h₁ : StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) (SSet.yonedaEquiv σ) = p') :
    x ⟶ x' :=
  s.inv ≫ pathHom _ (intervalVertex_comp_stabilisedLift hΦ hp hpq hq σ hσ 0 h₀)
    (intervalVertex_comp_stabilisedLift hΦ hp' hpq' hq' σ hσ 1 h₁) ≫ s'.hom

variable (s : hoCat.mk (surfaceObj q hq) ≅ x) (s' : hoCat.mk (surfaceObj q' hq') ≅ x')
  (hσ₀ : StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) (SSet.yonedaEquiv σ) = p)
  (hσ₁ : StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) (SSet.yonedaEquiv σ) = p')

/-- The shifted stabilisation of a path of surfaces is an isomorphism. -/
theorem isIso_shiftedPathHom :
    IsIso (shiftedPathHom hΦ hp hp' hpq hpq' hq hq' σ hσ s s' hσ₀ hσ₁) :=
  have := isIso_pathHom _ (intervalVertex_comp_stabilisedLift hΦ hp hpq hq σ hσ 0 hσ₀)
    (intervalVertex_comp_stabilisedLift hΦ hp' hpq' hq' σ hσ 1 hσ₁)
  inferInstanceAs (IsIso (s.inv ≫ _ ≫ s'.hom))

/-- The value of the shifted stabilisation of a path of surfaces is the morphism of the path under
the map to the objects, read at the shifts. -/
theorem map_shift_pathHom :
    (hoCat.map Z).map (shiftedPathHom hΦ hp hp' hpq hpq' hq hq' σ hσ s s' hσ₀ hσ₁) =
      (shiftIso hΦ Z hp hpq hq s).inv ≫
        pathHom (familyLift 2 (planar E) (zeroIndex 0) σ hσ ≫ stabilisedObj hΦ Z)
          (intervalVertex_comp_familyLift_comp (stabilisedObj hΦ Z) hp σ hσ 0 hσ₀)
          (intervalVertex_comp_familyLift_comp (stabilisedObj hΦ Z) hp' σ hσ 1 hσ₁) ≫
        (shiftIso hΦ Z hp' hpq' hq' s').hom := by
  have e₀ := stabilisedObj_app_ofCell hΦ Z hp hpq hq
  have e₁ := stabilisedObj_app_ofCell hΦ Z hp' hpq' hq'
  have g₀ := (intervalVertex_comp_familyLift_comp (stabilisedObj hΦ Z) hp σ hσ 0 hσ₀).trans
    (congrArg SSet.const e₀)
  have g₁ := (intervalVertex_comp_familyLift_comp (stabilisedObj hΦ Z) hp' σ hσ 1 hσ₁).trans
    (congrArg SSet.const e₁)
  have k := eqToHom_comp_pathHom e₀ e₁ rfl
    (intervalVertex_comp_familyLift_comp (stabilisedObj hΦ Z) hp σ hσ 0 hσ₀)
    (intervalVertex_comp_familyLift_comp (stabilisedObj hΦ Z) hp' σ hσ 1 hσ₁) g₀ g₁
  have k' := pathHom_comp_stabilisedCells hΦ Z σ hσ
    (intervalVertex_comp_stabilisedLift hΦ hp hpq hq σ hσ 0 hσ₀)
    (intervalVertex_comp_stabilisedLift hΦ hp' hpq' hq' σ hσ 1 hσ₁) g₀ g₁
  exact map_imageShift Z e₀ e₁ s s' _ _ k'.symm k

section Vectors

variable {B : Type} [TopologicalSpace B] {G : Type} [Group G]
  {C : Type*} [Category C] {one : C} (Λ : hoCat D ⥤ C)
  (v : ∀ c, one ⟶ Λ.obj (hoCat.mk ((colourlessObj B (stabilisedObj hΦ Z)).app (op ⦋0⦌) c)))
  (hv : IsPathNatural B (stabilisedObj hΦ Z) Λ v)
  (W : PrincipalBundleB G B) [Nonempty W.TotalSpace]
  (hW : ∀ (k : ℕ) (w : W.TotalSpace), Subsingleton (HomotopyGroup.Pi k W.TotalSpace w))
  {d : ℕ} {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
  (hS : ∀ y : S, ∃ c : OpenPartialHomeomorph S (Fin d → ℝ), y ∈ c.source)
  {r : ℕ} {e : C(S, (Fin r → ℝ) × (Fin 2 → ℝ))} (he : Function.Injective e)
  (hsupp : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0) = range (surfacePoints e))

/-- The vector of a class of bundles on a planar surface, at the value of the object to which the
object of its stabilisation is shifted. -/
def surfaceVector (P : BundleClass G S) : one ⟶ (hoCat.map Z ⋙ Λ).obj x :=
  bundleVector (stabilisedObj hΦ Z) Λ v W hW hS hp (surfacePoints e) (isEmbedding_surfacePoints he)
    hsupp P ≫ Λ.map (shiftIso hΦ Z hp hpq hq s).hom

variable {S' : Type} [TopologicalSpace S'] [CompactSpace S'] [T2Space S']
  (hS' : ∀ y : S', ∃ c : OpenPartialHomeomorph S' (Fin d → ℝ), y ∈ c.source)
  {r' : ℕ} {e' : C(S', (Fin r' → ℝ) × (Fin 2 → ℝ))} (he' : Function.Injective e')
  (hsupp' : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p'.1.2 0) = range (surfacePoints e'))
  (h : S ≃ₜ S') (Φ₁ : C(ℝ × S, TotalInf 2 1)) (hinj : Function.Injective Φ₁)
  (hrange : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((SSet.yonedaEquiv σ).1.2 0) = range Φ₁)
  (htime : ∀ t y, (Φ₁ (t, y)).2.2.1 1 = t)
  (hΦ₀ : ∀ y, atVertex (Φ₁ (0, y)) = surfacePoints e y)
  (hΦ₁ : ∀ y, atVertex (Φ₁ (1, y)) = surfacePoints e' (h y))

include hv hinj hrange htime hΦ₀ hΦ₁ in
/-- **The vectors along a path of surfaces.** The value of its shifted stabilisation carries the
vector of a class to that of the pull-back along the inverse. -/
theorem surfaceVector_comp_shift (P : BundleClass G S) :
    surfaceVector hΦ Z hp hpq hq s Λ v W hW hS he hsupp P ≫
        (hoCat.map Z ⋙ Λ).map (shiftedPathHom hΦ hp hp' hpq hpq' hq hq' σ hσ s s' hσ₀ hσ₁) =
      surfaceVector hΦ Z hp' hpq' hq' s' Λ v W hW hS' he' hsupp'
        (classPullback (h.symm : C(S', S)) P) := by
  rw [surfaceVector, surfaceVector, Functor.comp_map, Category.assoc, ← Λ.map_comp,
    map_shift_pathHom, Iso.hom_inv_id_assoc, Λ.map_comp, ← Category.assoc,
    bundleVector_comp_motion (stabilisedObj hΦ Z) Λ v hv W hW hS hS' hp hp' he he' hsupp hsupp' h σ
      hσ hσ₀ hσ₁ Φ₁ hinj hrange htime hΦ₀ hΦ₁ P]

include hv hinj hrange htime hΦ₀ hΦ₁ in
/-- **Homeomorphic surfaces.** An isomorphism, the value of the shifted stabilised path, carries
the vectors of one surface to those of the other. -/
theorem exists_surfaceIso :
    ∃ T₀ : (hoCat.map Z ⋙ Λ).obj x ≅ (hoCat.map Z ⋙ Λ).obj x',
      T₀.hom = (hoCat.map Z ⋙ Λ).map
          (shiftedPathHom hΦ hp hp' hpq hpq' hq hq' σ hσ s s' hσ₀ hσ₁) ∧
      ∀ P, surfaceVector hΦ Z hp hpq hq s Λ v W hW hS he hsupp P ≫
          T₀.hom =
        surfaceVector hΦ Z hp' hpq' hq' s' Λ v W hW hS' he' hsupp'
          (classPullback (h.symm : C(S', S)) P) :=
  have := isIso_shiftedPathHom hΦ hp hp' hpq hpq' hq hq' σ hσ s s' hσ₀ hσ₁
  ⟨(hoCat.map Z ⋙ Λ).mapIso (asIso (shiftedPathHom hΦ hp hp' hpq hpq' hq hq' σ hσ s s' hσ₀ hσ₁)),
    rfl, surfaceVector_comp_shift hΦ Z hp hp' hpq hpq' hq hq' σ hσ s s' hσ₀ hσ₁ Λ v hv W hW hS he
      hsupp hS' he' hsupp' h Φ₁ hinj hrange htime hΦ₀ hΦ₁⟩

end Vectors

section Transport

variable {B : Type} [TopologicalSpace B] {G : Type} [Group G]
  {C : Type*} [Category C] {one : C} (Λ : hoCat D ⥤ C)
  (v : ∀ c, one ⟶ Λ.obj (hoCat.mk ((colourlessObj B (stabilisedObj hΦ Z)).app (op ⦋0⦌) c)))
  (hv : IsPathNatural B (stabilisedObj hΦ Z) Λ v)
  (W : PrincipalBundleB G B) [Nonempty W.TotalSpace]
  (hW : ∀ (k : ℕ) (w : W.TotalSpace), Subsingleton (HomotopyGroup.Pi k W.TotalSpace w))
  {d : ℕ}
  {L : ClosedOrientedManifold 2} [CompactSpace L.carrier] [T2Space L.carrier]
  (hL : ∀ y : L.carrier, ∃ c : OpenPartialHomeomorph L.carrier (Fin d → ℝ), y ∈ c.source)
  {r₀ : ℕ} {eL : C(L.carrier, (Fin r₀ → ℝ) × (Fin 2 → ℝ))} (heL : Function.Injective eL)
  (hsuppL : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0) = range (surfacePoints eL))

include hv in
/-- **The transport clause in closed cells.** If the cell of a bordism followed by the cylinder of
a diffeomorphism is the cell of the bordism followed by the shifted stabilisation of a path of
structured surfaces that moves each point to its image, then the clause holds at the vectors. -/
theorem exists_transport_stabilised {x₀ : hoCat (closedCells 2 (n := 1) (oriented E'))}
    (i : (hoCat.map Z ⋙ Λ).obj x₀ ≅ one)
    (a : (ClosedOrientedManifold.empty 2 ⟶ L) → (x₀ ⟶ x))
    (f : ClosedOrientedManifold.empty 2 ⟶ L)
    (hmap : ∀ (φ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier)
      (hφ : L.orientation.Preserves L.orientation φ),
      ∃ (σ : Δ[1] ⟶ ((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0))))
        (hσ : HasUnitFaceFamily 2 (planar E) (zeroIndex 0) σ)
        (hσ₀ : StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) (SSet.yonedaEquiv σ) = p)
        (hσ₁ : StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) (SSet.yonedaEquiv σ) = p)
        (Φ₁ : C(ℝ × L.carrier, TotalInf 2 1)),
        Function.Injective Φ₁ ∧
        GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((SSet.yonedaEquiv σ).1.2 0) = range Φ₁ ∧
        (∀ t y, (Φ₁ (t, y)).2.2.1 1 = t) ∧
        (∀ y, atVertex (Φ₁ (0, y)) = surfacePoints eL y) ∧
        (∀ y, atVertex (Φ₁ (1, y)) = surfacePoints eL (φ y)) ∧
        a (f ≫ (ClosedOrientedManifold.isoOfDiffeo φ hφ).hom) =
          a f ≫ shiftedPathHom hΦ hp hp hpq hpq hq hq σ hσ s s hσ₀ hσ₁)
    (φ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier) (hφ : L.orientation.Preserves L.orientation φ) :
    ∃ T : (hoCat.map Z ⋙ Λ).obj x ⟶ (hoCat.map Z ⋙ Λ).obj x,
      (∀ P, surfaceVector hΦ Z hp hpq hq s Λ v W hW hL heL hsuppL P ≫
          T =
        surfaceVector hΦ Z hp hpq hq s Λ v W hW hL heL hsuppL
          (classPullback (ContinuousMap.mk φ.symm φ.symm.continuous) P)) ∧
      i.inv ≫ (hoCat.map Z ⋙ Λ).map (a (f ≫ (ClosedOrientedManifold.isoOfDiffeo φ hφ).hom)) =
        (i.inv ≫ (hoCat.map Z ⋙ Λ).map (a f)) ≫ T :=
  exists_transport (stabilisedObj hΦ Z) Λ v hv W hW hp hL heL hsuppL
    (hoCat.map Z) i (shiftIso hΦ Z hp hpq hq s) a f (fun φ hφ => by
      obtain ⟨σ, hσ, hσ₀, hσ₁, Φ₁, h₁, h₂, h₃, h₄, h₅, ha⟩ := hmap φ hφ
      exact ⟨σ, hσ, hσ₀, hσ₁, Φ₁, _, h₁, h₂, h₃, h₄, h₅, ha,
        map_shift_pathHom hΦ Z hp hp hpq hpq hq hq σ hσ s s hσ₀ hσ₁⟩) φ hφ

end Transport

end FusionFieldTheory
