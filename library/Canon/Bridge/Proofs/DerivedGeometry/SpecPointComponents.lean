import Canon.Bridge.Proofs.DerivedGeometry.SpecUnderlyingScheme
import Canon.Lemmas.DerivedGeometry.MappingPrestack.FieldPoints

/-!
# The components of the points of an affine prestack

A point of `Spec A` over `B` is an arrow `A → B`, so it gives a map `π₀ A → π₀ B`, natural along
edges of points.  The classical points over `S` thus give maps `π₀ A → S`, and two classical
points are joined over a map of algebras exactly when their maps are compatible.

## Main results

* `DerivedGeometry.Prestack.Spec.pointPiZero`: the map, with its naturality `pointPiZero_of_edge`.
* `DerivedGeometry.Prestack.Spec.exists_edge_of_classicalPiZero_comp`: edges of classical points.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry.Prestack.Spec

variable {k : Type u} [CommRing k] {A : (animatedAlgebras k) _⦋0⦌}

/-- A point of `Spec A` as an arrow out of `A`. -/
def pointArrow (p : (Prestack.Spec A).points _⦋0⦌) {B : (animatedAlgebras k) _⦋0⦌}
    (hp : (Prestack.Spec A).proj.app _ p = B) : SSet.Edge A B :=
  (homotopyEdge (altSlice.eval A) p).ofEq
    ((congrArg (fun m : (Prestack.Spec A).points ⟶ animatedAlgebras k => m.app _ p)
      altSlice.ι₀_eval).trans (congrArg (fun m => (animatedAlgebras k).map m A)
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)) |>.trans
          (Functor.map_id_apply (animatedAlgebras k) _ A)))
    ((congrArg (fun m : (Prestack.Spec A).points ⟶ animatedAlgebras k => m.app _ p)
      altSlice.ι₁_eval).trans hp)

/-- The map on components of a point. -/
def pointPiZero (p : (Prestack.Spec A).points _⦋0⦌) {B : (animatedAlgebras k) _⦋0⦌}
    (hp : (Prestack.Spec A).proj.app _ p = B) :
    nerveEquiv ((animatedAlgebras.piZero k).app _ A) ⟶
      nerveEquiv ((animatedAlgebras.piZero k).app _ B) :=
  nerve.homEquiv ((pointArrow p hp).map (animatedAlgebras.piZero k))

/-- The maps of points are natural along edges. -/
theorem pointPiZero_of_edge {p p' : (Prestack.Spec A).points _⦋0⦌}
    {B B' : (animatedAlgebras k) _⦋0⦌} (hp : (Prestack.Spec A).proj.app _ p = B)
    (hp' : (Prestack.Spec A).proj.app _ p' = B') (a : SSet.Edge p p') (f : SSet.Edge B B')
    (hf : (Prestack.Spec A).proj.app _ a.edge = f.edge) :
    pointPiZero p' hp' =
      pointPiZero p hp ≫ nerve.homEquiv (f.map (animatedAlgebras.piZero k)) := by
  subst hp hp'
  let H := altSlice.eval A
  have h₀ : (a.map (ι₀ ≫ H)).edge = (SSet.Edge.id A).edge := by
    refine (congrArg (fun m : (Prestack.Spec A).points ⟶ animatedAlgebras k => m.app _ a.edge)
      altSlice.ι₀_eval).trans ?_
    exact congrArg (fun g => (animatedAlgebras k).map g A)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  have h₁ : (a.map (ι₁ ≫ H)).edge = f.edge :=
    (congrArg (fun m : (Prestack.Spec A).points ⟶ animatedAlgebras k => m.app _ a.edge)
      altSlice.ι₁_eval).trans hf
  let U := homotopyUpper H a
  let L := homotopyLower H a
  let D : SSet.Edge A ((Prestack.Spec A).proj.app _ p') :=
    SSet.Edge.mk (homotopyDiagonal H a).edge
      ((homotopyDiagonal H a).src_eq.trans ((pointArrow p rfl).src_eq.symm.trans
        (homotopyEdge H p).src_eq).symm)
      ((homotopyDiagonal H a).tgt_eq.trans ((pointArrow p' rfl).tgt_eq.symm.trans
        (homotopyEdge H p').tgt_eq).symm)
  have upper : SSet.Edge.CompStruct (SSet.Edge.id A) (pointArrow p' rfl) D :=
    SSet.Edge.CompStruct.mk U.simplex (U.d₂.trans h₀) U.d₀ U.d₁
  have lower : SSet.Edge.CompStruct (pointArrow p rfl) f D :=
    SSet.Edge.CompStruct.mk L.simplex L.d₂ (L.d₀.trans h₁) L.d₁
  have hu := nerve.homEquiv_comp (upper.map (animatedAlgebras.piZero k))
  have hl := nerve.homEquiv_comp (lower.map (animatedAlgebras.piZero k))
  rw [SSet.Edge.map_id] at hu
  exact ((Category.id_comp _).symm.trans
    ((congrArg (· ≫ _) (nerve.homEquiv_id _)).symm.trans hu)).trans hl.symm

/-- The point of an arrow has the map of the arrow on components. -/
theorem pointPiZero_edgePoint {B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B)
    (hp : (Prestack.Spec A).proj.app _ (Prestack.Spec.edgePoint e) = B) :
    pointPiZero (Prestack.Spec.edgePoint e) hp =
      nerve.homEquiv (e.map (animatedAlgebras.piZero k)) :=
  congrArg (fun a => nerve.homEquiv (SSet.Edge.map a (animatedAlgebras.piZero k)))
    (SSet.Edge.ext (e := pointArrow (Prestack.Spec.edgePoint e) hp)
      (SSet.yonedaEquiv_symm_app_id e.edge))

/-- The identity point has the identity on components. -/
theorem pointPiZero_identityPoint (A : (animatedAlgebras k) _⦋0⦌) :
    pointPiZero (Prestack.Spec.identityPoint A) (Prestack.Spec.proj_identityPoint A) = 𝟙 _ := by
  have h : pointArrow (Prestack.Spec.identityPoint A) (Prestack.Spec.proj_identityPoint A) =
      SSet.Edge.id A :=
    SSet.Edge.ext (congrArg (fun g => (animatedAlgebras k).map g A)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)))
  rw [pointPiZero, h, SSet.Edge.map_id]
  exact nerve.homEquiv_id _

/-- The identity point of any presentation of its algebra has an invertible map on components. -/
theorem isIso_pointPiZero_of_eq_identityPoint {p : (Prestack.Spec A).points _⦋0⦌}
    (hp₀ : p = Prestack.Spec.identityPoint A) {B : (animatedAlgebras k) _⦋0⦌}
    (hp : (Prestack.Spec A).proj.app _ p = B) : IsIso (pointPiZero p hp) := by
  subst hp₀
  obtain rfl : B = A := hp.symm.trans (Prestack.Spec.proj_identityPoint A)
  rw [pointPiZero_identityPoint]
  infer_instance

/-- Maps of affine prestacks multiply the maps of points by that of the image of the identity. -/
theorem pointPiZero_app {B : (animatedAlgebras k) _⦋0⦌} (φ : Prestack.Spec B ⟶ Prestack.Spec A)
    {q : (Prestack.Spec B).points _⦋0⦌} {C : (animatedAlgebras k) _⦋0⦌}
    (hid : (Prestack.Spec A).proj.app _
      ((Prestack.Hom.points φ).app _ (Prestack.Spec.identityPoint B)) = B)
    (hq : (Prestack.Spec B).proj.app _ q = C)
    (hφq : (Prestack.Spec A).proj.app _ ((Prestack.Hom.points φ).app _ q) = C) :
    pointPiZero ((Prestack.Hom.points φ).app _ q) hφq =
      pointPiZero ((Prestack.Hom.points φ).app _ (Prestack.Spec.identityPoint B)) hid ≫
        pointPiZero q hq := by
  have := animatedAlgebras.quasicategory k
  let b := ((HomInitial.isStronglyInitial_identity B).nonempty_edge q).some
  let g := (b.map (Prestack.Spec B).proj).ofEq (Prestack.Spec.proj_identityPoint B) hq
  rw [pointPiZero_of_edge (Prestack.Spec.proj_identityPoint B) hq b g rfl,
    pointPiZero_identityPoint, Category.id_comp]
  exact pointPiZero_of_edge hid hφq (b.map (Prestack.Hom.points φ)) g
    (congrArg (fun m => m.app _ b.edge) (Prestack.Hom.points_proj φ))

/-- The maps of the images of all points factor through that of the image of the identity. -/
theorem exists_pointPiZero_app_eq_comp {B C : (animatedAlgebras k) _⦋0⦌}
    (φ : Prestack.Spec B ⟶ Prestack.Spec A) {p : (Prestack.Spec B).points _⦋0⦌}
    (hp : p = Prestack.Spec.identityPoint B)
    (hφp : (Prestack.Spec A).proj.app _ ((Prestack.Hom.points φ).app _ p) = C)
    (q : (Prestack.Spec B).points _⦋0⦌) {D : (animatedAlgebras k) _⦋0⦌}
    (hq : (Prestack.Spec B).proj.app _ q = D)
    (hφq : (Prestack.Spec A).proj.app _ ((Prestack.Hom.points φ).app _ q) = D) :
    ∃ g, pointPiZero ((Prestack.Hom.points φ).app _ q) hφq =
      pointPiZero ((Prestack.Hom.points φ).app _ p) hφp ≫ g := by
  subst hp
  obtain rfl : C = B := hφp.symm.trans ((congrArg (fun m => m.app _ (Prestack.Spec.identityPoint B))
    (Prestack.Hom.points_proj φ)).trans (Prestack.Spec.proj_identityPoint B))
  exact ⟨_, pointPiZero_app φ hφp hq hφq⟩

/-- The map on components of the discrete algebras of a map of algebras. -/
abbrev discretePiZero {z z' : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌}
    (f : SSet.Edge z z') :=
  nerve.homEquiv ((f.map (animatedAlgebras.ofAlgebraFunctor k)).map (animatedAlgebras.piZero k))

/-- The components of a discrete algebra are the algebra, naturally. -/
theorem exists_discretePiZero_iso (k : Type u) [CommRing k] :
    ∃ ν : ∀ z : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌, nerveEquiv
        ((animatedAlgebras.piZero k).app _ ((animatedAlgebras.ofAlgebraFunctor k).app _ z)) ≅
          nerveEquiv z,
      ∀ {z z' : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌} (f : SSet.Edge z z'),
        discretePiZero f ≫ (ν z').hom = (ν z).hom ≫ nerve.homEquiv f := by
  obtain ⟨Φ, ⟨η⟩, hΦ⟩ := exists_functor_ofAlgebraFunctor_piZero k
  have hobj : ∀ w : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌, nerveEquiv
      ((animatedAlgebras.piZero k).app _ ((animatedAlgebras.ofAlgebraFunctor k).app _ w)) =
        Φ.obj (nerveEquiv w) := fun w => by
    change nerveEquiv ((animatedAlgebras.ofAlgebraFunctor k ≫
      animatedAlgebras.piZero k).app _ w) = _
    rw [hΦ]
    rfl
  refine ⟨fun z => eqToIso (hobj z) ≪≫ η.app _, fun {z z'} f => ?_⟩
  have key : discretePiZero f =
      eqToHom (hobj z) ≫ Φ.map (nerve.homEquiv f) ≫ eqToHom (hobj z').symm :=
    Eq.trans (congrArg nerve.homEquiv (SSet.Edge.ext rfl))
      (homEquiv_map_eq_nerveMap hΦ f (hobj z) (hobj z'))
  refine (congrArg (· ≫ _) key).trans ?_
  simp only [Iso.trans_hom, eqToIso.hom, Iso.app_hom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  exact congrArg (eqToHom (hobj z) ≫ ·) (η.hom.naturality _)

/-- A map of algebras is determined by the components of its discrete map. -/
theorem discretePiZero_injective {z z' : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌}
    {f g : SSet.Edge z z'} (h : discretePiZero f = discretePiZero g) : f = g := by
  obtain ⟨ν, hν⟩ := exists_discretePiZero_iso k
  refine nerve.homEquiv.injective ((cancel_epi (ν z).hom).1 ?_)
  rw [← hν, ← hν, h]

/-- A classical point as a map on components. -/
def classicalPiZero (c : (classicalPoints (Prestack.Spec A).obj).left _⦋0⦌)
    {z : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌}
    (hz : (classicalPointsAlgebra (Prestack.Spec A).obj).app _ c = z) :
    nerveEquiv ((animatedAlgebras.piZero k).app _ A) ⟶ nerveEquiv ((animatedAlgebras.piZero k).app _
      ((animatedAlgebras.ofAlgebraFunctor k).app _ z)) :=
  pointPiZero c.1.1 (c.2.trans (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) hz))

/-- The maps of classical points are natural along edges. -/
theorem classicalPiZero_of_edge {c c' : (classicalPoints (Prestack.Spec A).obj).left _⦋0⦌}
    {z z' : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌}
    (hz : (classicalPointsAlgebra (Prestack.Spec A).obj).app _ c = z)
    (hz' : (classicalPointsAlgebra (Prestack.Spec A).obj).app _ c' = z')
    (a : SSet.Edge c c') (f : SSet.Edge z z')
    (hf : (classicalPointsAlgebra (Prestack.Spec A).obj).app _ a.edge = f.edge) :
    classicalPiZero c' hz' = classicalPiZero c hz ≫ discretePiZero f :=
  pointPiZero_of_edge _ _ (a.map ((fibreProduct (Prestack.Spec A).proj
      (animatedAlgebras.ofAlgebraFunctor k)).ι ≫ fst _ _))
    (f.map (animatedAlgebras.ofAlgebraFunctor k))
    (a.edge.2.trans (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) hf))

/-- Maps of affine prestacks multiply the maps of classical points by that of the image of the
identity. -/
theorem classicalPiZero_map {B : (animatedAlgebras k) _⦋0⦌}
    (φ : Prestack.Spec B ⟶ Prestack.Spec A)
    (c : (classicalPoints (Prestack.Spec B).obj).left _⦋0⦌)
    {z : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌}
    (hz : (classicalPointsAlgebra (Prestack.Spec B).obj).app _ c = z)
    (hid : (Prestack.Spec A).proj.app _
      ((Prestack.Hom.points φ).app _ (Prestack.Spec.identityPoint B)) = B)
    (hφz : (classicalPointsAlgebra (Prestack.Spec A).obj).app _
      ((classicalPointsMap φ.hom).app _ c) = z) :
    classicalPiZero ((classicalPointsMap φ.hom).app _ c) hφz =
      pointPiZero ((Prestack.Hom.points φ).app _ (Prestack.Spec.identityPoint B)) hid ≫
        classicalPiZero c hz :=
  pointPiZero_app φ hid _ _

/-- If the map of a strongly initial classical point is invertible, classical points with
compatible maps are joined. -/
theorem exists_edge_of_classicalPiZero_comp
    {v : (classicalPoints (Prestack.Spec A).obj).left _⦋0⦌} (hv : InfinityCat.IsStronglyInitial v)
    {z₀ : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌}
    (hz₀ : (classicalPointsAlgebra (Prestack.Spec A).obj).app _ v = z₀)
    (hiso : IsIso (classicalPiZero v hz₀))
    {c c' : (classicalPoints (Prestack.Spec A).obj).left _⦋0⦌}
    {z z' : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌}
    (hz : (classicalPointsAlgebra (Prestack.Spec A).obj).app _ c = z)
    (hz' : (classicalPointsAlgebra (Prestack.Spec A).obj).app _ c' = z') (f : SSet.Edge z z')
    (h : classicalPiZero c hz ≫ discretePiZero f = classicalPiZero c' hz') :
    ∃ e : SSet.Edge c c',
      (classicalPointsAlgebra (Prestack.Spec A).obj).app _ e.edge = f.edge := by
  let π := classicalPointsAlgebra (Prestack.Spec A).obj
  let e₀ := (hv.nonempty_edge c).some
  let e₁ := (hv.nonempty_edge c').some
  let f₀ : SSet.Edge z₀ z := (e₀.map π).ofEq hz₀ hz
  let f₁ : SSet.Edge z₀ z' := (e₁.map π).ofEq hz₀ hz'
  let g : SSet.Edge z₀ z' := nerve.homEquiv.symm (nerve.homEquiv f₀ ≫ nerve.homEquiv f)
  obtain ⟨s⟩ : Nonempty (SSet.Edge.CompStruct f₀ f g) :=
    (InfinityCat.nonempty_compStruct_iff_homEquiv f₀ f g).2 (Equiv.apply_symm_apply _ _).symm
  have hcomp : discretePiZero f₀ ≫ discretePiZero f = discretePiZero g :=
    nerve.homEquiv_comp ((s.map (animatedAlgebras.ofAlgebraFunctor k)).map
      (animatedAlgebras.piZero k))
  rw [classicalPiZero_of_edge hz₀ hz e₀ f₀ rfl, classicalPiZero_of_edge hz₀ hz' e₁ f₁ rfl,
    Category.assoc, hcomp, cancel_epi] at h
  have hg : g = f₁ := discretePiZero_injective h
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ :=
    (ClosedSupport.leftFibrations_classicalPointsAlgebra (Prestack.Spec A)).exists_triangle
      e₀.edge e₁.edge s.simplex (e₀.src_eq.trans e₁.src_eq.symm) s.d₂
      (s.d₁.trans (congrArg SSet.Edge.edge hg))
  refine ⟨SSet.Edge.mk ((classicalPoints (Prestack.Spec A).obj).left.δ 0 τ) ?_ ?_, ?_⟩
  · exact (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg ((classicalPoints (Prestack.Spec A).obj).left.δ 0) hτ₂).trans e₀.tgt_eq)
  · exact (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg ((classicalPoints (Prestack.Spec A).obj).left.δ 0) hτ₁).trans e₁.tgt_eq)
  · exact ((δ_naturality_apply π 0 τ).trans (congrArg
      ((nerve (CommAlgCat.{u} k) : SSet.{u + 1}).δ 0) hτ)).trans s.d₀

end DerivedGeometry.Prestack.Spec

end
