/-
Detection of the loop of one turn as a property of classes of arrows.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathArrow
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Cells
import Canon.Lemmas.FusionFieldTheory.RotationSphere.DetectsTurn

/-!
# Detection of the loop of one turn by composable classes

For a Segal space `Z` two composable morphisms of its homotopy category detect the turn when
composition detects it at their representatives, which depends on the classes only. The property
is transported both ways by levelwise weak equivalences, pulled back by inclusions of components,
and, when `Z` is complete, invariant under isomorphisms of composable pairs: an isomorphism is
then a path of objects, and paths of objects are points of the levelwise path spaces of `Z`, whose
two evaluations are levelwise weak equivalences.

## Main definitions

* `FusionFieldTheory.RotationSphere.DetectsTurnAt`: the property.
* `FusionFieldTheory.RotationSphere.pathRows`: the levelwise path spaces.

## Main results

* `FusionFieldTheory.RotationSphere.detectsTurnAt_map_iff`: invariance under equivalences.
* `FusionFieldTheory.RotationSphere.DetectsTurnAt.conj`: invariance under isomorphisms.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  CobordismLow.DualLink

noncomputable section

namespace FusionFieldTheory.RotationSphere

variable {Z Z' : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z} {hZ' : IsSegalSpace Z'}
  {p q r : HoPoint hZ}

/-- `u` and `v` detect the turn: composition detects it at all their representatives. -/
def DetectsTurnAt (u : p ⟶ q) (v : q ⟶ r) : Prop :=
  ∀ (f : (mapSpace Z p.point q.point) _⦋0⦌) (g : (mapSpace Z q.point r.point) _⦋0⦌),
    SSet.π₀.mk f = u → SSet.π₀.mk g = v → CompositionDetectsTurn f g

/-- Detection at classes is detection at one choice of representatives. -/
theorem detectsTurnAt_mk_iff (f : (mapSpace Z p.point q.point) _⦋0⦌)
    (g : (mapSpace Z q.point r.point) _⦋0⦌) :
    DetectsTurnAt (p := p) (q := q) (r := r) (SSet.π₀.mk f) (SSet.π₀.mk g) ↔
      CompositionDetectsTurn f g :=
  ⟨fun h => h f g rfl rfl, fun h _ _ hf hg =>
    have := (kanComplex_mapSpace_and_compSpace hZ.1 q.point r.point r.point).1
    DetectsTurn.congr h hf hg⟩

/-- **Detection is invariant under levelwise weak equivalences.** -/
theorem detectsTurnAt_map_iff (φ : Z ⟶ Z') (hφ : ∀ m : ℕ, IsWeakEquivalence (φ.app (op ⦋m⦌)))
    (u : p ⟶ q) (v : q ⟶ r) :
    DetectsTurnAt ((HoPoint.map (hZ' := hZ') φ).map u) ((HoPoint.map (hZ' := hZ') φ).map v) ↔
      DetectsTurnAt u v := by
  obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective u
  obtain ⟨g, rfl⟩ := SSet.π₀.mk_surjective v
  refine Iff.trans ?_ (detectsTurnAt_mk_iff f g).symm
  have key := detectsTurnAt_mk_iff (hZ := hZ') (p := (HoPoint.map φ).obj p)
    (q := (HoPoint.map φ).obj q) (r := (HoPoint.map φ).obj r)
    ((mapSpace.map φ p.point q.point).app _ f) ((mapSpace.map φ q.point r.point).app _ g)
  refine Iff.trans ?_ (key.trans ⟨fun h => h.of_isWeakEquivalence hφ hZ.1 hZ'.1,
    fun h => h.map_isWeakEquivalence hφ hZ.1 hZ'.1⟩)
  exact iff_of_eq (congrArg₂ (DetectsTurnAt (p := (HoPoint.map φ).obj p)
    (q := (HoPoint.map φ).obj q) (r := (HoPoint.map φ).obj r)) (SSet.mapπ₀_mk _ _)
    (SSet.mapπ₀_mk _ _))

/-- **Detection pulls back along inclusions of components** of objects and arrows. -/
theorem DetectsTurnAt.of_componentInclusion {φ : Z ⟶ Z'} {u : p ⟶ q} {v : q ⟶ r}
    (h : DetectsTurnAt ((HoPoint.map (hZ' := hZ') φ).map u) ((HoPoint.map (hZ' := hZ') φ).map v))
    (h0 : IsComponentInclusion (φ.app (op ⦋0⦌))) (h1 : IsComponentInclusion (φ.app (op ⦋1⦌))) :
    DetectsTurnAt u v := fun f g hf hg => by
  subst hf hg
  exact (h _ _ (SSet.mapπ₀_mk _ _).symm (SSet.mapπ₀_mk _ _).symm).of_componentInclusion h0 h1

/-- **Detection passes forward along inclusions of components** of objects, arrows and triangles
that contain every arrow and triangle over their objects. -/
theorem DetectsTurnAt.map_componentInclusion {u : p ⟶ q} {v : q ⟶ r} (h : DetectsTurnAt u v)
    {φ : Z ⟶ Z'} (h0 : IsComponentInclusion (φ.app (op ⦋0⦌)))
    (h1 : IsComponentInclusion (φ.app (op ⦋1⦌))) (h2 : IsComponentInclusion (φ.app (op ⦋2⦌)))
    (hcart : ∀ (m : ℕ) (e : (Z' _⦋m⦌) _⦋0⦌), (∀ i : Fin (m + 1),
      (Z'.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op).app (op ⦋0⦌) e ∈
        Set.range ((φ.app (op ⦋0⦌)).app (op ⦋0⦌))) →
      e ∈ Set.range ((φ.app (op ⦋m⦌)).app (op ⦋0⦌))) :
    DetectsTurnAt ((HoPoint.map (hZ' := hZ') φ).map u) ((HoPoint.map (hZ' := hZ') φ).map v) := by
  obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective u
  obtain ⟨g, rfl⟩ := SSet.π₀.mk_surjective v
  have key := (detectsTurnAt_mk_iff (hZ := hZ') (p := (HoPoint.map φ).obj p)
    (q := (HoPoint.map φ).obj q) (r := (HoPoint.map φ).obj r) _ _).2
    (((detectsTurnAt_mk_iff f g).1 h).map_componentInclusion h0 h1 h2 hcart hZ.1 hZ'.1)
  exact (congrArg₂ (DetectsTurnAt (p := (HoPoint.map φ).obj p)
    (q := (HoPoint.map φ).obj q) (r := (HoPoint.map φ).obj r)) (SSet.mapπ₀_mk _ _)
    (SSet.mapπ₀_mk _ _)).mpr key

/-- Detection does not see the names of the objects. -/
theorem detectsTurnAt_eqToHom_comp {p' q' r' : HoPoint hZ} (ep : p' = p) (eq : q' = q)
    (er : r' = r) (u : p ⟶ q) (v : q ⟶ r) :
    DetectsTurnAt (eqToHom ep ≫ u ≫ eqToHom eq.symm) (eqToHom eq ≫ v ≫ eqToHom er.symm) ↔
      DetectsTurnAt u v := by
  subst ep eq er
  simp

variable (Z) in
/-- The levelwise path spaces of a simplicial space. -/
abbrev pathRows : SimplicialObject SSet.{0} := Z ⋙ ihom Δ[1]

variable (Z) in
/-- Evaluation of the levelwise paths at an end. -/
def pathRowsEv (i : Fin 2) : pathRows Z ⟶ Z where
  app m := pathSpace.ev (Z.obj m) i
  naturality _ _ θ := pathSpace.map_ev (Z.map θ) i

variable (Z) in
/-- The levelwise constant paths. -/
def pathRowsConst : Z ⟶ pathRows Z where
  app m := pathSpace.const (Z.obj m)
  naturality _ _ θ := (pathSpace.const_map (Z.map θ)).symm

/-- Both ends of the constant paths are the identity. -/
theorem pathRowsConst_ev (i : Fin 2) : pathRowsConst Z ≫ pathRowsEv Z i = 𝟙 Z :=
  NatTrans.ext (funext fun m => pathSpace.const_ev (Z.obj m) i)

/-- Evaluation is a levelwise weak equivalence. -/
theorem isWeakEquivalence_pathRowsEv (i : Fin 2) (m : ℕ) :
    IsWeakEquivalence ((pathRowsEv Z i).app (op ⦋m⦌)) :=
  isWeakEquivalence_pathSpace_ev _ i

include hZ in
/-- The levelwise paths of a Segal space are a Segal space. -/
theorem isSegalSpace_pathRows : IsSegalSpace (pathRows Z) :=
  have hk : ∀ m : ℕ, SSet.KanComplex ((pathRows Z) _⦋m⦌) := fun m =>
    have := hZ.1 m
    kanComplex_pathSpace _
  (isSegalSpace_iff_of_isWeakEquivalence (pathRowsEv Z 0) (isWeakEquivalence_pathRowsEv 0) hk
    hZ.1).2 hZ

/-- **An isomorphism is the end of an arrow of paths** out of the constant path with trivial
start. -/
theorem exists_pathRows_arrow (h : IsCompleteSegalSpace Z) (e : p ≅ q) :
    ∃ (Q : HoPoint (isSegalSpace_pathRows (hZ := hZ)))
      (η : (HoPoint.map (hZ := hZ) (pathRowsConst Z)).obj p ⟶ Q), IsIso η ∧
      HoPoint.arrow ((HoPoint.map (hZ' := hZ) (pathRowsEv Z 0)).map η) = HoArrow.id p.point ∧
      HoPoint.arrow ((HoPoint.map (hZ' := hZ) (pathRowsEv Z 1)).map η) = HoPoint.arrow e.hom := by
  obtain ⟨g, hgs, hgt, hg⟩ := CobordismLow.DimensionTwo.DualPart.isPath_of_isIso h e.hom
  obtain ⟨x, y, c⟩ := g
  obtain rfl : x = p.point := hgs
  obtain rfl : y = q.point := hgt
  have := hZ.1 0
  obtain ⟨w, hws, hw₀, hw₁⟩ := exists_arrow_pathSpace c
  obtain ⟨η, hη, hpath⟩ := HoPoint.exists_isPath (hZ := isSegalSpace_pathRows (hZ := hZ)) w
    (p := (HoPoint.map (hZ := hZ) (pathRowsConst Z)).obj p) (q := ⟨w.tgt⟩) hws rfl
  have hend : ∀ i, HoPoint.arrow ((HoPoint.map (hZ' := hZ) (pathRowsEv Z i)).map η) =
      (w.map (constSpaceMap (pathSpace.ev _ i))).map (constMap Z) := fun i => by
    rw [HoPoint.arrow_map, hη, HoArrow.map_map, HoArrow.map_map]
    exact congrArg w.map (constMap_naturality (pathRowsEv Z i)).symm
  refine ⟨⟨w.tgt⟩, η, hpath.isIso, ?_, ?_⟩
  · rw [hend, hw₀, HoArrow.map_id_arrow, constMap_app_zero_apply]
  · rw [hend, hw₁, hg]

/-- **Detection is invariant under isomorphisms of composable pairs** in a complete Segal
space. -/
theorem DetectsTurnAt.conj (h : IsCompleteSegalSpace Z) {u : p ⟶ q} {v : q ⟶ r}
    (hd : DetectsTurnAt u v) {p' q' r' : HoPoint hZ} (α : p ≅ p') (β : q ≅ q') (γ : r ≅ r') :
    DetectsTurnAt (α.inv ≫ u ≫ β.hom) (β.inv ≫ v ≫ γ.hom) := by
  obtain ⟨P, η, hη, hη₀, hη₁⟩ := exists_pathRows_arrow h α
  obtain ⟨Q, θ, hθ, hθ₀, hθ₁⟩ := exists_pathRows_arrow h β
  obtain ⟨R, ζ, hζ, hζ₀, hζ₁⟩ := exists_pathRows_arrow h γ
  let F (i : Fin 2) := HoPoint.map (hZ := isSegalSpace_pathRows (hZ := hZ)) (hZ' := hZ)
    (pathRowsEv Z i)
  let C := HoPoint.map (hZ := hZ) (hZ' := isSegalSpace_pathRows (hZ := hZ)) (pathRowsConst Z)
  have hC : ∀ (i : Fin 2) {a b : HoPoint hZ} (w : a ⟶ b) (ea : (F i).obj (C.obj a) = a)
      (eb : (F i).obj (C.obj b) = b),
      (F i).map (C.map w) = eqToHom ea ≫ w ≫ eqToHom eb.symm := fun i {a b} w ea eb =>
    HoPoint.arrow_injective (((HoPoint.arrow_map _ _).trans ((HoArrow.map_map _ _ _).trans
      ((congrArg (HoPoint.arrow w).map (pathRowsConst_ev i)).trans
        (HoPoint.map_id_arrow_eq _)))).trans
          (HoPoint.arrow_eqToHom_comp_comp_eqToHom ea eb.symm w).symm)
  have ec : ∀ (i : Fin 2) (a : HoPoint hZ), (F i).obj (C.obj a) = a := fun i a =>
    congrArg HoPoint.mk (congrArg (fun k => (k.app (op ⦋0⦌)).app (op ⦋0⦌) a.point)
      (pathRowsConst_ev i))
  have at' : ∀ {a a' : HoPoint hZ} {A : HoPoint (isSegalSpace_pathRows (hZ := hZ))}
      (w : C.obj a ⟶ A) (k : a ⟶ a') (i : Fin 2),
      HoPoint.arrow ((F i).map w) = HoPoint.arrow k →
      ∃ e : (F i).obj A = a', (F i).map w = eqToHom (ec i a) ≫ k ≫ eqToHom e.symm :=
    fun {a a' A} w k i hk => ⟨congrArg HoPoint.mk (congrArg HoArrow.tgt hk),
      HoPoint.arrow_injective (hk.trans
        (HoPoint.arrow_eqToHom_comp_comp_eqToHom (ec i a) _ k).symm)⟩
  obtain ⟨eP₀, hP₀⟩ := at' η (𝟙 p) 0 (hη₀.trans (HoPoint.arrow_id p).symm)
  obtain ⟨eQ₀, hQ₀⟩ := at' θ (𝟙 q) 0 (hθ₀.trans (HoPoint.arrow_id q).symm)
  obtain ⟨eR₀, hR₀⟩ := at' ζ (𝟙 r) 0 (hζ₀.trans (HoPoint.arrow_id r).symm)
  obtain ⟨eP₁, hP₁⟩ := at' η α.hom 1 hη₁
  obtain ⟨eQ₁, hQ₁⟩ := at' θ β.hom 1 hθ₁
  obtain ⟨eR₁, hR₁⟩ := at' ζ γ.hom 1 hζ₁
  let u' : P ⟶ Q := inv η ≫ C.map u ≫ θ
  let v' : Q ⟶ R := inv θ ≫ C.map v ≫ ζ
  -- at the start
  have hd' : DetectsTurnAt u' v' := by
    refine (detectsTurnAt_map_iff (hZ' := hZ) _ (isWeakEquivalence_pathRowsEv 0) u' v').1 ?_
    have e₁ : (F 0).map u' = eqToHom eP₀ ≫ u ≫ eqToHom eQ₀.symm := by
      rw [Functor.map_comp, Functor.map_comp, Functor.map_inv, hC 0 u (ec 0 p) (ec 0 q),
        IsIso.inv_comp_eq, hP₀, hQ₀]
      simp
    have e₂ : (F 0).map v' = eqToHom eQ₀ ≫ v ≫ eqToHom eR₀.symm := by
      rw [Functor.map_comp, Functor.map_comp, Functor.map_inv, hC 0 v (ec 0 q) (ec 0 r),
        IsIso.inv_comp_eq, hQ₀, hR₀]
      simp
    exact e₁ ▸ e₂ ▸ (detectsTurnAt_eqToHom_comp eP₀ eQ₀ eR₀ u v).2 hd
  -- at the end
  have e₁ : (F 1).map u' = eqToHom eP₁ ≫ (α.inv ≫ u ≫ β.hom) ≫ eqToHom eQ₁.symm := by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_inv, hC 1 u (ec 1 p) (ec 1 q),
      IsIso.inv_comp_eq, hP₁, hQ₁]
    simp
  have e₂ : (F 1).map v' = eqToHom eQ₁ ≫ (β.inv ≫ v ≫ γ.hom) ≫ eqToHom eR₁.symm := by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_inv, hC 1 v (ec 1 q) (ec 1 r),
      IsIso.inv_comp_eq, hQ₁, hR₁]
    simp
  have := (detectsTurnAt_map_iff (hZ' := hZ) _ (isWeakEquivalence_pathRowsEv 1) u' v').2 hd'
  exact (detectsTurnAt_eqToHom_comp eP₁ eQ₁ eR₁ _ _).1 (e₁ ▸ e₂ ▸ this)

end FusionFieldTheory.RotationSphere
