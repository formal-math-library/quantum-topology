import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductValues
import Canon.Lemmas.DerivedGeometry.ComponentsTransformation
import Canon.Lemmas.DerivedGeometry.EtaleLift.FreeModuleMaps
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ProductHomotopyCategory
import Canon.Lemmas.DerivedGeometry.ModuleComponents
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.RestrictionWhisker
import Canon.Lemmas.InfinityCat.Stable.Sign.SuspensionSign

/-!
# Maps out of free modules

A connective module `X` over an animated algebra `B` receives, for every component `w` of its
value at the pair of no variable and `m` basis vectors, a map from the free module of rank `m`
over `B` that is the identity on algebras and has `w` in its image.

The map is built in the homotopy category of functors to spaces.  The value of `X` at the pair of
an algebra and a free module of rank `m` is the product of its values at the algebra and at the
free module, so a choice of `w` gives a section of the restriction to algebras; composing it with
the map from a pair into its algebra with coordinates and a free module of rank `m` gives the map.

## Main results

* `DerivedGeometry.animatedModules.exists_edge_free_mem_range`.
-/

universe u

open CategoryTheory MvPolynomial MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SSet InfinityCat Limits

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace PolynomialModuleCat

/-- An equality of pairs renames the variables. -/
theorem eqToHom_algebraMap {P Q : PolynomialModuleCat k} (h : P = Q) :
    (eqToHom h).algebraMap = rename (Fin.cast (congrArg (fun R => R.algebra.arity) h)) := by
  subst h
  exact MvPolynomial.algHom_ext fun i => (rename_X (Fin.cast rfl) i).symm

variable {m : ℕ}

/-- On an algebra with the zero module the unit of the coordinates is the inclusion of the
algebra. -/
theorem coordinateUnit_app_zeroModule (S : PolynomialAlgebraCat k) :
    (coordinateUnit k m).app ((zeroModule k).obj S) ≫
      eqToHom (congrArg (withRank k m).obj
        (congrArg (fun F => F.obj S) (animatedModules.zeroModule_comp_coordinates (k := k) m))) =
      (zeroInclusion k m).app S := by
  refine hom_ext ?_ (Matrix.ext fun i => i.elim0)
  refine MvPolynomial.algHom_ext fun i => ?_
  rw [comp_algebraMap, AlgHom.comp_apply, eqToHom_algebraMap]
  exact ((congrArg (rename _) (rename_X _ i)).trans (rename_X _ _)).trans
    (congrArg X (Fin.ext rfl))

/-- At the standard basis the matrix of coordinates is the identity. -/
theorem coordinates_map_counitHom :
    (Matrix.of fun (i : Fin m) (l : Fin m) => coordinate (P := basisPair k m) i l).map
      (counitHom k m ⟨0⟩) * (1 : Matrix (Fin m) (Fin m) (⟨0⟩ : PolynomialAlgebraCat k).Ring) =
      1 := by
  refine Matrix.ext fun i l => ?_
  rw [Matrix.mul_one, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
  exact counitHom_coordinate _ i l

/-- The standard basis is sent to itself. -/
theorem coordinateUnit_comp_counitHom :
    (coordinateUnit k m).app (basisPair k m) ≫
      (withRank k m).map (X := coordinateAlgebra m (basisPair k m)) (Y := ⟨0⟩)
        (counitHom k m ⟨0⟩) = 𝟙 _ := by
  exact hom_ext (MvPolynomial.algHom_ext fun i => i.elim0) coordinates_map_counitHom

/-- The rows of the basis in the coproduct with an algebra. -/
theorem one_map_mul_rows (A : Type u) [CommRing A] [Algebra k A] :
    (1 : Matrix (Fin m) (Fin m) A).map (AlgHom.id k A) *
        (Matrix.of fun (i : Fin m) (j : Fin (0 + m)) =>
          if Fin.cast (Nat.zero_add m).symm i = j then (1 : A) else 0) =
      Matrix.of fun (i : Fin m) (j : Fin (0 + m)) => if j = Fin.natAdd 0 i then (1 : A) else 0 := by
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  refine Matrix.ext fun i j => if_congr ?_ rfl rfl
  have h : Fin.cast (Nat.zero_add m).symm i = Fin.natAdd 0 i := Fin.ext (Nat.zero_add _).symm
  rw [h]
  exact eq_comm

/-- The inclusion of the algebra is that of the coproduct. -/
theorem zeroInclusion_comp_sumBasisIso (S : PolynomialAlgebraCat k) :
    (zeroInclusion k m).app S ≫ (sumBasisIso k m S).hom = inl _ _ :=
  hom_ext (MvPolynomial.algHom_ext fun i => (rename_X (Fin.castAdd 0) i).symm)
    (Matrix.ext fun i => i.elim0)

/-- The inclusion of the basis is that of the coproduct. -/
theorem basisInclusion_comp_sumBasisIso (S : PolynomialAlgebraCat k) :
    (basisInclusion k m).app S ≫ (sumBasisIso k m S).hom = inr _ _ :=
  hom_ext (MvPolynomial.algHom_ext fun i => i.elim0) (one_map_mul_rows (m := m) S.Ring)

end PolynomialModuleCat

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

open MapEdge (cls component mapVertex)

section generalities

variable {K Y : SSet.{u + 1}}

/-- The vertex of the map that a vertex of a functor complex names is that vertex. -/
theorem mapVertex_eq_of_homOfVertex_eq {v : ((ihom K).obj Y) _⦋0⦌} {f : K ⟶ Y}
    (h : SSet.homOfVertex v = f) : mapVertex f = v := by
  subst h
  refine Eq.trans ?_ (diagramVertex_homOfVertex_eq v)
  apply Functor.functorHom_ext
  intro d p
  rfl

/-- An edge of a functor complex on a transformation of trivial class has trivial class. -/
theorem homotopyHom_eq_id_of_cls {f : K ⟶ Y} {v : ((ihom K).obj Y) _⦋0⦌}
    (hv : mapVertex f = v) (e : SSet.Edge v v) (h : K ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ h = f)
    (h₁ : ι₁ ≫ h = f) (he : e.edge = (MapEdge.mapEdge h h₀ h₁).edge) (hc : cls h h₀ h₁ = 𝟙 _) :
    homotopyHom e = 𝟙 _ := by
  subst hv
  obtain rfl : e = MapEdge.mapEdge h h₀ h₁ := SSet.Edge.ext he
  exact hc

/-- An edge whose class is trivial between renamed ends has the class of that renaming. -/
theorem homotopyHom_eq_eqToHom {x y : K _⦋0⦌} (e : SSet.Edge x y) (h : x = y)
    (he : homotopyHom (e.ofEq h rfl) = 𝟙 _) : homotopyHom e = eqToHom (congrArg homotopyObj h) := by
  subst h
  exact he

/-- Equal maps of sets have equal images. -/
theorem mem_range_of_heq {A A' B B' : Type u} (hA : A = A') (hB : B = B') {f : A ⟶ B}
    {g : A' ⟶ B'} (h : f ≍ g) {x : B} {x' : B'} (hx : x ≍ x') {a' : A'} (ha : g a' = x') :
    ∃ a, f a = x := by
  subst hA hB
  obtain rfl := eq_of_heq h
  exact ⟨a', ha.trans (eq_of_heq hx).symm⟩

/-- Equal maps of sets take equal values. -/
theorem heq_apply {A A' B B' : Type u} (hA : A = A') (hB : B = B') {f : A ⟶ B} {g : A' ⟶ B'}
    (h : f ≍ g) {x : A} {x' : A'} (hx : x ≍ x') : f x ≍ g x' := by
  subst hA hB
  rw [eq_of_heq h, eq_of_heq hx]

/-- Transformations into two functors to spaces factor through a functor to spaces that maps to
them by transformations whose components are products in the homotopy category. -/
theorem exists_cls_comp_eq_pair {f g f₀ f₁ : K ⟶ SSet.infinityCategoryOfSpaces.{u}}
    {A B a b : K ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u}} (A₀ : ι₀ ≫ A = g)
    (A₁ : ι₁ ≫ A = f₀) (B₀ : ι₀ ≫ B = g) (B₁ : ι₁ ≫ B = f₁) (a₀ : ι₀ ≫ a = f)
    (a₁ : ι₁ ≫ a = f₀) (b₀ : ι₀ ≫ b = f) (b₁ : ι₁ ≫ b = f₁)
    (hAB : ∀ t w, Function.Bijective fun v : homotopyObj w ⟶ homotopyObj (g.app (op ⦋0⦌) t) =>
      (v ≫ homotopyHom (component A A₀ A₁ t), v ≫ homotopyHom (component B B₀ B₁ t))) :
    ∃ (σ : K ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u}) (σ₀ : ι₀ ≫ σ = f) (σ₁ : ι₁ ≫ σ = g),
      cls σ σ₀ σ₁ ≫ cls A A₀ A₁ = cls a a₀ a₁ ∧ cls σ σ₀ σ₁ ≫ cls B B₀ B₁ = cls b b₀ b₁ := by
  obtain ⟨P, -, π, π₀, π₁, hlim, hfac⟩ := SpacesProduct.exists_pointwiseProduct (T := K)
    (fun _ => True) trivial (fun _ _ _ _ => trivial) 2 ![f₀, f₁] fun _ => trivial
  obtain ⟨θ, θ₀, θ₁, hθ⟩ := hfac g ![A, B] (Fin.forall_fin_two.2 ⟨A₀, B₀⟩)
    (Fin.forall_fin_two.2 ⟨A₁, B₁⟩)
  obtain ⟨τ, τ₀, τ₁, hτ⟩ := hfac f ![a, b] (Fin.forall_fin_two.2 ⟨a₀, b₀⟩)
    (Fin.forall_fin_two.2 ⟨a₁, b₁⟩)
  have : IsIso (cls θ θ₀ θ₁) := by
    refine MapEdge.isIso_cls θ θ₀ θ₁
      ((MapEdge.isInvertibleTransformation_iff θ θ₀ θ₁).2 fun t => ?_)
    obtain ⟨M⟩ := hlim t
    obtain ⟨v, hv⟩ := (hAB t _).2 (homotopyHom (component (π 0) (π₀ 0) (π₁ 0) t),
      homotopyHom (component (π 1) (π₀ 1) (π₁ 1) t))
    have h0 := MapEdge.homotopyHom_component_of_cls_comp (hθ 0) t
    have h1 := MapEdge.homotopyHom_component_of_cls_comp (hθ 1) t
    have hv0 := congrArg Prod.fst hv
    have hv1 := congrArg Prod.snd hv
    refine ⟨v, (hAB t _).1 (Prod.ext ?_ ?_), M.hom_ext ?_⟩
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hv0).trans
        (h0.trans (Category.id_comp _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hv1).trans
        (h1.trans (Category.id_comp _).symm))
    · rintro ⟨s⟩
      revert s
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h0).trans
          (hv0.trans (Category.id_comp _).symm))
      · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1).trans
          (hv1.trans (Category.id_comp _).symm))
  obtain ⟨σ, σ₀, σ₁, hσ⟩ := MapEdge.exists_cls_eq (cls τ τ₀ τ₁ ≫ inv (cls θ θ₀ θ₁))
  refine ⟨σ, σ₀, σ₁, ?_, ?_⟩
  · exact (congrArg (· ≫ _) hσ).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ((IsIso.inv_comp_eq _).2 (hθ 0).symm)).trans (hτ 0)))
  · exact (congrArg (· ≫ _) hσ).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ((IsIso.inv_comp_eq _).2 (hθ 1).symm)).trans (hτ 1)))

/-- Morphisms that agree up to a renaming of the target have equal images in the small opposite
category. -/
theorem heq_map_op_of_comp_eqToHom {C : Type} [Category.{u} C] {P Q Q' : C} (e : Q = Q')
    {f : P ⟶ Q} {g : P ⟶ Q'} (h : f ≫ eqToHom e = g) :
    (AsSmall.up : Cᵒᵖ ⥤ AsSmall.{u + 1} Cᵒᵖ).map f.op ≍
      (AsSmall.up : Cᵒᵖ ⥤ AsSmall.{u + 1} Cᵒᵖ).map g.op := by
  subst e h
  rw [eqToHom_refl, Category.comp_id]

end generalities

section values

open SpacesProduct (edgeOfHom pointKan toPointHomotopy)

/-- The map of components of the edge of a map of Kan complexes is that of the map. -/
theorem homEquiv_map_componentsMap_edgeOfHom {A B : InfinityCat.Kan.{u}} (q : A ⟶ B) :
    nerve.homEquiv ((edgeOfHom q).map componentsMap) ≍ componentsFunctor.map q := by
  refine HEq.trans (congr_arg_heq (fun z : ComposableArrows (Type u) 1 => z.map' 0 1)
    (FunctorNerve.edge_eq_mk₁ ((edgeOfHom q).map componentsMap)).symm) ?_
  refine congr_arg_heq componentsFunctor.map (?_ : _ = q)
  exact CoherentNerve.underlying_ofOrderFunctor_map_edgePath
    (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ q) (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩
    (show (0 : Fin 2) ≤ 1 from Fin.zero_le _)

variable {C : Type} [Category.{u} C] {D : Type} [Category.{u} D]

/-- The component at an object of the transformation of indices is the edge of the component. -/
theorem component_indexTransformation {X : SSet.{u + 1}} {F F' : C ⥤ D} (α : F ⟶ F')
    (p : opIndex D ⟶ X) {f g : opIndex C ⟶ X}
    (h₀ : ι₀ ≫ nerveHomotopy (indexTransformation α) ≫ p = f)
    (h₁ : ι₁ ≫ nerveHomotopy (indexTransformation α) ≫ p = g) (a : C) :
    (component (nerveHomotopy (indexTransformation α) ≫ p) h₀ h₁ (opVertex a)).edge =
      p.app _ (opEdge (α.app a)) :=
  (component_comp (nerveHomotopy (indexTransformation α)) p (opVertex a)).trans
    (congrArg (p.app _) (component_nerveHomotopy (indexTransformation α) _))

/-- The map of components of the transformation of a natural transformation is the value of the
components on its component. -/
theorem componentsPresheafHom_indexTransformation {F F' : C ⥤ D} (α : F ⟶ F')
    (p : opIndex D ⟶ SSet.infinityCategoryOfSpaces.{u})
    {f g : opIndex C ⟶ SSet.infinityCategoryOfSpaces.{u}}
    (h₀ : ι₀ ≫ nerveHomotopy (indexTransformation α) ≫ p = f)
    (h₁ : ι₁ ≫ nerveHomotopy (indexTransformation α) ≫ p = g) (a : C) :
    (componentsPresheafHom _ h₀ h₁).app (op a) ≍ (componentsPresheaf p).map (α.app a).op :=
  FunctorNerve.heq_homEquiv _ _
    (congrArg (componentsMap.app _) (component_indexTransformation α p h₀ h₁ a))

/-- A functor to spaces maps to the constant functor at a space with any chosen component as the
only value on components. -/
theorem exists_transformation_toConst (f : opIndex C ⟶ SSet.infinityCategoryOfSpaces.{u})
    (Y : InfinityCat.Kan.{u}) (y : Y.obj _⦋0⦌) :
    ∃ (ω : opIndex C ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u}) (ω₀ : ι₀ ≫ ω = f)
      (ω₁ : ι₁ ≫ ω = SSet.const (CoherentNerve.vertexOf Y)),
      ∀ a z, (componentsPresheafHom ω ω₀ ω₁).app a z ≍ π₀.mk y := by
  let q : pointKan.{u} ⟶ Y := ObjectProperty.homMk (SSet.yonedaEquiv.symm y)
  let b : opIndex C ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u} :=
    snd _ _ ≫ SSet.yonedaEquiv.symm (edgeOfHom q).edge
  have b₀ : ι₀ ≫ b = SSet.const (CoherentNerve.vertexOf pointKan.{u}) :=
    (ι₀_snd_assoc _ _).trans ((const_comp _ _).trans (congrArg SSet.const
      ((yonedaEquiv_symm_app_vertex_zero _).trans (edgeOfHom q).src_eq)))
  have b₁ : ι₁ ≫ b = SSet.const (CoherentNerve.vertexOf Y) :=
    (ι₁_snd_assoc _ _).trans ((const_comp _ _).trans (congrArg SSet.const
      ((yonedaEquiv_symm_app_vertex_one _).trans (edgeOfHom q).tgt_eq)))
  have a₀ : ι₀ ≫ f ▷ Δ[1] ≫ toPointHomotopy = f :=
    (ι₀_comp_assoc f _).trans ((congrArg (f ≫ ·) SpacesProduct.ι₀_toPointHomotopy).trans
      (Category.comp_id _))
  have a₁ : ι₁ ≫ f ▷ Δ[1] ≫ toPointHomotopy =
      SSet.const (CoherentNerve.vertexOf pointKan.{u}) :=
    (ι₁_comp_assoc f _).trans ((congrArg (f ≫ ·) SpacesProduct.ι₁_toPointHomotopy).trans
      (comp_const _ _))
  obtain ⟨ω, ω₀, ω₁, hω⟩ := MapEdge.exists_cls_eq (cls _ a₀ a₁ ≫ cls b b₀ b₁)
  refine ⟨ω, ω₀, ω₁, fun a z => ?_⟩
  rw [← componentsPresheafHom_comp hω.symm a]
  let t : (opIndex C) _⦋0⦌ := nerveEquiv.symm ((AsSmall.up (C := Cᵒᵖ)).obj a)
  have hb : (component b b₀ b₁ t).edge = (edgeOfHom q).edge := by
    refine Eq.trans (congrArg SSet.yonedaEquiv
      ((lift_snd_assoc _ _ _).trans (Category.id_comp _))) ?_
    exact Equiv.apply_symm_apply _ _
  have hh : (componentsPresheafHom b b₀ b₁).app a ≍ componentsFunctor.map q :=
    (FunctorNerve.heq_homEquiv ((component b b₀ b₁ t).map componentsMap)
      ((edgeOfHom q).map componentsMap) (congrArg (componentsMap.app _) hb)).trans
      (homEquiv_map_componentsMap_edgeOfHom q)
  have hobj : ∀ Z : InfinityCat.Kan.{u},
      (componentsPresheaf (SSet.const (CoherentNerve.vertexOf Z))).obj a =
        componentsFunctor.obj Z := fun Z =>
    congrArg (fun v => (nerveEquiv (componentsMap.app (op ⦋0⦌) v) : Type u))
      (SSet.const_app_vertex _ t)
  have hpt : ∀ u' : componentsFunctor.obj pointKan.{u},
      componentsFunctor.map q u' = π₀.mk y := by
    intro u'
    induction u' using π₀.rec with
    | mk c =>
      refine congrArg π₀.mk ?_
      change (SSet.yonedaEquiv.symm y).app _ c = y
      rw [yonedaEquiv_symm_zero]
      exact SSet.const_app_vertex y c
  refine HEq.trans (heq_apply (hobj _) (hobj _) hh (cast_heq (hobj _) _).symm) ?_
  exact heq_of_eq (hpt _)

/-- A constant functor of small categories gives a constant functor to spaces. -/
theorem opIndexMap_const_comp (d : D)
    (p : opIndex D ⟶ SSet.infinityCategoryOfSpaces.{u}) :
    opIndexMap ((Functor.const C).obj d) ≫ p = SSet.const (p.app _ (opVertex d)) := by
  have h : (AsSmall.down ⋙ ((Functor.const C).obj d).op ⋙ AsSmall.up :
      AsSmall.{u + 1} Cᵒᵖ ⥤ AsSmall.{u + 1} Dᵒᵖ) =
        (Functor.const _).obj ((AsSmall.up (C := Dᵒᵖ)).obj (op d)) :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
  rw [opIndexMap, h, nerveMap_const]
  exact const_comp _ _

end values

namespace animatedModules

open PolynomialModuleCat

variable {m : ℕ}

variable (p : opIndex (PolynomialModuleCat k) ⟶ SSet.infinityCategoryOfSpaces.{u})

/-- The value of a pair at an algebra and a free module of rank `m` is the product of its values at
the algebra and at the free module. -/
theorem bijective_components_withRank (hp : IsProductPreservingModule k p)
    (A₀ : ι₀ ≫ nerveHomotopy (indexTransformation (zeroInclusion k m)) ≫ p =
      opIndexMap (withRank k m) ≫ p)
    (A₁ : ι₁ ≫ nerveHomotopy (indexTransformation (zeroInclusion k m)) ≫ p =
      opIndexMap (zeroModule k) ≫ p)
    (B₀ : ι₀ ≫ nerveHomotopy (indexTransformation (basisInclusion k m)) ≫ p =
      opIndexMap (withRank k m) ≫ p)
    (B₁ : ι₁ ≫ nerveHomotopy (indexTransformation (basisInclusion k m)) ≫ p =
      opIndexMap ((Functor.const (PolynomialAlgebraCat k)).obj (basisPair k m)) ≫ p) :
    ∀ t w, Function.Bijective fun v : homotopyObj w ⟶
      homotopyObj ((opIndexMap (withRank k m) ≫ p).app (op ⦋0⦌) t) =>
        (v ≫ homotopyHom (component _ A₀ A₁ t), v ≫ homotopyHom (component _ B₀ B₁ t)) := by
  let Z := zeroModule k
  let G := withRank k m
  let E := (Functor.const (PolynomialAlgebraCat k)).obj (basisPair k m)
  let A := nerveHomotopy (indexTransformation (zeroInclusion k m)) ≫ p
  let B' := nerveHomotopy (indexTransformation (basisInclusion k m)) ≫ p
  intro t
  suffices h : ∀ S : PolynomialAlgebraCat k, ∀ w, Function.Bijective fun v : homotopyObj w ⟶
      homotopyObj ((opIndexMap G ≫ p).app (op ⦋0⦌) (opVertex S)) =>
        (v ≫ homotopyHom (component A A₀ A₁ (opVertex S)),
          v ≫ homotopyHom (component B' B₀ B₁ (opVertex S))) by
    obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective t
    exact h (AsSmall.down.obj j).unop
  intro S
  have he₁ := zeroInclusion_comp_sumBasisIso (k := k) (m := m) S
  have he₂ := basisInclusion_comp_sumBasisIso (k := k) (m := m) S
  have hS := (takesToProduct_iff_isHomotopyProduct p _ _).1
    (takesToProduct_of_iso p (sumBasisIso k m S) he₁ he₂ (hp.2 _ _))
  let tgt : ULift.{u + 1} Bool → SSet.infinityCategoryOfSpaces.{u} _⦋0⦌ := fun s =>
    match s.down with
    | false => (opIndexMap Z ≫ p).app _ (opVertex S)
    | true => (opIndexMap E ≫ p).app _ (opVertex S)
  let ed : ∀ s, SSet.Edge ((opIndexMap G ≫ p).app _ (opVertex S)) (tgt s) := fun s =>
    match s with
    | ⟨false⟩ => component A A₀ A₁ (opVertex S)
    | ⟨true⟩ => component B' B₀ B₁ (opVertex S)
  have hed : DiscreteDiagram.IsHomotopyProduct ed := hS.congr
    (congrArg (p.app _) (opIndexMap_opVertex G S))
    (by rintro ⟨_ | _⟩ <;> exact congrArg (p.app _) (opIndexMap_opVertex _ S))
    (by rintro ⟨_ | _⟩ <;> exact component_indexTransformation _ p _ _ S)
  intro w
  refine ⟨fun v v' hv => (hed w).1 (funext fun s => ?_), fun l => ?_⟩
  · obtain ⟨_ | _⟩ := s
    exacts [congrArg Prod.fst hv, congrArg Prod.snd hv]
  · obtain ⟨v, hv⟩ := (hed w).2 fun s => match s with
      | ⟨false⟩ => l.1
      | ⟨true⟩ => l.2
    exact ⟨v, Prod.ext (congrFun hv ⟨false⟩) (congrFun hv ⟨true⟩)⟩

/-- The choice of a point of the value at the free module gives a section of the restriction to
algebras with that point as the only value on components at no variable. -/
theorem exists_section_toAlgebra (hp : IsProductPreservingModule k p)
    (x : (spaceAt p (basisPair k m)) _⦋0⦌)
    (A₀ : ι₀ ≫ nerveHomotopy (indexTransformation (zeroInclusion k m)) ≫ p =
      opIndexMap (withRank k m) ≫ p)
    (A₁ : ι₁ ≫ nerveHomotopy (indexTransformation (zeroInclusion k m)) ≫ p =
      opIndexMap (zeroModule k) ≫ p) :
    ∃ (σ : opIndex (PolynomialAlgebraCat k) ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u})
      (σ₀ : ι₀ ≫ σ = opIndexMap (zeroModule k) ≫ p) (σ₁ : ι₁ ≫ σ = opIndexMap (withRank k m) ≫ p),
      cls σ σ₀ σ₁ ≫ cls _ A₀ A₁ = 𝟙 _ ∧
        ∀ z, (componentsPresheafHom σ σ₀ σ₁).app (op ⟨0⟩) z ≍ π₀.mk x := by
  let G := withRank k m
  let E := (Functor.const (PolynomialAlgebraCat k)).obj (basisPair k m)
  have B₀ : ι₀ ≫ nerveHomotopy (indexTransformation (basisInclusion k m)) ≫ p =
    opIndexMap G ≫ p := by
    rw [← Category.assoc, ι₀_nerveHomotopy]; rfl
  have B₁ : ι₁ ≫ nerveHomotopy (indexTransformation (basisInclusion k m)) ≫ p =
    opIndexMap E ≫ p := by
    rw [← Category.assoc, ι₁_nerveHomotopy]; rfl
  obtain ⟨ω, ω₀, ω₁, hω⟩ :=
    exists_transformation_toConst (opIndexMap (zeroModule k) ≫ p) (kanObj p (op (basisPair k m))) x
  have hE : SSet.const (CoherentNerve.vertexOf (kanObj p (op (basisPair k m)))) =
      opIndexMap E ≫ p :=
    (congrArg SSet.const (vertexOf_kanObj p _)).trans (opIndexMap_const_comp _ p).symm
  obtain ⟨σ, σ₀, σ₁, hσA, hσB⟩ := exists_cls_comp_eq_pair A₀ A₁ B₀ B₁
    (ι₀_fst_assoc _ (opIndexMap (zeroModule k) ≫ p)) (ι₁_fst_assoc _ _) ω₀ (ω₁.trans hE)
    (bijective_components_withRank p hp A₀ A₁ B₀ B₁)
  refine ⟨σ, σ₀, σ₁, hσA.trans (MapEdge.cls_fst _ _ _), fun z => ?_⟩
  have key : ∀ (f' : opIndex (PolynomialAlgebraCat k) ⟶ SSet.infinityCategoryOfSpaces.{u})
      (h' : ι₁ ≫ ω = f') (z' : (componentsPresheaf (opIndexMap (zeroModule k) ≫ p)).obj
        (op ⟨0⟩)), (componentsPresheafHom ω ω₀ h').app (op ⟨0⟩) z' ≍ π₀.mk x := by
    intro f' h' z'
    obtain rfl : _ = f' := ω₁.symm.trans h'
    exact hω _ z'
  have hz := key _ (ω₁.trans hE) z
  rw [← componentsPresheafHom_comp hσB] at hz
  have h₁ := componentsPresheafHom_indexTransformation (basisInclusion k m) p B₀ B₁ ⟨0⟩
  have h₂ : (basisInclusion k m).app (⟨0⟩ : PolynomialAlgebraCat k) = 𝟙 (basisPair k m) :=
    hom_ext (MvPolynomial.algHom_ext fun i => i.elim0) rfl
  have eE := Functor.congr_obj (componentsPresheaf_comp E p) (op ⟨0⟩)
  have eG := Functor.congr_obj (componentsPresheaf_comp G p) (op ⟨0⟩)
  have h₃ : (componentsPresheaf p).map ((basisInclusion k m).app ⟨0⟩).op =
      𝟙 ((componentsPresheaf p).obj (op (basisPair k m))) :=
    (congrArg (fun q : basisPair k m ⟶ basisPair k m => (componentsPresheaf p).map q.op) h₂).trans
      ((componentsPresheaf p).map_id _)
  refine HEq.trans ?_ hz
  exact (cast_heq eG _).symm.trans
    (heq_apply (g := 𝟙 ((componentsPresheaf p).obj (op (basisPair k m)))) eG eE
      (h₁.trans (heq_of_eq h₃)) (cast_heq eG _).symm).symm

/-- A transformation built from such a section has the point in the image of its components. -/
theorem exists_componentsPresheafHom_eq
    {σ : opIndex (PolynomialAlgebraCat k) ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u}}
    {σ₀ : ι₀ ≫ σ = opIndexMap (zeroModule k) ≫ p} {σ₁ : ι₁ ≫ σ = opIndexMap (withRank k m) ≫ p}
    {ρ : opIndex (PolynomialModuleCat k) ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u}}
    {ρ₀ : ι₀ ≫ ρ = opIndexMap (coordinates k m) ≫ opIndexMap (zeroModule k) ≫ p}
    {ρ₁ : ι₁ ≫ ρ = p}
    {σ'₀ : ι₀ ≫ opIndexMap (coordinates k m) ▷ Δ[1] ≫ σ =
      opIndexMap (coordinates k m) ≫ opIndexMap (zeroModule k) ≫ p}
    {σ'₁ : ι₁ ≫ opIndexMap (coordinates k m) ▷ Δ[1] ≫ σ =
      opIndexMap (coordinates k m) ≫ opIndexMap (withRank k m) ≫ p}
    {H₀ : ι₀ ≫ nerveHomotopy (indexTransformation (coordinateUnit k m)) ≫ p =
      opIndexMap (coordinates k m) ≫ opIndexMap (withRank k m) ≫ p}
    {H₁ : ι₁ ≫ nerveHomotopy (indexTransformation (coordinateUnit k m)) ≫ p = p}
    (hρ : cls _ σ'₀ σ'₁ ≫ cls _ H₀ H₁ = cls ρ ρ₀ ρ₁)
    {P₀ : Type u} (x : P₀) (z : (componentsPresheaf (opIndexMap (zeroModule k) ≫ p)).obj (op ⟨0⟩))
    (hz : (componentsPresheafHom σ σ₀ σ₁).app (op ⟨0⟩) z ≍ x) :
    ∃ y, (componentsPresheafHom ρ ρ₀ ρ₁).app (op (basisPair k m)) y ≍ x := by
  let T : PolynomialAlgebraCat k := (coordinates k m).obj (basisPair k m)
  let δ : T ⟶ ⟨0⟩ := counitHom k m ⟨0⟩
  have eG := componentsPresheaf_comp (withRank k m) p
  have eFZ := Functor.congr_obj (componentsPresheaf_comp (coordinates k m)
    (opIndexMap (zeroModule k) ≫ p)) (op (basisPair k m))
  have eFG := Functor.congr_obj (componentsPresheaf_comp (coordinates k m)
    (opIndexMap (withRank k m) ≫ p)) (op (basisPair k m))
  have h₁ := componentsPresheafHom_precomp σ σ₀ σ₁ (coordinates k m) σ'₀ σ'₁ (basisPair k m)
  have h₂ := componentsPresheafHom_indexTransformation (coordinateUnit k m) p H₀ H₁ (basisPair k m)
  let u' := (componentsPresheaf (opIndexMap (zeroModule k) ≫ p)).map δ.op z
  let v := (componentsPresheafHom σ σ₀ σ₁).app (op ⟨0⟩) z
  let G' := componentsPresheaf (opIndexMap (withRank k m) ≫ p)
  refine ⟨cast eFZ.symm u', ?_⟩
  rw [← componentsPresheafHom_comp hρ (op (basisPair k m))]
  have hu : (componentsPresheafHom _ σ'₀ σ'₁).app (op (basisPair k m)) (cast eFZ.symm u') ≍
      G'.map δ.op v :=
    (heq_apply eFZ eFG h₁ (cast_heq _ _)).trans
      (heq_of_eq (ConcreteCategory.congr_hom ((componentsPresheafHom σ σ₀ σ₁).naturality δ.op) z))
  have e₀ := Functor.congr_obj eG (op (⟨0⟩ : PolynomialAlgebraCat k))
  have e₁ := Functor.congr_obj eG (op T)
  have hG : G'.map δ.op v ≍
      (componentsPresheaf p).map ((withRank k m).map δ).op (cast e₀ v) :=
    heq_apply e₀ e₁ (Functor.hcongr_hom eG δ.op) (cast_heq _ _).symm
  refine (heq_apply (eFG.trans e₁) rfl h₂ (x' := (componentsPresheaf p).map
    ((withRank k m).map δ).op (cast e₀ v)) (hu.trans hG)).trans ?_
  refine HEq.trans (heq_of_eq (a' := cast e₀ v) ?_) ((cast_heq e₀ v).trans hz)
  refine ((Functor.map_comp_apply (componentsPresheaf p) _ _ _).symm.trans ?_)
  rw [← op_comp, show (coordinateUnit k m).app (basisPair k m) ≫ (withRank k m).map δ =
    𝟙 (basisPair k m) from coordinateUnit_comp_counitHom]
  exact Functor.map_id_apply (componentsPresheaf p) _ _

/-- A transformation built from a section restricts to the identity on algebras. -/
theorem cls_restrict_eq_id
    {σ : opIndex (PolynomialAlgebraCat k) ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u}}
    {σ₀ : ι₀ ≫ σ = opIndexMap (zeroModule k) ≫ p} {σ₁ : ι₁ ≫ σ = opIndexMap (withRank k m) ≫ p}
    {ρ : opIndex (PolynomialModuleCat k) ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u}}
    {ρ₀ : ι₀ ≫ ρ = opIndexMap (coordinates k m) ≫ opIndexMap (zeroModule k) ≫ p}
    {ρ₁ : ι₁ ≫ ρ = p}
    {σ'₀ : ι₀ ≫ opIndexMap (coordinates k m) ▷ Δ[1] ≫ σ =
      opIndexMap (coordinates k m) ≫ opIndexMap (zeroModule k) ≫ p}
    {σ'₁ : ι₁ ≫ opIndexMap (coordinates k m) ▷ Δ[1] ≫ σ =
      opIndexMap (coordinates k m) ≫ opIndexMap (withRank k m) ≫ p}
    {H₀ : ι₀ ≫ nerveHomotopy (indexTransformation (coordinateUnit k m)) ≫ p =
      opIndexMap (coordinates k m) ≫ opIndexMap (withRank k m) ≫ p}
    {H₁ : ι₁ ≫ nerveHomotopy (indexTransformation (coordinateUnit k m)) ≫ p = p}
    (hρ : cls _ σ'₀ σ'₁ ≫ cls _ H₀ H₁ = cls ρ ρ₀ ρ₁)
    {A₀ : ι₀ ≫ nerveHomotopy (indexTransformation (zeroInclusion k m)) ≫ p =
      opIndexMap (withRank k m) ≫ p}
    {A₁ : ι₁ ≫ nerveHomotopy (indexTransformation (zeroInclusion k m)) ≫ p =
      opIndexMap (zeroModule k) ≫ p}
    (hσA : cls σ σ₀ σ₁ ≫ cls _ A₀ A₁ = 𝟙 _) :
    ∃ r₀ r₁, cls (f := opIndexMap (zeroModule k) ≫ p) (g := opIndexMap (zeroModule k) ≫ p)
      (opIndexMap (zeroModule k) ▷ Δ[1] ≫ ρ) r₀ r₁ = 𝟙 _ := by
  let Z := zeroModule k
  let F := coordinates k m
  let G := withRank k m
  let H := nerveHomotopy (indexTransformation (coordinateUnit k m)) ≫ p
  let A := nerveHomotopy (indexTransformation (zeroInclusion k m)) ≫ p
  have hid : opIndexMap Z ≫ opIndexMap F = 𝟙 (opIndex (PolynomialAlgebraCat k)) := by
    rw [show opIndexMap Z ≫ opIndexMap F = opIndexMap (Z ⋙ F) from rfl,
      zeroModule_comp_coordinates]
    rfl
  have e₁ : opIndexMap Z ▷ Δ[1] ≫ opIndexMap F ▷ Δ[1] ≫ σ = σ := by
    rw [← comp_whiskerRight_assoc, hid, id_whiskerRight, Category.id_comp]
  have e₂ : opIndexMap Z ▷ Δ[1] ≫ H = A := by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) ?_)
    refine (nerveMap_whiskerRight_nerveHomotopy _ _).trans (nerveHomotopy_congr ?_ rfl ?_)
    · exact congrArg (fun Φ : PolynomialAlgebraCat k ⥤ PolynomialAlgebraCat k =>
        (AsSmall.down ⋙ (Φ ⋙ G).op ⋙ AsSmall.up :
          AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ ⥤ _)) (zeroModule_comp_coordinates m)
    · intro j
      exact heq_map_op_of_comp_eqToHom _
        (coordinateUnit_app_zeroModule (m := m) (AsSmall.down.obj j).unop)
  have r₀ : ι₀ ≫ opIndexMap Z ▷ Δ[1] ≫ ρ = opIndexMap Z ≫ p := by
    rw [ι₀_comp_assoc, ρ₀, ← Category.assoc, hid, Category.id_comp]
  have r₁ : ι₁ ≫ opIndexMap Z ▷ Δ[1] ≫ ρ = opIndexMap Z ≫ p := by rw [ι₁_comp_assoc, ρ₁]
  have h₁ := MapEdge.cls_precomp_comp hρ (opIndexMap Z)
    (f' := opIndexMap Z ≫ p) (g' := opIndexMap G ≫ p) (j' := opIndexMap Z ≫ p)
    (by rw [e₁, σ₀]) (by rw [e₁, σ₁]) (by rw [e₂, A₀]) (by rw [e₂, A₁]) r₀ r₁
  exact ⟨r₀, r₁, (MapEdge.cls_comp_congr h₁ e₁ e₂ rfl σ₀ σ₁ A₀ A₁ r₀ r₁).symm.trans hσA⟩

/-- **Maps out of free modules.** For every component `w` of the value of `X` at the pair of no
variable and `m` basis vectors there is an edge from the free module of rank `m` over the algebra
of `X` to `X` that is the identity on algebras and has `w` in the image of its components. -/
theorem exists_edge_free_mem_range (X : (animatedModules k) _⦋0⦌)
    (w : SSet.π₀ (spaceAt (SSet.homOfVertex X.1) (basisPair k m))) :
    ∃ r : SSet.Edge (free m ((toAlgebra k).app _ X)) X,
      homotopyHom (r.map (toAlgebra k)) =
          eqToHom (congrArg homotopyObj (toAlgebra_free m ((toAlgebra k).app _ X))) ∧
        cast (valueComponents_vertex (basisPair k m) X).symm w ∈
          Set.range (nerve.homEquiv (r.map (valueComponents (basisPair k m)))) := by
  let B := (toAlgebra k).app _ X
  let p := SSet.homOfVertex X.1
  have hp : IsProductPreservingModule k p := (vertex_mem_fullSubcomplex_iff _).1 X.2
  let Z := zeroModule k
  let F := coordinates k m
  let G := withRank k m
  have A₀ : ι₀ ≫ nerveHomotopy (indexTransformation (zeroInclusion k m)) ≫ p =
    opIndexMap G ≫ p := by
    rw [← Category.assoc, ι₀_nerveHomotopy]; rfl
  have A₁ : ι₁ ≫ nerveHomotopy (indexTransformation (zeroInclusion k m)) ≫ p =
    opIndexMap Z ≫ p := by
    rw [← Category.assoc, ι₁_nerveHomotopy]; rfl
  obtain ⟨x, rfl⟩ := π₀.mk_surjective w
  obtain ⟨σ, σ₀, σ₁, hσA, hσ⟩ := exists_section_toAlgebra p hp x A₀ A₁
  have H₀ : ι₀ ≫ nerveHomotopy (indexTransformation (coordinateUnit k m)) ≫ p =
    opIndexMap F ≫ opIndexMap G ≫ p := by
    rw [← Category.assoc, ι₀_nerveHomotopy]; rfl
  have H₁ : ι₁ ≫ nerveHomotopy (indexTransformation (coordinateUnit k m)) ≫ p = p := by
    rw [← Category.assoc, ι₁_nerveHomotopy]; exact Category.id_comp p
  have σ'₀ : ι₀ ≫ opIndexMap F ▷ Δ[1] ≫ σ = opIndexMap F ≫ opIndexMap Z ≫ p := by
    rw [ι₀_comp_assoc, σ₀]
  have σ'₁ : ι₁ ≫ opIndexMap F ▷ Δ[1] ≫ σ = opIndexMap F ≫ opIndexMap G ≫ p := by
    rw [ι₁_comp_assoc, σ₁]
  obtain ⟨ρ, ρ₀, ρ₁, hρ⟩ := MapEdge.exists_cls_eq (cls _ σ'₀ σ'₁ ≫ cls _ H₀ H₁)
  have hB : SSet.homOfVertex B.1 = opIndexMap Z ≫ p := homOfVertex_toAlgebra k X
  have hsrc : mapVertex (opIndexMap F ≫ opIndexMap Z ≫ p) = (free m B).1 :=
    mapVertex_eq_of_homOfVertex_eq ((SSet.homOfVertex_pre_app_vertex _ B.1).trans
      (congrArg (_ ≫ ·) hB))
  have htgt : mapVertex p = X.1 := mapVertex_eq_of_homOfVertex_eq rfl
  refine ⟨edgeOfFullSubcomplex ((MapEdge.mapEdge ρ ρ₀ ρ₁).ofEq hsrc htgt), ?_, ?_⟩
  · obtain ⟨r₀, r₁, hr⟩ := cls_restrict_eq_id p hρ.symm hσA
    refine homotopyHom_eq_eqToHom _ (toAlgebra_free m B) ?_
    refine (homotopyHom_eq_of_map_ι _ (SSet.Edge.id B) ?_).trans
      (Truncated.HomotopyCategory.homMk_id _)
    refine Eq.trans ?_ ((congrArg homotopyHom (SSet.Edge.map_id _ _)).trans
      (Truncated.HomotopyCategory.homMk_id _)).symm
    refine homotopyHom_eq_id_of_cls (mapVertex_eq_of_homOfVertex_eq hB) _ _ r₀ r₁ ?_ hr
    exact TwoCells.pre_app_funSimplex (opIndexMap Z) ρ
  · obtain ⟨s, -, -⟩ := takesToPoint_comp (a := (⟨0⟩ : PolynomialAlgebraCat k)) Z p rfl hp.1
    obtain ⟨y, hy⟩ := exists_componentsPresheafHom_eq p hρ.symm _ (π₀.mk (s.app _ PUnit.unit))
      (hσ _)
    have hh : nerve.homEquiv ((edgeOfFullSubcomplex ((MapEdge.mapEdge ρ ρ₀ ρ₁).ofEq hsrc
        htgt)).map (valueComponents (basisPair k m))) ≍
          (componentsPresheafHom ρ ρ₀ ρ₁).app (op (basisPair k m)) :=
      FunctorNerve.heq_homEquiv _ _ (congrArg (componentsMap.app _)
        (evalAt_app_mapEdge ρ ρ₀ ρ₁ (opVertex (basisPair k m))))
    have hsrc' : (nerveEquiv ((valueComponents (basisPair k m)).app _ (free m B)) : Type u) =
        (componentsPresheaf (opIndexMap F ≫ opIndexMap Z ≫ p)).obj (op (basisPair k m)) :=
      (valueComponents_vertex (basisPair k m) (free m B)).trans
        (congrArg (fun q => SSet.π₀ (spaceAt q (basisPair k m)))
          ((SSet.homOfVertex_pre_app_vertex _ B.1).trans (congrArg (_ ≫ ·) hB)))
    exact mem_range_of_heq hsrc' (valueComponents_vertex (basisPair k m) X) hh (cast_heq _ _)
      (eq_of_heq hy)

end animatedModules

end DerivedGeometry

end
