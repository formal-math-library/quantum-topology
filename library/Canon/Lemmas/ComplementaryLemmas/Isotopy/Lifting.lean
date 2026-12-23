import Canon.AlgebraicTopology.SimplicialSet.Smooth
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Lifting the vertices of a cofibrant smooth simplicial set

Let `p : E ⟶ B` be a map of smooth sets with the right lifting property against the inclusions of
the boundaries of the extended simplices. Then every map from the vertices of a cofibrant smooth
simplicial set to `B` lifts to `E` (`exists_lift_of_cofibrant`). So a choice of such a map `p`
gives additional structure on the vertices of all cofibrant objects.

The condition on `p` is spelled out in `hasLiftingProperty_boundaryInclusion`: an element of `B`
over the extended simplex, with compatible lifts of its restrictions to the proper faces, has a lift
that restricts to them.
-/

open CategoryTheory Opposite Simplicial Limits

noncomputable section

namespace ComplementaryLemmas.SmoothCell

/-! ### Maps out of a realisation -/

/-- The extended simplices as smooth sets. -/
abbrev cells : SimplexCategory ⥤ SmoothSet.{0} :=
  ExtendedSimplex.cosimplicial ⋙ uliftYoneda.{0}

/-- The map of the extended simplex to the realisation of the simplex. -/
def unit : cells ⟶ uliftYoneda.{0} ⋙ SmoothSet.realization.{0} :=
  uliftYoneda.{0}.leftKanExtensionUnit cells

instance : SmoothSet.realization.{0}.IsLeftKanExtension unit :=
  inferInstanceAs ((uliftYoneda.{0}.leftKanExtension cells).IsLeftKanExtension
    (uliftYoneda.{0}.leftKanExtensionUnit cells))

/-- The cell of the realisation of a simplicial set that belongs to one of its simplices. -/
def cell (P : SSet.{0}) {m : SimplexCategory} (θ : P.obj (op m)) :
    cells.obj m ⟶ SmoothSet.realization.obj P :=
  unit.app m ≫ SmoothSet.realization.map (uliftYonedaEquiv.symm θ)

/-- A map out of a realisation is determined by its restrictions to the cells. -/
theorem realization_hom_ext {P : SSet.{0}} {W : SmoothSet.{0}}
    {f g : SmoothSet.realization.obj P ⟶ W}
    (h : ∀ (m : SimplexCategory) (θ : P.obj (op m)), cell P θ ≫ f = cell P θ ≫ g) : f = g := by
  apply ((Presheaf.uliftYonedaAdjunction.{0} SmoothSet.realization.{0} unit).homEquiv P W).injective
  refine NatTrans.ext (funext fun Z => ConcreteCategory.hom_ext _ _ fun z => ?_)
  rw [Presheaf.uliftYonedaAdjunction_homEquiv_app, Presheaf.uliftYonedaAdjunction_homEquiv_app]
  exact congrArg ULift.up (by simpa [cell] using h Z.unop z)

/-- The cell of a face of a simplex is the restriction of the cell of the simplex. -/
theorem cell_map (P : SSet.{0}) {m m' : SimplexCategory} (φ : m' ⟶ m) (θ : P.obj (op m)) :
    cell P (P.map φ.op θ) = cells.map φ ≫ cell P θ := by
  have h : uliftYonedaEquiv.symm (P.map φ.op θ) = uliftYoneda.{0}.map φ ≫ uliftYonedaEquiv.symm θ :=
    uliftYonedaEquiv_symm_map φ.op θ
  rw [cell, cell, h, Functor.map_comp]
  exact (unit.naturality_assoc φ _).symm

/-- The inclusion of the boundary is on each cell the affine map of the simplex. -/
theorem cell_boundaryInclusion {n : ℕ} {m : SimplexCategory} (θ : (∂Δ[n] : SSet.{0}).obj (op m)) :
    cell _ θ ≫ ExtendedSimplex.boundaryInclusion n =
      cells.map (SSet.stdSimplex.objEquiv θ.1) := by
  let f : m ⟶ ⦋n⦌ := SSet.stdSimplex.objEquiv θ.1
  let e := (Presheaf.isExtensionAlongULiftYoneda.{0} cells).hom
  have h : uliftYonedaEquiv.symm θ ≫ ∂Δ[n].ι = uliftYoneda.map f := by
    apply uliftYonedaEquiv.injective
    rfl
  have he : unit.app ⦋n⦌ ≫ e.app ⦋n⦌ = 𝟙 _ :=
    congrArg (fun t => NatTrans.app t ⦋n⦌)
      (Presheaf.isExtensionAlongULiftYoneda.{0} cells).inv_hom_id
  have h₁ : cell _ θ ≫ ExtendedSimplex.boundaryInclusion n =
      unit.app m ≫ SmoothSet.realization.map (uliftYonedaEquiv.symm θ ≫ ∂Δ[n].ι) ≫ e.app ⦋n⦌ := by
    rw [Functor.map_comp]
    exact (Category.assoc _ _ _).trans
      (congrArg (fun t => unit.app m ≫ t) (Category.assoc _ _ _).symm)
  rw [h] at h₁
  have h₂ := (unit.naturality_assoc f (e.app ⦋n⦌)).symm
  rw [he, Category.comp_id] at h₂
  exact h₁.trans h₂

/-- The simplex of the boundary given by a monotone map that misses a vertex. -/
def boundarySimplex {n : ℕ} {m : SimplexCategory} (f : m ⟶ ⦋n⦌)
    (hf : ¬ Function.Surjective f.toOrderHom) : (∂Δ[n] : SSet.{0}).obj (op m) :=
  ⟨SSet.stdSimplex.objEquiv.symm f, hf⟩

/-- A map of smooth sets `p : E ⟶ B` has the right lifting property against the inclusion of the
boundary of the extended `n`-simplex if for every element `s` of `B` over the simplex any compatible
lifts of its restrictions to the proper faces are the restrictions of a lift of `s`. -/
theorem hasLiftingProperty_boundaryInclusion {E B : SmoothSet.{0}} (p : E ⟶ B) (n : ℕ)
    (h : ∀ (s : B.obj (op (ExtendedSimplex.cartesianSpace n)))
      (τ : ∀ (m : SimplexCategory) (f : m ⟶ ⦋n⦌), ¬ Function.Surjective f.toOrderHom →
        E.obj (op (ExtendedSimplex.cosimplicial.obj m))),
      (∀ m m' (φ : m' ⟶ m) (f : m ⟶ ⦋n⦌) hf hf', τ m' (φ ≫ f) hf' =
        E.map (ExtendedSimplex.cosimplicial.map φ).op (τ m f hf)) →
      (∀ m f hf, p.app _ (τ m f hf) = B.map (ExtendedSimplex.cosimplicial.map f).op s) →
      ∃ ε, p.app _ ε = s ∧
        ∀ m f hf, E.map (ExtendedSimplex.cosimplicial.map f).op ε = τ m f hf) :
    HasLiftingProperty (ExtendedSimplex.boundaryInclusion.{0} n) p := by
  refine ⟨fun {u v} sq => ?_⟩
  let τ (m : SimplexCategory) (f : m ⟶ ⦋n⦌) (hf : ¬ Function.Surjective f.toOrderHom) :
      E.obj (op (ExtendedSimplex.cosimplicial.obj m)) :=
    uliftYonedaEquiv (cell _ (boundarySimplex f hf) ≫ u)
  have h₁ (m m' : SimplexCategory) (φ : m' ⟶ m) (f : m ⟶ ⦋n⦌) (hf hf') : τ m' (φ ≫ f) hf' =
      E.map (ExtendedSimplex.cosimplicial.map φ).op (τ m f hf) := by
    have e : boundarySimplex (φ ≫ f) hf' = (∂Δ[n] : SSet.{0}).map φ.op (boundarySimplex f hf) :=
      Subtype.ext rfl
    change uliftYonedaEquiv (cell _ (boundarySimplex (φ ≫ f) hf') ≫ u) = _
    rw [e, cell_map, Category.assoc]
    exact (uliftYonedaEquiv_naturality (cell _ (boundarySimplex f hf) ≫ u)
      (ExtendedSimplex.cosimplicial.map φ).op).symm
  have h₂ (m : SimplexCategory) (f : m ⟶ ⦋n⦌) (hf) : p.app _ (τ m f hf) =
      B.map (ExtendedSimplex.cosimplicial.map f).op (uliftYonedaEquiv v) := by
    have e : cell _ (boundarySimplex f hf) ≫ u ≫ p = cells.map f ≫ v := by
      rw [sq.w, ← Category.assoc, cell_boundaryInclusion]
      rfl
    refine (uliftYonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, e]
    exact (uliftYonedaEquiv_naturality v (ExtendedSimplex.cosimplicial.map f).op).symm
  obtain ⟨ε, hε, hτ⟩ := h (uliftYonedaEquiv v) τ h₁ h₂
  refine ⟨⟨⟨uliftYonedaEquiv.symm ε, ?_, ?_⟩⟩⟩
  · refine realization_hom_ext fun m θ => ?_
    rw [← Category.assoc, cell_boundaryInclusion]
    apply uliftYonedaEquiv.injective
    have e := (uliftYonedaEquiv_naturality (uliftYonedaEquiv.symm ε)
      (ExtendedSimplex.cosimplicial.map (SSet.stdSimplex.objEquiv θ.1)).op).symm
    rw [Equiv.apply_symm_apply] at e
    exact e.trans (hτ m (SSet.stdSimplex.objEquiv θ.1) θ.2)
  · apply uliftYonedaEquiv.injective
    rw [uliftYonedaEquiv_comp, Equiv.apply_symm_apply, hε]

/-! ### The vertices of a smooth simplicial set -/

/-- The smooth set of the vertices of a smooth simplicial set. -/
def vertices : SmoothSSet.{0} ⥤ SmoothSet.{0} :=
  (Functor.whiskeringRight _ _ _).obj ((evaluation SimplexCategoryᵒᵖ (Type)).obj (op ⦋0⦌))

/-- The smooth simplicial set whose `m`-simplices are all the `m + 1`-tuples of elements of a smooth
set. -/
def codiscrete : SmoothSet.{0} ⥤ SmoothSSet.{0} :=
  (Functor.whiskeringRight _ _ _).obj
    (evaluationRightAdjoint (C := SimplexCategoryᵒᵖ) Type (op ⦋0⦌))

/-- A map into a codiscrete smooth simplicial set is a map of the vertices. -/
def verticesAdjunction : vertices ⊣ codiscrete :=
  (evaluationAdjunctionLeft (C := SimplexCategoryᵒᵖ) Type (op ⦋0⦌)).whiskerRight CartesianSpaceᵒᵖ

instance : vertices.IsLeftAdjoint :=
  ⟨_, ⟨verticesAdjunction⟩⟩

/-- A map of simplicial sets that is a bijection on the vertices gives an isomorphism on the
vertices of the box products with a smooth set. -/
theorem isIso_vertices_map_boxProduct {A A' : SSet.{0}} (i : A ⟶ A')
    (hi : Function.Bijective (i.app (op ⦋0⦌))) (W : SmoothSet.{0}) :
    IsIso (vertices.map ((SmoothSSet.boxProduct.map i).app W)) := by
  have (L : CartesianSpaceᵒᵖ) :
      IsIso ((vertices.map ((SmoothSSet.boxProduct.map i).app W)).app L) := by
    rw [isIso_iff_bijective]
    exact Function.bijective_id.prodMap hi
  exact NatIso.isIso_of_isIso_app _

/-- The vertices of the box product of a simplicial set with one vertex and a smooth set are that
smooth set. -/
def verticesBoxProductIso {A : SSet.{0}} [Unique (A.obj (op ⦋0⦌))] (W : SmoothSet.{0}) :
    vertices.obj ((SmoothSSet.boxProduct.obj A).obj W) ≅ W :=
  NatIso.ofComponents (fun L => Equiv.toIso (Equiv.prodUnique (W.obj L) (A.obj (op ⦋0⦌))))
    fun _ => rfl

/-- A map of smooth sets with the right lifting property against the inclusion of the boundary of
the extended `n`-simplex has it against the map of vertices of the pushout product of that inclusion
with the boundary of the `m`-simplex: for `m = 0` that map is the inclusion, and otherwise it is an
isomorphism. -/
theorem hasLiftingProperty_vertices_map {E B : SmoothSet.{0}} (p : E ⟶ B) (m n : ℕ)
    [HasLiftingProperty (ExtendedSimplex.boundaryInclusion.{0} n) p] :
    HasLiftingProperty (vertices.map (Functor.PushoutObjObj.ofHasPushout SmoothSSet.boxProduct.{0}
      ∂Δ[m].ι (ExtendedSimplex.boundaryInclusion.{0} n)).ι) p := by
  set sq := Functor.PushoutObjObj.ofHasPushout SmoothSSet.boxProduct.{0}
      ∂Δ[m].ι (ExtendedSimplex.boundaryInclusion.{0} n)
  have hP := sq.isPushout.map vertices
  obtain _ | m := m
  · have : IsEmpty ((∂Δ[0] : SSet.{0}).obj (op ⦋0⦌)) := ⟨fun x => x.2 fun _ =>
      ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩⟩
    have (L : CartesianSpaceᵒᵖ) : IsIso ((vertices.map ((SmoothSSet.boxProduct.obj
        (∂Δ[0] : SSet.{0})).map (ExtendedSimplex.boundaryInclusion.{0} n))).app L) := by
      rw [isIso_iff_bijective]
      exact ⟨fun x => isEmptyElim x.2, fun x => isEmptyElim x.2⟩
    have : IsIso (vertices.map ((SmoothSSet.boxProduct.obj
        (∂Δ[0] : SSet.{0})).map (ExtendedSimplex.boundaryInclusion.{0} n))) :=
      NatIso.isIso_of_isIso_app _
    have h₁ : IsIso (vertices.map sq.inl) := hP.isIso_inl_of_isIso
    let : Unique ((Δ[0] : SSet.{0}).obj (op ⦋0⦌)) :=
      Equiv.unique (β := Fin 1) SSet.stdSimplex.obj₀Equiv
    have h₂ : vertices.map sq.inl ≫ vertices.map sq.ι = vertices.map ((SmoothSSet.boxProduct.obj
        Δ[0]).map (ExtendedSimplex.boundaryInclusion.{0} n)) := by
      rw [← Functor.map_comp, sq.inl_ι]
    have h₃ : inv (vertices.map sq.inl) ≫ (verticesBoxProductIso _).hom ≫
        ExtendedSimplex.boundaryInclusion.{0} n =
          vertices.map sq.ι ≫ (verticesBoxProductIso _).hom := by
      rw [IsIso.inv_comp_eq, ← Category.assoc, h₂]
      rfl
    exact (HasLiftingProperty.iff_of_arrow_iso_left
      (i' := ExtendedSimplex.boundaryInclusion.{0} n) (Arrow.isoMk
        ((asIso (vertices.map sq.inl)).symm ≪≫ verticesBoxProductIso _)
        (verticesBoxProductIso _) ((Category.assoc _ _ _).trans h₃)) p).2 inferInstance
  · have hi : Function.Bijective ((∂Δ[m + 1] : (Δ[m + 1] : SSet.{0}).Subcomplex).ι.app (op ⦋0⦌)) :=
      ⟨Subtype.val_injective, fun x => ⟨⟨x, by
        rw [SSet.boundary_obj_eq_univ 0 (m + 1)]; trivial⟩, rfl⟩⟩
    have := isIso_vertices_map_boxProduct _ hi
    have h₁ : IsIso (vertices.map sq.inr) := hP.isIso_inr_of_isIso
    have h₂ : vertices.map sq.inr ≫ vertices.map sq.ι =
        vertices.map ((SmoothSSet.boxProduct.map ∂Δ[m + 1].ι).app _) := by
      rw [← Functor.map_comp, sq.inr_ι]
    have : IsIso (vertices.map sq.inr ≫ vertices.map sq.ι) := by rw [h₂]; infer_instance
    have : IsIso (vertices.map sq.ι) := IsIso.of_isIso_comp_left (vertices.map sq.inr) _
    infer_instance

/-- A map of smooth sets with the right lifting property against the inclusions of the boundaries of
the extended simplices gives a map of codiscrete smooth simplicial sets with the right lifting
property against all generating cofibrations. -/
theorem generatingCofibrations_rlp_codiscrete_map {E B : SmoothSet.{0}} (p : E ⟶ B)
    (hp : ∀ n, HasLiftingProperty (ExtendedSimplex.boundaryInclusion.{0} n) p) :
    SmoothSSet.generatingCofibrations.rlp (codiscrete.map p) := by
  rintro _ _ _ ⟨k⟩
  have := hp k.2
  exact (verticesAdjunction.hasLiftingProperty_iff _ _).1
    (hasLiftingProperty_vertices_map p k.1 k.2)

/-- A map from the vertices of a cofibrant smooth simplicial set lifts along every map of smooth
sets with the right lifting property against the inclusions of the boundaries of the extended
simplices. -/
theorem exists_lift_of_cofibrant {K : SmoothSSet.{0}}
    (hK : SmoothSSet.cofibrations (initial.to K)) {E B : SmoothSet.{0}} (p : E ⟶ B)
    (hp : ∀ n, HasLiftingProperty (ExtendedSimplex.boundaryInclusion.{0} n) p)
    (e : vertices.obj K ⟶ B) : ∃ l : vertices.obj K ⟶ E, l ≫ p = e := by
  have := hK _ (generatingCofibrations_rlp_codiscrete_map p hp)
  have sq : CommSq (initial.to _) (initial.to K) (codiscrete.map p)
    (verticesAdjunction.homEquiv _ _ e) := ⟨initial.hom_ext _ _⟩
  refine ⟨(verticesAdjunction.homEquiv _ _).symm sq.lift, ?_⟩
  rw [← Adjunction.homEquiv_naturality_right_symm, sq.fac_right, Equiv.symm_apply_apply]

end ComplementaryLemmas.SmoothCell
