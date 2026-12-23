import Canon.InfinityCat.DeltaAlgebra
import Canon.InfinityCat.DeltaOfSymmetric
import Canon.InfinityCat.OperadAlgebra
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Associative and commutative algebra objects

A symmetric monoidal infinity-category `q : V ⟶ N(Fin_*)` has an underlying monoidal
infinity-category over `N(Δᵒᵖ)`, the pullback of `q` along the nerve of the cut functor.  The
associative algebra objects of a monoidal infinity-category `p : C ⟶ N(Δᵒᵖ)` are the sections
that send the inclusions of intervals to coCartesian edges, the simplicial set
`DeltaAlg (𝟙 _) p`; the commutative algebra objects of `q` are the sections of `q` that send
inert edges to coCartesian edges.  Both come with evaluation at the generating object.

## Main definitions

* `InfinityCat.algebraObjects p`: the infinity-category of algebras in `p`.
* `InfinityCat.associativeMonoidalTotal q`, `InfinityCat.associativeMonoidal q`: the monoidal infinity-category underlying `q`.
* `InfinityCat.algebraForget p`: an algebra in `p` to its underlying object.
* `InfinityCat.associativeAlgebraForget q`: an associative algebra in `q` to its underlying object.
* `InfinityCat.commutativeAlgebras q`: the infinity-category of commutative algebra objects.
* `InfinityCat.commutativeAlgebraForget q`: a commutative algebra to its underlying object.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- Evaluation of the maps out of `O` at a vertex `a` of `O`. -/
noncomputable def evalVertex {O : SSet.{u}} (X : SSet.{u}) (a : O _⦋0⦌) :
    (ihom O).obj X ⟶ X :=
  lift (SSet.const a) (𝟙 _) ≫ (ihom.ev O).app X

/-- Evaluation at a vertex is natural in the target. -/
theorem map_evalVertex {O X Y : SSet.{u}} (g : X ⟶ Y) (a : O _⦋0⦌) :
    (ihom O).map g ≫ evalVertex Y a = evalVertex X a ≫ g := by
  rw [evalVertex, evalVertex, Category.assoc, ← ihom.ev_naturality, comp_lift_assoc,
    lift_whiskerLeft_assoc, comp_const, Category.comp_id, Category.id_comp]

/-- The vertex of a map `π` is the transpose of `π` pulled back to the product with a point. -/
theorem homVertexEquiv_eq_yonedaEquiv {O X : SSet.{u}} (π : O ⟶ X) :
    homVertexEquiv O X π = yonedaEquiv (MonoidalClosed.curry (fst O Δ[0] ≫ π)) := by
  apply Functor.functorHom_ext
  intro Y f
  rfl

/-- Evaluation at `a` sends the vertex of a map to its value at `a`. -/
theorem evalVertex_homVertexEquiv {O X : SSet.{u}} (π : O ⟶ X) (a : O _⦋0⦌) :
    (evalVertex X a).app _ (homVertexEquiv O X π) = π.app _ a := by
  rw [homVertexEquiv_eq_yonedaEquiv, ← yonedaEquiv_comp]
  have h' : MonoidalClosed.curry (fst O Δ[0] ≫ π) ≫ evalVertex X a = SSet.const a ≫ π := by
    rw [evalVertex, comp_lift_assoc, comp_const, Category.comp_id,
      ← Category.id_comp (MonoidalClosed.curry (fst O Δ[0] ≫ π)), ← lift_whiskerLeft_assoc,
      MonoidalClosed.whiskerLeft_curry_ihom_ev_app, lift_fst_assoc]
  rw [h', const_comp, yonedaEquiv_const]

/-- Evaluation at `a` sends the maps over `π` into the fibre over `π a`. -/
theorem range_evalVertex_le {O C S : SSet.{u}} (p : C ⟶ S) (π : O ⟶ S) (a : O _⦋0⦌)
    {Z : ((ihom O).obj C).Subcomplex}
    (hZ : Z ≤ fibre ((ihom O).map p) (homVertexEquiv O S π)) :
    Subcomplex.range (Z.ι ≫ evalVertex C a) ≤ fibre p (π.app _ a) := by
  rintro Δ _ ⟨x, rfl⟩
  have h : ((ihom O).map p).app Δ x.1 ∈
      (Subcomplex.ofSimplex (homVertexEquiv O S π)).obj Δ := hZ _ x.2
  obtain ⟨f, hf⟩ := h
  refine ⟨f, ?_⟩
  have h' : p.app Δ ((evalVertex C a).app Δ x.1) =
      (evalVertex S a).app Δ (((ihom O).map p).app Δ x.1) :=
    (congrArg (fun φ => φ.app Δ x.1) (map_evalVertex p a)).symm
  refine (Eq.trans ?_ h'.symm)
  rw [← hf, ← evalVertex_homVertexEquiv π a]
  exact (NatTrans.naturality_apply (evalVertex S a) f _).symm

/-- The infinity-category of algebra objects of a monoidal infinity-category
`p : C ⟶ N(Δᵒᵖ)`: the sections of `p` that send the inclusions of intervals to coCartesian
edges, as a full simplicial subset of the maps to `C` over `N(Δᵒᵖ)`.

See more: lurie-ha p.468
Convention: associative algebras are taken in the model over `N(Δᵒᵖ)`; `p` may be any map to the base. -/
noncomputable abbrev algebraObjects {C : SSet.{u}} (p : C ⟶ NDelta.{u} 1) : SSet.{u} :=
  DeltaAlg (𝟙 (NDelta.{u} 1)) p

/-- The total space of the monoidal infinity-category underlying a symmetric monoidal
infinity-category `q : V ⟶ N(Fin_*)`: the pullback of `V` along the nerve of the functor from the
opposite of the simplex category to pointed finite sets that sends `[n]` to `{*, 1, …, n}`, the
cut functor.  It is also the planar ∞-operad of the fibration over the associative ∞-operad that
`q` pulls back to, since the cut functor factors through that operad.

See more: lurie-ha p.468 ; haugseng-higher-morita p.83
See more: groth-short-course p.58
Convention: the construction is made for any map `q` to `N(Fin_*)`; Lurie's planar operad of an arbitrary fibration over the associative operad is taken only for the fibrations pulled back from such a `q`. -/
noncomputable abbrev associativeMonoidalTotal {V : SSet.{u}} (q : V ⟶ NFin.{u}) : SSet.{u} :=
  pullback q (NDelta.cut.{u} 1)

/-- The monoidal infinity-category underlying a symmetric monoidal infinity-category
`q : V ⟶ N(Fin_*)`: the pullback of `q` along the nerve of the cut functor from `Δᵒᵖ` to
pointed finite sets, with its map to `N(Δᵒᵖ)`.

See more: lurie-ha p.468 ; haugseng-higher-morita p.83
Convention: monoidal infinity-categories are taken in the model over `N(Δᵒᵖ)`; the construction is made for any map `q`. -/
noncomputable def associativeMonoidal {V : SSet.{u}} (q : V ⟶ NFin.{u}) :
    associativeMonoidalTotal q ⟶ NDelta.{u} 1 :=
  pullback.snd q (NDelta.cut 1)

/-- The forgetful map from the algebra objects of a monoidal infinity-category
`p : C ⟶ N(Δᵒᵖ)` to its underlying infinity-category: evaluation at `[1]`.

See more: lurie-ha p.458 ; lurie-ha p.457
Convention: algebra objects are taken in the model over `N(Δᵒᵖ)`, as `DeltaAlg (𝟙 _) p`; `p` may be any map to the base. -/
noncomputable def algebraForget {C : SSet.{u}} (p : C ⟶ NDelta.{u} 1) :
    algebraObjects p ⟶ deltaUnderlying 1 p :=
  Subcomplex.lift ((DeltaAlg (𝟙 (NDelta.{u} 1)) p).ι ≫ evalVertex C (NDelta.corolla 1))
    (range_evalVertex_le p (𝟙 _) (NDelta.corolla 1) inf_le_left)

/-- The cut functor sends the corolla to the pointed set `{*, 1}`. -/
theorem cut_corolla : (NDelta.cut.{u} 1).app _ (NDelta.corolla 1) = NFin.pt 1 :=
  ComposableArrows.ext₀ rfl

/-- The projection to `V` sends the underlying infinity-category of the monoidal
infinity-category underlying `q` into that of `q`. -/
theorem range_fst_le_underlying {V : SSet.{u}} (q : V ⟶ NFin.{u}) :
    Subcomplex.range ((deltaUnderlying 1 (associativeMonoidal q)).ι ≫ pullback.fst q _) ≤
      underlying q := by
  rintro Δ _ ⟨x, rfl⟩
  obtain ⟨f, hf⟩ := x.2
  refine ⟨f, ?_⟩
  have h : q.app Δ ((pullback.fst q (NDelta.cut.{u} 1)).app Δ x.1) =
      (NDelta.cut.{u} 1).app Δ ((associativeMonoidal q).app Δ x.1) :=
    congrArg (fun φ : pullback q (NDelta.cut.{u} 1) ⟶ NFin.{u} => φ.app Δ x.1)
      pullback.condition
  refine Eq.trans ?_ h.symm
  rw [← hf, ← cut_corolla]
  exact (NatTrans.naturality_apply (NDelta.cut.{u} 1) f _).symm

/-- The underlying infinity-category of the monoidal infinity-category underlying `q` maps to
that of `q`. -/
noncomputable def associativeUnderlying {V : SSet.{u}} (q : V ⟶ NFin.{u}) :
    (deltaUnderlying 1 (associativeMonoidal q) : SSet.{u}) ⟶ underlying q :=
  Subcomplex.lift ((deltaUnderlying 1 (associativeMonoidal q)).ι ≫ pullback.fst q _)
    (range_fst_le_underlying q)

/-- The forgetful map from the associative algebra objects of a symmetric monoidal
infinity-category `q : V ⟶ N(Fin_*)` to its underlying infinity-category.

See more: lurie-ha p.458 ; lurie-ha p.457
Convention: associative algebras are those of the underlying monoidal infinity-category over `N(Δᵒᵖ)`; `q` may be any map to `N(Fin_*)`. -/
noncomputable def associativeAlgebraForget {V : SSet.{u}} (q : V ⟶ NFin.{u}) :
    algebraObjects (associativeMonoidal q) ⟶ underlying q :=
  algebraForget (associativeMonoidal q) ≫ associativeUnderlying q

/-- The infinity-category `CAlg(V)` of commutative algebra objects of a symmetric monoidal
infinity-category `q : V ⟶ N(Fin_*)`: the sections of `q` that send inert edges to coCartesian
edges, as a full simplicial subset of the maps from `N(Fin_*)` to `V` over `N(Fin_*)`.

See more: lurie-ha p.184
Convention: defined for every map `q`; it is the simplicial set of algebras over the commutative operad, whose structure map is the identity of `N(Fin_*)`. -/
noncomputable abbrev commutativeAlgebras {V : SSet.{u}} (q : V ⟶ NFin.{u}) : SSet.{u} :=
  operadAlgebras (𝟙 NFin.{u}) q

/-- The forgetful map from commutative algebra objects to the underlying infinity-category:
evaluation at `{*, 1}`.

See more: lurie-ha p.184 ; lurie-ha p.316 -/
noncomputable def commutativeAlgebraForget {V : SSet.{u}} (q : V ⟶ NFin.{u}) :
    commutativeAlgebras q ⟶ underlying q :=
  Subcomplex.lift ((operadAlgebras (𝟙 NFin.{u}) q).ι ≫ evalVertex V (NFin.pt 1))
    (range_evalVertex_le q (𝟙 _) (NFin.pt 1) inf_le_left)

end InfinityCat
