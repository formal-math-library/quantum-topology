/-
The zero algebra is not symmetric monoidal.
-/
import Canon.FactorizationHomology.SurfaceOperad
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.FactorizationHomology.SurfaceInvariant
import Canon.Lemmas.FactorizationHomology.SurfaceUnion
import Canon.Lemmas.FactorizationHomology.ZeroAlgebra
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.OperadicNerveUnion
import Canon.Lemmas.PrOperad.Simplices
import Canon.Lemmas.PrOperad.Object

/-!
# The zero algebra is not symmetric monoidal

Over a nontrivial ring the zero category is not the unit of the locally presentable linear
categories: the edge of `PrTensor.PrOp k` from the empty family to the zero category is not
coCartesian.  So the zero algebra, which sends the empty surface to the zero category, is not a
symmetric monoidal functor.

* `PrTensor.PrOp.not_isCoCartesianEdge_edge_ofObj_zero`: the edge of an object of the zero
  category is not coCartesian.
* `FactorizationHomology.not_isSymMonFunctor_zeroAlgebra`: the zero algebra is not a symmetric
  monoidal functor.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite InfinityCat

namespace PrTensor

namespace PrOp

variable {k : Type w} [CommRing k]

/-- The 2-simplex of the nerve of pointed finite sets over which an edge from the empty family
to a one-member family is compared with another one: `⟨0⟩ ⟶ ⟨1⟩ ⟶ ⟨1⟩`, the second map being
the identity. -/
abbrev unitTriangle : (NFin.{w + 2}) _⦋2⦌ :=
  ComposableArrows.mk₂ (X₀ := FinPtd.of.{w + 2} 0) (X₁ := FinPtd.of 1) (X₂ := FinPtd.of 1)
    (fun i => i.elim0) (𝟙 (FinPtd.of.{w + 2} 1))

/-- The first face of `unitTriangle` is the image of the edge of an object. -/
theorem δ_two_unitTriangle {D : Pr.{w, w, w+1} k} (x : D.carrier) :
    (NFin.{w + 2}).δ 2 unitTriangle.{w} = (PrOp.proj k).app _ (PrOp.edge (PrOp.Fam.Hom.ofObj x)) :=
  (nerve.δ₂_mk₂_eq _ _).trans (Eq.trans
    (congrArg ComposableArrows.mk₁ (funext fun i => i.elim0))
    (PrOp.proj_app_edge (PrOp.Fam.Hom.ofObj x)).symm)

/-- The long face of `unitTriangle` is the image of the edge of an object. -/
theorem δ_one_unitTriangle {D : Pr.{w, w, w+1} k} (x : D.carrier) :
    (NFin.{w + 2}).δ 1 unitTriangle.{w} = (PrOp.proj k).app _ (PrOp.edge (PrOp.Fam.Hom.ofObj x)) :=
  (nerve.δ₁_mk₂_eq _ _).trans (Eq.trans
    (congrArg ComposableArrows.mk₁ (funext fun i => i.elim0))
    (PrOp.proj_app_edge (PrOp.Fam.Hom.ofObj x)).symm)

/-- Let `σ` be a 2-simplex of `PrOp k` over `unitTriangle` whose first edge is the edge of an
object of the zero category and whose long edge is the edge of an object `x` of a category
`D`.  Then `x` is a zero object: it is the image of a zero object under an additive functor. -/
theorem isZero_of_two_simplex_edge_ofObj_zero (O : (PrCat.zero.{w} k).carrier)
    {D : Pr.{w, w, w+1} k} (x : D.carrier) (σ : (PrOp.{w} k) _⦋2⦌)
    (hσ₂ : (PrOp.{w} k).δ 2 σ = PrOp.edge (PrOp.Fam.Hom.ofObj (D := PrCat.zero.{w} k) O))
    (hσ₁ : (PrOp.{w} k).δ 1 σ = PrOp.edge (PrOp.Fam.Hom.ofObj x))
    (hσ : (PrOp.proj k).app _ σ = unitTriangle.{w}) : IsZero x := by
  let f : PrOp.Fam.empty k ⟶ PrOp.Fam.single (PrCat.zero.{w} k) := PrOp.Fam.Hom.ofObj O
  let h : PrOp.Fam.empty k ⟶ PrOp.Fam.single D := PrOp.Fam.Hom.ofObj x
  have hE : (PrOp.proj k).app (op ⦋1⦌) ((PrOp.{w} k).δ 0 σ) =
      (NFin.{w + 2}).σ 0 (NFin.pt 1) := by
    rw [SSet.δ_naturality_apply, hσ]
    exact (nerve.δ₀_mk₂_eq _ _).trans (nerve.σ_zero_nerveEquiv_symm (FinPtd.of.{w + 2} 1)).symm
  have hd₁ : (PrOp.{w} k).δ 1 ((PrOp.{w} k).δ 0 σ) = PrOp.pt (PrCat.zero.{w} k) :=
    (SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) σ).symm.trans
      ((congrArg ((PrOp.{w} k).δ 0) hσ₂).trans ((PrOp.δ_zero_edge f).trans
        (PrOp.pt_eq_vertex _).symm))
  have hd₀ : (PrOp.{w} k).δ 0 ((PrOp.{w} k).δ 0 σ) = PrOp.pt D :=
    (SSet.δ_comp_δ_apply (i := 0) (j := 0) (by decide) σ).symm.trans
      ((congrArg ((PrOp.{w} k).δ 0) hσ₁).trans ((PrOp.δ_zero_edge h).trans
        (PrOp.pt_eq_vertex _).symm))
  obtain ⟨G, hG, hσ₀⟩ := PrOp.exists_edge_ofFunctor_eq _ hd₁ hd₀ hE
  obtain ⟨-, ⟨e⟩⟩ := (PrOp.exists_two_simplex_iff_comp f (PrOp.Fam.Hom.ofFunctor G hG) h).1
    ⟨σ, hσ₂, hσ₀, hσ₁⟩
  have iso : G.obj O ≅ x :=
    ((Pi.eval (fun _ : Fin 1 => D.carrier) 0).mapIso (e.app fun i => i.elim0)).symm
  have := hG.1
  have hO : IsZero O := (IsZero.iff_id_eq_zero O).2 (Subsingleton.elim _ _)
  exact (G.map_isZero hO).of_iso iso.symm

/-- Over a nontrivial ring, the edge of `PrOp k` from the empty family to the zero category is
not coCartesian: the zero category is not the unit. -/
theorem not_isCoCartesianEdge_edge_ofObj_zero [Nontrivial k] (O : (PrCat.zero.{w} k).carrier) :
    ¬ IsCoCartesianEdge (PrOp.proj.{w} k)
      (PrOp.edge (PrOp.Fam.Hom.ofObj (D := PrCat.zero.{w} k) O)) := by
  intro he
  have hV := PrTensor.isLocallyPresentable_moduleCat.{w} k
  let V : Pr.{w, w, w+1} k := ⟨ModuleCat.{w} k⟩
  let x : V.carrier := ModuleCat.of k k
  have hs : (PrOp.{w} k).δ 1 (PrOp.edge (PrOp.Fam.Hom.ofObj x)) =
      (PrOp.{w} k).δ 1 (PrOp.edge (PrOp.Fam.Hom.ofObj (D := PrCat.zero.{w} k) O)) :=
    (PrOp.δ_one_edge _).trans (PrOp.δ_one_edge _).symm
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := he.exists_two_simplex (PrOp.edge (PrOp.Fam.Hom.ofObj x)) hs _
    (δ_two_unitTriangle O) (δ_one_unitTriangle x)
  exact not_subsingleton k (ModuleCat.subsingleton_of_isZero
    (isZero_of_two_simplex_edge_ofObj_zero O x σ hσ₂ hσ₁ hσ))

end PrOp

end PrTensor

namespace FactorizationHomology

open PrTensor

variable (k : Type w) [CommRing k]

/-- Over a nontrivial ring the zero algebra is not a symmetric monoidal functor: it sends the
coCartesian edge from the empty family of surfaces to the empty surface to the edge from the
empty family of categories to the zero category, which is not coCartesian. -/
theorem not_isSymMonFunctor_zeroAlgebra [Nontrivial k] (s : Bool) :
    ¬ IsSymMonFunctor (Mfld2Op.{w+1} s).2 (PrOp.proj k) (zeroAlgebra k s) := by
  intro h
  let S₀ : Surface.{w+1} s := (Surface.plane.{w+1} s).restrict ⊥
  have he : IsCoCartesianEdge (Mfld2Op.{w+1} s).2 (OperadicNerve.edge
      (OperadicNerve.Fam.Hom.ofEmpty (OperadicNerve.Fam.singleObj _ _ S₀))) :=
    OperadicNerve.isCoCartesianEdge_edge_of_isEmpty
      (inferInstanceAs (IsEmpty ((Surface.plane.{w+1} s).restrict ⊥)))
      (fun Z => Surface.nonempty_unique_hom_of_isEmpty S₀ Z) _
  have h' := h.2 _ he
  rw [show (zeroAlgebra k s).app _ (OperadicNerve.edge
      (OperadicNerve.Fam.Hom.ofEmpty (OperadicNerve.Fam.singleObj _ _ S₀))) = _ from
    zeroAlgebra_app_ofEmpty k s S₀] at h'
  exact PrOp.not_isCoCartesianEdge_edge_ofObj_zero _ h'

end FactorizationHomology
