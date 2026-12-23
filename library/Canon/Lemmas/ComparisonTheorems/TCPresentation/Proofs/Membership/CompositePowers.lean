import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Link.PredicateTransfer
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Products
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.RowZero
import Canon.Lemmas.HigherCat.AlgUpleTrivial
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness

/-!
# Composite algebras in the powers are tuples of composite algebras

Let `q` be a symmetric monoidal infinity-category with good relative tensor products.  A map over
`N((Δⁿ)ᵒᵖ)` into the `m`-th power of `q` is a composite algebra once its `m` components in the
first power are.

## Main results

* `ComparisonTheorems.TCPresentation.isComposite_deltaPower_of_components`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits InfinityCat HigherCat
open HigherCat.Bridge
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace ComparisonTheorems.TCPresentation

/-- The ends of an equivalence of a quasicategory are isomorphic in the homotopy category. -/
theorem vertexIso_of_isEquivalenceEdge {X : SSet.{u}} {x y : X _⦋0⦌} {e : Edge x y}
    (he : IsEquivalenceEdge_o e) : X.VertexIso x y := by
  obtain ⟨i⟩ := he
  exact ⟨⟨Truncated.HomotopyCategory.homMk e.toTruncated,
    Truncated.HomotopyCategory.homMk i.inv.toTruncated,
    (Truncated.HomotopyCategory.homMk_comp_homMk i.homInvId.toTruncated).trans
      (Truncated.HomotopyCategory.homMk_id _),
    (Truncated.HomotopyCategory.homMk_comp_homMk i.invHomId.toTruncated).trans
      (Truncated.HomotopyCategory.homMk_id _)⟩⟩

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} (hq : InfinityCat.IsSymmetricMonoidal q)
  {n : ℕ} {I : Fin n → SimplexCategory} {m : ℕ}

include hq in
/-- Maps over the base into the `m`-th power with equivalent components are naturally
equivalent. -/
theorem areNaturallyEquivalent_of_components
    {X Y : NDelta.over.{u} I ⟶ (deltaPower q n (m : ℕ) : SSet.{u})}
    (hX : X ≫ deltaPower.proj q n (m : ℕ) = NDelta.overProj.{u} I)
    (hY : Y ≫ deltaPower.proj q n (m : ℕ) = NDelta.overProj.{u} I)
    (h : ∀ β : Fin m, ∃ e : Edge
      ((overHomMap (NDelta.overProj.{u} I) (deltaPowerMap q n (SegalGamma.segalMorphism m β))
        (deltaPowerMap_proj q n (SegalGamma.segalMorphism m β))).app _ (overVertex X hX))
      ((overHomMap (NDelta.overProj.{u} I) (deltaPowerMap q n (SegalGamma.segalMorphism m β))
        (deltaPowerMap_proj q n (SegalGamma.segalMorphism m β))).app _ (overVertex Y hY)),
      IsEquivalenceEdge_o e) : AreNaturallyEquivalent X Y := by
  let t := NDelta.overProj.{u} I
  let E := fun k : SegalGamma => (overHom t (deltaPower.proj q n k) : SSet.{u})
  have := innerFibration_deltaPower_proj hq (n := n) (m : ℕ)
  have := innerFibration_deltaPower_proj hq (n := n) (1 : ℕ)
  have := quasicategory_of_innerFibration_nDelta (deltaPower.proj q n (m : ℕ))
  have : Quasicategory (∏ᶜ fun _ : Fin m => E (1 : ℕ)) :=
    quasicategory_pi (P := fun _ : Fin m => E (1 : ℕ))
  let f := fun β : Fin m => overHomMap t (deltaPowerMap q n (SegalGamma.segalMorphism m β))
    (deltaPowerMap_proj q n (SegalGamma.segalMorphism m β))
  have hf := isCategoricalEquivalence_lift_overHomMap_deltaPower t hq m
  choose d hd using h
  obtain ⟨w, hw⟩ := exists_piObj (A := fun _ : Fin m => E (1 : ℕ)) fun β => (d β).edge
  have hfa : ∀ β a, (Pi.π (fun _ : Fin m => E (1 : ℕ)) β).app _ ((Pi.lift f).app _ a) =
      (f β).app (op ⦋0⦌) a := fun β a => piLift_app_π _ f β a
  let e : Edge ((Pi.lift f).app _ (overVertex X hX)) ((Pi.lift f).app _ (overVertex Y hY)) :=
    Edge.mk w (piObj_ext fun β => by
        rw [δ_naturality_apply, hw β, hfa β]; exact (d β).src_eq)
      (piObj_ext fun β => by rw [δ_naturality_apply, hw β, hfa β]; exact (d β).tgt_eq)
  have he : IsEquivalenceEdge_o e := isEquivalenceEdge_pi _ fun β =>
    isEquivalenceEdge_of_edge_eq (hw β).symm (hd β)
  have := isEquivalence_hoFunctor_map ((isEquivalence_iff_isCategoricalEquivalence _).2 hf)
  exact areNaturallyEquivalent_iff_vertexIso.2 (nonempty_hoIso_map (overHom t _).ι
    ⟨(hoFunctor.map (Pi.lift f)).toFunctor.preimageIso (vertexIso_of_isEquivalenceEdge he).some⟩)

variable (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r)

include hq hgood in
/-- **A map over the base into the `m`-th power is a composite algebra** once its components in
the first power are composite algebras. -/
theorem isComposite_deltaPower_of_components (hn : 1 ≤ n)
    {X : NDelta.over.{u} I ⟶ (deltaPower q n (m : ℕ) : SSet.{u})}
    (hX : X ≫ deltaPower.proj q n (m : ℕ) = NDelta.overProj.{u} I)
    (h : ∀ β : Fin m, DeltaAlg.IsComposite (deltaPower.proj q n (1 : ℕ)) I
      (X ≫ deltaPowerMap q n (SegalGamma.segalMorphism m β))) :
    DeltaAlg.IsComposite (deltaPower.proj q n (m : ℕ)) I X := by
  obtain ⟨u, rfl⟩ : ∃ u : Fin (n + 1) → SimplexCategory, (initFunctor n).obj u = I :=
    ⟨Fin.snoc I ⦋0⦌,
      funext fun i => Fin.snoc_castSucc (α := fun _ => SimplexCategory) ⦋0⦌ I i⟩
  let I := (initFunctor n).obj u
  let v : (SSet.stdSimplex.{u}.obj (u (Fin.last n))) _⦋0⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  have := innerFibration_deltaPower_proj hq (n := n) (m : ℕ)
  have := innerFibration_deltaPower_proj hq (n := n) (1 : ℕ)
  have := quasicategory_of_innerFibration_nDelta (deltaPower.proj q n (1 : ℕ))
  let t := NDelta.overProj.{u} I
  let c : Fin m → (compositeAlg (deltaPower.proj q n (1 : ℕ)) I : SSet.{u}) _⦋0⦌ := fun β =>
    ⟨homVertexEquiv _ _ (X ≫ deltaPowerMap q n (SegalGamma.segalMorphism m β)),
      (homVertexEquiv_mem_compositeAlg_iff _ _ _).2 (h β)⟩
  obtain ⟨⟨a, ha⟩, hac⟩ := exists_compositeAlg_equivalent_tuple hq hgood hn u v c
  obtain ⟨A, rfl⟩ := (homVertexEquiv _ _).surjective a
  have hA := (homVertexEquiv_mem_compositeAlg_iff _ I _).1 ha
  refine (DeltaAlg.isComposite_iff_of_areNaturallyEquivalent _ I ?_).1 hA
  refine areNaturallyEquivalent_of_components hq hA.2.2.1.1 hX fun β => ?_
  obtain ⟨x, y, e, hx, hy⟩ := hac β
  let φ : (compositeAlg (deltaPower.proj q n (1 : ℕ)) I : SSet.{u}) ⟶
      (overHom t (deltaPower.proj q n (1 : ℕ)) : SSet.{u}) :=
    Subcomplex.homOfLE (inf_le_left.trans inf_le_left)
  let d := e.map ((core _).ι ≫ evalAt v _ ≫ φ)
  exact ⟨d.ofEq (Subtype.ext hx) (Subtype.ext (congrArg Subtype.val hy :)),
    isEquivalenceEdge_of_edge_eq (e := d) rfl (isEquivalenceEdge_core_evalAt v φ e)⟩

end ComparisonTheorems.TCPresentation
