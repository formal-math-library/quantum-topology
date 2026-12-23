import Canon.Lemmas.DerivedGeometry.ReducedPoints.JointPointSpace

/-!
# The points over the completion of an algebra

Let `D` be a Noetherian algebra over `R₁` and `G` a tower of quotients of it over `R₁` with
kernels cofinal among the powers of an ideal that `D → A` kills. The spaces of points with given
reduction over the stages have as colimit that over `D`, up to weak equivalence.

## Main results

* `ReducedPoints.isWeakEquivalence_desc_pointSpace`
-/

universe u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory DerivedGeometry CommDGAlgCat

namespace ReducedPoints

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Z : (semifreeAlgebras k).Obj} {A : Type u}
  [CommRing A] [Algebra k A] (ρ : ((tensorForms Z.1).obj (op ⦋0⦌)).zeroHomology →ₐ[k] A)
  {R₁ : CommAlgCat.{u} k} (i : R₁ →ₐ[k] A)

/-- **The points over a completion.** -/
theorem isWeakEquivalence_desc_pointSpace {D : Over R₁} [IsNoetherianRing D.left]
    (hρ : ∀ x, ρ x = 0 → IsNilpotent x) (J : Ideal D.left) (hJ : ∀ x ∈ J, i (D.hom.hom x) = 0)
    {G : ℕᵒᵖ ⥤ Over R₁} (q : (Functor.const ℕᵒᵖ).obj D ⟶ G)
    (hq : ∀ j : ℕ, Function.Surjective (q.app (op j)).left.hom)
    (hker : ∀ j : ℕ, ∃ N, ∀ x ∈ J ^ N, (q.app (op j)).left.hom x = 0)
    (hker' : ∀ N : ℕ, ∃ j : ℕ, ∀ x, (q.app (op j)).left.hom x = 0 → x ∈ J ^ N)
    {c : Cocone (G.rightOp ⋙ pointSpace ρ i)} (hc : IsColimit c)
    (m : c.pt ⟶ (pointSpace ρ i).obj (op D))
    (hm : ∀ j, c.ι.app j ≫ m = (pointSpace ρ i).map (q.app (op j)).op) :
    HigherCat.IsWeakEquivalence m := by
  let C : ℕᵒᵖ ⥤ CommDGAlgCat.{u} k :=
    { obj := fun j => ofAlgebra k (G.obj j).left
      map := fun g => ofAlgebraMap (G.map g).left.hom
      map_id := fun j => by
        rw [G.map_id]
        rfl
      map_comp := fun g h => by
        rw [G.map_comp]
        rfl }
  let p : (Functor.const ℕᵒᵖ).obj (ofAlgebra k D.left) ⟶ C :=
    { app := fun j => ofAlgebraMap (q.app j).left.hom
      naturality := fun j l g => by
        refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => ?_))
        exact congrArg (fun f : D ⟶ G.obj l => f.left.hom x) (q.naturality g) }
  let K := pointComponents ρ ((resolve k).obj (ofAlgebra k D.left))
    ((i.comp D.hom.hom).comp (resolutionPoint D.left))
  have hK : ∀ j : ℕ, K.preimage (mapsPrecomp Z.1 ((resolveBase p).app (op j))) =
      pointComponents ρ (resolutionObj k (G.obj (op j)).left).1 (pointClass i (G.obj (op j))) :=
    fun j => by
      show (pointComponents ρ (resolutionObj k D.left).1 (pointClass i D)).preimage
        (mapsPrecomp Z.1 (resolutionLift k (q.app (op j)).left)) = _
      let f : D ⟶ G.obj (op j) := q.app (op j)
      refine (congrArg (fun χ => (pointComponents ρ (resolutionObj k D.left).1 χ).preimage
        (mapsPrecomp Z.1 (resolutionLift k f.left))) (pointClass_comp i f).symm).trans ?_
      exact preimage_pointComponents ρ _ (exists_resolutionLift_sub_mem _ (hq j)) _ fun z hz => by
        show i ((G.obj (op j)).hom.hom (resolutionPoint _ z)) = 0
        rw [resolutionPoint_eq_zero_of_mem _ z hz, map_zero, map_zero]
  let η : G.rightOp ⋙ pointSpace ρ i ⟶ towerMaps (resolveBase p) K :=
    { app := fun j => (SSet.Subcomplex.eqToIso (hK j)).inv
      naturality := fun j l g => by
        ext d φ
        refine Subtype.ext ?_
        exact congrArg (fun f => f.app d φ.1) (sPrecomp_homOfMap (Z := Z)
          (X := resolutionObj k (G.obj (op l)).left) (Y := resolutionObj k (G.obj (op j)).left)
          (resolutionLift k (G.map g.op).left)) }
  have hη : HigherCat.IsWeakEquivalence (hc.desc ((Cocone.precompose η).obj
      (colimit.cocone (towerMaps (resolveBase p) K)))) :=
    CobordismProgram.isWeakEquivalence_of_isColimit η
      (fun j => @HigherCat.isWeakEquivalence_of_isIso _ _ _ (Iso.isIso_inv _)) hc
      (colimit.isColimit _) _ fun j => hc.fac _ j
  have hw := isWeakEquivalence_desc_powers ρ D.left J (i.comp D.hom.hom) Z.2 hρ hJ p hq hker hker'
  have e : m = hc.desc ((Cocone.precompose η).obj (colimit.cocone _)) ≫
      colimit.desc _ (towerMapsCocone (resolveBase p) K) := hc.hom_ext fun j => by
    rw [hm]
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hc.fac _ j)) |>.trans
      (Category.assoc (η.app j) (colimit.ι (towerMaps (resolveBase p) K) j) _)).symm
    refine Eq.trans ?_ (congrArg (η.app j ≫ ·)
      (colimit.ι_desc (towerMapsCocone (resolveBase p) K) j)).symm
    ext d φ
    refine Subtype.ext ?_
    exact congrArg (fun f => f.app d φ.1) (sPrecomp_homOfMap (Z := Z)
      (X := resolutionObj k D.left) (Y := resolutionObj k (G.obj (op j)).left)
      (resolutionLift k (q.app (op j)).left))
  rw [e]
  exact hη.comp hw

end ReducedPoints
