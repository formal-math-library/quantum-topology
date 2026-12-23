import Canon.DerivedGeometry.IntegralTransform
import Canon.Lemmas.DerivedGeometry.AffineProduct.DGCoproduct
import Canon.Lemmas.DerivedGeometry.IndProper.ProductRestrictedPoints
import Canon.Lemmas.DerivedGeometry.QCohPointValues
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.InfinityCat.CorepresentedPairEdges
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductMaps
import Canon.Lemmas.InfinityCat.InnerFibrationInverse

/-!
# Values of sheaves on a product with a corepresented prestack

Over the point the dg points of a fibre product are the pairs of dg points over one algebra.  So
when `X` and `U` have strongly initial dg points over `A` and `R` the product has one over
`A ⊗ R`, and through the values at these points pullback from `U` is base change along
`R → A ⊗ R`.  For `A` the polynomial algebra this is how the charts of a projective line over an
affine prestack become polynomial algebras.

## Main results

* `DerivedGeometry.Prestack.isPullback_dgPointsMap_fibreProduct_point`: the pairs.
* `DerivedGeometry.Prestack.isIso_dgPointsMap_snd_point`: the path replacement over the point.
* `DerivedGeometry.Prestack.exists_dgPoint_fibreProduct_point`: the initial point over `A ⊗ R`.
* `DerivedGeometry.Prestack.exists_edge_mapLeft`: restriction of the first factor.
* `DerivedGeometry.Prestack.areNaturallyEquivalent_pointValue_pullback`: so pullbacks are base
  changes.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet
  InfinityCat

noncomputable section

namespace SSet.leftFibrations

variable {X S : SSet.{u}} {q : X ⟶ S} {a b c : X _⦋0⦌}

/-- Edges over two sides of a triangle of the base compose over the third. -/
theorem exists_edge_comp (hq : leftFibrations q) (e₁ : Edge a b) (e₂ : Edge b c) (σ : S _⦋2⦌)
    (h₂ : S.δ 2 σ = q.app _ e₁.edge) (h₀ : S.δ 0 σ = q.app _ e₂.edge) :
    ∃ e : Edge a c, q.app _ e.edge = S.δ 1 σ := by
  have := hq.innerFibration
  obtain ⟨τ, t₂, t₀, ht⟩ := exists_triangle_over q e₁.edge e₂.edge
    (e₁.tgt_eq.trans e₂.src_eq.symm) σ h₂ h₀
  refine ⟨Edge.mk (X.δ 1 τ) ?_ ?_, (δ_naturality_apply q 1 τ).trans (congrArg (S.δ 1) ht)⟩
  · exact ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl τ).symm.trans
      (congrArg (X.δ 1) t₂)).trans e₁.src_eq
  · exact ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).trans
      (congrArg (X.δ 0) t₀)).trans e₂.tgt_eq

/-- Between the ends of two edges from one vertex there is an edge over the third side of a
triangle of the base. -/
theorem exists_edge_between (hq : leftFibrations q) (e₁ : Edge a b) (e₂ : Edge a c) (σ : S _⦋2⦌)
    (h₂ : S.δ 2 σ = q.app _ e₁.edge) (h₁ : S.δ 1 σ = q.app _ e₂.edge) :
    ∃ e : Edge b c, q.app _ e.edge = S.δ 0 σ := by
  obtain ⟨τ, t₂, t₁, ht⟩ := hq.exists_triangle e₁.edge e₂.edge σ
    (e₁.src_eq.trans e₂.src_eq.symm) h₂ h₁
  refine ⟨Edge.mk (X.δ 0 τ) ?_ ?_, (δ_naturality_apply q 0 τ).trans (congrArg (S.δ 0) ht)⟩
  · exact ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      (congrArg (X.δ 0) t₂)).trans e₁.tgt_eq
  · exact ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      (congrArg (X.δ 0) t₁)).trans e₂.tgt_eq

end SSet.leftFibrations

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Composable maps of algebras span a triangle of their edges and that of the composite. -/
theorem exists_algebraTriangle {R S T : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (φ : R.1 ⟶ S.1) (ψ : S.1 ⟶ T.1) :
    ∃ σ : (DGAlgebra k) _⦋2⦌, (DGAlgebra k).δ 2 σ = (algebraEdge φ).edge ∧
      (DGAlgebra k).δ 0 σ = (algebraEdge ψ).edge ∧
      (DGAlgebra k).δ 1 σ = (algebraEdge (φ ≫ ψ)).edge := by
  obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff (algebraMapHom φ) (algebraMapHom ψ)
    (algebraMapHom (φ ≫ ψ))).2 (homOfMap_comp φ ψ).symm
  let s' := s.map (CoherentNerve.ofNerve (semifreeAlgebras k).Obj)
  exact ⟨s'.simplex, s'.d₂, s'.d₀, s'.d₁⟩

end DerivedGeometry

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X U : Prestack k}

/-- Over the point the dg points of a fibre product are the pairs of dg points over one
algebra. -/
theorem isPullback_dgPointsMap_fibreProduct_point (f : X ⟶ point k) (g : U ⟶ point k) :
    IsPullback (dgPointsMap (fibreProduct.fst f g)) (dgPointsMap (fibreProduct.snd f g))
      (dgPoints.algebra X) (dgPoints.algebra U) := by
  have hι : ∀ {Y Z : Prestack k} (h : Y ⟶ Z), dgPointsMap h ≫ (dgPoints Z).ι ≫ fst _ _ =
      ((dgPoints Y).ι ≫ fst _ _) ≫ Hom.points h := fun h => by
    rw [dgPointsMap, Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst, Category.assoc]
  have s₁ : IsPullback ((dgPoints (fibreProduct f g)).ι ≫ fst _ _)
      (dgPointsMap (fibreProduct.snd f g)) (Hom.points (fibreProduct.snd f g))
      ((dgPoints U).ι ≫ fst _ _) :=
    IsPullback.of_bot (by
      rw [dgPointsMap_algebra, Hom.points_proj]
      exact isPullback_dgPoints _) (hι _).symm (isPullback_dgPoints U)
  have s₂ := s₁.paste_horiz (isPullback_fibreProduct_point f g)
  refine IsPullback.of_right ?_ (by rw [dgPointsMap_algebra, dgPointsMap_algebra])
    (isPullback_dgPoints X).flip.flip
  rw [hι, ← (isPullback_dgPoints U).w]
  exact s₂

/-- The dg points of the path replacement of a map to the point are those of its source. -/
theorem isIso_dgPointsMap_snd_point (g : U ⟶ point k) :
    IsIso (dgPointsMap (fibreProduct.snd (𝟙 (point k)) g)) := by
  have h : IsIso (dgPoints.algebra (point k)) :=
    MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms SSet.{u + 1})
      (isPullback_dgPoints (point k))
      (inferInstanceAs (IsIso (𝟙 (animatedAlgebras k : SSet.{u + 1}))))
  exact MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms SSet.{u + 1})
    (isPullback_dgPointsMap_fibreProduct_point (𝟙 (point k)) g) h

/-- Edges of the two projections over one edge of algebras are those of an edge of a product over
the point. -/
theorem exists_edge_fibreProduct_point (f : X ⟶ point k) (g : U ⟶ point k)
    {z w : (dgPoints (fibreProduct f g) : SSet.{u + 1}) _⦋0⦌}
    (v₁ : SSet.Edge ((dgPointsMap (fibreProduct.fst f g)).app _ z)
      ((dgPointsMap (fibreProduct.fst f g)).app _ w))
    (v₂ : SSet.Edge ((dgPointsMap (fibreProduct.snd f g)).app _ z)
      ((dgPointsMap (fibreProduct.snd f g)).app _ w)) {a : (DGAlgebra k) _⦋1⦌}
    (h₁ : (dgPoints.algebra X).app _ v₁.edge = a) (h₂ : (dgPoints.algebra U).app _ v₂.edge = a) :
    ∃ e : SSet.Edge z w, (dgPoints.algebra (fibreProduct f g)).app _ e.edge = a := by
  have sq := isPullback_dgPointsMap_fibreProduct_point f g
  let e : (Δ[1] : SSet.{u + 1}) ⟶ dgPoints (fibreProduct f g) :=
    sq.lift (SSet.yonedaEquiv.symm v₁.edge) (SSet.yonedaEquiv.symm v₂.edge) (by
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₁, h₂])
  have heX : (dgPointsMap (fibreProduct.fst f g)).app _ (SSet.yonedaEquiv e) = v₁.edge := by
    rw [← SSet.yonedaEquiv_comp, sq.lift_fst, Equiv.apply_symm_apply]
  have heU : (dgPointsMap (fibreProduct.snd f g)).app _ (SSet.yonedaEquiv e) = v₂.edge := by
    rw [← SSet.yonedaEquiv_comp, sq.lift_snd, Equiv.apply_symm_apply]
  have hends : ∀ (i : Fin 2) (d : (dgPoints (fibreProduct f g) : SSet.{u + 1}) _⦋0⦌),
      (dgPoints X : SSet.{u + 1}).δ i v₁.edge = (dgPointsMap (fibreProduct.fst f g)).app _ d →
        (dgPoints U : SSet.{u + 1}).δ i v₂.edge = (dgPointsMap (fibreProduct.snd f g)).app _ d →
          (dgPoints (fibreProduct f g) : SSet.{u + 1}).δ i (SSet.yonedaEquiv e) = d := by
    intro i d k₁ k₂
    refine SSet.yonedaEquiv.symm.injective (sq.hom_ext ?_ ?_)
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, SSet.δ_naturality_apply, heX, k₁]
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, SSet.δ_naturality_apply, heU, k₂]
  refine ⟨SSet.Edge.mk (SSet.yonedaEquiv e) (hends 1 _ v₁.src_eq v₂.src_eq)
    (hends 0 _ v₁.tgt_eq v₂.tgt_eq), ?_⟩
  rw [← h₁, ← heX]
  exact (congrArg (fun l => l.app _ (SSet.yonedaEquiv e))
    (dgPointsMap_algebra (fibreProduct.fst f g))).symm

variable [Algebra ℚ k]

/-- With strongly initial dg points over `A` and `R` on the factors, the product over the point
has one over `A ⊗ R`, with edges over the two inclusions. -/
theorem exists_dgPoint_fibreProduct_point (f : X ⟶ point k) (g : U ⟶ point k)
    {A R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {x : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (hx : (dgPoints.algebra X).app _ x = algebraVertex A)
    (hxi : IsStronglyInitial x) {y : (dgPoints (pathReplacement g) : SSet.{u + 1}) _⦋0⦌}
    (hy : (dgPoints.algebra (pathReplacement g)).app _ y = algebraVertex R)
    (hyi : IsStronglyInitial y) :
    ∃ z : (dgPoints (fibreProduct f g) : SSet.{u + 1}) _⦋0⦌,
      (dgPoints.algebra (fibreProduct f g)).app _ z = algebraVertex (tensorSemifree A R) ∧
      IsStronglyInitial z ∧
      (∃ η : SSet.Edge x ((dgPointsMap (fibreProduct.fst f g)).app _ z),
        (dgPoints.algebra X).app _ η.edge = (algebraEdge (R := A) (S := tensorSemifree A R)
          (CommDGAlgCat.tensorLeft A.1 R.1)).edge) ∧
      ∃ ε : SSet.Edge y ((dgPointsMap (fibreProduct.toPathReplacement f g)).app _ z),
        (dgPoints.algebra (pathReplacement g)).app _ ε.edge = (algebraEdge (R := R)
          (S := tensorSemifree A R) (CommDGAlgCat.tensorRight A.1 R.1)).edge := by
  have := quasicategory_dgAlgebra k
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have hL : ∀ Y : Prestack k, SSet.leftFibrations (dgPoints.algebra Y) := fun Y =>
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints Y) Y.2
  have := isIso_dgPointsMap_snd_point g
  let v := dgPointsMap (fibreProduct.snd (𝟙 (point k)) g)
  have hvy : (dgPoints.algebra U).app _ (v.app _ y) = algebraVertex R :=
    (congrArg (fun m => m.app _ y) (dgPointsMap_algebra (fibreProduct.snd (𝟙 (point k)) g))).trans
      hy
  obtain ⟨w, hw, hw₁, hw₂⟩ := CoherentNerve.exists_isStronglyInitial_binaryCoproduct_edges
    (algebraMapHom (R := A) (S := tensorSemifree A R) (CommDGAlgCat.tensorLeft A.1 R.1))
    (algebraMapHom (R := R) (S := tensorSemifree A R) (CommDGAlgCat.tensorRight A.1 R.1))
    (bijective_sComp_tensor A R)
  obtain ⟨z₀, hz₀, ⟨η₁, he₁⟩, η₂, he₂⟩ := SSet.leftFibrations.exists_isStronglyInitial_pullback_edges
    (hL X) (hL U) hxi ((isStronglyInitial_app_iff_of_isIso v y).2 hyi) hx hvy
    (algebraEdge (R := A) (S := tensorSemifree A R) (CommDGAlgCat.tensorLeft A.1 R.1))
    (algebraEdge (R := R) (S := tensorSemifree A R) (CommDGAlgCat.tensorRight A.1 R.1)) hw hw₁ hw₂
  let e := (isPullback_dgPointsMap_fibreProduct_point f g).isoPullback
  let z := e.inv.app _ z₀
  have hzU : (dgPointsMap (fibreProduct.snd f g)).app _ z =
      (pullback.snd (dgPoints.algebra X) (dgPoints.algebra U)).app _ z₀ :=
    congrArg (fun m => m.app _ z₀)
      (isPullback_dgPointsMap_fibreProduct_point f g).isoPullback_inv_snd
  have hzX : (dgPointsMap (fibreProduct.fst f g)).app _ z =
      (pullback.fst (dgPoints.algebra X) (dgPoints.algebra U)).app _ z₀ :=
    congrArg (fun m => m.app _ z₀)
      (isPullback_dgPointsMap_fibreProduct_point f g).isoPullback_inv_fst
  have hz : (dgPoints.algebra (fibreProduct f g)).app _ z =
      algebraVertex (tensorSemifree A R) := by
    refine (congrArg (fun m => m.app _ z) (dgPointsMap_algebra (fibreProduct.snd f g))).symm.trans
      ((congrArg ((dgPoints.algebra U).app _) hzU).trans ?_)
    have h₀ := SSet.δ_naturality_apply (dgPoints.algebra U) 0 η₂.edge
    rw [η₂.tgt_eq, he₂] at h₀
    exact h₀.trans (algebraEdge _).tgt_eq
  have hzi : IsStronglyInitial z := (isStronglyInitial_app_iff_of_isIso e.inv z₀).2 hz₀
  let w' := (dgPointsMap (fibreProduct.toPathReplacement f g)).app _ z
  have hw' : (dgPoints.algebra (pathReplacement g)).app _ w' =
      algebraVertex (tensorSemifree A R) :=
    (congrArg (fun m => m.app _ z)
      (dgPointsMap_algebra (fibreProduct.toPathReplacement f g))).trans hz
  have hsnd : fibreProduct.toPathReplacement f g ≫ fibreProduct.snd (𝟙 (point k)) g =
      fibreProduct.snd f g :=
    fibreProduct.toPathReplacement_snd f g
  have hvw : v.app _ w' = (pullback.snd (dgPoints.algebra X) (dgPoints.algebra U)).app _ z₀ := by
    refine Eq.trans ?_ hzU
    rw [← hsnd, dgPointsMap_comp]
    rfl
  have hinv : ∀ p : (dgPoints (pathReplacement g) : SSet.{u + 1}) _⦋0⦌,
      (inv v).app _ (v.app _ p) = p := fun p =>
    congrArg (fun m : (dgPoints (pathReplacement g) : SSet.{u + 1}) ⟶ dgPoints (pathReplacement g) =>
      m.app _ p) (IsIso.hom_inv_id v)
  let ε : SSet.Edge y w' := (η₂.map (inv v)).ofEq (hinv y)
    (((congrArg ((inv v).app _) hvw).symm).trans (hinv w'))
  have hε : (dgPoints.algebra (pathReplacement g)).app _ ε.edge =
      (algebraEdge (R := R) (S := tensorSemifree A R)
        (CommDGAlgCat.tensorRight A.1 R.1)).edge := by
    refine Eq.trans ?_ he₂
    have hv : inv v ≫ dgPoints.algebra (pathReplacement g) = dgPoints.algebra U := by
      rw [IsIso.inv_comp_eq]
      exact (dgPointsMap_algebra _).symm
    exact congrArg (fun m => m.app _ η₂.edge) hv
  exact ⟨z, hz, hzi, ⟨η₁.ofEq rfl hzX.symm, he₁⟩, ε, hε⟩

omit [Algebra ℚ k] in
/-- **Restriction**: along a map `j` of first factors lying over `ψ : A → A'` at the given dg
points, the point over `A' ⊗ R` receives an edge over `ψ ⊗ R` from that over `A ⊗ R`. -/
theorem exists_edge_mapLeft {X' : Prestack k} (j : X' ⟶ X) {f : X ⟶ point k} {f' : X' ⟶ point k}
    (hj : j ≫ f = f') (g : U ⟶ point k) {A A' R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (ψ : A.1 ⟶ A'.1) {x : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    {x' : (dgPoints X' : SSet.{u + 1}) _⦋0⦌} (ξ : SSet.Edge x ((dgPointsMap j).app _ x'))
    (hξ : (dgPoints.algebra X).app _ ξ.edge = (algebraEdge ψ).edge)
    {y : (dgPoints (pathReplacement g) : SSet.{u + 1}) _⦋0⦌}
    {z : (dgPoints (fibreProduct f g) : SSet.{u + 1}) _⦋0⦌}
    {z' : (dgPoints (fibreProduct f' g) : SSet.{u + 1}) _⦋0⦌}
    (η : SSet.Edge x ((dgPointsMap (fibreProduct.fst f g)).app _ z))
    (hη : (dgPoints.algebra X).app _ η.edge = (algebraEdge (R := A) (S := tensorSemifree A R)
      (CommDGAlgCat.tensorLeft A.1 R.1)).edge)
    (η' : SSet.Edge x' ((dgPointsMap (fibreProduct.fst f' g)).app _ z'))
    (hη' : (dgPoints.algebra X').app _ η'.edge = (algebraEdge (R := A') (S := tensorSemifree A' R)
      (CommDGAlgCat.tensorLeft A'.1 R.1)).edge)
    (ε : SSet.Edge y ((dgPointsMap (fibreProduct.toPathReplacement f g)).app _ z))
    (hε : (dgPoints.algebra (pathReplacement g)).app _ ε.edge = (algebraEdge (R := R)
      (S := tensorSemifree A R) (CommDGAlgCat.tensorRight A.1 R.1)).edge)
    (ε' : SSet.Edge y ((dgPointsMap (fibreProduct.toPathReplacement f' g)).app _ z'))
    (hε' : (dgPoints.algebra (pathReplacement g)).app _ ε'.edge = (algebraEdge (R := R)
      (S := tensorSemifree A' R) (CommDGAlgCat.tensorRight A'.1 R.1)).edge) :
    ∃ e : SSet.Edge z ((dgPointsMap (fibreProduct.mapLeft (g := g) j hj)).app _ z'),
      (dgPoints.algebra (fibreProduct f g)).app _ e.edge = (algebraEdge (R := tensorSemifree A R)
        (S := tensorSemifree A' R) (CommDGAlgCat.tensorMap ψ (𝟙 R.1))).edge := by
  let T : (tensorSemifree A R).1 ⟶ (tensorSemifree A' R).1 := CommDGAlgCat.tensorMap ψ (𝟙 R.1)
  let P := fibreProduct f g
  have hL : ∀ Y : Prestack k, SSet.leftFibrations (dgPoints.algebra Y) := fun Y =>
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints Y) Y.2
  have hmap : ∀ {Y Z : Prestack k} (m : Y ⟶ Z) (d : (dgPoints Y : SSet.{u + 1}) _⦋1⦌),
      (dgPoints.algebra Z).app _ ((dgPointsMap m).app _ d) = (dgPoints.algebra Y).app _ d :=
    fun m d => congrArg (fun l => l.app _ d) (dgPointsMap_algebra m)
  have hcomm : ∀ {W Y Z : Prestack k} (m : W ⟶ Y) (n : Y ⟶ Z)
      (d : (dgPoints W : SSet.{u + 1}) _⦋0⦌), (dgPointsMap n).app _ ((dgPointsMap m).app _ d) =
        (dgPointsMap (m ≫ n)).app _ d := fun m n d =>
    (congrArg (fun l => l.app _ d) (dgPointsMap_comp m n)).symm
  let t := (dgPointsMap (fibreProduct.mapLeft (g := g) j hj)).app _ z'
  -- the first factor
  have htX : (dgPointsMap (fibreProduct.fst f g)).app _ t =
      (dgPointsMap j).app _ ((dgPointsMap (fibreProduct.fst f' g)).app _ z') := by
    rw [hcomm, hcomm, fibreProduct.mapLeft_fst]
  obtain ⟨σ, s₂, s₀, s₁⟩ := exists_algebraTriangle ψ
    (show A'.1 ⟶ (tensorSemifree A' R).1 from CommDGAlgCat.tensorLeft A'.1 R.1)
  obtain ⟨c, hc⟩ := (hL X).exists_edge_comp ξ (η'.map (dgPointsMap j)) σ (s₂.trans hξ.symm)
    (s₀.trans ((hmap j η'.edge).trans hη').symm)
  obtain ⟨σ', r₂, r₀, r₁⟩ := exists_algebraTriangle
    (show A.1 ⟶ (tensorSemifree A R).1 from CommDGAlgCat.tensorLeft A.1 R.1) T
  obtain ⟨v₁, hv₁⟩ := (hL X).exists_edge_between η (c.ofEq rfl htX.symm) σ' (r₂.trans hη.symm) (by
    refine r₁.trans (Eq.trans ?_ (hc.trans s₁).symm)
    exact congrArg (fun φ => (algebraEdge (R := A) (S := tensorSemifree A' R) φ).edge)
      (CommDGAlgCat.tensorLeft_tensorMap ψ (𝟙 R.1)))
  -- the second factor
  let v := dgPointsMap (fibreProduct.snd (𝟙 (point k)) g)
  have hzU : v.app _ ((dgPointsMap (fibreProduct.toPathReplacement f g)).app _ z) =
      (dgPointsMap (fibreProduct.snd f g)).app _ z := by
    rw [hcomm, fibreProduct.toPathReplacement_snd]
  have htU : v.app _ ((dgPointsMap (fibreProduct.toPathReplacement f' g)).app _ z') =
      (dgPointsMap (fibreProduct.snd f g)).app _ t := by
    rw [hcomm, hcomm, fibreProduct.toPathReplacement_snd, fibreProduct.mapLeft_snd]
  obtain ⟨σ'', q₂, q₀, q₁⟩ := exists_algebraTriangle
    (show R.1 ⟶ (tensorSemifree A R).1 from CommDGAlgCat.tensorRight A.1 R.1) T
  obtain ⟨v₂, hv₂⟩ := (hL U).exists_edge_between ((ε.map v).ofEq rfl hzU)
    ((ε'.map v).ofEq rfl htU) σ'' (q₂.trans ((hmap _ ε.edge).trans hε).symm) (by
      refine q₁.trans (Eq.trans ?_ ((hmap _ ε'.edge).trans hε').symm)
      exact congrArg (fun φ => (algebraEdge (R := R) (S := tensorSemifree A' R) φ).edge)
        ((CommDGAlgCat.tensorRight_tensorMap ψ (𝟙 R.1)).trans (Category.id_comp _)))
  obtain ⟨e, he⟩ := exists_edge_fibreProduct_point f g (w := t) v₁ v₂ (hv₁.trans r₀)
    (hv₂.trans q₀)
  exact ⟨e, he⟩

/-- At the end of an edge over `φ` the value of a pullback is the base change of the value. -/
theorem areNaturallyEquivalent_pointValue_pullback {Y Z : Prestack k} (m : Y ⟶ Z)
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {φ : R.1 ⟶ S.1}
    {a : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} (ha : (dgPoints.algebra Z).app _ a = algebraVertex R)
    {b : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hb : (dgPoints.algebra Y).app _ b = algebraVertex S)
    (e : SSet.Edge a ((dgPointsMap m).app _ b))
    (he : (dgPoints.algebra Z).app _ e.edge = (algebraEdge φ).edge) :
    AreNaturallyEquivalent (underlyingPullback m ≫ pointValue hb)
      (pointValue ha ≫ moduleCategoryBaseChange φ) := by
  have hw : (dgPoints.algebra Z).app _ ((dgPointsMap m).app _ b) = algebraVertex S :=
    (congrArg (fun l => l.app _ b) (dgPointsMap_algebra m)).trans hb
  rw [underlyingPullback_comp_pointValue m hb rfl hw]
  exact areNaturallyEquivalent_pointValue φ ha hw e he

end DerivedGeometry.Prestack

end
