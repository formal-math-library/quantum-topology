import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DiagonalTor
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.NormalClass
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ProductModulesExtension

/-!
# The pair points of the affine opens of the square over a point

Let `X` lie over a point, `D` be the diagonal of the self fibre product and `y` dg points at
affine opens.  The pair points `z` lie over the tensor squares of the algebras, with edges `c` to
the images `D y` that are the multiplication on `H₀`; they are strongly initial, so maps of the
`y` lift to maps of the `z` that respect the two copies, and the slices of the replacement of `D`
under them have strongly initial vertices at `y`.  These are the data of the normal class of the
diagonal (`exists_normalClass`) in Verdier's computation of the dualising sheaf.

## Main results

* `DerivedGeometry.Prestack.exists_pairPoints`.
-/

universe u v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat CommDGAlgCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

section Values

variable {T : Prestack k} (Q : (QCoh T : SSet.{u + 1}) _⦋0⦌)

/-- The algebra of a point is that of the value of a sheaf there. -/
theorem algebra_app_eq_valueAlg (t : (dgPoints T : SSet.{u + 1}) _⦋0⦌) :
    (dgPoints.algebra T).app _ t =
      algebraVertex (SemifreePair.ofVertex ((qcohSingle T).app _ (t, Q))).alg :=
  (congrArg (fun g => g.app (op ⦋0⦌) (t, Q)) (qcohSingle_algebra T)).symm.trans
    ((congrArg (fun w : (singleModules k : SSet.{u + 1}) _⦋0⦌ =>
      (moduleFamilyToAlgebra k).app _ w.1) (SemifreePair.toSingle_ofVertex _)).symm.trans
        (SemifreePair.moduleFamilyToAlgebra_toSingle _))

/-- The algebra edge of a map of points is that of the map of the values of a sheaf. -/
theorem algebra_app_eq_valueMap {t t' : (dgPoints T : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge t t') :
    (dgPoints.algebra T).app _ e.edge =
      (algebraEdge (SemifreePair.algMap (valueMap e Q))).edge :=
  (congrArg (fun g => g.app (op ⦋1⦌) (e.edge, (SSet.Edge.id Q).edge))
    (qcohSingle_algebra T)).symm.trans
      ((congrArg (fun w => (moduleFamilyToAlgebra k).app _ w)
        (SemifreePair.edge_edgeMap ((pointPairEdge e Q).map (qcohSingle T)))).symm.trans
          (moduleFamilyToAlgebra_edge _))

end Values

variable {X Y : Prestack k} {f : X ⟶ Y}

/-- A triangle of points gives a commuting triangle on `H₀` of the maps over its edges. -/
theorem zeroHomologyMap_eq_of_points {P : SSet.{u + 1}} (α : P ⟶ DGAlgebra k) {a b c : P _⦋0⦌}
    {e : SSet.Edge a b} {e' : SSet.Edge b c} {e'' : SSet.Edge a c}
    (t : SSet.Edge.CompStruct e e' e'') {A B C : (semifreeAlgebras k).Obj} {g : A.1 ⟶ B.1}
    {g' : B.1 ⟶ C.1} {g'' : A.1 ⟶ C.1} (h : α.app _ e.edge = (algebraEdge g).edge)
    (h' : α.app _ e'.edge = (algebraEdge g').edge)
    (h'' : α.app _ e''.edge = (algebraEdge g'').edge) :
    zeroHomologyMap (g ≫ g') = zeroHomologyMap g'' :=
  zeroHomologyMap_comp_eq_of_compStruct (SSet.Edge.CompStruct.mk (α.app _ t.simplex)
    ((δ_naturality_apply α 2 _).symm.trans ((congrArg _ t.d₂).trans h))
    ((δ_naturality_apply α 0 _).symm.trans ((congrArg _ t.d₀).trans h'))
    ((δ_naturality_apply α 1 _).symm.trans ((congrArg _ t.d₁).trans h'')))

/-- Squares of maps of points commute on `H₀`. -/
theorem zeroHomologyMap_square_of_points {P : SSet.{u + 1}} [Quasicategory P]
    (α : P ⟶ DGAlgebra k) {a : P _⦋0⦌}
    (hP : ∀ x x' (e : SSet.Edge a x) (e' : SSet.Edge x x') (e'' : SSet.Edge a x'),
      Nonempty (SSet.Edge.CompStruct e e' e''))
    {b b' c : P _⦋0⦌} (e : SSet.Edge a b) (e' : SSet.Edge b c) (g : SSet.Edge a b')
    (g' : SSet.Edge b' c) {A B B' C : (semifreeAlgebras k).Obj} {u : A.1 ⟶ B.1} {u' : B.1 ⟶ C.1}
    {v : A.1 ⟶ B'.1} {v' : B'.1 ⟶ C.1} (hu : α.app _ e.edge = (algebraEdge u).edge)
    (hu' : α.app _ e'.edge = (algebraEdge u').edge) (hv : α.app _ g.edge = (algebraEdge v).edge)
    (hv' : α.app _ g'.edge = (algebraEdge v').edge) :
    zeroHomologyMap (u ≫ u') = zeroHomologyMap (v ≫ v') := by
  obtain ⟨h, -⟩ := InfinityCat.exists_compStruct e e'
  have h₀ : α.app _ a = algebraVertex A :=
    ((δ_naturality_apply α 1 _).trans ((congrArg _ hu).trans (algebraEdge u).src_eq) :) ▸
      (congrArg (α.app _) e.src_eq).symm
  have h₁ : α.app _ c = algebraVertex C :=
    ((δ_naturality_apply α 0 _).trans ((congrArg _ hu').trans (algebraEdge u').tgt_eq) :) ▸
      (congrArg (α.app _) e'.tgt_eq).symm
  obtain ⟨w, hw⟩ := exists_algebraEdge_eq ((h.map α).ofEq h₀ h₁)
  obtain ⟨t⟩ := hP _ _ e e' h
  obtain ⟨t'⟩ := hP _ _ g g' h
  exact (zeroHomologyMap_eq_of_points α t hu hu' hw.symm).trans
    (zeroHomologyMap_eq_of_points α t' hv hv' hw.symm).symm

/-- The first or second copy has a map of rings over it, which is a section of the
multiplication. -/
theorem exists_copy_ringMap (Q : (QCoh (fibreProduct f f) : SSet.{u + 1}) _⦋0⦌)
    (D : X ⟶ fibreProduct f f) (π : fibreProduct f f ⟶ X) (hπ : D ≫ π = 𝟙 X)
    {y : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    {zz : (dgPoints (fibreProduct f f) : SSet.{u + 1}) _⦋0⦌}
    (c : SSet.Edge zz ((dgPointsMap D).app _ y)) (x : SSet.Edge y ((dgPointsMap π).app _ zz))
    (htri : ∀ t t' (e : SSet.Edge y t) (e' : SSet.Edge t t') (e'' : SSet.Edge y t'),
      Nonempty (SSet.Edge.CompStruct e e' e'')) :
    ∃ l : (SemifreePair.ofVertex ((qcohSingle (fibreProduct f f)).app _
          ((dgPointsMap D).app _ y, Q))).alg.1 ⟶
        (SemifreePair.ofVertex ((qcohSingle (fibreProduct f f)).app _ (zz, Q))).alg.1,
      (dgPoints.algebra X).app _ x.edge = (algebraEdge l).edge ∧
      zeroHomologyMap (l ≫ SemifreePair.algMap (valueMap c Q)) = AlgHom.id k _ := by
  have hy : (dgPoints.algebra X).app _ y = algebraVertex (SemifreePair.ofVertex
      ((qcohSingle (fibreProduct f f)).app _ ((dgPointsMap D).app _ y, Q))).alg :=
    (congrArg (fun φ : (dgPoints X : SSet.{u + 1}) ⟶ DGAlgebra k => φ.app _ y)
      (dgPointsMap_algebra D)).symm.trans (algebra_app_eq_valueAlg Q _)
  have hz : (dgPoints.algebra X).app _ ((dgPointsMap π).app _ zz) = algebraVertex
      (SemifreePair.ofVertex ((qcohSingle (fibreProduct f f)).app _ (zz, Q))).alg :=
    (congrArg (fun φ : (dgPoints (fibreProduct f f) : SSet.{u + 1}) ⟶ DGAlgebra k => φ.app _ zz)
      (dgPointsMap_algebra π)).trans (algebra_app_eq_valueAlg Q zz)
  obtain ⟨l, hl⟩ := exists_algebraEdge_eq ((x.map (dgPoints.algebra X)).ofEq hy hz)
  refine ⟨l, hl.symm, ?_⟩
  have hDy : (dgPointsMap π).app _ ((dgPointsMap D).app _ y) = y :=
    congrArg (fun φ : (dgPoints X : SSet.{u + 1}) ⟶ (dgPoints X : SSet.{u + 1}) => φ.app _ y)
      ((dgPointsMap_comp D π).symm.trans ((congrArg dgPointsMap hπ).trans (dgPointsMap_id X)))
  obtain ⟨t⟩ := htri _ _ x ((c.map (dgPointsMap π)).ofEq rfl hDy) (SSet.Edge.id y)
  refine (zeroHomologyMap_eq_of_points (dgPoints.algebra X) t (g'' := 𝟙 _) hl.symm ?_ ?_).trans
    zeroHomologyMap_id
  · exact (congrArg (fun φ : (dgPoints (fibreProduct f f) : SSet.{u + 1}) ⟶ DGAlgebra k =>
      φ.app _ c.edge) (dgPointsMap_algebra π)).trans (algebra_app_eq_valueMap Q c)
  · exact (σ_naturality_apply (dgPoints.algebra X) 0 y).trans
      ((congrArg ((DGAlgebra k).σ 0) hy).trans (congrArg SSet.Edge.edge
        ((edgeOfHom_id (SemifreePair.ofVertex ((qcohSingle (fibreProduct f f)).app _
          ((dgPointsMap D).app _ y, Q))).alg).symm.trans (congrArg _ homOfMap_id.symm))))

/-- **The pair points of affine opens.** -/
theorem exists_pairPoints {k : Type u} [Field k] [CharZero k] {X Y : Prestack k} {f : X ⟶ Y}
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hY : InfinityCat.IsEquivalence Y.proj)
    (D : X ⟶ fibreProduct f f) (hD₁ : D ≫ fibreProduct.fst f f = 𝟙 X)
    (hD₂ : D ≫ fibreProduct.snd f f = 𝟙 X)
    (Q : (QCoh (fibreProduct f f) : SSet.{u + 1}) _⦋0⦌) {ι : Type v}
    (y : ι → (dgPoints X : SSet.{u + 1}) _⦋0⦌) (hy : ∀ i, IsAffineOpenPoint X (y i).1.1)
    (hd : ∀ i, ∃ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
      (dgPoints.algebra X).app _ (y i) = algebraVertex R ∧
        ∀ q : ℤ, q ≠ 0 → homogeneousCycles R.1 q ≤ homogeneousBoundaries R.1 q) :
    ∃ (z : ι → (dgPoints (fibreProduct f f) : SSet.{u + 1}) _⦋0⦌)
      (c : ∀ i, SSet.Edge (z i) ((dgPointsMap D).app _ (y i)))
      (l r : ∀ i, ((sheafHomologyIn 1 (fibreProduct f f)).obj
          (.mk ((dgPointsMap D).app _ (y i)), .mk Q)).ring →ₐ[k]
        ((sheafHomologyIn 0 (fibreProduct f f)).obj (.mk (z i), .mk Q)).ring),
      (∀ i x, ((sheafHomologyIn 0 (fibreProduct f f)).map (pointClass (c i) Q)).ring.hom (l i x) =
        x) ∧
      (∀ i x, ((sheafHomologyIn 0 (fibreProduct f f)).map (pointClass (c i) Q)).ring.hom (r i x) =
        x) ∧
      (∀ i, Function.Bijective (Algebra.TensorProduct.productMap (l i) (r i))) ∧
      (∀ i j (e : SSet.Edge (y i) (y j)), ∃ (ee : SSet.Edge (z i) (z j))
        (d : SSet.Edge (z i) ((dgPointsMap D).app _ (y j))),
        Nonempty (SSet.Edge.CompStruct (c i) (e.map (dgPointsMap D)) d) ∧
        Nonempty (SSet.Edge.CompStruct ee (c j) d) ∧
        (∀ x, ((sheafHomologyIn 0 (fibreProduct f f)).map (pointClass ee Q)).ring.hom (l i x) =
          l j (((sheafHomologyIn 1 (fibreProduct f f)).map
            (pointClass (e.map (dgPointsMap D)) Q)).ring.hom x)) ∧
        ∀ x, ((sheafHomologyIn 0 (fibreProduct f f)).map (pointClass ee Q)).ring.hom (r i x) =
          r j (((sheafHomologyIn 1 (fibreProduct f f)).map
            (pointClass (e.map (dgPointsMap D)) Q)).ring.hom x)) ∧
      (∀ i, ∃ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
        (dgPoints.algebra X).app _ (y i) = algebraVertex R ∧
          (dgPoints.algebra (fibreProduct f f)).app _ (z i) =
            algebraVertex (tensorSemifree R R)) ∧
      ∀ i, ∃ w : (Limits.pullback (dgPointsMap (pathReplacement.proj D))
          (altSlice.forget (SSet.const (z i) :
            Δ[0] ⟶ (dgPoints (fibreProduct f f) : SSet.{u + 1})))) _⦋0⦌,
        IsStronglyInitial w ∧
        (Limits.pullback.fst (dgPointsMap (pathReplacement.proj D))
          (altSlice.forget (SSet.const (z i) : Δ[0] ⟶ _))).app _ w =
            (dgPointsMap (pathReplacement.incl D)).app _ (y i) ∧
        (slicePointEdge ((Limits.pullback.snd (dgPointsMap (pathReplacement.proj D))
          (altSlice.forget (SSet.const (z i) : Δ[0] ⟶ _))).app _ w)).edge = (c i).edge := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (dgPoints X : SSet.{u + 1}) :=
    quasicategory_of_leftFibrations (leftFibrations_dgPointsAlgebra X)
  have : Quasicategory (dgPoints (fibreProduct f f) : SSet.{u + 1}) :=
    quasicategory_of_leftFibrations (leftFibrations_dgPointsAlgebra _)
  choose R φ z c hR hz hc h₁ h₂ hx₁ hx₂ hmap htriT htriX hw using fun i =>
    exists_diagonal_pairPoint hT hY D hD₁ hD₂ (y i) (hy i)
  choose x₁ hl₁ using hx₁
  choose x₂ hl₂ using hx₂
  choose l hl hlc using fun i =>
    exists_copy_ringMap Q D (fibreProduct.fst f f) hD₁ (c i) (x₁ i) (htriX i)
  choose r hr hrc using fun i =>
    exists_copy_ringMap Q D (fibreProduct.snd f f) hD₂ (c i) (x₂ i) (htriX i)
  refine ⟨z, c, fun i => zeroHomologyMap (l i), fun i => zeroHomologyMap (r i),
    fun i x => ?_, fun i x => ?_, fun i => ?_, fun i j e => ?_,
    fun i => ⟨R i, hR i, hz i⟩, hw⟩
  · exact (sheafHomologyIn_map_pointClass_ring 0 (c i) Q _).trans
      ((AlgHom.congr_fun (zeroHomologyMap_comp _ _) x).symm.trans (AlgHom.congr_fun (hlc i) x))
  · exact (sheafHomologyIn_map_pointClass_ring 0 (c i) Q _).trans
      ((AlgHom.congr_fun (zeroHomologyMap_comp _ _) x).symm.trans (AlgHom.congr_fun (hrc i) x))
  · obtain ⟨R', hR', hd'⟩ := hd i
    obtain rfl := eq_of_algebraVertex_eq (hR'.symm.trans (hR i))
    have hA : (SemifreePair.ofVertex ((qcohSingle (fibreProduct f f)).app _
        ((dgPointsMap D).app _ (y i), Q))).alg = R i :=
      eq_of_algebraVertex_eq ((algebra_app_eq_valueAlg Q _).symm.trans ((congrArg
        (fun ψ : (dgPoints X : SSet.{u + 1}) ⟶ DGAlgebra k => ψ.app _ (y i))
          (dgPointsMap_algebra D)).trans (hR i)))
    have hB : (SemifreePair.ofVertex ((qcohSingle (fibreProduct f f)).app _ (z i, Q))).alg =
        tensorSemifree (R i) (R i) :=
      eq_of_algebraVertex_eq ((algebra_app_eq_valueAlg Q _).symm.trans (hz i))
    show Function.Bijective
      (Algebra.TensorProduct.productMap (zeroHomologyMap (l i)) (zeroHomologyMap (r i)))
    generalize l i = a, r i = b, hl i = ha, hr i = hb
    revert a b
    generalize (SemifreePair.ofVertex ((qcohSingle (fibreProduct f f)).app _
      ((dgPointsMap D).app _ (y i), Q))).alg = A at hA
    generalize (SemifreePair.ofVertex ((qcohSingle (fibreProduct f f)).app _ (z i, Q))).alg = B
      at hB
    subst hA hB
    intro a b ha hb
    rw [zeroHomologyMap_eq_of_homMk_eq (hl₁ i a ha), zeroHomologyMap_eq_of_homMk_eq (hl₂ i b hb)]
    obtain ⟨-, e, he₁, he₂⟩ := exists_zeroHomology_tensor_equiv (R i).2 (R i).2 hd' hd'
    refine (Function.Bijective.of_comp_iff' e.bijective _).1 ?_
    have : e.toAlgHom.comp (Algebra.TensorProduct.productMap
        (zeroHomologyMap (tensorLeft (R i).1 (R i).1))
        (zeroHomologyMap (tensorRight (R i).1 (R i).1))) = AlgHom.id k _ :=
      Algebra.TensorProduct.ext (AlgHom.ext fun x => by simp [he₁]) (AlgHom.ext fun x => by
        simp [he₂])
    exact (congrArg DFunLike.coe this).symm.subst (motive := Function.Bijective)
      Function.bijective_id
  · obtain ⟨g₁, -⟩ := InfinityCat.exists_compStruct e (x₁ j)
    obtain ⟨g₂, -⟩ := InfinityCat.exists_compStruct e (x₂ j)
    obtain ⟨ee⟩ := hmap i (z j) ⟨g₁⟩ ⟨g₂⟩
    obtain ⟨d, -⟩ := InfinityCat.exists_compStruct ee (c j)
    refine ⟨ee, d, htriT i _ _ _ _ _, htriT i _ _ _ _ _, fun x => ?_, fun x => ?_⟩
    all_goals
      refine (sheafHomologyIn_map_pointClass_ring 0 ee Q _).trans (Eq.trans ?_ (congrArg _
        (sheafHomologyIn_map_pointClass_ring 1 (e.map (dgPointsMap D)) Q x)).symm)
      refine (AlgHom.congr_fun (zeroHomologyMap_comp _ _) x).symm.trans
        (Eq.trans ?_ (AlgHom.congr_fun (zeroHomologyMap_comp _ _) x))
      refine AlgHom.congr_fun ?_ x
    · exact zeroHomologyMap_square_of_points (dgPoints.algebra X) (htriX i) (x₁ i)
        (ee.map (dgPointsMap (fibreProduct.fst f f))) e (x₁ j) (hl i)
        ((congrArg (fun ψ : (dgPoints (fibreProduct f f) : SSet.{u + 1}) ⟶ DGAlgebra k =>
          ψ.app _ ee.edge) (dgPointsMap_algebra _)).trans (algebra_app_eq_valueMap Q ee))
        ((congrArg (fun ψ : (dgPoints X : SSet.{u + 1}) ⟶ DGAlgebra k =>
          ψ.app _ e.edge) (dgPointsMap_algebra D)).symm.trans (algebra_app_eq_valueMap Q
            (e.map (dgPointsMap D))))
        (hl j)
    · exact zeroHomologyMap_square_of_points (dgPoints.algebra X) (htriX i) (x₂ i)
        (ee.map (dgPointsMap (fibreProduct.snd f f))) e (x₂ j) (hr i)
        ((congrArg (fun ψ : (dgPoints (fibreProduct f f) : SSet.{u + 1}) ⟶ DGAlgebra k =>
          ψ.app _ ee.edge) (dgPointsMap_algebra _)).trans (algebra_app_eq_valueMap Q ee))
        ((congrArg (fun ψ : (dgPoints X : SSet.{u + 1}) ⟶ DGAlgebra k =>
          ψ.app _ e.edge) (dgPointsMap_algebra D)).symm.trans (algebra_app_eq_valueMap Q
            (e.map (dgPointsMap D))))
        (hr j)

end DerivedGeometry.Prestack

end
