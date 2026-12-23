import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DiagonalKappa
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.NormalPairs
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.PairPoints
import Canon.Lemmas.DerivedGeometry.ClassicalStacks.Charts
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology

/-!
# The homology of the diagonal over the affine opens

Let `X` lie over a point and have affine diagonal, let `D` be the diagonal of the self fibre
product, `G` a right adjoint of pullback along `D` on homotopy categories of sheaves and `Q` the
value of `G` at the structure sheaf.  At affine opens with discrete algebras the first homology of
`Q` at the diagonal is the module of differentials, and its homology is that of an algebra, both
naturally along every map of the opens; in coordinates that algebra has exterior homology.  These
are the data of the top forms in Verdier's computation of the dualising sheaf.

## Main results

* `DerivedGeometry.Prestack.exists_discrete_algebra`: the algebras of classical affine opens;
* `DerivedGeometry.Prestack.exists_homologyFamily`: the algebras of a pushforward;
* `DerivedGeometry.Prestack.exists_diagonalFamily`: the differentials and algebras of a diagonal.
-/

universe u v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat CommDGAlgCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry.RingModule

variable {k : Type u} [CommRing k]

/-- Equal composites agree on modules. -/
theorem map_map_eq {L M M' N : RingModule k} {f : L ⟶ M} {g : M ⟶ N} {f' : L ⟶ M'} {g' : M' ⟶ N}
    (h : f ≫ g = f' ≫ g') (m : L.module) : g.map (f.map m) = g'.map (f'.map m) :=
  congrArg (fun q : L ⟶ N => q.map m) h

end DerivedGeometry.RingModule

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

section Family

variable {X T : Prestack k} (g : X ⟶ T)

/-- An affine path replacement has initial points under every point of the target. -/
theorem exists_isStronglyInitial_sliceReplacement
    (haff : IsAffineMorphism (dgPointsMap (pathReplacement.proj g)))
    (z : (dgPoints T : SSet.{u + 1}) _⦋0⦌) :
    ∃ w : (Limits.pullback (dgPointsMap (pathReplacement.proj g))
        (altSlice.forget (SSet.const z : Δ[0] ⟶ (dgPoints T : SSet.{u + 1})))) _⦋0⦌,
      IsStronglyInitial w := by
  have := quasicategory_dgPoints T
  obtain ⟨s, hs, -⟩ := exists_slice_vertex z
  exact (exists_isStronglyInitial_iff_of_iso (Limits.pullbackSymmetry _ _)).1
    (haff.exists_isStronglyInitial_pullback (altSlice.leftFibrations_forget _) hs)

/-- A map of sheaves commutes with a map of points on homology. -/
theorem sheafHomologyIn_map_swap_apply (n : ℤ) {z z' : (dgPoints T : SSet.{u + 1}) _⦋0⦌}
    (c : pointObj z ⟶ pointObj z')
    {F F' : ((SSet.truncation 2).obj (QCoh T : SSet.{u + 1})).HomotopyCategory} (q : F ⟶ F')
    (m : ((sheafHomologyIn n T).obj (pointObj z, F)).module) :
    ((sheafHomologyIn n T).map (Prod.mkHom (𝟙 (pointObj z')) q)).map
        (((sheafHomologyIn n T).map (Prod.mkHom c (𝟙 F))).map m) =
      ((sheafHomologyIn n T).map (Prod.mkHom c (𝟙 F'))).map
        (((sheafHomologyIn n T).map (Prod.mkHom (𝟙 (pointObj z)) q)).map m) :=
  RingModule.map_map_eq (((sheafHomologyIn n T).map_comp _ _).symm.trans
    ((congrArg (sheafHomologyIn n T).map
      (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm))).trans
          ((sheafHomologyIn n T).map_comp _ _))) m

variable (haff : IsAffineMorphism (dgPointsMap (pathReplacement.proj g)))
  {G : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ⥤
    ((SSet.truncation 2).obj (QCoh T : SSet.{u + 1})).HomotopyCategory}
  (a : mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback g)) ⊣ G)
  {Q : ((SSet.truncation 2).obj (QCoh T : SSet.{u + 1})).HomotopyCategory}
  (iQ : G.obj (HomotopyCategory.mk (structureSheaf X)) ≅ Q)
  {z : (dgPoints T : SSet.{u + 1}) _⦋0⦌}
  {w : (Limits.pullback (dgPointsMap (pathReplacement.proj g))
    (altSlice.forget (SSet.const z : Δ[0] ⟶ (dgPoints T : SSet.{u + 1})))) _⦋0⦌}
  (hw : IsStronglyInitial w) (n : ℤ)
  {P : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hP : (dgPoints.algebra (pathReplacement g)).app _
    ((Limits.pullback.fst (dgPointsMap (pathReplacement.proj g)) (altSlice.forget _)).app _ w) =
      algebraVertex P)

/-- The homology at `z` of a sheaf isomorphic to the pushforward of the structure sheaf is that of
the algebra of an initial point under `z`. -/
def valueKappa : ((sheafHomologyIn n T).obj (HomotopyCategory.mk z, Q)).module ≃+
    P.1.homologyModule n :=
  (AddEquiv.ofBijective ((sheafHomologyIn n T).map (Prod.mkHom (𝟙 (pointObj z)) iQ.inv)).map
    (RingModule.bijective_map
      ((sheafHomologyIn n T).mapIso (Iso.prod (Iso.refl (pointObj z)) iQ.symm)).hom)).trans
    (replacementKappa g a haff hw n hP)

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hR : (dgPoints.algebra T).app _ z = algebraVertex R) (φ : R.1 ⟶ P.1)
  (hφ : (dgPoints.algebra T).app _ (sliceArrow (pathReplacement.proj g) w).edge =
    (algebraEdge φ).edge)

include hφ in
set_option synthInstance.maxHeartbeats 100000 in
/-- The identification is semilinear. -/
theorem valueKappa_smul (r : ((sheafHomologyIn n T).obj (HomotopyCategory.mk z, Q)).ring) (m) :
    valueKappa g haff a iQ hw n hP (r • m) =
      homologyZeroMap φ (sheafRingEquiv n hR Q r) • valueKappa g haff a iQ hw n hP m := by
  refine (congrArg (replacementKappa g a haff hw n hP)
    (((sheafHomologyIn n T).map (Prod.mkHom (𝟙 (pointObj z)) iQ.inv)).map_smul r m)).trans ?_
  refine (replacementKappa_smul g a haff hw n hP hR φ hφ _ _).trans ?_
  exact congrArg (fun c => homologyZeroMap φ c • valueKappa g haff a iQ hw n hP m)
    (sheafRingEquiv_map_id n hR iQ.inv r)

include hR hφ in
set_option maxHeartbeats 800000 in
/-- The identification is natural along maps of points, by one map of algebras in all degrees. -/
theorem exists_valueKappa_map {z' : (dgPoints T : SSet.{u + 1}) _⦋0⦌}
    {w' : (Limits.pullback (dgPointsMap (pathReplacement.proj g))
      (altSlice.forget (SSet.const z' : Δ[0] ⟶ (dgPoints T : SSet.{u + 1})))) _⦋0⦌}
    (hw' : IsStronglyInitial w') {R' P' : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR' : (dgPoints.algebra T).app _ z' = algebraVertex R')
    (hP' : (dgPoints.algebra (pathReplacement g)).app _
      ((Limits.pullback.fst (dgPointsMap (pathReplacement.proj g)) (altSlice.forget _)).app _ w') =
        algebraVertex P')
    (φ' : R'.1 ⟶ P'.1)
    (hφ' : (dgPoints.algebra T).app _ (sliceArrow (pathReplacement.proj g) w').edge =
      (algebraEdge φ').edge)
    (e : SSet.Edge z z') :
    ∃ ψ : P.1 ⟶ P'.1,
      (∀ (n : ℤ) m, valueKappa g haff a iQ hw' n hP' (((sheafHomologyIn n T).map
          (Prod.mkHom (HomotopyCategory.homMk e.toTruncated) (𝟙 Q))).map m) =
        homologyModuleMap ψ n (valueKappa g haff a iQ hw n hP m)) ∧
      ∀ r, homologyZeroMap φ' (sheafRingEquiv 0 hR' Q (((sheafHomologyIn 0 T).map
          (Prod.mkHom (HomotopyCategory.homMk e.toTruncated) (𝟙 Q))).ring.hom r)) =
        homologyZeroMap ψ (homologyZeroMap φ (sheafRingEquiv 0 hR Q r)) := by
  obtain ⟨ρ, hρ⟩ := exists_algebraEdge_eq ((e.map (dgPoints.algebra T)).ofEq hR hR')
  obtain ⟨ψ, hψ₀, hψ⟩ := replacementKappa_natural g a haff hw hP hR φ hφ hw' hR' hP' φ' hφ' e ρ
    hρ.symm
  refine ⟨ψ, fun n m => ?_, fun r => ?_⟩
  · refine Eq.trans (congrArg (replacementKappa g a haff hw' n hP')
      (sheafHomologyIn_map_swap_apply n (HomotopyCategory.homMk e.toTruncated) iQ.inv m)) ?_
    exact hψ n (((sheafHomologyIn n T).map (Prod.mkHom (𝟙 (pointObj z)) iQ.inv)).map m)
  · exact (congrArg (homologyZeroMap φ')
      (sheafRingEquiv_map 0 hR hR' e ρ hρ.symm (𝟙 Q) r)).trans (hψ₀ _).symm

end Family

section

variable {X T : Prestack k} (g : X ⟶ T)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- **The homology of a pushforward of the structure sheaf as that of algebras**, semilinearly and
naturally along every map of the points; each algebra is that of a chosen initial point. -/
theorem exists_homologyFamily (haff : IsAffineMorphism (dgPointsMap (pathReplacement.proj g)))
    {G : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (QCoh T : SSet.{u + 1})).HomotopyCategory}
    (a : mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback g)) ⊣ G)
    (Q : (QCoh T : SSet.{u + 1}) _⦋0⦌)
    (iQ : G.obj (HomotopyCategory.mk (structureSheaf X)) ≅ HomotopyCategory.mk Q)
    {ι : Type v} (z : ι → (dgPoints T : SSet.{u + 1}) _⦋0⦌) :
    ∃ (B : ι → CommDGAlgCat.{u} k)
      (φ : ∀ i, ((sheafHomologyIn 0 T).obj (.mk (z i), .mk Q)).ring →+* (B i).homologyZero)
      (κ : ∀ i (n : ℤ), ((sheafHomologyIn n T).obj (.mk (z i), .mk Q)).module ≃+
        (B i).homologyModule n),
      (∀ i (n : ℤ) (r : ((sheafHomologyIn n T).obj (.mk (z i), .mk Q)).ring) x,
        κ i n (r • x) = φ i r • κ i n x) ∧
      (∀ i j (e : SSet.Edge (z i) (z j)), ∃ ψ : B i ⟶ B j,
        (∀ (n : ℤ) x, κ j n (((sheafHomologyIn n T).map (pointClass e Q)).map x) =
          homologyModuleMap ψ n (κ i n x)) ∧
        ∀ r, φ j (((sheafHomologyIn 0 T).map (pointClass e Q)).ring.hom r) =
          homologyZeroMap ψ (φ i r)) ∧
      ∀ i, ∃ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
        (w : (Limits.pullback (dgPointsMap (pathReplacement.proj g))
          (altSlice.forget (SSet.const (z i) : Δ[0] ⟶ (dgPoints T : SSet.{u + 1})))) _⦋0⦌),
        (dgPoints.algebra T).app _ (z i) = algebraVertex R ∧ IsStronglyInitial w ∧
        ∀ (P : {R : CommDGAlgCat.{u} k // IsSemifree R}) (u : R.1 ⟶ P.1),
          (dgPoints.algebra T).app _ (sliceArrow (pathReplacement.proj g) w).edge =
            (algebraEdge u).edge →
          B i = P.1 ∧ (Function.Bijective (homologyZeroMap u) → Function.Bijective (φ i)) := by
  choose w hw using fun i => exists_isStronglyInitial_sliceReplacement g haff (z i)
  choose R hR using fun i => exists_vertexOf_eq ((dgPoints.algebra T).app _ (z i))
  choose P hP using fun i => exists_vertexOf_eq ((dgPoints.algebra (pathReplacement g)).app _
    ((Limits.pullback.fst (dgPointsMap (pathReplacement.proj g)) (altSlice.forget _)).app _ (w i)))
  choose φ₁ hφ₁ using fun i => exists_algebraEdge_eq
    (((sliceArrow (pathReplacement.proj g) (w i)).map (dgPoints.algebra T)).ofEq (hR i).symm
      (algebra_app_dgPointsMap (pathReplacement.proj g) (hP i).symm))
  refine ⟨fun i => (P i).1,
    fun i => (homologyZeroMap (φ₁ i)).comp
      (sheafRingEquiv 0 (hR i).symm (HomotopyCategory.mk Q)).toRingHom,
    fun i n => valueKappa g haff a iQ (hw i) n (hP i).symm,
    fun i n r x => valueKappa_smul g haff a iQ (hw i) n (hP i).symm (hR i).symm (φ₁ i)
      (hφ₁ i).symm r x,
    fun i j e => exists_valueKappa_map g haff a iQ (hw i) (hP i).symm (hR i).symm (φ₁ i)
      (hφ₁ i).symm (hw j) (hR j).symm (hP j).symm (φ₁ j) (hφ₁ j).symm e,
    fun i => ⟨R i, w i, (hR i).symm, hw i, ?_⟩⟩
  · intro P' u hu
    obtain rfl : P' = P i := eq_of_algebraVertex_eq <| (algebraEdge u).tgt_eq.symm.trans
      ((congrArg ((DGAlgebra k).δ 0) hu.symm).trans ((δ_naturality_apply (dgPoints.algebra T) 0
        (sliceArrow (pathReplacement.proj g) (w i)).edge).symm.trans
          ((congrArg _ (sliceArrow (pathReplacement.proj g) (w i)).tgt_eq).trans
            (algebra_app_dgPointsMap (pathReplacement.proj g) (hP i).symm))))
    obtain rfl : u = φ₁ i := eq_of_algebraEdge_eq (hu.symm.trans (hφ₁ i).symm)
    exact ⟨rfl, fun h => h.comp (sheafRingEquiv 0 (hR i).symm _).bijective⟩

end

/-- The algebra of an affine open of a classical prestack has no homology outside degree zero. -/
theorem exists_discrete_algebra {X : Prestack k} (hX : IsClassical X)
    {y : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (hy : IsAffineOpenPoint X y.1.1) :
    ∃ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
      (dgPoints.algebra X).app _ y = algebraVertex R ∧
        ∀ q : ℤ, q ≠ 0 → homogeneousCycles R.1 q ≤ homogeneousBoundaries R.1 q := by
  refine ⟨algebraOf ((dgPoints.algebra X).app _ y), CoherentNerve.eq_ofNerve_zero _,
    fun q hq a ha => ?_⟩
  obtain ⟨hd, hda⟩ := mem_homogeneousCycles.1 ha
  rcases lt_or_gt_of_ne hq with hq | hq
  · obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree (algebraOf ((dgPoints.algebra X).app _ y)).2
    exact (G.eq_zero_of_neg hq hd) ▸ zero_mem _
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hq.le
    have h := hX.isTruncated y.1.1 hy m (by omega)
    rw [show X.proj.app _ y.1.1 = (toAnimated k).app _ ((dgPoints.algebra X).app _ y) from y.2] at h
    have := (homotopyGroupEquiv ((dgPoints.algebra X).app _ y) (0 : Fin 1)
      m).injective.subsingleton
    exact (toHomologyModule_eq_zero_iff
      (A := (simplexAlgebra ((dgPoints.algebra X).app _ y) (0 : Fin 1)).1) ⟨a, ha⟩).1
        (Subsingleton.elim _ _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- **The differentials and the algebras of the diagonal over the affine opens.** -/
theorem exists_diagonalFamily {X Y : Prestack k} {f : X ⟶ Y}
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hY : InfinityCat.IsEquivalence Y.proj)
    (hdiag : HasAffineDiagonal X.proj) (D : X ⟶ fibreProduct f f)
    (hD₁ : D ≫ fibreProduct.fst f f = 𝟙 X) (hD₂ : D ≫ fibreProduct.snd f f = 𝟙 X)
    {G : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (QCoh (fibreProduct f f) : SSet.{u + 1})).HomotopyCategory}
    (a : mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback D)) ⊣ G)
    (Q : (QCoh (fibreProduct f f) : SSet.{u + 1}) _⦋0⦌)
    (iQ : G.obj (HomotopyCategory.mk (structureSheaf X)) ≅ HomotopyCategory.mk Q)
    {ι : Type v} (y : ι → (dgPoints X : SSet.{u + 1}) _⦋0⦌)
    (hy : ∀ i, IsAffineOpenPoint X (y i).1.1)
    (hd : ∀ i, ∃ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
      (dgPoints.algebra X).app _ (y i) = algebraVertex R ∧
        ∀ q : ℤ, q ≠ 0 → homogeneousCycles R.1 q ≤ homogeneousBoundaries R.1 q) :
    ∃ (ν : ∀ i, Ω[((sheafHomologyIn 1 (fibreProduct f f)).obj
          (.mk ((dgPointsMap D).app _ (y i)), .mk Q)).ring⁄k]
        ≃ₗ[((sheafHomologyIn 1 (fibreProduct f f)).obj
          (.mk ((dgPointsMap D).app _ (y i)), .mk Q)).ring]
          ((sheafHomologyIn 1 (fibreProduct f f)).obj
            (.mk ((dgPointsMap D).app _ (y i)), .mk Q)).module)
      (B : ι → CommDGAlgCat.{u} k)
      (φ : ∀ i, ((sheafHomologyIn 0 (fibreProduct f f)).obj
        (.mk ((dgPointsMap D).app _ (y i)), .mk Q)).ring →+* (B i).homologyZero)
      (κ : ∀ i (n : ℤ), ((sheafHomologyIn n (fibreProduct f f)).obj
        (.mk ((dgPointsMap D).app _ (y i)), .mk Q)).module ≃+ (B i).homologyModule n),
      (∀ (i j : ι) (e : SSet.Edge (y i) (y j)) x,
        ((sheafHomologyIn 1 (fibreProduct f f)).map (pointClass (e.map (dgPointsMap D)) Q)).map
            (ν i (KaehlerDifferential.D k _ x)) =
          ν j (KaehlerDifferential.D k _ (((sheafHomologyIn 1 (fibreProduct f f)).map
            (pointClass (e.map (dgPointsMap D)) Q)).ring.hom x))) ∧
      (∀ i (n : ℤ) (r : ((sheafHomologyIn n (fibreProduct f f)).obj
          (.mk ((dgPointsMap D).app _ (y i)), .mk Q)).ring) x,
        κ i n (r • x) = φ i r • κ i n x) ∧
      (∀ (i j : ι) (e : SSet.Edge (y i) (y j)), ∃ ψ : B i ⟶ B j,
        (∀ (n : ℤ) x, κ j n (((sheafHomologyIn n (fibreProduct f f)).map
            (pointClass (e.map (dgPointsMap D)) Q)).map x) =
          homologyModuleMap ψ n (κ i n x)) ∧
        ∀ r, φ j (((sheafHomologyIn 0 (fibreProduct f f)).map
            (pointClass (e.map (dgPointsMap D)) Q)).ring.hom r) =
          homologyZeroMap ψ (φ i r)) ∧
      ∀ i (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
        (_ : (dgPoints.algebra X).app _ (y i) = algebraVertex R)
        [Algebra.FiniteType k R.1.zeroHomology] {d : ℕ} (r : Fin d → R.1.zeroHomology)
        (b : Module.Basis (Fin d) R.1.zeroHomology Ω[R.1.zeroHomology⁄k])
        (_ : ∀ j, b j = KaehlerDifferential.D k R.1.zeroHomology (r j)),
        Function.Bijective (φ i) ∧
        (∀ n : ℤ, n < 0 ∨ (d : ℤ) < n → Subsingleton ((B i).homologyModule n)) ∧
        ∃ (e : Module.Basis (Fin d) (B i).homologyZero ((B i).homologyModule 1))
          (t : Module.Basis Unit (B i).homologyZero ((B i).homologyModule (d : ℤ))),
          t () = ProperPushforward.classProduct e := by
  have haff := isAffineMorphism_dgPointsMap_diagonalReplacement hY hdiag hD₁ hD₂ hT
  obtain ⟨z, c, l, r₂, hl, hr, hlr, hsq, -, hw⟩ := exists_pairPoints hT hY D hD₁ hD₂ Q y hy hd
  obtain ⟨ν, hν⟩ := exists_normalPairs D haff a Q iQ y hd z c hw l r₂ hl hr hlr hsq
  obtain ⟨B, φ, κ, hκ, hκe, hB⟩ :=
    exists_homologyFamily D haff a Q iQ fun i => (dgPointsMap D).app _ (y i)
  refine ⟨ν, B, φ, κ, hν, hκ, fun i j e => hκe i j (e.map (dgPointsMap D)),
    fun i R hR _ d r b hb => ?_⟩
  obtain ⟨R', w, hR', hw', hP⟩ := hB i
  obtain rfl : R' = R :=
    eq_of_algebraVertex_eq (hR'.symm.trans (algebra_app_dgPointsMap D hR))
  obtain ⟨R'', hR'', hd'⟩ := hd i
  obtain rfl : R'' = R' := eq_of_algebraVertex_eq (hR''.symm.trans hR)
  obtain ⟨P, u, hu, hu₀, hsub, -, hB'⟩ :=
    exists_diagonal_homology hT hY D hD₁ hD₂ (y i) (hy i) R'' hR hd' r b hb w hw'
  obtain ⟨hBP, hφ⟩ := hP P u hu
  exact ⟨hφ hu₀, Eq.subst (motive := fun C : CommDGAlgCat.{u} k =>
    (∀ n : ℤ, n < 0 ∨ (d : ℤ) < n → Subsingleton (C.homologyModule n)) ∧
      ∃ (e : Module.Basis (Fin d) C.homologyZero (C.homologyModule 1))
        (t : Module.Basis Unit C.homologyZero (C.homologyModule (d : ℤ))),
        t () = ProperPushforward.classProduct e) hBP.symm ⟨hsub, hB'⟩⟩

end DerivedGeometry.Prestack

end
