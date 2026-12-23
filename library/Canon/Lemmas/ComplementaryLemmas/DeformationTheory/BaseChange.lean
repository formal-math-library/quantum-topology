import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.AffineLimits
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ArrowsIntoSection
import Canon.Lemmas.InfinityCat.CartesianSquareReplace

/-!
# The cotangent spaces of affine prestacks are compatible with base change

Let `(B, M) ⟶ (B', M')` be a Cartesian map of algebras with a module, so that `M` is `M'` with its
scalars restricted along `B ⟶ B'`.  For an affine prestack the deformations along `M` of a point
over `B` are the deformations along `M'` of its image over `B'`.  For the universal deformation lies
over the initial point, so its maps to deformations along `M'` factor through the Cartesian map.  So
affine prestacks have connective cotangent complexes.

## Main results

* `ComplementaryLemmas.DeformationTheory.exists_lift_of_isCartesianEdge`: the general form.
* `ComplementaryLemmas.DeformationTheory.exists_isStronglyInitial_deformations`: the universal deformation.
* `ComplementaryLemmas.DeformationTheory.hasBaseChange_of_isStronglyInitial`: base change.
* `ComplementaryLemmas.DeformationTheory.hasCotangentComplex_spec`: affine prestacks have connective
  cotangent complexes.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat DerivedGeometry
open FoundationalLemmas.Spectrification (squareCospan)

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

section

variable {W V P B : SSet.{u}} {q : W ⟶ V} {r : V ⟶ P}

/-- The end of a cylinder on a cylinder. -/
theorem endIncl_associator_inv (ε : Fin 2) (B C : SSet.{u}) :
    endIncl ε (B ⊗ C) ≫ (α_ _ _ _).inv = endIncl ε B ▷ C := by
  ext n x
  · rfl
  · rfl
  · rfl

/-- **Universal objects and Cartesian edges.** Let `q : W ⟶ V` be a left fibration, the functor to
spaces on `V` corepresented by an initial object of `W`, and let this object lie over an initial
object of `P` for an inner fibration `r : V ⟶ P`.  Then `W` has the lifting property of a right
fibration for the homotopies in `V` along Cartesian edges of `r`: the functor sends Cartesian edges
to equivalences. -/
theorem exists_lift_of_isCartesianEdge [InnerFibration r] (hq : leftFibrations q) {o : W _⦋0⦌}
    (ho : IsStronglyInitial o) (hp : IsStronglyInitial ((q ≫ r).app _ o)) (S : B.Subcomplex)
    (F : Δ[1] ⊗ B ⟶ V) (hF : ∀ b : B _⦋0⦌, IsCartesianEdge r (cylinderEdge F b))
    (u : Δ[1] ⊗ (S : SSet.{u}) ⟶ W) (v : B ⟶ W) (huv : endIncl 1 _ ≫ u = S.ι ≫ v)
    (hu : u ≫ q = Δ[1] ◁ S.ι ≫ F) (hv : v ≫ q = endIncl 1 B ≫ F) :
    ∃ L : Δ[1] ⊗ B ⟶ W, L ≫ q = F ∧ Δ[1] ◁ S.ι ≫ L = u ∧ endIncl 1 B ≫ L = v := by
  obtain ⟨h, h₀, h₁, -⟩ := ho.exists_contraction
  let Q : (Δ[1] ⊗ B : SSet.{u}).Subcomplex := Subcomplex.unionProd Λ[1, 1] S
  obtain ⟨f, hfu, hfv, hf⟩ := exists_desc_unionProd S 1 horn_one_one_ι u v F huv hu hv
  let e : B ⟶ (Q : SSet.{u}) := lift (SSet.const hornOneVertex) (𝟙 B) ≫ Subcomplex.unionProd.ι₂ _ _
  have he : e ≫ f = v := by rw [Category.assoc, hfv, lift_snd_assoc, Category.id_comp]
  have he' : e ≫ Q.ι = endIncl 1 B := rfl
  -- the cones in the base
  obtain ⟨H, hH₀, hH₁, hH⟩ := hp.exists_extension_ends (S := Q) (f ▷ Δ[1] ≫ h ≫ q ≫ r)
    (SSet.const _) (F ≫ r)
    (by rw [ι₀_comp_assoc, reassoc_of% h₀, const_comp, comp_const, comp_const])
    (by rw [ι₁_comp_assoc, reassoc_of% h₁, ← Category.assoc, hf, Category.assoc])
    (fun n b _ => SSet.const_app_vertex _ _)
  -- lifted along Cartesian edges
  obtain ⟨g, hgS, hg₀, hg₁⟩ := exists_sideAndEnds_desc (S := S)
    (curry ((α_ _ _ _).inv ≫ u ▷ Δ[1] ≫ h ≫ q)) (curry (SSet.const (q.app _ o))) (curry F)
    (by
      rw [← curry_natural_left, ← curry_natural_left, comp_const]
      refine congrArg curry ?_
      change ι₀ ≫ u ▷ Δ[1] ≫ h ≫ q = _
      rw [ι₀_comp_assoc, reassoc_of% h₀, const_comp, comp_const])
    (by
      rw [← curry_natural_left, ← curry_natural_left]
      refine congrArg curry ?_
      change ι₁ ≫ u ▷ Δ[1] ≫ h ≫ q = _
      rw [ι₁_comp_assoc, reassoc_of% h₁, hu])
  obtain ⟨l, hl, hl₁, hlr⟩ := exists_lift_homotopy_one_of_isCartesianEdge (p := r) (sideAndEnds S)
    (fun b => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ])))
    (uncurry g) (v ▷ Δ[1] ≫ h ≫ q) ((α_ _ _ _).inv ≫ H) (by
      rw [lift_const_comp_uncurry]
      refine sideAndEnds_hom_ext ?_ ?_ ?_
      · rw [← Category.assoc, hgS, toSide_ι_assoc, ← lift_const_comp_uncurry, uncurry_curry,
          ← Category.assoc, endIncl_associator_inv, ← comp_whiskerRight_assoc, huv,
          comp_whiskerRight_assoc]
      · rw [← Category.assoc, hg₀, toEnd_zero_ι_assoc, ← lift_const_comp_uncurry, uncurry_curry,
          comp_const, ι₀_comp_assoc, reassoc_of% h₀, const_comp, comp_const]
      · rw [← Category.assoc, hg₁, toEnd_one_ι_assoc, ← lift_const_comp_uncurry, uncurry_curry,
          ι₁_comp_assoc, reassoc_of% h₁, hv]) (by
      refine curry_injective ?_
      rw [curry_natural_right, curry_uncurry, curry_natural_left]
      refine sideAndEnds_hom_ext ?_ ?_ ?_
      · rw [← Category.assoc, hgS, toSide_ι_assoc, ← curry_natural_left, ← curry_natural_right,
          associator_inv_naturality_middle_assoc, ← Subcomplex.unionProd.ι₁_ι Λ[1, 1] S,
          comp_whiskerRight_assoc, hH, ← comp_whiskerRight_assoc, hfu]
        simp only [Category.assoc]
      · rw [← Category.assoc, hg₀, toEnd_zero_ι_assoc, ← curry_natural_left, ← curry_natural_right,
          const_comp]
        exact congrArg curry hH₀.symm
      · rw [← Category.assoc, hg₁, toEnd_one_ι_assoc, ← curry_natural_left, ← curry_natural_right]
        exact congrArg curry hH₁.symm) (by
      rw [← Category.assoc (endIncl 1 _), endIncl_associator_inv, ← he', comp_whiskerRight_assoc,
        hH, ← comp_whiskerRight_assoc, he, Category.assoc, Category.assoc]) fun n b _ hb => by
      have ht : b.2 ∉ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj _ := fun h =>
        hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
      have e : (⟨(B ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b,
          (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))⟩ :
            (sideAndEnds S : SSet.{u}) _⦋0⦌) = (toEnd S 1).app _
            (B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b.1) :=
        Subtype.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ =>
          (apply_eq_of_notMem_boundary ht).2))
      refine (congrArg (fun z => IsCartesianEdge r (cylinderEdge (uncurry g) z)) e).mpr ?_
      rw [← cylinderEdge_whiskerLeft, ← uncurry_natural_left, hg₁, uncurry_curry]
      exact hF _
  obtain ⟨L, hL, hLf, -⟩ := hq.exists_homotopy_lift Q.ι ((α_ _ _ _).hom ≫ l) (f ▷ Δ[1] ≫ h)
    (SSet.const o) (by
      rw [← cylinderOf_pathsOf ((f ▷ Δ[1] ≫ h) ≫ q),
        ← cylinderOf_pathsOf (Q.ι ▷ Δ[1] ≫ (α_ _ _ _).hom ≫ l)]
      refine congrArg cylinderOf ((Subcomplex.unionProd.isPushout Λ[1, 1] S).hom_ext ?_ ?_)
      · rw [comp_pathsOf, comp_pathsOf, Category.assoc, ← comp_whiskerRight_assoc, hfu,
          ← comp_whiskerRight_assoc, Subcomplex.unionProd.ι₁_ι, associator_naturality_middle_assoc,
          ← toSide_ι, MonoidalCategory.whiskerLeft_comp, Category.assoc, hl, ← uncurry_natural_left,
          hgS, uncurry_curry, Iso.hom_inv_id_assoc]
      · rw [comp_pathsOf, comp_pathsOf, Category.assoc, ← comp_whiskerRight_assoc, hfv,
          ← comp_whiskerRight_assoc, Subcomplex.unionProd.ι₂_ι, associator_naturality_left_assoc,
          horn_one_one_ι]
        have h : SSet.const (stdSimplex.obj₀Equiv.symm 1) ▷ (B ⊗ Δ[1]) ≫ l =
            snd (Λ[1, 1] : SSet.{u}) _ ≫ v ▷ Δ[1] ≫ h ≫ q := by
          rw [← hl₁]
          rfl
        rw [h]
        rfl) (by
      have e : ι₀ ≫ (α_ Δ[1] B Δ[1]).hom ≫ l = Δ[1] ◁ (toEnd S 0 ≫ (sideAndEnds S).ι) ≫ l := rfl
      rw [e, MonoidalCategory.whiskerLeft_comp, Category.assoc, hl, ← uncurry_natural_left, hg₀,
        uncurry_curry, const_comp])
    (by rw [ι₀_comp_assoc, h₀, comp_const, comp_const])
  have hf' : Q.ι ≫ ι₁ ≫ L = f := by
    rw [← ι₁_comp_assoc, hLf, ι₁_comp_assoc, h₁, Category.comp_id]
  refine ⟨ι₁ ≫ L, ?_, ?_, ?_⟩
  · have e : ι₁ ≫ (α_ Δ[1] B Δ[1]).hom ≫ l = Δ[1] ◁ (toEnd S 1 ≫ (sideAndEnds S).ι) ≫ l := rfl
    rw [Category.assoc, hL, e, MonoidalCategory.whiskerLeft_comp, Category.assoc, hl,
      ← uncurry_natural_left, hg₁, uncurry_curry]
  · exact (congrArg (Subcomplex.unionProd.ι₁ _ S ≫ ·) hf').trans hfu
  · rw [← he', Category.assoc, hf', he]

end

variable {k : Type u} [CommRing k] {Y : Prestack k} {a : Y.points _⦋0⦌}

/-- **The deformations of the points of an affine prestack have an initial object**, the universal
derivation of the algebra of the prestack.  It deforms the initial point. -/
theorem exists_isStronglyInitial_deformations (ha : IsStronglyInitial a) :
    ∃ v : (deformations Y) _⦋0⦌, IsStronglyInitial v ∧
      IsStronglyInitial ((deformations.point Y).app _ v) := by
  obtain ⟨n, hn⟩ := (exists_isStronglyInitial_iff_of_iso (asIso (Limits.pullback.fst
    (SSet.evalAt Y.points (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Y.points)))).1
      (exists_isStronglyInitial_arrows ha (𝟙 _) ha)
  obtain ⟨v, hv⟩ := (exists_isStronglyInitial_pullback_iff (leftFibrations_ihom_map Y.property _) hn
    (augmentation k)).2 (exists_isStronglyInitial_underObjects_augmentation k _)
  refine ⟨v, hv, isStronglyInitial_app_of_final_lifts (fun y => ⟨(zeroDeformation Y).app _ y, ?_,
    isFinalOver_zeroDeformation Y y⟩) hv⟩
  rw [← NatTrans.comp_app_apply, zeroDeformation_point]
  rfl

/-- The sides of the square into its last corner. -/
def cospanSide (i : Fin 2) : (Δ[1] : SSet.{u}) ⟶ (squareCospan : SSet.{u}) :=
  match i with
  | 0 => Subcomplex.lift (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) (by
      rintro n _ ⟨x, rfl⟩
      exact Or.inr fun _ => rfl)
  | 1 => Subcomplex.lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)) (by
      rintro n _ ⟨x, rfl⟩
      exact Or.inl fun _ => rfl)

/-- Families of cospans are equal when their sides are. -/
theorem cospan_hom_ext {T X : SSet.{u}} {f g : (squareCospan : SSet.{u}) ⊗ T ⟶ X}
    (h : ∀ i, cospanSide i ▷ T ≫ f = cospanSide i ▷ T ≫ g) : f = g := by
  ext d ⟨⟨⟨p, q⟩, hx | hx⟩, t⟩
  · obtain rfl : p =
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app d q :=
      SSet.stdSimplex.ext _ _ hx
    exact congrArg (fun φ => φ.app d (q, t)) (h 1)
  · obtain rfl : q =
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app d p :=
      SSet.stdSimplex.ext _ _ hx
    exact congrArg (fun φ => φ.app d (p, t)) (h 0)

/-- The first side of the cospan in a square times a simplicial set. -/
theorem cospanSide_zero_comp (T : SSet.{u}) :
    (Δ[1] : SSet.{u}) ◁ endIncl 1 T ≫ (α_ _ _ _).inv = (cospanSide 0 ≫ squareCospan.ι) ▷ T := rfl

/-- The second side of the cospan in a square times a simplicial set. -/
theorem cospanSide_one_comp (T : SSet.{u}) :
    endIncl 1 _ ≫ (α_ (Δ[1] : SSet.{u}) Δ[1] T).inv = (cospanSide 1 ≫ squareCospan.ι) ▷ T := rfl

/-- The two sides of the cospan end at the same point. -/
theorem endIncl_cospanSide (T : SSet.{u}) :
    endIncl 1 T ≫ cospanSide 0 ▷ T = endIncl 1 T ≫ cospanSide 1 ▷ T := by
  rw [lift_whiskerRight, lift_whiskerRight]
  refine congrArg (lift · (𝟙 T)) ((cancel_mono squareCospan.ι).1 ?_)
  have h₀ : cospanSide 0 ≫ squareCospan.ι =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := rfl
  have h₁ : cospanSide 1 ≫ squareCospan.ι =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := rfl
  rw [Category.assoc, Category.assoc, h₀, h₁, comp_lift, comp_lift]
  simp

/-- **The cotangent spaces of affine prestacks are compatible with base change.** -/
theorem hasBaseChange_of_isStronglyInitial (ha : IsStronglyInitial a) : HasBaseChange Y := by
  intro e he
  have sq := IsPullback.of_hasPullback Y.proj (animatedModules.toAlgebra k)
  have : InnerFibration (Limits.pullback.fst Y.proj (animatedModules.toAlgebra k)) := by
    have := quasicategory_points Y
    exact ((isIsofibration_toAlgebra k).of_isPullback sq.flip).2.2.1
  obtain ⟨o, ho, hp⟩ := exists_isStronglyInitial_deformations ha
  let E : (Δ[1] : SSet.{u + 1}) ⟶ animatedModules k := SSet.yonedaEquiv.symm e
  refine isLocalAlong_of_restricts Y.property (LeftLocalization.restricts_of_boundary fun n =>
    LeftLocalization.hasLiftingProperty_restr _ _ _ fun u v hu hv huv => ?_)
  dsimp at u v hu hv huv
  let S : (Δ[n] : SSet.{u + 1}).Subcomplex := ∂Δ[n]
  let i₀ : (Δ[1] : SSet.{u + 1}) ⟶ (squareCospan : SSet.{u + 1}) := cospanSide 0
  let i₁ : (Δ[1] : SSet.{u + 1}) ⟶ (squareCospan : SSet.{u + 1}) := cospanSide 1
  let F : (Δ[1] : SSet.{u + 1}) ⊗ Δ[n] ⟶ Limits.pullback Y.proj (animatedModules.toAlgebra k) :=
    Limits.pullback.lift (i₁ ▷ _ ≫ v) (fst _ _ ≫ E) (by
      refine (Category.assoc _ _ _).trans ((congrArg (i₁ ▷ _ ≫ ·) hv).trans ?_)
      rw [Category.assoc, ← augmentation_target, ← Category.assoc E, ← lift_const_comp_uncurry]
      rfl)
  let U : (Δ[1] : SSet.{u + 1}) ⊗ (S : SSet.{u + 1}) ⟶ deformations Y :=
    Limits.pullback.lift (curry ((α_ _ _ _).inv ≫ u)) (fst _ _ ≫ E) (by
      rw [← curry_natural_right, Category.assoc]
      refine (congrArg (fun f => curry ((α_ _ _ _).inv ≫ f)) hu).trans ?_
      rw [← curry_uncurry ((fst _ _ ≫ E) ≫ augmentation k), Category.assoc, uncurry_natural_left]
      rfl)
  let V : (Δ[n] : SSet.{u + 1}) ⟶ deformations Y :=
    Limits.pullback.lift (curry (i₀ ▷ _ ≫ v)) ((endIncl 1 _ ≫ fst _ _) ≫ E) (by
      rw [← curry_natural_right, Category.assoc]
      refine (congrArg (fun f => curry (i₀ ▷ _ ≫ f)) hv).trans ?_
      rw [← curry_uncurry (((endIncl 1 _ ≫ fst _ _) ≫ E) ≫ augmentation k), Category.assoc,
        uncurry_natural_left]
      rfl)
  have hA : ∀ i : Fin 2, (cospanSide i ≫ squareCospan.ι) ▷ (S : SSet.{u + 1}) ≫ u =
      (Δ[1] : SSet.{u + 1}) ◁ S.ι ≫ cospanSide i ▷ Δ[n] ≫ v := fun i => by
    rw [comp_whiskerRight_assoc, whisker_exchange_assoc]
    exact congrArg (cospanSide i ▷ _ ≫ ·) huv
  obtain ⟨L, hL, hLU, hLV⟩ := exists_lift_of_isCartesianEdge (leftFibrations_pointAndPair Y) ho
    (r := Limits.pullback.fst _ _) (by rwa [pointAndPair_fst]) S F (fun b => by
      refine IsCartesianEdge.of_isPullback sq.flip (Eq.mpr (congrArg _ ?_) he)
      refine Eq.trans (b := cylinderEdge (F ≫ Limits.pullback.snd _ _) b) rfl ?_
      rw [Limits.pullback.lift_snd]
      exact SSet.yonedaEquiv.apply_symm_apply e) U V (by
      refine Limits.pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst,
          ← curry_natural_left, ← curry_natural_left]
        refine congrArg curry ?_
        rw [← Category.assoc, cospanSide_zero_comp, hA]
      · rw [Category.assoc, Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd]
        rfl) (by
      refine Limits.pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, pointAndPair_fst, Limits.pullback.lift_fst,
          deformations.point, Limits.pullback.lift_fst_assoc, ← lift_const_comp_uncurry,
          uncurry_curry, ← Category.assoc, cospanSide_one_comp, hA]
      · rw [Category.assoc, Category.assoc, pointAndPair_snd, Limits.pullback.lift_snd,
          Limits.pullback.lift_snd]
        rfl) (by
      refine Limits.pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, pointAndPair_fst, Limits.pullback.lift_fst,
          deformations.point, Limits.pullback.lift_fst_assoc, ← lift_const_comp_uncurry,
          uncurry_curry, ← Category.assoc, endIncl_cospanSide, Category.assoc]
      · rw [Category.assoc, Category.assoc, pointAndPair_snd, Limits.pullback.lift_snd,
          Limits.pullback.lift_snd, Category.assoc])
  have hpair : L ≫ deformations.pair Y = fst _ _ ≫ E := by
    rw [← pointAndPair_snd, ← Category.assoc, hL, Limits.pullback.lift_snd]
  have hpoint : L ≫ deformations.point Y = i₁ ▷ _ ≫ v := by
    rw [← pointAndPair_fst, ← Category.assoc, hL, Limits.pullback.lift_fst]
  have hproj : uncurry (L ≫ Limits.pullback.fst _ _) ≫ Y.proj =
      (Δ[1] : SSet.{u + 1}) ◁ fst _ _ ≫ uncurry (E ≫ augmentation k) := by
    rw [← uncurry_natural_right, Category.assoc, Limits.pullback.condition, ← Category.assoc,
      hpair, Category.assoc, uncurry_natural_left]
  refine ⟨(α_ _ _ _).hom ≫ uncurry (L ≫ Limits.pullback.fst _ _), ?_, ?_, ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg ((α_ _ _ _).hom ≫ ·) hproj).trans ?_)
    rw [← Category.assoc]
    rfl
  · dsimp only [Over.mk_left]
    have h : (Δ[1] ◁ S.ι ≫ L) ≫ Limits.pullback.fst _ _ = curry ((α_ _ _ _).inv ≫ u) := by
      rw [hLU, Limits.pullback.lift_fst]
    rw [associator_naturality_right_assoc, ← uncurry_natural_left, ← Category.assoc]
    exact (congrArg (fun f => (α_ _ _ _).hom ≫ uncurry f) h).trans
      (by rw [uncurry_curry, Iso.hom_inv_id_assoc])
  · refine cospan_hom_ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · have h : (endIncl 1 _ ≫ L) ≫ Limits.pullback.fst _ _ = curry (i₀ ▷ _ ≫ v) := by
        rw [hLV, Limits.pullback.lift_fst]
      refine Eq.trans (b := ((cospanSide 0 ≫ squareCospan.ι) ▷ _ ≫ (α_ _ _ _).hom) ≫
        uncurry (L ≫ Limits.pullback.fst _ _)) ?_ ?_
      · rw [comp_whiskerRight, Category.assoc, Category.assoc]
        rfl
      · rw [← cospanSide_zero_comp, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
          ← uncurry_natural_left, ← Category.assoc]
        exact (congrArg uncurry h).trans (uncurry_curry _)
    · refine Eq.trans (b := ((cospanSide 1 ≫ squareCospan.ι) ▷ _ ≫ (α_ _ _ _).hom) ≫
        uncurry (L ≫ Limits.pullback.fst _ _)) ?_ ?_
      · rw [comp_whiskerRight, Category.assoc, Category.assoc]
        rfl
      · rw [← cospanSide_one_comp, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
        refine (lift_const_comp_uncurry _ _).trans ?_
        rw [Category.assoc]
        exact hpoint

/-- The cotangent spaces of the spectrum of an animated algebra are compatible with base change. -/
theorem hasBaseChange_spec (A : (animatedAlgebras k) _⦋0⦌) : HasBaseChange (Prestack.Spec A) :=
  hasBaseChange_of_isStronglyInitial (HomInitial.isStronglyInitial_identity A)

/-- **Affine prestacks have connective cotangent complexes.** -/
theorem hasCotangentComplex_spec (A : (animatedAlgebras k) _⦋0⦌) :
    HasCotangentComplex (Prestack.Spec A) 0 :=
  ⟨hasCotangentSpaces_spec A, hasBaseChange_spec A⟩

end ComplementaryLemmas.DeformationTheory

end
