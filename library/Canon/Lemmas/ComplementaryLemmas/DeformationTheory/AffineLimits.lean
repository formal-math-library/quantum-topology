import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.InitialDeformation

/-!
# Affine prestacks preserve limits of algebras

A functor to spaces that is corepresented by an object of a quasicategory preserves limits.  So an
affine prestack takes pullback squares of animated algebras to pullback squares of spaces.  In
particular it is infinitesimally cohesive, since the square of a square-zero extension is a pullback
square.

## Main results

* `ComplementaryLemmas.DeformationTheory.isLocalAlong_of_isFinalOver`: corepresented functors preserve
  limits.
* `ComplementaryLemmas.DeformationTheory.isInfinitesimallyCohesive_spec`: affine prestacks are
  infinitesimally cohesive.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

section

variable {B K : SSet.{u}}

/-- The map at a vertex of a family of maps. -/
theorem homVertexEquiv_symm_app {Z : SSet.{u}} (g : Z ⟶ (ihom K).obj B) (z : Z _⦋0⦌) :
    (homVertexEquiv K B).symm (g.app _ z) = lift (𝟙 K) (SSet.const z) ≫ uncurry g := by
  rw [homVertexEquiv_symm_eq_lift_ev, uncurry_eq, lift_whiskerLeft_assoc, const_comp]

/-- **Corepresented functors preserve limits.** Let `W` be a left fibration over `B` with an initial
object and let `A ⊆ K`.  If the diagram `s : K ⟶ B` is final among the diagrams with its restriction
to `A`, as a limit cone is among the cones over a diagram, then the restriction of sections of `W`
over `s` to those over the restriction of `s` is an equivalence. -/
theorem isLocalAlong_of_isFinalOver (A : K.Subcomplex) (s : K ⟶ B)
    (hs : IsFinalOver ((pre A.ι).app B) (homVertexEquiv K B s)) {W : Over B}
    (hW : leftFibrations W.hom) {o : W.left _⦋0⦌} (ho : IsStronglyInitial o) :
    IsLocalAlong (Over.homMk A.ι rfl : Over.mk (A.ι ≫ s) ⟶ Over.mk s) W := by
  obtain ⟨h, h₀, h₁, -⟩ := ho.exists_contraction
  refine isLocalAlong_of_restricts hW (LeftLocalization.restricts_of_boundary fun n =>
    LeftLocalization.hasLiftingProperty_restr _ _ _ fun u v hu hv huv => ?_)
  dsimp at u v hu hv huv
  let S : (Δ[n] : SSet.{u}).Subcomplex := ∂Δ[n]
  replace huv : A.ι ▷ (S : SSet.{u}) ≫ u = (A : SSet.{u}) ◁ S.ι ≫ v := huv
  have hS : ∀ b : (Δ[n] ⊗ Δ[1] : SSet.{u}) _⦋0⦌, b ∈ (sideAndEnds S).obj (op ⦋0⦌) := fun b =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))
  -- the cones from the corepresenting object
  let G : (S : SSet.{u}) ⊗ Δ[1] ⟶ (ihom K).obj B :=
    curry ((α_ _ _ _).inv ≫ u ▷ Δ[1] ≫ h ≫ W.hom)
  let V : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (A : SSet.{u})).obj B :=
    curry ((α_ _ _ _).inv ≫ v ▷ Δ[1] ≫ h ≫ W.hom)
  obtain ⟨f, hfG, hf₀, hf₁⟩ := exists_sideAndEnds_desc (S := S) G
    (curry (SSet.const (W.hom.app _ o))) (curry (fst K Δ[n] ≫ s)) (by
      rw [← curry_natural_left, ← curry_natural_left, comp_const]
      refine congrArg curry ?_
      change ι₀ ≫ u ▷ Δ[1] ≫ h ≫ W.hom = _
      rw [ι₀_comp_assoc, reassoc_of% h₀, const_comp, comp_const]) (by
      rw [← curry_natural_left, ← curry_natural_left, whiskerLeft_fst_assoc]
      refine congrArg curry ?_
      change ι₁ ≫ u ▷ Δ[1] ≫ h ≫ W.hom = _
      rw [ι₁_comp_assoc, reassoc_of% h₁, hu])
  obtain ⟨F, hF, hFV⟩ := IsFinalOver.exists_extension (π := (pre A.ι).app B) (sideAndEnds S) hS f V
    (by
      refine sideAndEnds_hom_ext ?_ ?_ ?_
      · rw [← Category.assoc, hfG, toSide_ι_assoc, curry_pre_app, ← curry_natural_left]
        rw [associator_inv_naturality_left_assoc, associator_inv_naturality_middle_assoc,
          ← comp_whiskerRight_assoc, huv, comp_whiskerRight_assoc]
      · rw [← Category.assoc, hf₀, toEnd_zero_ι_assoc, curry_pre_app, ← curry_natural_left,
          comp_const]
        refine congrArg curry ?_
        change _ = ι₀ ≫ v ▷ Δ[1] ≫ h ≫ W.hom
        rw [ι₀_comp_assoc, reassoc_of% h₀, const_comp, comp_const]
      · rw [← Category.assoc, hf₁, toEnd_one_ι_assoc, curry_pre_app, ← curry_natural_left,
          whiskerRight_fst_assoc]
        refine congrArg curry ?_
        change _ = ι₁ ≫ v ▷ Δ[1] ≫ h ≫ W.hom
        rw [ι₁_comp_assoc, reassoc_of% h₁, hv]) fun m b _ hbS => by
      obtain ⟨x, t⟩ := b
      have ht : t ∉ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj _ := fun h =>
        hbS ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
      have e : (homVertexEquiv K B).symm ((curry (fst K Δ[n] ≫ s)).app _
          ((Δ[n] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op x)) = s := by
        rw [homVertexEquiv_symm_app, uncurry_curry, lift_fst_assoc, Category.id_comp]
      rw [Equiv.symm_apply_eq] at e
      refine Eq.mpr (congrArg _ ?_) hs
      refine Eq.trans ?_ e
      refine Eq.trans (congrArg (a₂ := (toEnd S 1).app _
          ((Δ[n] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op x)) (f.app _)
            (Subtype.ext (Prod.ext rfl ?_)))
        (ConcreteCategory.congr_hom (NatTrans.congr_app hf₁ (op ⦋0⦌)) _)
      exact SSet.stdSimplex.ext _ _ fun _ => (apply_eq_of_notMem_boundary ht).2
  let Φ : (K ⊗ Δ[n]) ⊗ Δ[1] ⟶ B := (α_ _ _ _).hom ≫ uncurry F
  let f' : (A.unionProd S : SSet.{u}) ⟶ W.left :=
    (Subcomplex.unionProd.isPushout A S).desc u v huv
  have hu' : Subcomplex.unionProd.ι₁ A S ≫ f' = u :=
    (Subcomplex.unionProd.isPushout A S).inl_desc _ _ _
  have hv' : Subcomplex.unionProd.ι₂ A S ≫ f' = v :=
    (Subcomplex.unionProd.isPushout A S).inr_desc _ _ _
  have hΦ : (f' ▷ Δ[1] ≫ h) ≫ W.hom = (A.unionProd S).ι ▷ Δ[1] ≫ Φ := by
    rw [← cylinderOf_pathsOf ((f' ▷ Δ[1] ≫ h) ≫ W.hom),
      ← cylinderOf_pathsOf ((A.unionProd S).ι ▷ Δ[1] ≫ Φ)]
    refine congrArg cylinderOf ((Subcomplex.unionProd.isPushout A S).hom_ext ?_ ?_)
    · rw [comp_pathsOf, comp_pathsOf, Category.assoc, ← comp_whiskerRight_assoc, hu',
        ← comp_whiskerRight_assoc, Subcomplex.unionProd.ι₁_ι, associator_naturality_middle_assoc,
        ← uncurry_natural_left, ← toSide_ι, Category.assoc, hF, hfG, uncurry_curry,
        Iso.hom_inv_id_assoc]
    · rw [comp_pathsOf, comp_pathsOf, Category.assoc, ← comp_whiskerRight_assoc, hv',
        ← comp_whiskerRight_assoc, Subcomplex.unionProd.ι₂_ι, associator_naturality_left_assoc,
        ← uncurry_pre_app, hFV, uncurry_curry, Iso.hom_inv_id_assoc]
  obtain ⟨L, hL, hLf, -⟩ := hW.exists_homotopy_lift (A.unionProd S).ι Φ (f' ▷ Δ[1] ≫ h)
    (SSet.const o) hΦ (by
      have e : ι₀ ≫ Φ = uncurry (ι₀ ≫ F) := by
        rw [uncurry_natural_left]
        rfl
      rw [e, ← toEnd_zero_ι, Category.assoc, hF, hf₀, uncurry_curry, const_comp])
    (by rw [ι₀_comp_assoc, h₀, comp_const, comp_const])
  have hf' : (A.unionProd S).ι ≫ ι₁ ≫ L = f' := by
    rw [← ι₁_comp_assoc, hLf, ι₁_comp_assoc, h₁, Category.comp_id]
  refine ⟨ι₁ ≫ L, ?_, ?_, ?_⟩
  · have e : ι₁ ≫ Φ = uncurry (ι₁ ≫ F) := by
      rw [uncurry_natural_left]
      rfl
    rw [Category.assoc, hL, e, ← toEnd_one_ι, Category.assoc, hF, hf₁, uncurry_curry]
    rfl
  · exact (congrArg (Subcomplex.unionProd.ι₁ A S ≫ ·) hf').trans hu'
  · exact (congrArg (Subcomplex.unionProd.ι₂ A S ≫ ·) hf').trans hv'

end

variable {k : Type u} [CommRing k] {Y : Prestack k} {a : Y.points _⦋0⦌}

/-- **Affine prestacks take pullback squares of algebras to pullback squares of spaces.** -/
theorem takesToPullback_of_isPullbackSquare (ha : IsStronglyInitial a)
    (s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k)
    (hs : IsPullbackSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s)) :
    TakesToPullback Y s := by
  have := Cotangent.quasicategory_animatedAlgebras k
  exact isLocalAlong_of_isFinalOver _ s
    (FoundationalLemmas.Spectrification.isFinalOver_pre_squareCospan s hs) Y.property ha

/-- A prestack whose points have an initial object is infinitesimally cohesive. -/
theorem isInfinitesimallyCohesive_of_isStronglyInitial (ha : IsStronglyInitial a) :
    IsInfinitesimallyCohesive Y :=
  fun _ E => takesToPullback_of_isPullbackSquare ha E.square E.isPullbackSquare

/-- **Affine prestacks are infinitesimally cohesive.** -/
theorem isInfinitesimallyCohesive_spec (A : (animatedAlgebras k) _⦋0⦌) :
    IsInfinitesimallyCohesive (Prestack.Spec A) :=
  isInfinitesimallyCohesive_of_isStronglyInitial (HomInitial.isStronglyInitial_identity A)

end ComplementaryLemmas.DeformationTheory

end
