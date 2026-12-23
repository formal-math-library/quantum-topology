import Canon.HigherCat.PointedMorita
import Canon.InfinityCat.CutPullback
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveRestriction
import Canon.Lemmas.FurtherTheory.InfinityCat.KanValues
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.LeftFibrationVertices
import Canon.Lemmas.InfinityCat.LeftModuleFamily.ExtensionOverZero
import Canon.Lemmas.InfinityCat.PathFibreProduct.StrictCones
import Canon.Lemmas.InfinityCat.SectionsThroughUnit
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.InfinityCat.TrivialDelta
import Canon.Lemmas.InfinityCat.UnitalLifts.LocalTuples
import Canon.Lemmas.SSet.Anodyne

/-!
# Algebras have one pointing

For `n ≥ 1` the object `([0], …, [0])` of `Δⁿ` has no cells, and it is initial in the opposite of
`Δⁿ`.  So an algebra with `n` compatible multiplications in a symmetric monoidal infinity-category
is pointed in one way up to equivalence: by its unit.

## Main results

* `InfinityCat.IsPointedObjects.trivialFibrations_fromPreimage`
* `InfinityCat.IsPointedObjects.areNaturallyEquivalentOver_of_forget`
* `InfinityCat.IsPointedObjects.exists_isDeltaAlg_forget`
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

/-- The object `([0], …, [0])` is initial in the opposite of `Δⁿ`. -/
def deltaNInitial (n : ℕ) : IsInitial (op (DeltaN.of.{u} fun _ : Fin n => ⦋0⦌)) :=
  IsInitial.ofUniqueHom
    (fun X => Quiver.Hom.op (fun k => SimplexCategory.isTerminalZero.from (X.unop.shape k)))
    fun _ _ => Quiver.Hom.unop_inj (DeltaN.hom_zero_ext _ _)

/-- For `n ≥ 1` the object `([0], …, [0])` has no cells. -/
theorem cut_app_pt_zero {n : ℕ} (hn : 0 < n) :
    (NDelta.cut.{u} n).app _ (NDelta.pt fun _ => ⦋0⦌) = NFin.pt 0 :=
  ComposableArrows.ext₀ (congrArg FinPtd.of.{u} (Finset.prod_eq_zero
    (f := fun _ : Fin n => 0) (Finset.mem_univ (⟨0, hn⟩ : Fin n)) rfl))

variable {V V' : SSet.{u}} {q : V ⟶ NFin.{u}} {q' : V' ⟶ NFin.{u}} {U : V' ⟶ V}

/-- Any two objects over the pointed set without other points are joined by an edge over it. -/
theorem IsSymmetricMonoidal.nonempty_edge_of_zero (hq : IsSymmetricMonoidal q)
    (x y : (fibre q (NFin.pt 0) : SSet.{u}) _⦋0⦌) : Nonempty (Edge x y) :=
  KanHomotopy.nonempty_edge_of_rlp _ (hq.rlp_fibre_zero stdSimplex.isTerminalObj₀)
    ((Edge.id _).ofEq rfl
    (SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)))

/-- Every object over the pointed set without other points has a pointing. -/
theorem IsPointedObjects.exists_app_eq_of_zero (h : IsPointedObjects q q' U)
    (hq : IsSymmetricMonoidal q) {o : V _⦋0⦌} (ho : q.app _ o = NFin.pt 0) :
    ∃ o' : V' _⦋0⦌, U.app _ o' = o := by
  obtain ⟨-, ⟨hU, -⟩, hf, -, e, -, he, -⟩ := h
  have hx : q.app _ (U.app _ (V'.δ 1 e)) = NFin.pt 0 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hU _) (V'.δ 1 e)).trans
      ((δ_naturality_apply q' 1 e).trans ((congrArg (NFin.{u}.δ 1) he).trans (NFin.fold 0).src_eq))
  obtain ⟨f⟩ := hq.nonempty_edge_of_zero ⟨_, (vertex_mem_fibre_iff _ _ _).2 hx⟩
    ⟨o, (vertex_mem_fibre_iff _ _ _).2 ho⟩
  obtain ⟨l, -, hl, -⟩ := hf.2 (V'.δ 1 e) f.edge.1 (congrArg Subtype.val f.src_eq)
  exact ⟨V'.δ 0 l, (δ_naturality_apply U 0 l).trans
    ((congrArg (V.δ 0) hl).trans (congrArg Subtype.val f.tgt_eq))⟩

/-- Over the pointed set without other points, forgetting the pointings is a trivial fibration. -/
theorem IsPointedObjects.trivialFibrations_fromPreimage (h : IsPointedObjects q q' U)
    (hq : IsSymmetricMonoidal q) : trivialFibrations ((fibre q (NFin.pt 0)).fromPreimage U) := by
  obtain ⟨hq', ⟨rfl, -⟩, hf, he, -⟩ := h
  have := Operators.quasicategory_total ⟨V, q, hq⟩
  have : MorphismProperty.IsStableUnderBaseChange leftFibrations.{u} := by
    unfold leftFibrations
    infer_instance
  exact leftFibrations.rlp_monomorphisms_of_comp_eq (MorphismProperty.of_isPullback
    (LeftLocalization.isPullback_fromPreimage U _)
      (FurtherTheory.InfinityCat.leftFibrations_of_isCoCartesianEdge hf he))
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (hq'.rlp_fibre_zero stdSimplex.isTerminalObj₀)
    (hq.rlp_fibre_zero stdSimplex.isTerminalObj₀)

/-- Two objects of the pointed objects over the pointed set without other points that have the same
underlying object are equivalent over it. -/
theorem IsPointedObjects.areNaturallyEquivalentOver_of_zero (h : IsPointedObjects q q' U)
    (hq : IsSymmetricMonoidal q) {x y : V' _⦋0⦌} (hx : q'.app _ x = NFin.pt 0)
    (hxy : U.app _ x = U.app _ y) :
    AreNaturallyEquivalentOver U (SSet.const x : (Δ[0] : SSet.{u}) ⟶ V') (SSet.const y) := by
  have hr := h.trivialFibrations_fromPreimage hq
  obtain ⟨hq', ⟨rfl, -⟩, hf, he, -⟩ := h
  have := Operators.quasicategory_total ⟨V, q, hq⟩
  let T := fibre q (NFin.pt 0)
  let a : (T.preimage U : SSet.{u}) _⦋0⦌ := ⟨x, (vertex_mem_fibre_iff _ _ _).2 hx⟩
  let b : (T.preimage U : SSet.{u}) _⦋0⦌ := ⟨y, (vertex_mem_fibre_iff _ _ _).2
    ((congrArg (q.app _) hxy).symm.trans hx)⟩
  obtain ⟨H, h₀, h₁, hH, -⟩ := TangleGeneral.exists_homotopy_of_rlp_monomorphisms hr
    (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (SSet.const a) (SSet.const b)
    (Subcomplex.isInitialBot.hom_ext _ _)
    ((SSet.const_comp _ _).trans ((congrArg SSet.const (Subtype.ext hxy)).trans
      (SSet.const_comp _ _).symm))
  refine areNaturallyEquivalentOver_of_overHomotopy (T := Over.mk (SSet.const (U.app _ x)))
    (Q := Over.mk U) (FurtherTheory.InfinityCat.leftFibrations_of_isCoCartesianEdge hf he)
    (H ≫ (T.preimage U).ι) ?_ ?_ ?_
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₀).trans (SSet.const_comp _ _))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans (SSet.const_comp _ _))
  · have := congrArg (· ≫ T.ι) hH
    simp only [Category.assoc] at this
    exact (Category.assoc _ _ _).trans (this.trans (congrArg (fst _ _ ≫ ·)
      (SSet.const_comp a ((T.preimage U).ι ≫ U))))

/-- **Algebras have one pointing**: two diagrams of pointed objects, on a category with an initial
object that goes to the empty tensor product, are equivalent if they are so without the pointings.
-/
theorem IsPointedObjects.areNaturallyEquivalentOver_of_forget (h : IsPointedObjects q q' U)
    (hq : IsSymmetricMonoidal q) {D : Type u} [Category.{0} D] {x₀ : D} (h₀ : IsInitial x₀)
    {F G : nerve D ⟶ V'} (hF : q'.app _ (F.app (op ⦋0⦌) (nerveEquiv.symm x₀)) = NFin.pt 0)
    (hFG : AreNaturallyEquivalentOver q (F ≫ U) (G ≫ U)) : AreNaturallyEquivalentOver q' F G := by
  have := Operators.quasicategory_total ⟨V, q, hq⟩
  have := h.1.isCoCartesianFibration.1
  have hU := FurtherTheory.InfinityCat.leftFibrations_of_isCoCartesianEdge h.2.2.1 h.2.2.2.1
  have hv : IsStronglyInitial (nerveEquiv.symm x₀ : (nerve D) _⦋0⦌) :=
    fun m σ hσ => nerve_boundary_extension_of_isInitial h₀ m σ hσ
  obtain ⟨H, H₀, H₁, hH, hi⟩ := hFG.exists_invertibleTransformation
  obtain ⟨L, hL, hL₀⟩ := hU.exists_homotopy_lift₀ H F H₀.symm
  have hLq : L ≫ q' = fst _ _ ≫ F ≫ q' := by
    rw [← h.2.1.1, ← Category.assoc, hL, hH, Category.assoc]
  have hL₁ : (ι₁ ≫ L) ≫ U = G ≫ U := by rw [Category.assoc, hL, H₁]
  have hx : (ι₁ ≫ L) ≫ q' = F ≫ q' := by rw [Category.assoc, hLq, ι₁_fst_assoc]
  obtain ⟨K, K₀, K₁, hK, hi'⟩ := (hU.areNaturallyEquivalentOver_of_vertex (nerveEquiv.symm x₀)
    (SSet.yonedaEquiv_symm_zero _ ▸ hv.leftAnodyne) hL₁ (h.areNaturallyEquivalentOver_of_zero hq
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hx _) _).trans hF)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hL₁ _) _))).exists_invertibleTransformation
  refine CatTransfer.areNaturallyEquivalentOver_trans h.1.isCoCartesianFibration
    (areNaturallyEquivalentOver_of_transformation L hL₀ rfl hLq fun k => ?_)
    (areNaturallyEquivalentOver_of_transformation K K₀ K₁ ?_ hi')
  · have e := SSet.yonedaEquiv_comp (lift (SSet.const k) (𝟙 Δ[1]) ≫ L) U
    rw [Category.assoc, hL] at e
    obtain ⟨I⟩ := IsCoCartesianEdge.isInvertibleEdge_of_base h.2.2.1.1
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ L))) (h.2.2.2.1 _)
      (e ▸ (hi k).nonempty_invStruct)
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  · rw [← h.2.1.1, reassoc_of% hK, Category.assoc]

/-- An algebra in the pointed objects is an algebra when its pointing is forgotten. -/
theorem IsPointedObjects.exists_isDeltaAlg_forget (h : IsPointedObjects q q' U) {n : ℕ}
    {C C' : SSet.{u}} {p : C ⟶ NDelta.{u} n} {p' : C' ⟶ NDelta.{u} n} {t : C ⟶ V} {t' : C' ⟶ V'}
    (ht : IsCutPullback q p t) (ht' : IsCutPullback q' p' t') {A' : NDelta.{u} n ⟶ C'}
    (hA' : IsDeltaAlg (𝟙 (NDelta.{u} n)) p' A') :
    ∃ A : NDelta.{u} n ⟶ C, IsDeltaAlg (𝟙 (NDelta.{u} n)) p A ∧ A ≫ t = A' ≫ t' ≫ U := by
  have e₂ : (A' ≫ t' ≫ U) ≫ q = 𝟙 (NDelta.{u} n) ≫ NDelta.cut n := by
    rw [Category.assoc, Category.assoc, h.2.1.1, ht'.w, ← Category.assoc, hA'.1]
  refine ⟨ht.lift _ _ e₂, ⟨ht.lift_snd _ _ e₂, fun e he hi => ?_⟩, ht.lift_fst _ _ e₂⟩
  refine IsCoCartesianEdge.of_isPullback ht ?_
  have e₃ := ConcreteCategory.congr_hom (NatTrans.congr_app (ht.lift_fst _ _ e₂) _) e
  exact e₃ ▸ h.2.1.2 _ ((Straightening.isCoCartesianEdge_app_iff_of_isPullback
    h.1.isCoCartesianFibration ht' _).2 (hA'.2 e he hi))

end InfinityCat
