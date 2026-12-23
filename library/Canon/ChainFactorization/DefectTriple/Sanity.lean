import Canon.ChainFactorization.DefectTriple
import Canon.ChainFactorization.CollarAlgebra.Sanity
import Canon.FactorizationHomology.ChiralHomology.Sanity
import Canon.InfinityCat.EquivalentOver.Sanity
import Canon.Lemmas.FactorizationHomology.CompactPart
import Canon.Lemmas.FurtherTheory.ConicalExcision.ContractibleTarget
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.FunTensorEquivalent
import Canon.Lemmas.InfinityCat.Monadicity.EquivalentDiagrams
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# Tests for factorization homology computed as chiral homology

* The value at a framed manifold of such a functor is the topological chiral homology of the
  manifold with coefficients in the algebra it has on unions of cubes.
* That value is also the chiral homology with coefficients in the algebra itself, so two such
  functors have equivalent values at every algebra and manifold.
* In truth values the left adjoint of restriction is such a functor, and the values agree.
* In truth values `A ↦ (M ↦ A ∧ (M contains a cube))` is such a functor, and every such functor
  has these values: the algebra at Euclidean space and at the circle, the unit at the empty
  manifold.
* In sets every such functor gives the circle, at the noncommutative monoid of first labels,
  the monoid modulo `a * b = b * a`.
* The functor with the extra summand "has a compact open part" is none, although it restricts to
  the identity; the functor constant at "contains a cube" is none, although each of its values
  is the chiral homology of its own restriction.
* In a target all whose objects are isomorphic, each in one way, every functor is such a functor.
-/

noncomputable section

namespace FieldTheoryResults.DefectTriple.Sanity

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat FactorizationHomology
open ChainFactorization ChainFactorization.TruthValueTheories

variable {n : ℕ} {V : SSet.{1}} {q : V ⟶ NFin.{1}}

/-- The value of such a functor at a manifold is the chiral homology of the manifold with
coefficients in the restriction of that value to unions of cubes. -/
theorem isChiralHomology_value
    {G : (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}) ⟶
      (FunTensor (FrOp.proj.{1} n) q : SSet.{1})} (hG : IsPointwiseChiralHomology q G)
    (A : (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}) _⦋0⦌) (M : FramedManifold n) :
    ∃ x : (underlying q : SSet.{1}) _⦋0⦌,
      x.1 = ((homVertexEquiv _ _).symm (G.app _ A).1).app _
          (FrOp.vertex (FrFam.single (Sum.inr M))) ∧
        IsChiralHomology q
          ((cubeFamilies n).ι ≫ (homVertexEquiv _ _).symm (G.app _ A).1) M x := by
  obtain ⟨F₁, hι, ⟨hs, hA, -, hc⟩, -⟩ := hG A
  refine ⟨_, congrArg (fun φ => φ.app _ (IsChiralHomology.pieceVertex (Sum.inr M))) hι,
    hs, hA, IsChiralHomology.cubesCocone M ≫ F₁, ?_, hc M⟩
  rw [Category.assoc, hι, forget_comp_eq_ι₀ M]

/-- On unions of cubes such a functor has the algebra, up to natural equivalence. -/
theorem restriction_equivalent
    {G : (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}) ⟶
      (FunTensor (FrOp.proj.{1} n) q : SSet.{1})} (hG : IsPointwiseChiralHomology q G)
    (A : (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}) _⦋0⦌) :
    AreNaturallyEquivalent ((cubeFamilies n).ι ≫ (homVertexEquiv _ _).symm (G.app _ A).1)
      ((homVertexEquiv _ _).symm A.1) := by
  obtain ⟨F₁, -, -, he⟩ := hG A
  exact EquivalentOverSanity.areNaturallyEquivalent_of_over he

/-! ### Sets -/

/-- Equivalent algebras have the same topological chiral homology. -/
theorem isChiralHomology_of_equivalentOver
    {F F' : (cubeFamilies.{1} n : SSet.{1}) ⟶ V} (hF' : IsSymMonFunctor (cubeFamilies.proj n) q F')
    (he : AreNaturallyEquivalentOver q F F') {M : FramedManifold n}
    {x : (underlying q : SSet.{1}) _⦋0⦌} (hx : IsChiralHomology q F M x) :
    IsChiralHomology q F' M x := by
  obtain ⟨hq, hF, h, hh, hcol⟩ := hx
  have := he.innerFibration
  have : Quasicategory (underlying q : SSet.{1}) := quasicategory_fibre q _
  have hr : Subcomplex.range (IsChiralHomology.forget.{1} M) ≤
      fibre (cubeFamilies.proj.{1} n) (NFin.pt 1) :=
    range_le_fibre _ _ _ (by
      rw [← hF.1, ← Category.assoc, ← hh, Category.assoc, Category.assoc, fibre_ι_comp,
        comp_const, comp_const])
  have hφ : Subcomplex.lift _ hr ≫ fibreMap F hF.1 (NFin.pt 1) = ι₀ ≫ h := by
    rw [← cancel_mono (fibre q (NFin.pt 1)).ι, Category.assoc, Straightening.fibreMap_ι,
      Subcomplex.lift_ι_assoc, Category.assoc]
    exact hh.symm
  obtain ⟨h', h₀, hcol'⟩ := hcol.exists_of_areNaturallyEquivalent_of_apex
    (hφ ▸ (he.fibreMap (hF := hF.1) (hG := hF'.1) (NFin.pt 1)).comp_left (Subcomplex.lift _ hr))
  refine ⟨hq, hF', h', ?_, hcol'⟩
  rw [← Category.assoc, h₀, Category.assoc, Straightening.fibreMap_ι, Subcomplex.lift_ι_assoc]

/-- The value of such a functor at a manifold is the chiral homology of the manifold with
coefficients in the algebra itself: the colimit of the algebra over the cubes inside. -/
theorem isChiralHomology_value_self
    {G : (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}) ⟶
      (FunTensor (FrOp.proj.{1} n) q : SSet.{1})} (hG : IsPointwiseChiralHomology q G)
    (A : (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}) _⦋0⦌) (M : FramedManifold n) :
    ∃ x : (underlying q : SSet.{1}) _⦋0⦌,
      x.1 = ((homVertexEquiv _ _).symm (G.app _ A).1).app _
          (FrOp.vertex (FrFam.single (Sum.inr M))) ∧
        IsChiralHomology q ((homVertexEquiv _ _).symm A.1) M x := by
  obtain ⟨x, hx, hc⟩ := isChiralHomology_value hG A M
  obtain ⟨-, -, -, he⟩ := hG A
  exact ⟨x, hx, isChiralHomology_of_equivalentOver
    ((vertex_mem_fullSubcomplex_iff _).1 A.2.2) he hc⟩

/-- The values do not depend on the functor: two such functors have at every algebra and every
manifold values joined by an invertible edge of the target. -/
theorem values_unique
    {G G' : (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}) ⟶
      (FunTensor (FrOp.proj.{1} n) q : SSet.{1})}
    (hG : IsPointwiseChiralHomology q G) (hG' : IsPointwiseChiralHomology q G')
    (A : (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}) _⦋0⦌) (M : FramedManifold n) :
    ∃ x x' : (underlying q : SSet.{1}) _⦋0⦌,
      x.1 = ((homVertexEquiv _ _).symm (G.app _ A).1).app _
          (FrOp.vertex (FrFam.single (Sum.inr M))) ∧
        x'.1 = ((homVertexEquiv _ _).symm (G'.app _ A).1).app _
          (FrOp.vertex (FrFam.single (Sum.inr M))) ∧
        ∃ e : Edge x x', InfinityCat.IsInvertibleEdge e := by
  obtain ⟨x, hx, -, -, h, hh, hc⟩ := isChiralHomology_value_self hG A M
  obtain ⟨x', hx', -, -, h', hh', hc'⟩ := isChiralHomology_value_self hG' A M
  exact ⟨x, x', hx, hx', hc.exists_isInvertibleEdge hc' ((cancel_mono (underlying q).ι).1
    (by rw [Category.assoc, Category.assoc, hh, hh']))⟩

/-- In sets, whatever such functor is given, the circle has as value at the monoid of first
labels, which is not commutative, the monoid modulo `a * b = b * a`: two elements. -/
theorem card_circle_firstLabel
    {G : (FunTensor (cubeFamilies.proj.{1} 1) TypeProd.proj : SSet.{1}) ⟶
      (FunTensor (FrOp.proj.{1} 1) TypeProd.proj : SSet.{1})}
    (hG : IsPointwiseChiralHomology TypeProd.proj G) :
    ∃ x : (underlying TypeProd.proj : SSet.{1}) _⦋0⦌,
      x.1 = ((homVertexEquiv _ _).symm (G.app _
          ⟨_, homVertexEquiv_mem_funTensor FirstLabel.isSymMonFunctor_algebra⟩).1).app _
          (FrOp.vertex (FrFam.single (Sum.inr FramedManifold.circle))) ∧
        Nat.card (nerveEquiv (TypeProd.underlyingIso.inv.app _ x)) = 2 := by
  let A : (FunTensor (cubeFamilies.proj.{1} 1) TypeProd.proj : SSet.{1}) _⦋0⦌ :=
    ⟨_, homVertexEquiv_mem_funTensor FirstLabel.isSymMonFunctor_algebra⟩
  obtain ⟨x, hx, hc⟩ := isChiralHomology_value hG A FramedManifold.circle
  obtain ⟨-, -, -, he⟩ := hG A
  have h := isChiralHomology_of_equivalentOver FirstLabel.isSymMonFunctor_algebra
    ((Equiv.symm_apply_apply (homVertexEquiv _ _) FirstLabel.algebra) ▸ he) hc
  obtain ⟨e⟩ := (isChiralHomology_firstLabel_circle_iff x).1 h
  exact ⟨x, hx, by rw [Nat.card_congr e]; simp⟩

/-! ### A contractible target -/

open FurtherTheory.CodiscreteTarget in
/-- **The algebra is kept up to equivalence only**: when any two objects of the target are
isomorphic in exactly one way, every functor is pointwise chiral homology, whatever values it has
on unions of cubes. -/
theorem isPointwiseChiralHomology_codiscrete {T : Type 1} [Nonempty T]
    (G : (FunTensor (cubeFamilies.proj.{1} n) (proj T) : SSet.{1}) ⟶
      (FunTensor (FrOp.proj.{1} n) (proj T) : SSet.{1})) :
    IsPointwiseChiralHomology (proj T) G := fun A => by
  have hF := ((vertex_mem_fullSubcomplex_iff _).1 (G.app _ A).2.2).1
  have hA := ((vertex_mem_fullSubcomplex_iff _).1 A.2.2).1
  have hc : ((cubeFamilies n).ι ≫ (homVertexEquiv _ _).symm (G.app _ A).1) ≫ proj T =
      cubeFamilies.proj n := by rw [Category.assoc, hF]
  refine ⟨underlyingMap _ hF, underlyingMap_ι _ hF,
    ⟨inferInstance, (isSymMonFunctor_iff _ _).2 hc, ?_, fun M => isColimitCocone_underlying ?_⟩,
    areNaturallyEquivalentOver (hc.trans hA.symm)⟩
  · rw [underlyingMap_ι]
    rfl
  · rw [IsChiralHomology.cubesCocone, Category.assoc, ι₁_comp_assoc, ← Category.assoc (ι₁),
      altSliceOver.ι₁_cocone, const_comp, comp_const]

/-! ### Truth values -/

theorem innerFibration_proj : InnerFibration PropFam.proj.{1} :=
  PropFam.isSymmetricMonoidal_proj.isCoCartesianFibration.1

/-- In truth values the functor of an algebra that contains a cube is such a functor. -/
theorem isPointwiseChiralHomology_truthFunctor (n : ℕ) :
    IsPointwiseChiralHomology PropFam.proj (truthFunctor n) := by
  intro A
  obtain ⟨res, hres⟩ := exists_restriction (n := n)
  have hF := (isSymMonFunctor_of_vertex ((truthFunctor n).app _ A)).1
  have hA : (cubeFamilies n).ι ≫ (homVertexEquiv _ _).symm ((truthFunctor n).app _ A).1 =
      (homVertexEquiv _ _).symm A.1 :=
    (restriction_vertex hres _).symm.trans (congrArg
      (fun φ : Algebras n ⟶ Algebras n => (homVertexEquiv _ _).symm (φ.app _ A).1)
      (functorWith_comp_restriction _ _ _ (fun _ => id) hres))
  refine ⟨underlyingMap _ hF, underlyingMap_ι _ hF,
    CollarAlgebraSanity.isChiralHomologyFunctor_truthFunctor A _ hF
      ((homVertexEquiv _ _).apply_symm_apply _), ?_⟩
  have := innerFibration_proj
  exact hA ▸ EquivalentOverSanity.areNaturallyEquivalentOver_refl _ _

/-- The endpoints of a component of a transformation are its values at the two times. -/
theorem component_ends {C D : SSet.{1}} (H : C ⊗ Δ[1] ⟶ D) (v : C _⦋0⦌) :
    D.δ 1 (yonedaEquiv (lift (const v) (𝟙 Δ[1]) ≫ H)) = (ι₀ ≫ H).app _ v ∧
      D.δ 0 (yonedaEquiv (lift (const v) (𝟙 Δ[1]) ≫ H)) = (ι₁ ≫ H).app _ v := by
  have hp : yonedaEquiv (lift (const v) (𝟙 Δ[1])) =
      ((C.σ 0 v, stdSimplex.objEquiv.symm (𝟙 _)) : (C ⊗ Δ[1] : SSet.{1}) _⦋1⦌) := by
    exact Prod.ext (InfinityCat.yonedaEquiv_const_edge v) rfl
  rw [SSet.yonedaEquiv_comp, hp]
  refine ⟨(SSet.δ_naturality_apply H 1 _).symm.trans (congrArg (H.app _) ?_),
    (SSet.δ_naturality_apply H 0 _).symm.trans (congrArg (H.app _) ?_)⟩
  · exact Prod.ext (δ_comp_σ_succ_apply 0 v) (stdSimplex.obj₀Equiv.injective rfl)
  · exact Prod.ext (δ_comp_σ_self_apply 0 v) (stdSimplex.obj₀Equiv.injective rfl)

/-- In truth values two maps that are equivalent over pointed sets hold at the same unions. -/
theorem any_iff_of_equivalentOver {C : SSet.{1}} {F F' : C ⟶ nerve PropFam.{1}}
    (h : AreNaturallyEquivalentOver PropFam.proj F F') (v : C _⦋0⦌)
    (hv : (F ≫ PropFam.proj).app _ v = NFin.pt 1) :
    ((F.app _ v).obj 0).any ↔ ((F'.app _ v).obj 0).any := by
  obtain ⟨-, H, h₀, h₁, -, hk⟩ := h
  obtain ⟨e, he, g, l, -, -⟩ := hk v
  have hs := (congrArg ((nerve PropFam.{1}).δ 1) he).trans
    ((component_ends H v).1.trans (congrArg (fun φ => φ.app _ v) h₀))
  have ht := (congrArg ((nerve PropFam.{1}).δ 0) he).trans
    ((component_ends H v).2.trans (congrArg (fun φ => φ.app _ v) h₁))
  have mono : ∀ {x y : (fibre PropFam.proj.{1} ((F ≫ PropFam.proj).app _ v) : SSet.{1}) _⦋0⦌}
      (d : Edge x y), (x.1.obj 0).any → (y.1.obj 0).any := fun {x y} d hx => by
    rw [← congrArg Subtype.val d.src_eq] at hx
    rw [← congrArg Subtype.val d.tgt_eq]
    have hd : d.edge.1 ∈ (underlying PropFam.proj.{1}).obj _ :=
      (congrArg (fun w => (fibre PropFam.proj.{1} w).obj _) hv).subset d.edge.2
    exact PropFam.any_of_mem_fibre hd (homOfLE (Fin.zero_le (1 : Fin 2))) hx
  rw [← hs, ← ht]
  exact ⟨mono (Edge.mk' e), mono g⟩

/-- The value at a union of cubes in truth values of such a functor is that of the algebra. -/
theorem restriction_eq {G : Algebras n ⟶ Theories n}
    (hG : IsPointwiseChiralHomology PropFam.proj G) (A : (Algebras n) _⦋0⦌) :
    (cubeFamilies n).ι ≫ (homVertexEquiv _ _).symm (G.app _ A).1 =
      (homVertexEquiv _ _).symm A.1 := by
  obtain ⟨F₁, -, hF₁, he⟩ := hG A
  refine algebra_ext hF₁.2.1 (isSymMonFunctor_of_vertex A) (any_iff_of_equivalentOver he _ ?_)
  rw [hF₁.2.1.1]
  exact FrOp.proj_vertex _

/-- In truth values every such functor has at a framed manifold the truth value
"`A` and contains a cube". -/
theorem anyAt_iff {G : Algebras n ⟶ Theories n}
    (hG : IsPointwiseChiralHomology PropFam.proj G) (A : (Algebras n) _⦋0⦌)
    (M : FramedManifold n) :
    anyAt (G.app _ A) (Sum.inr M) ↔
      PropFam.val ((value n).app _ A) ∧ Nonempty (Emb1 (Sum.inl 1 : Piece n) (Sum.inr M)) := by
  obtain ⟨x, hx, hc⟩ := isChiralHomology_value hG A M
  rw [restriction_eq hG A,
    ← restriction_eq (isPointwiseChiralHomology_truthFunctor n) A, truthFunctor,
    functorWith_vertex, isChiralHomology_ofInvariant_iff] at hc
  have hv : PropFam.val x ↔ anyAt (G.app _ A) (Sum.inr M) :=
    Iff.of_eq (congrArg (fun c : ComposableArrows PropFam.{1} 0 => (c.obj 0).any) hx :)
  rw [← hv, hc.2]
  constructor
  · rintro ⟨k, ⟨e⟩, hk⟩
    obtain ⟨hA, ⟨ε⟩⟩ := hk.resolve_right id
    exact ⟨hA, ⟨e.comp ε⟩⟩
  · rintro ⟨hA, hM⟩
    exact ⟨1, hM, Or.inl ⟨hA, ⟨Emb1.id _⟩⟩⟩

/-- At Euclidean space such a functor has the algebra, at the empty manifold the unit. -/
theorem anyAt_lin_and_empty {G : Algebras n ⟶ Theories n}
    (hG : IsPointwiseChiralHomology PropFam.proj G) (A : (Algebras n) _⦋0⦌) :
    (anyAt (G.app _ A) (Sum.inr (FramedManifold.lin 1)) ↔ PropFam.val ((value n).app _ A)) ∧
      ¬ anyAt (G.app _ A) (Sum.inr (FramedManifold.empty n)) :=
  ⟨(anyAt_iff hG A _).trans (and_iff_left nonempty_emb1_cube_lin),
    fun h => not_nonempty_emb1_cube_empty ((anyAt_iff hG A _).1 h).2⟩

/-- In truth values the formula and the left adjoint of restriction agree: some functor is
both, and any functor of either kind has the values of any functor of the other. -/
theorem agrees_with_leftAdjoint (n : ℕ) :
    (∃ G : Algebras n ⟶ Theories n,
      IsFactorizationHomology PropFam.proj G ∧ IsPointwiseChiralHomology PropFam.proj G) ∧
    ∀ G G' : Algebras n ⟶ Theories n, IsFactorizationHomology PropFam.proj G →
      IsPointwiseChiralHomology PropFam.proj G' → ∀ (A : (Algebras n) _⦋0⦌) (M : FramedManifold n),
        (anyAt (G.app _ A) (Sum.inr M) ↔ anyAt (G'.app _ A) (Sum.inr M)) :=
  ⟨⟨truthFunctor n, CollarAlgebraSanity.isFactorizationHomology_truthFunctor,
      isPointwiseChiralHomology_truthFunctor n⟩, fun _ _ hG hG' A M =>
    (CollarAlgebraSanity.anyAt_iff_of_isFactorizationHomology hG A _).trans
      (anyAt_iff hG' A M).symm⟩

/-- The functor “`A`, or has a compact open part” is no such functor, although it restricts to
the identity: the circle would have a truth value that no union of cubes in it has. -/
theorem not_isPointwiseChiralHomology_compactOpen :
    ¬ IsPointwiseChiralHomology PropFam.proj
      (functorWith (fun Q : Piece 1 => HasCompactOpen Q) (fun _ _ e h => h.of_emb1 e)
        fun _ _ f hf j hj => FrOp.exists_index_of_isCoCartesianEdge_of_compactOpen f hf j hj) := by
  intro hG
  refine CollarAlgebraSanity.val_falseVertex (n := 1)
    ((anyAt_iff hG (falseVertex 1) FramedManifold.circle).1 ?_).1
  unfold anyAt
  rw [functorWith_vertex, FrOp.ofInvariant_app_vertex]
  exact ⟨(0 : Fin 1), Or.inr hasCompactOpen_circle⟩

/-- The functor constant at the functor of the algebra `True` is no such functor, although its
value is chiral homology with coefficients in its own restriction. -/
theorem not_isPointwiseChiralHomology_const_true (n : ℕ) :
    ¬ IsPointwiseChiralHomology PropFam.proj
      (SSet.const ((truthFunctor n).app _ (trueVertex n)) : Algebras n ⟶ Theories n) := fun hG => by
  refine CollarAlgebraSanity.val_falseVertex (n := n)
    (((anyAt_lin_and_empty hG (falseVertex n)).1).1 ?_)
  rw [InfinityCat.const_app_vertex]
  exact (CollarAlgebraSanity.anyAt_truthFunctor _ _).2 ⟨val_trueVertex, nonempty_emb1_cube_lin⟩

end FieldTheoryResults.DefectTriple.Sanity

end
