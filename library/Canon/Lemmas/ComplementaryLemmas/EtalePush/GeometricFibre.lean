import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-!
# Geometric fibres of finite morphisms

Let `q : Y ⟶ X` be finite. The liftings of a geometric point of `X` to `Y` are the points of its
fibre (`ComplementaryLemmas.liftingEquiv`). If `q` is flat, they have multiplicities, whose sums are the
ranks of the open and closed parts of the base changes of `q`
(`ComplementaryLemmas.exists_multiplicity`).
-/

universe u

open CategoryTheory Limits

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace ComplementaryLemmas

open AlgebraicGeometry AlgebraicGeometry.Scheme

/-- Every point of a scheme is the image of a geometric point. -/
lemma exists_geometricPoint {Z : Scheme.{u}} (z : Z) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (w : Spec (.of Ω) ⟶ Z), w default = z := by
  refine ⟨AlgebraicClosure (Z.residueField z), inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom (algebraMap (Z.residueField z) _)) ≫ Z.fromSpecResidueField z, ?_⟩
  rw [Scheme.Hom.comp_apply, fromSpecResidueField_apply]

/-- An open and closed subscheme is finite over the scheme. -/
lemma isFinite_opens_ι {Z : Scheme.{u}} (U : Z.Opens) (hU : IsClosed (U : Set Z)) :
    IsFinite U.ι := by
  have : IsClosedImmersion U.ι := .of_isPreimmersion _ (by rwa [Opens.range_ι])
  infer_instance

/-- The rank of an open and closed part of `V ×_X Y` over `V` is locally constant. -/
lemma isLocallyConstant_finrank_opens {X Y V : Scheme.{u}} {q : Y ⟶ X} [IsFinite q] [Flat q]
    [LocallyOfFinitePresentation q] {p : V ⟶ X} (U : (pullback p q).Opens)
    (hU : IsClosed (U : Set ↥(pullback p q))) :
    IsLocallyConstant (U.ι ≫ pullback.fst p q).finrank :=
  have := isFinite_opens_ι U hU
  Scheme.Hom.isLocallyConstant_finrank _

section

variable {X Y V W : Scheme.{u}} {q : Y ⟶ X} {p : V ⟶ X} {p' : W ⟶ X} {f : V ⟶ W}
  (hf : f ≫ p' = p) {g : pullback p q ⟶ pullback p' q}
  (h : g ≫ pullback.fst p' q = pullback.fst p q ≫ f)
  (h' : g ≫ pullback.snd p' q = pullback.snd p q)

include hf h h'

/-- For a map `V ⟶ W` over `X`, `V ×_X Y` is the pull-back of `W ×_X Y`. -/
lemma isPullback_fst_fst : IsPullback g (pullback.fst p q) (pullback.fst p' q) f := by
  refine .of_right (h₁₂ := pullback.snd p' q) (h₂₂ := p') (v₁₃ := q) ?_ h
    (IsPullback.of_hasPullback p' q).flip
  rw [h', hf]
  exact (IsPullback.of_hasPullback p q).flip

/-- The ranks of open and closed parts do not change under base change. -/
lemma finrank_preimage [IsFinite q] [Flat q] (U : (pullback p' q).Opens)
    (hU : IsClosed (U : Set ↥(pullback p' q))) (v : V) :
    ((g ⁻¹ᵁ U).ι ≫ pullback.fst p q).finrank v = (U.ι ≫ pullback.fst p' q).finrank (f v) := by
  have := isFinite_opens_ι U hU
  exact Scheme.Hom.finrank_of_isPullback (g ∣_ U) _ _ _
    ((isPullback_morphismRestrict g U).paste_vert (isPullback_fst_fst hf h h')) v

end

/-- The rank of a finite disjoint union of finite flat morphisms is the sum of the ranks. -/
theorem finrank_sigmaDesc {R : CommRingCat.{u}} {ι : Type u} [Finite ι] {B : ι → Scheme.{u}}
    (g : ∀ i, B i ⟶ Spec R) [∀ i, IsFinite (g i)] [∀ i, Flat (g i)] (x : Spec R) :
    (Sigma.desc g).finrank x = ∑ᶠ i, (g i).finrank x := by
  have (i : ι) : IsAffine (B i) := isAffine_of_isAffineHom (g i)
  let φ (i : ι) : R ⟶ Γ(B i, ⊤) := Spec.preimage ((B i).isoSpec.inv ≫ g i)
  have hφ (i : ι) : (B i).isoSpec.hom ≫ Spec.map (φ i) = g i := by
    rw [Spec.map_preimage, Iso.hom_inv_id_assoc]
  let _ (i : ι) : Algebra R Γ(B i, ⊤) := (φ i).hom.toAlgebra
  have h1 (i : ι) : IsFinite (Spec.map (φ i)) := by
    rw [Spec.map_preimage]
    infer_instance
  have h2 (i : ι) : Flat (Spec.map (φ i)) := by
    rw [Spec.map_preimage]
    infer_instance
  have h3 (i : ι) : Module.Finite R Γ(B i, ⊤) := (IsFinite.SpecMap_iff _).1 (h1 i)
  have h4 (i : ι) : Module.Flat R Γ(B i, ⊤) := Flat.SpecMap_iff.1 (h2 i)
  have h5 (i : ι) : (g i).finrank x = Module.rankAtStalk Γ(B i, ⊤) x := by
    rw [← hφ, Scheme.Hom.finrank_comp_left_of_isIso]
    exact Scheme.Hom.finrank_SpecMap_algebraMap R Γ(B i, ⊤) x
  have h6 : Sigma.desc g = (Sigma.mapIso fun i ↦ (B i).isoSpec).hom ≫
      sigmaSpec (fun i ↦ Γ(B i, ⊤)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (∀ i, Γ(B i, ⊤)))) := by
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    rw [Sigma.ι_desc, Sigma.ι_mapIso_hom_assoc, ι_sigmaSpec_assoc, ← Spec.map_comp]
    exact (hφ i).symm
  have : Module.Flat R (∀ i, Γ(B i, ⊤)) := by
    cases nonempty_fintype ι
    classical
    exact .of_linearEquiv (DirectSum.linearEquivFunOnFintype R ι fun i ↦ Γ(B i, ⊤)).symm
  have h7 : Flat (Spec.map (CommRingCat.ofHom (algebraMap R (∀ i, Γ(B i, ⊤))))) := by
    exact Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 this)
  have h8 : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R (∀ i, Γ(B i, ⊤))))) := by
    exact (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)
  rw [h6, Scheme.Hom.finrank_comp_left_of_isIso, Scheme.Hom.finrank_comp_left_of_isIso]
  refine (Scheme.Hom.finrank_SpecMap_algebraMap R (∀ i, Γ(B i, ⊤)) x).trans ?_
  rw [Module.rankAtStalk_pi]
  exact finsum_congr fun i ↦ (h5 i).symm

variable {X Y : Scheme.{u}} (q : Y ⟶ X) [IsFinite q] {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (x : Spec (.of Ω) ⟶ X)

/-- The geometric fibre of a finite morphism is a finite discrete scheme. -/
instance isArtinianScheme_pullback : IsArtinianScheme (pullback x q) where
  __ := IsLocallyArtinian.of_locallyQuasiFinite (pullback.fst x q)
  __ : CompactSpace ↥(pullback x q) := by
    have : IsAffine (pullback x q) := isAffine_of_isAffineHom (pullback.fst x q)
    infer_instance

/-- The liftings of a geometric point along a finite morphism are the points of the geometric
fibre. -/
def liftingEquiv : {y : Spec (.of Ω) ⟶ Y // y ≫ q = x} ≃ (pullback x q : Scheme) where
  toFun y := pullback.lift (𝟙 _) y.1 ((Category.id_comp _).trans y.2.symm) default
  invFun p := ⟨pointOfClosedPoint (pullback.fst x q) p (isClosed_discrete _) ≫ pullback.snd x q, by
    rw [Category.assoc, ← pullback.condition, pointOfClosedPoint_comp_assoc]⟩
  left_inv y := by
    refine Subtype.ext ((congrArg (· ≫ pullback.snd x q) ?_).trans (pullback.lift_snd (𝟙 _) y.1
      ((Category.id_comp _).trans y.2.symm)))
    refine ext_of_apply_closedPoint_eq (pullback.fst x q) (pointOfClosedPoint_comp _ _ _)
      (pullback.lift_fst _ _ _) ((pointOfClosedPoint_apply _ _ _ _).trans ?_)
    exact congrArg _ (Subsingleton.elim _ _)
  right_inv p := by
    refine Eq.trans ?_ (pointOfClosedPoint_apply (pullback.fst x q) p (isClosed_discrete _) default)
    refine congrArg (fun k : Spec (.of Ω) ⟶ pullback x q ↦ k default) ?_
    refine pullback.hom_ext ?_ (pullback.lift_snd _ _ _)
    exact (pullback.lift_fst _ _ _).trans (pointOfClosedPoint_comp _ _ _).symm

instance finite_lifting : Finite {y : Spec (.of Ω) ⟶ Y // y ≫ q = x} :=
  .of_equiv _ (liftingEquiv q x).symm

variable {q} in
/-- A geometric point of `V` lifts to every point of `V ×_X Y` over its image. -/
lemma exists_lift_apply_eq {V : Scheme.{u}} {p : V ⟶ X} (v : Spec (.of Ω) ⟶ V)
    (z : ↥(pullback p q)) (hz : pullback.fst p q z = v default) :
    ∃ (y : Spec (.of Ω) ⟶ Y) (h : v ≫ p = y ≫ q), pullback.lift v y h default = z := by
  obtain ⟨a, -, ha⟩ := Pullback.exists_preimage_pullback (f := v) (g := pullback.fst p q) default z
    hz.symm
  obtain ⟨c, rfl, rfl⟩ : ∃ c : Spec (.of Ω) ⟶ pullback p q,
      c ≫ pullback.fst p q = v ∧ c default = z := by
    refine ⟨pointOfClosedPoint (pullback.fst v _) a (isClosed_discrete _) ≫ pullback.snd _ _, ?_,
      (congrArg (pullback.snd v _) (pointOfClosedPoint_apply _ _ _ _)).trans ha⟩
    rw [Category.assoc, ← pullback.condition, pointOfClosedPoint_comp_assoc]
  refine ⟨c ≫ pullback.snd p q, by simp only [Category.assoc, pullback.condition], ?_⟩
  exact congrArg (fun k : Spec (.of Ω) ⟶ pullback p q ↦ k default)
    (pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))

/-- The rank of a finite flat morphism with discrete source, on an open part, is the sum of the
ranks at its points. -/
lemma finrank_opens_ι {R : CommRingCat.{u}} {Z : Scheme.{u}} (f : Z ⟶ Spec R) [IsFinite f] [Flat f]
    [Finite Z] [DiscreteTopology Z] (U : Z.Opens) (x : Spec R) :
    (U.ι ≫ f).finrank x =
      ∑ᶠ z : U, (Opens.ι (⟨{z.1}, isOpen_discrete _⟩ : Z.Opens) ≫ f).finrank x := by
  let W (z : U) : Z.Opens := ⟨{z.1}, isOpen_discrete _⟩
  have hW (z : U) : W z ≤ U := Set.singleton_subset_iff.2 z.2
  have h (V : Z.Opens) : IsFinite V.ι := isFinite_opens_ι V (isClosed_discrete _)
  have h1 : IsOpenImmersion (Sigma.desc fun z : U ↦ Z.homOfLE (hW z)) := by
    refine isOpenImmersion_sigmaDesc _ _ fun z z' hz ↦ Set.disjoint_left.2 ?_
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    refine hz (Subtype.ext ?_)
    exact (a.2.symm.trans (Scheme.homOfLE_apply _ a).symm).trans
      ((congrArg Subtype.val hb).symm.trans ((Scheme.homOfLE_apply _ b).trans b.2))
  have h2 : Surjective (Sigma.desc fun z : U ↦ Z.homOfLE (hW z)) :=
    Surjective.sigmaDesc_of_union_range_eq_univ (Set.eq_univ_of_forall fun z ↦
      Set.mem_iUnion.2 ⟨z, ⟨⟨z.1, rfl⟩, Subtype.ext (Scheme.homOfLE_apply _ _)⟩⟩)
  have h3 : IsIso (Sigma.desc fun z : U ↦ Z.homOfLE (hW z)) :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ (top_unique fun z _ ↦ h2.surj z)
  rw [← Scheme.Hom.finrank_comp_left_of_isIso (Sigma.desc fun z : U ↦ Z.homOfLE (hW z)),
    ← finrank_sigmaDesc]
  refine congrArg (fun k ↦ Scheme.Hom.finrank k x) (Sigma.hom_ext _ _ fun z ↦ ?_)
  rw [Sigma.ι_desc_assoc, Sigma.ι_desc, Scheme.homOfLE_ι_assoc]

open scoped Classical in
/-- The points of a geometric fibre of a finite flat morphism `q : Y ⟶ X` have multiplicities such
that the rank of an open and closed part of `V ×_X Y` over `V` is the sum of the multiplicities of
its geometric points. -/
theorem exists_multiplicity {X Y : Scheme.{u}} (q : Y ⟶ X) [IsFinite q] [Flat q] {Ω : Type u}
    [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X)
    [Fintype {y : Spec (.of Ω) ⟶ Y // y ≫ q = x}] :
    ∃ m : {y : Spec (.of Ω) ⟶ Y // y ≫ q = x} → ℕ, ∀ {V : Scheme.{u}} {p : V ⟶ X}
      (v : Spec (.of Ω) ⟶ V) (h : v ≫ p = x) (U : (pullback p q).Opens),
        IsClosed (U : Set ↥(pullback p q)) → (U.ι ≫ pullback.fst p q).finrank (v default) =
          ∑ y with pullback.lift v y.1 (h.trans y.2.symm) default ∈ U, m y := by
  refine ⟨fun y ↦ (Opens.ι (⟨{liftingEquiv q x y}, isOpen_discrete _⟩ :
    (pullback x q).Opens) ≫ pullback.fst x q).finrank default, fun {V p} v h U hU ↦ ?_⟩
  let g : pullback x q ⟶ pullback p q :=
    pullback.lift (pullback.fst x q ≫ v) (pullback.snd x q) (by
      rw [Category.assoc, h, pullback.condition])
  rw [← finrank_preimage h (g := g) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) U hU,
    finrank_opens_ι]
  have h1 (y : {y : Spec (.of Ω) ⟶ Y // y ≫ q = x}) :
      pullback.lift v y.1 (h.trans y.2.symm) default ∈ U ↔ liftingEquiv q x y ∈ g ⁻¹ᵁ U := by
    have h2 : pullback.lift v y.1 (h.trans y.2.symm) =
        pullback.lift (𝟙 _) y.1 ((Category.id_comp _).trans y.2.symm) ≫ g := by
      refine pullback.hom_ext ?_ ?_
      · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
          Category.id_comp]
      · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]
    rw [h2]
    rfl
  rw [Finset.sum_subtype _ fun y ↦ (Finset.mem_filter_univ y).trans (h1 y),
    ← finsum_eq_sum_of_fintype]
  exact (finsum_comp_equiv ((liftingEquiv q x).subtypeEquiv fun _ ↦ Iff.rfl)).symm

end ComplementaryLemmas
