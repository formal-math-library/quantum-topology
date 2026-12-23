import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.FibreProductArtin
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Proofs.PathsAffine
import Canon.Lemmas.DerivedGeometry.BaseChange.AffineSlices
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.LocallyAffine
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.QuotientCovering
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.QuotientProjection
import Canon.Lemmas.InfinityCat.LeftClasses.Cells

/-!
# The diagonal of a quotient stack

Let `Z` be the quotient of a prestack `X` with affine diagonal by an affine group.  Then the
projection is affine and the slices of `Z` under the images of points of `X` are affine over `Z`.
So the paths of `Z` are affine over every pair of points whose second one comes from `X`.  As
every pair has an étale covering with this property and affineness is étale local, `Z` has affine
diagonal.

## Main results

* `DerivedGeometry.isAffineMorphism_forget_app`: affine slices along an affine map.
* `DerivedGeometry.exists_isStronglyInitial_underObjects_ends`: paths over a pair.
* `DerivedGeometry.IsQuotientStack.hasAffineDiagonal`: quotients have affine diagonal.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

/-- The slice under the image of a vertex along an affine map of left fibrations is affine if the
slice under that vertex is. -/
theorem isAffineMorphism_forget_app {B : SSet.{u}} [Quasicategory B] {X Z : Over B}
    (hX : leftFibrations X.hom) (hZ : leftFibrations Z.hom) (f : X ⟶ Z)
    (hf : IsAffineMorphism f.left) (c : X.left _⦋0⦌)
    (hc : IsAffineMorphism (altSlice.forget (SSet.const c : Δ[0] ⟶ X.left))) :
    IsAffineMorphism (altSlice.forget (SSet.const (f.left.app _ c) : Δ[0] ⟶ Z.left)) := by
  have := quasicategory_of_leftFibrations hX
  have := quasicategory_of_leftFibrations hZ
  let σ := altSlice.forget (SSet.const c : Δ[0] ⟶ X.left)
  let τ := altSlice.forget (SSet.const (f.left.app _ c) : Δ[0] ⟶ Z.left)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  obtain ⟨s, hs, hsc⟩ := exists_slice_vertex c
  obtain ⟨t, ht, htc⟩ := exists_slice_vertex (f.left.app _ c)
  obtain ⟨φ, hφ, hφs⟩ := leftFibrations.exists_map_of_isStronglyInitial hτ (σ ≫ f.left) hs t
    (htc.trans (congrArg (f.left.app _) hsc).symm)
  have hφe : InfinityCat.IsEquivalence φ := leftFibrations.isEquivalence_of_isStronglyInitial
    (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hσ hX)
    (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hτ hZ) φ
    (by rw [reassoc_of% hφ, Over.w f]) hs (hφs.symm ▸ ht)
  refine isAffineMorphism_iff_forall_underObjects.2 fun z ↦ ?_
  obtain ⟨v, hv, hvz⟩ := exists_slice_vertex z
  let π := altSlice.forget (SSet.const z : Δ[0] ⟶ Z.left)
  have hπ : leftFibrations π := altSlice.leftFibrations_forget _
  rw [← hvz, ← exists_isStronglyInitial_pullback_iff hπ hv]
  obtain ⟨w, hw⟩ := (hc.comp hf).exists_isStronglyInitial_pullback hπ hv
  let Ψ : pullback π (σ ≫ f.left) ⟶ pullback π τ :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ φ) (by
      rw [Category.assoc, hφ, pullback.condition])
  have sq : IsPullback Ψ (pullback.snd π (σ ≫ f.left)) (pullback.snd π τ) φ := by
    refine IsPullback.of_right (h₁₂ := pullback.fst π τ) (h₂₂ := τ) (v₁₃ := π) ?_
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback π τ)
    rw [pullback.lift_fst, hφ]
    exact IsPullback.of_hasPullback π (σ ≫ f.left)
  obtain ⟨-, -, G, -, hG⟩ := id hφe
  exact ⟨_, ((leftFibrations.isCoCartesianFibration (MorphismProperty.pullback_snd
    (P := leftHornInclusions.{u}.rlp) π τ hπ)).exists_isEquivalence_lift_of_isPullback sq hφe
      hG.symm).1.isStronglyInitial_app hw⟩

/-- **Paths over a pair of points** form an affine if the slice under the second point is affine,
when the base has pushouts and coproducts. -/
theorem exists_isStronglyInitial_underObjects_ends {B Y : SSet.{u}} [Quasicategory B]
    (hpush : HasColimitsOfShape (pushout intervalZero.{u} intervalZero.{u}) B)
    (hS : ∀ s a : B _⦋0⦌, ∃ w : (pullback (altSlice.forget (SSet.const s : Δ[0] ⟶ B))
      (altSlice.forget (SSet.const a : Δ[0] ⟶ B))) _⦋0⦌, IsStronglyInitial w)
    {q : Y ⟶ B} (hq : leftFibrations q) (v : (pullback q q : SSet.{u}) _⦋0⦌)
    (hv : IsAffineMorphism
      (altSlice.forget (SSet.const ((pullback.snd q q).app _ v) : Δ[0] ⟶ Y))) :
    ∃ c : (underObjects (VerticalPath.ends q) v) _⦋0⦌, IsStronglyInitial c := by
  have := quasicategory_of_leftFibrations hq
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hq)
  let y₁ := (pullback.fst q q).app _ v
  let y₂ := (pullback.snd q q).app _ v
  let σ₁ := altSlice.forget (SSet.const y₁ : Δ[0] ⟶ Y)
  let σ₂ := altSlice.forget (SSet.const y₂ : Δ[0] ⟶ Y)
  have hσ₁ : leftFibrations σ₁ := altSlice.leftFibrations_forget _
  have hσ₂ : leftFibrations σ₂ := altSlice.leftFibrations_forget _
  have h₁q := MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hσ₁ hq
  have h₂q := MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hσ₂ hq
  obtain ⟨s₁, hs₁, e₁⟩ := exists_slice_vertex y₁
  obtain ⟨s₂, hs₂, e₂⟩ := exists_slice_vertex y₂
  obtain ⟨a₁, ha₁, d₁⟩ := exists_slice_vertex (q.app _ y₁)
  obtain ⟨a₂, ha₂, d₂⟩ := exists_slice_vertex (q.app _ y₂)
  let m : pullback (σ₁ ≫ q) (σ₂ ≫ q) ⟶ pullback q q :=
    pullback.map _ _ _ _ σ₁ σ₂ (𝟙 B) (Category.comp_id _) (Category.comp_id _)
  have hm : leftFibrations m := MorphismProperty.pullbackMap (P := leftHornInclusions.{u}.rlp)
    (f := σ₁ ≫ q) (g := σ₂ ≫ q) (f' := q) (g' := q) hσ₁ hσ₂ rfl rfl
  have hM := leftFibrations.fst_comp_pullback h₁q h₂q
  have := quasicategory_of_leftFibrations hM
  -- the pairs of arrows out of the two points over one algebra
  obtain ⟨w, hw⟩ := hS (q.app _ y₁) (q.app _ y₂)
  obtain ⟨r, hr, -⟩ := leftFibrations.exists_isStronglyInitial_pullback
    (altSlice.leftFibrations_forget _) (altSlice.leftFibrations_forget _) h₁q h₂q ha₁ ha₂ hs₁ hs₂
    ((congrArg (q.app _) e₁).trans d₁.symm) ((congrArg (q.app _) e₂).trans d₂.symm) hw
  -- with a path, they are those over one point
  have hΔ : VerticalPath.refl q ≫ VerticalPath.ends q = pullback.diagonal q := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, VerticalPath.ends_fst, VerticalPath.refl_source, pullback.diagonal_fst]
    · rw [Category.assoc, VerticalPath.ends_snd, VerticalPath.refl_target, pullback.diagonal_snd]
  let e : pullback (pullback.snd m (VerticalPath.ends q)) (VerticalPath.refl q) ≅ pullback σ₁ σ₂ :=
    pullbackLeftPullbackSndIso m (VerticalPath.ends q) (VerticalPath.refl q) ≪≫
      pullback.congrHom rfl hΔ ≪≫ (pullback_map_diagonal_isPullback σ₁ σ₂ q).flip.isoPullback.symm
  have hP : ∃ p : (pullback m (VerticalPath.ends q) : SSet.{u}) _⦋0⦌, IsStronglyInitial p :=
    (exists_isStronglyInitial_iff_of_isEquivalence
      (isEquivalence_pullback_fst_of_section hq.rlp_monomorphisms_source
        (VerticalPath.refl_source q)
        (MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) m (VerticalPath.ends q)
          hm))).1
      ((exists_isStronglyInitial_iff_of_iso e).2
        (hv.exists_isStronglyInitial_pullback hσ₁ hs₁))
  have hG : IsAffineMorphism (pullback.fst m (VerticalPath.ends q)) :=
    isAffineMorphism_of_isStronglyInitial hpush _ hM
      (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _
        (MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) m (VerticalPath.ends q)
          hq.leftFibrations_ends) hM) hP ⟨r, hr⟩
  obtain ⟨u, hu₁, hu₂⟩ := LeftClass.exists_pullback_vertex (f := σ₁ ≫ q) (g := σ₂ ≫ q) s₁ s₂
    ((congrArg (q.app _) e₁).trans ((ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := q) (g := q)) _) v).trans
        (congrArg (q.app _) e₂).symm))
  have hmu : m.app _ u = v := by
    refine LeftClass.pullback_vertex_ext ?_ ?_
    · change (m ≫ pullback.fst q q).app _ u = y₁
      rw [pullback.lift_fst, NatTrans.comp_app_apply, hu₁]
      exact e₁
    · change (m ≫ pullback.snd q q).app _ u = y₂
      rw [pullback.lift_snd, NatTrans.comp_app_apply, hu₂]
      exact e₂
  rw [← hmu]
  exact (exists_isStronglyInitial_underObjects_iff_of_isPullback
    (IsPullback.of_hasPullback m (VerticalPath.ends q)).flip hm u).1
      (isAffineMorphism_iff_forall_underObjects.1 hG u)

variable {k : Type u} [Field k] [CharZero k]

/-- **Quotient stacks have affine diagonal.**  The quotient of a prestack with affine diagonal by
an affine group has affine diagonal, given that the trivial torsor has affine slice and effective
étale descent of affines. -/
theorem IsQuotientStack.hasAffineDiagonal {H : Type u} [CommRing H] [HopfAlgebra k H]
    {X Z : Prestack k} {q : X ⟶ Z} (hq : IsQuotientStack k H q)
    (hBG : ∀ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η →
      IsAffineMorphism (altSlice.forget
        (SSet.const (η.left.app _ (trivialTorsor k H)) : Δ[0] ⟶ BG.obj.left)))
    (hdesc : ∀ {T L : SSet.{u + 1}} (p : T ⟶ L) (r : L ⟶ animatedAlgebras k),
      leftFibrations p → leftFibrations r → IsDerivedStack (Over.mk (p ≫ r)) →
      ∀ (l₀ b : L _⦋0⦌) (e : SSet.Edge l₀ b), IsStronglyInitial l₀ →
        r.app _ e.edge ∈ etaleCoverings k →
        (∃ u : (pullback (altSlice.forget (SSet.const b : Δ[0] ⟶ L)) p : SSet.{u + 1}) _⦋0⦌,
          IsStronglyInitial u) →
        ∃ t : T _⦋0⦌, IsStronglyInitial t)
    (hX : HasAffineDiagonal X.proj) : HasAffineDiagonal Z.proj := by
  have := animatedAlgebras.quasicategory k
  have hT := isEquivalence_toAnimated (k := k)
  have hZs : IsDerivedStack Z.obj := hq.1
  let p := Z.obj.hom
  have hp : leftFibrations p := Z.property
  have := quasicategory_of_leftFibrations hp
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hp)
  -- slices under the images of points of the atlas
  have hslice : ∀ c : X.points _⦋0⦌, IsAffineMorphism
      (altSlice.forget (SSet.const (q.hom.left.app _ c) : Δ[0] ⟶ Z.obj.left)) := fun c =>
    isAffineMorphism_forget_app X.property hp q.hom (hq.isAffineMorphism hBG) c
      (Prestack.isAffineMorphism_forget_points hT hX c)
  -- the stacks of pairs and of paths
  let D : Over (animatedAlgebras k : SSet.{u + 1}) := Over.mk (pullback.snd p p ≫ p)
  have hD : IsDerivedStack D := isDerivedStack_pairs hZs
  have hpaths : IsDerivedStack (Over.mk (VerticalPath.ends p ≫ D.hom)) := isDerivedStack_paths hZs
  have hends : IsAffineMorphism (VerticalPath.ends p) := by
    refine isAffineMorphism_of_locally hT hdesc hD (VerticalPath.ends p) hp.leftFibrations_ends
      hpaths fun z => ?_
    obtain ⟨c, e₂, he⟩ := hq.exists_covering_point hT ((pullback.snd p p).app _ z)
    obtain ⟨z₁, e₁, -, hd⟩ := leftFibrations.exists_edge_lift hp ((pullback.fst p p).app _ z)
      ((e₂.map p).ofEq (ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := p) (g := p)) _) z).symm rfl)
    obtain ⟨z', h₁, h₂⟩ := LeftClass.exists_pullback_vertex (f := p) (g := p) z₁
      ((Prestack.Hom.points q).app _ c) (by
        rw [← e₁.tgt_eq, ← e₂.tgt_eq, δ_naturality_apply, δ_naturality_apply, hd]
        rfl)
    let E := yonedaEquiv (pullback.lift (yonedaEquiv.symm e₁.edge) (yonedaEquiv.symm e₂.edge)
      (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hd]; rfl) : Δ[1] ⟶ pullback p p)
    have hE₁ : (pullback.fst p p).app _ E = e₁.edge := by
      rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
    have hE₂ : (pullback.snd p p).app _ E = e₂.edge := by
      rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
    refine ⟨z', Edge.mk E ?_ ?_, ?_, exists_isStronglyInitial_underObjects_ends
      (animatedAlgebras.hasPushouts k)
      (exists_isStronglyInitial_slices_animatedAlgebras hT) hp z' ?_⟩
    · refine LeftClass.pullback_vertex_ext ?_ ?_
      · exact (δ_naturality_apply _ _ _).trans ((congrArg _ hE₁).trans e₁.src_eq)
      · exact (δ_naturality_apply _ _ _).trans ((congrArg _ hE₂).trans e₂.src_eq)
    · refine LeftClass.pullback_vertex_ext ?_ ?_
      · exact ((δ_naturality_apply _ _ _).trans
          ((congrArg _ hE₁).trans e₁.tgt_eq)).trans h₁.symm
      · exact ((δ_naturality_apply _ _ _).trans
          ((congrArg _ hE₂).trans e₂.tgt_eq)).trans h₂.symm
    · change p.app _ ((pullback.snd p p).app _ E) ∈ _
      rw [hE₂]
      exact he
    · rw [h₂]
      exact hslice c
  exact hasAffineDiagonal_of_isAffineMorphism_ends hp hends

end DerivedGeometry

end
