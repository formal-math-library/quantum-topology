/-
The algebra of a trivialised collar is the restriction of the module pair of the gluing.
-/
import Canon.FactorizationHomology.SurfaceExcision
import Canon.FactorizationHomology.IntervalAlgebra
import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.PreimageMonoidal
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveQCat

/-!
# Reparametrisation of a trivialised collar

Let `g` be a trivialisation of the collar of a function `f`, over the increasing bijection `ψ`
of the line onto `(-1, 1)`.  The preimage in the collar of a disc-like open subset `U` of the
line and the preimage in the surface of `ψ U` are the same open subset of the surface, and these
identifications are natural.  So a functor on surfaces takes the algebra of the collar to an
algebra that is equivalent over the nerve of pointed finite sets to the restriction of the
algebra of the gluing to the open interval.

## Main results

* `FactorizationHomology.Surface.exists_iso_restrict_restrict`
* `FactorizationHomology.Mfld2Op.areNaturallyEquivalentOver_preimage_collar`
-/

universe u

open CategoryTheory Simplicial Opposite Set InfinityCat MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.OperadicNerve.Fam

open scoped Topology

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- Morphisms with injective underlying maps, one for each index, make a morphism of families
with the same index set. -/
theorem isHom_diagonal {n : ℕ} {A B : Fin n → C} (a : ∀ i, A i ⟶ B i)
    (ha : ∀ i, Function.Injective (U.map (a i))) :
    IsHom (U := U) (hC := hC) (X := ⟨n, A⟩) (Y := ⟨n, B⟩)
      fun i => Sum.inr ⟨i, a i⟩ := by
  refine ⟨fun i j f h => ?_, fun i i' j f f' hii' h h' => ?_⟩
  · obtain ⟨rfl, hf⟩ := Sigma.mk.inj (Sum.inr.inj h)
    obtain rfl := eq_of_heq hf
    exact ha i
  · exact absurd ((congrArg Sigma.fst (Sum.inr.inj h)).trans
      (congrArg Sigma.fst (Sum.inr.inj h')).symm) hii'

end InfinityCat.OperadicNerve.Fam

namespace FactorizationHomology

namespace Surface

variable {s : Bool}

/-- An open subset of an open subset of a surface is, as a surface, the open subset of the
surface with the same points, compatibly with the inclusions. -/
theorem exists_iso_restrict_restrict (M : Surface.{u} s) (C W : TopologicalSpace.Opens M)
    (V : TopologicalSpace.Opens (M.restrict C))
    (h : Subtype.val '' (V : Set (M.restrict C)) = (W : Set M)) :
    ∃ a : (M.restrict C).restrict V ≅ M.restrict W,
      a.hom ≫ M.ofRestrict W = (M.restrict C).ofRestrict V ≫ M.ofRestrict C := by
  have he : ∀ x, Hom.toContinuousMap ((M.restrict C).ofRestrict V ≫ M.ofRestrict C) x =
      (x.1.1 : M) := fun x =>
    (congrArg (fun k : C((M.restrict C).restrict V, M) => k x)
      (Hom.toContinuousMap_comp ((M.restrict C).ofRestrict V) (M.ofRestrict C))).trans
      ((toContinuousMap_ofRestrict M C _).trans
        (congrArg Subtype.val (toContinuousMap_ofRestrict (M.restrict C) V x)))
  have hW : range (Hom.toContinuousMap (M.ofRestrict W)) = (W : Set M) := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ (toContinuousMap_ofRestrict M W y).symm ▸ y.2,
      fun hx => ⟨⟨x, hx⟩, toContinuousMap_ofRestrict M W ⟨x, hx⟩⟩⟩
  have hV : range (Hom.toContinuousMap ((M.restrict C).ofRestrict V ≫ M.ofRestrict C)) =
      (W : Set M) := by
    rw [← h]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.1, y.2, (he y).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, he _⟩
  obtain ⟨a, ha⟩ := exists_comp_eq_of_range_subset (M.ofRestrict W)
    ((M.restrict C).ofRestrict V ≫ M.ofRestrict C) (hV.trans hW.symm).subset
  obtain ⟨b, hb⟩ := exists_comp_eq_of_range_subset
    ((M.restrict C).ofRestrict V ≫ M.ofRestrict C) (M.ofRestrict W) (hW.trans hV.symm).subset
  have := mono_of_hom ((M.restrict C).ofRestrict V ≫ M.ofRestrict C)
  have := mono_of_hom (M.ofRestrict W)
  exact ⟨⟨a, b,
    by rw [← cancel_mono ((M.restrict C).ofRestrict V ≫ M.ofRestrict C), Category.assoc, hb, ha,
      Category.id_comp],
    by rw [← cancel_mono (M.ofRestrict W), Category.assoc, ha, hb, Category.id_comp]⟩, ha⟩

/-- The preimage of a morphism of families of disc-like open subsets has the same map of index
sets. -/
theorem index_preimageHom (M : Surface.{u} s) {J : Set ℝ} (p : C(M, ℝ)) (hp : ∀ x, p x ∈ J)
    {X Y : IntervalOp.Fam.{u} J} (φ : X ⟶ Y) (i : Fin X.card) :
    OperadicNerve.Fam.Hom.index (M.preimageHom p hp φ) i = φ.down.1 i := by
  change Sum.elim (fun _ => none) (fun r => some r.1) (M.preimageComponent p hp φ i) = _
  rcases hi : φ.down.1 i with _ | j
  · rw [M.preimageComponent_of_eq_none p hp φ hi]
    rfl
  · rw [M.preimageComponent_of_eq_some p hp φ hi]
    rfl

end Surface

namespace Mfld2Op

variable {s : Bool}

/-- In a collar on which the function `f` is `ψ ∘ p`, the preimages under `p` of families of
disc-like open subsets of the line are naturally isomorphic, by isomorphisms that keep the
indices, to the preimages under `f` of their images under `ψ`. -/
theorem exists_natIso_preimage_collar (M : Surface.{u} s) (f : C(M, ℝ))
    (hf : M.IsCollarGluing f) (ψ : ℝ ≃o Ioo (-1 : ℝ) 1) (p : C(M.collar hf, ℝ))
    (hψ : ∀ x : M.collar hf, f x.1 = ψ (p x)) :
    ∃ α : preimage.functor (M.collar hf) p (J := univ) (fun _ => mem_univ _) ≅
        IntervalOp.reparamFunctor.{u} ψ ⋙ preimage.functor M f hf.1,
      ∀ (X : IntervalOp.Fam.{u} univ) (i : Fin X.card),
        OperadicNerve.Fam.Hom.index (α.hom.app X) i = some i := by
  let S := fun X : IntervalOp.Fam.{u} univ => (M.collar hf).preimageFam p (fun _ => mem_univ _) X
  let T := fun X : IntervalOp.Fam.{u} univ =>
    M.preimageFam f hf.1 ((IntervalOp.reparamFunctor.{u} ψ).obj X)
  have himg : ∀ (X : IntervalOp.Fam.{u} univ) (i : Fin X.card),
      Subtype.val '' (((M.collar hf).preimageOpens p (fun _ => mem_univ _) (X.down.2 i) :
        TopologicalSpace.Opens (M.collar hf)) : Set (M.collar hf)) =
      (M.preimageOpens f hf.1 (((IntervalOp.reparamFunctor.{u} ψ).obj X).down.2 i) :
        Set M) := fun X i => by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨p y, hy, (hψ y).symm⟩
    · rintro ⟨t, ht, htx⟩
      have hx : f x ∈ Ioo (-1 : ℝ) 1 := htx ▸ (ψ t).2
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      have : ψ (p ⟨x, hx⟩) = ψ t := Subtype.ext ((hψ ⟨x, hx⟩).symm.trans htx.symm)
      exact (congrArg (fun r => r ∈ X.mem i) (ψ.injective this)).mpr ht
  choose a ha using fun X i => M.exists_iso_restrict_restrict _ _ _ (himg X i)
  let hom : ∀ X, S X ⟶ T X := fun X =>
    ⟨fun i => Sum.inr ⟨i, (a X i).hom⟩, OperadicNerve.Fam.isHom_diagonal
      (fun i => (a X i).hom)
      fun i => Surface.injective_forget_map _⟩
  let inv : ∀ X, T X ⟶ S X := fun X =>
    ⟨fun i => Sum.inr ⟨i, (a X i).inv⟩, OperadicNerve.Fam.isHom_diagonal
      (fun i => (a X i).inv)
      fun i => Surface.injective_forget_map _⟩
  refine ⟨NatIso.ofComponents (fun X => ⟨hom X, inv X, ?_, ?_⟩) fun {X Y} φ => ?_,
    fun X i => rfl⟩
  · exact Subtype.ext (funext fun i => congrArg Sum.inr
      (congrArg (Sigma.mk i) (a X i).hom_inv_id))
  · exact Subtype.ext (funext fun i => congrArg Sum.inr
      (congrArg (Sigma.mk i) (a X i).inv_hom_id))
  · refine Subtype.ext (funext fun i => ?_)
    change OperadicNerve.Fam.compComponent
        ((M.collar hf).preimageComponent p (fun _ => mem_univ _) φ i) (hom Y).1 =
      OperadicNerve.Fam.compComponent ((hom X).1 i)
        (fun j => M.preimageComponent f hf.1 ((IntervalOp.reparamFunctor.{u} ψ).map φ) j)
    dsimp only [hom, OperadicNerve.Fam.compComponent, Sum.elim_inr]
    rcases hi : φ.down.1 i with _ | j
    · rw [(M.collar hf).preimageComponent_of_eq_none p _ φ hi,
        M.preimageComponent_of_eq_none f hf.1 ((IntervalOp.reparamFunctor.{u} ψ).map φ)
          (i := i) hi]
      rfl
    · rw [(M.collar hf).preimageComponent_of_eq_some p _ φ hi,
        M.preimageComponent_of_eq_some f hf.1 ((IntervalOp.reparamFunctor.{u} ψ).map φ) (i := i)
          (j := j) hi]
      refine congrArg Sum.inr (congrArg (Sigma.mk j) ?_)
      have := Surface.mono_of_hom (M.ofRestrict (M.preimageOpens f hf.1
        (((IntervalOp.reparamFunctor.{u} ψ).obj Y).down.2 j)))
      rw [← cancel_mono (M.ofRestrict (M.preimageOpens f hf.1
        (((IntervalOp.reparamFunctor.{u} ψ).obj Y).down.2 j)))]
      refine (Category.assoc _ _ _).trans ?_
      exact (congrArg (fun k => (M.collar hf).homOfLE _ ≫ k) (ha Y j)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (fun k => k ≫ M.ofRestrict _)
          ((M.collar hf).homOfLE_ofRestrict _)).trans ((ha X i).symm.trans
            ((congrArg (fun k => (a X i).hom ≫ k) (M.homOfLE_ofRestrict _)).symm.trans
              (Category.assoc _ _ _).symm))))

/-- A functor on surfaces takes the preimages of intervals in a trivialised collar to an
algebra equivalent over the nerve of pointed finite sets to its values on the preimages, in
the surface, of the reparametrised intervals. -/
theorem areNaturallyEquivalentOver_preimage_collar {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    [SSet.InnerFibration q] {G : (Mfld2Op.{u} s).1 ⟶ V} (hG : G ≫ q = (Mfld2Op.{u} s).2) (M : Surface.{u} s)
    (f : C(M, ℝ)) (hf : M.IsCollarGluing f) (Y : Type u) [TopologicalSpace Y]
    (g : M.collar hf ≃ₜ Y × ℝ) (hg : M.IsCollarTrivialization f g) :
    ∃ φ : ℝ ≃o Ioo (-1 : ℝ) 1, AreNaturallyEquivalentOver q
      ((preimage (M.collar hf) univ (ContinuousMap.snd.comp (g : C(M.collar hf, Y × ℝ)))
        (fun _ => mem_univ _)).1.1 ≫ G)
      (IntervalOp.reparam φ ≫ (preimage M (Icc (-1) 1) f hf.1).1.1 ≫ G) := by
  obtain ⟨ψ, hψ⟩ := hg
  let p : C(M.collar hf, ℝ) := ContinuousMap.snd.comp (g : C(M.collar hf, Y × ℝ))
  obtain ⟨α, hα⟩ := exists_natIso_preimage_collar M f hf ψ p hψ
  have hidx : transformationFunctor α.hom ⋙ OperadicNerve.Fam.indexFunctor _ _ =
      CategoryTheory.Prod.snd (Fin 2) (IntervalOp.Fam.{u} univ) ⋙
        IntervalOp.Fam.index.{u} univ := by
    refine Functor.hext ?_ ?_
    · rintro ⟨i, X⟩
      fin_cases i <;> rfl
    · rintro ⟨i, X⟩ ⟨i', X'⟩ ⟨l, φ⟩
      fin_cases i <;> fin_cases i'
      · refine heq_of_eq ?_
        change OperadicNerve.Fam.Hom.index
          (𝟙 _ ≫ (M.collar hf).preimageHom p (fun _ => mem_univ _) φ) = φ.down.1
        rw [Category.id_comp]
        exact funext fun k => Surface.index_preimageHom _ _ _ φ k
      · refine heq_of_eq (funext fun k => ?_)
        change OperadicNerve.Fam.Hom.index (α.hom.app X ≫
          M.preimageHom f hf.1 ((IntervalOp.reparamFunctor.{u} ψ).map φ)) k = φ.down.1 k
        refine (OperadicNerve.Fam.Hom.index_comp _ _ k).trans ?_
        refine (congrArg (fun o => Option.bind o _) (hα X k)).trans ?_
        exact Surface.index_preimageHom M f hf.1 ((IntervalOp.reparamFunctor.{u} ψ).map φ) k
      · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom l) (by decide)
      · refine heq_of_eq ?_
        change OperadicNerve.Fam.Hom.index (𝟙 _ ≫
          M.preimageHom f hf.1 ((IntervalOp.reparamFunctor.{u} ψ).map φ)) = φ.down.1
        rw [Category.id_comp]
        exact funext fun k => Surface.index_preimageHom _ _ _ _ k
  refine ⟨ψ, areNaturallyEquivalentOver_of_transformation
    (nerveHomotopy α.hom ≫ Mfld2Op.ofNerve s ≫ G) ?_ ?_ ?_ ?_⟩
  · exact congrArg (fun t => t ≫ Mfld2Op.ofNerve s ≫ G) (ι₀_nerveHomotopy α.hom)
  · exact congrArg (fun t => t ≫ Mfld2Op.ofNerve s ≫ G) (ι₁_nerveHomotopy α.hom)
  · refine (congrArg (fun t => nerveHomotopy α.hom ≫ Mfld2Op.ofNerve s ≫ t) hG).trans ?_
    refine Eq.trans ?_ (congrArg (fun t => fst _ Δ[1] ≫ t)
      ((congrArg (fun t => (preimage (M.collar hf) univ p (fun _ => mem_univ _)).1.1 ≫ t) hG).trans
        (preimage (M.collar hf) univ p (fun _ => mem_univ _)).1.2.1.1)).symm
    ext d x
    refine (Mfld2Op.proj_ofNerve s d _).trans ?_
    exact congrArg (fun F => ((SimplexCategory.toCat.map
      (SSet.stdSimplex.objEquiv x.2)).toFunctor.prod'
        (show ComposableArrows (IntervalOp.Fam.{u} univ) d.unop.len from x.1)) ⋙ F) hidx
  · intro k
    exact isInvertibleEdge_of_edge_eq
      (f := (SSet.Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫
        nerveHomotopy α.hom))).map (Mfld2Op.ofNerve s ≫ G)) rfl
      (((isInvertibleTransformation_nerveHomotopy_iff α.hom).2
        (fun X => inferInstance) k).map _)

end Mfld2Op

end FactorizationHomology
