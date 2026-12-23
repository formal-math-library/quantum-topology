import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Lemmas.CobordismLow.Equivariant.ExtendedRetraction
import Canon.Lemmas.CobordismLow.Equivariant.FibreLiftEquivalence
import Canon.Lemmas.HigherCat.ExtendedSingular
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Gluing
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.SmallSimplices

/-!
# Small simplices on extended simplices

For two open sets covering a space, the simplices on extended simplices with image in one of them
model all simplices.  Restriction to the standard simplices is a trivial fibration on each open
set, and the statement for the standard simplices is the small simplices theorem.

## Main results

* `CobordismLow.isWeakEquivalence_restrictSub`: restriction to standard simplices inside a subset.
* `CobordismLow.isWeakEquivalence_toSing`: restriction to standard simplices on the whole space.
* `CobordismLow.isWeakEquivalence_extSub_sup_ι`: the small simplices of an open cover by two sets.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Set

namespace CobordismLow

variable {X : Type} [TopologicalSpace X]

/-- The simplices on extended simplices of a space, as a simplicial set. -/
abbrev extComplex (X : Type) [TopologicalSpace X] : SSet.{0} :=
  ContinuousMap.yonedaPresheaf extSimplexTop X

/-- The simplices on extended simplices with image in `W`. -/
def extSub (W : Set X) : (extComplex X).Subcomplex where
  obj c := {σ | ∀ s : ExtSimplex c.unop.len, (show C(ExtSimplex c.unop.len, X) from σ) s ∈ W}
  map _ _ hσ _ := hσ _

/-- The simplices inside an intersection are those inside both sets. -/
theorem extSub_inter (U V : Set X) : extSub (U ∩ V) = extSub U ⊓ extSub V := by
  ext c σ
  exact forall_and

/-- The singular simplices with image in `W`. -/
noncomputable def topSub (W : Set X) : (TopCat.toSSet.obj (TopCat.of X)).Subcomplex where
  obj c := {τ | ∀ x, (TopCat.of X).toSSetObjEquiv c τ x ∈ W}
  map θ τ hτ x := (toSSet_map_apply (TopCat.of X) θ τ x).symm ▸ hτ _

/-- The simplices inside an intersection are those inside both sets. -/
theorem topSub_inter (U V : Set X) : topSub (U ∩ V) = topSub U ⊓ topSub V := by
  ext c τ
  exact forall_and

/-- Restriction to standard simplices, inside `W`. -/
noncomputable def restrictSub (W : Set X) : (extSub W).toSSet ⟶ (topSub W).toSSet :=
  SSet.Subcomplex.lift ((extSub W).ι ≫ extSing.toSing X) (by
    rintro c _ ⟨σ, rfl⟩ x
    exact (extSing.toSing_app_apply c σ.1 x).symm ▸ σ.2 _)

/-- The values of the restriction. -/
theorem restrictSub_apply (W : Set X) (c : SimplexCategoryᵒᵖ) (σ : (extSub W).toSSet.obj c)
    (x : stdSimplex ℝ (Fin (c.unop.len + 1))) :
    (TopCat.of X).toSSetObjEquiv c ((restrictSub W).app c σ).1 x =
      (show C(ExtSimplex c.unop.len, X) from σ.1) (ExtSimplex.ofStdSimplex x) :=
  extSing.toSing_app_apply c σ.1 x

/-- A face of a simplex with image in `W`, at a point of the standard simplex. -/
theorem topSub_face_apply (W : Set X) {n : ℕ} (j : Fin (n + 2))
    (t : (topSub W).toSSet _⦋n + 1⦌) (z : stdSimplex ℝ (Fin (n + 1))) :
    (TopCat.of X).toSSetObjEquiv (op ⦋n⦌) ((topSub W).toSSet.δ j t).1 z =
      (TopCat.of X).toSSetObjEquiv (op ⦋n + 1⦌) t.1 (stdSimplex.map j.succAbove z) :=
  toSSet_map_apply (TopCat.of X) (SimplexCategory.δ j).op t.1 z

/-- A face of a map from the boundary of a simplex into the simplices on extended simplices, as a
map of an extended simplex. -/
def boundaryFace (W : Set X) {n : ℕ}
    (f : ((∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶ (extSub W).toSSet)
    (j : Fin (n + 2)) : C(ExtSimplex n, X) :=
  (SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)).1

/-- The faces of a map from the boundary agree where two of the coordinates vanish. -/
theorem boundaryFace_faceProj_eq (W : Set X) {n : ℕ}
    (f : ((∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶ (extSub W).toSSet)
    (j k : Fin (n + 2)) (y : ExtSimplex (n + 1)) (hyj : y.1 j = 0) (hyk : y.1 k = 0) :
    boundaryFace W f j (ExtSimplex.faceProj j y) =
      boundaryFace W f k (ExtSimplex.faceProj k y) := by
  wlog hjk : j < k generalizing j k
  · rcases (not_lt.1 hjk).eq_or_lt with rfl | h
    · rfl
    · exact (this k j hyk hyj h).symm
  obtain _ | n := n
  · exfalso
    have h2 := y.2
    fin_cases j <;> fin_cases k <;> simp_all [Fin.sum_univ_two]
  · have hδ : SSet.stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ SSet.boundary.ι j =
        SSet.stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ SSet.boundary.ι.{0} k := by
      rw [← cancel_mono (∂Δ[n + 2] : (Δ[n + 2] : SSet.{0}).Subcomplex).ι]
      simp only [Category.assoc, SSet.boundary.ι_ι]
      exact (Eq.symm (SSet.stdSimplex.δ_comp_δ' (i := j.castPred (Fin.ne_last_of_lt hjk))
        (j := k) (by simpa using hjk)))
    have hc := congrArg (fun d => (SSet.yonedaEquiv (d ≫ f)).1) hδ
    simp only [Category.assoc, SSet.stdSimplex.yonedaEquiv_δ_comp] at hc
    have hu := ExtSimplex.map_faceProj j y hyj
    have hu0 : (ExtSimplex.faceProj j y).1 (k.pred (Fin.ne_zero_of_lt hjk)) = 0 := by
      have := ExtSimplex.map_succAbove_val_succAbove j (ExtSimplex.faceProj j y)
        (k.pred (Fin.ne_zero_of_lt hjk))
      rw [hu, Fin.succAbove_pred_of_lt j k hjk] at this
      rw [← this, hyk]
    have hw := ExtSimplex.map_faceProj _ _ hu0
    set w := ExtSimplex.faceProj (k.pred (Fin.ne_zero_of_lt hjk)) (ExtSimplex.faceProj j y)
    have hk' : ExtSimplex.faceProj k y =
        ExtSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove w := by
      rw [← ExtSimplex.faceProj_map k
        (ExtSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove w),
        map_succAbove_map_succAbove j k hjk w, hw, hu]
    rw [hk', ← hw]
    exact congrArg (fun τ : C(ExtSimplex n, X) => τ w) hc

/-- Restriction to standard simplices lifts against the boundary inclusions. -/
theorem hasLiftingProperty_restrictSub (W : Set X) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι (restrictSub W) := by
  refine ⟨fun {f b} sq => ?_⟩
  let t := SSet.yonedaEquiv b
  let g : C(stdSimplex ℝ (Fin (n + 1)), X) := (TopCat.of X).toSSetObjEquiv (op ⦋n⦌) t.1
  obtain _ | n := n
  · let σ : (extSub W).toSSet _⦋0⦌ :=
      ⟨g.comp ⟨ExtSimplex.toStdSimplex, ExtSimplex.continuous_toStdSimplex⟩, fun s => t.2 _⟩
    refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm σ, SSet.boundary.hom_ext₀, ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine Subtype.ext (((TopCat.of X).toSSetObjEquiv (op ⦋0⦌)).injective ?_)
    ext x
    exact (restrictSub_apply W (op ⦋0⦌) σ x).trans
      (congrArg g (ExtSimplex.toStdSimplex_ofStdSimplex x))
  · let a : Fin (n + 2) → C(ExtSimplex n, X) := boundaryFace W f
    have hga : ∀ (j : Fin (n + 2)) (z : stdSimplex ℝ (Fin (n + 1))),
        g (stdSimplex.map j.succAbove z) = a j (ExtSimplex.ofStdSimplex z) := by
      intro j z
      have h : SSet.stdSimplex.δ j ≫ b = SSet.boundary.ι j ≫ f ≫ restrictSub W := by
        rw [sq.w, ← Category.assoc, SSet.boundary.ι_ι]
      have h2 := congrArg SSet.yonedaEquiv h
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp] at h2
      rw [show g (stdSimplex.map j.succAbove z) =
          (TopCat.of X).toSSetObjEquiv (op ⦋n⦌) ((topSub W).toSSet.δ j t).1 z from
          (topSub_face_apply W j t z).symm, show (topSub W).toSSet.δ j t = _ from h2]
      exact restrictSub_apply W (op ⦋n⦌) _ z
    have hg : ∀ (j : Fin (n + 2)) (y : stdSimplex ℝ (Fin (n + 2))), y.1 j = 0 →
        g y = a j (ExtSimplex.faceProj j (ExtSimplex.ofStdSimplex y)) := by
      intro j y hy
      let u := ExtSimplex.faceProj j (ExtSimplex.ofStdSimplex y)
      have hu : ExtSimplex.map j.succAbove u = ExtSimplex.ofStdSimplex y :=
        ExtSimplex.map_faceProj j _ hy
      have hpos : ∀ i, 0 ≤ u.1 i := fun i => by
        rw [← ExtSimplex.map_succAbove_val_succAbove j u i, hu]
        exact y.2.1 _
      let z : stdSimplex ℝ (Fin (n + 1)) := ⟨u.1, hpos, u.2⟩
      have hz : stdSimplex.map j.succAbove z = y :=
        Subtype.ext ((congrArg Subtype.val (ExtSimplex.map_ofStdSimplex j.succAbove z)).symm.trans
          (congrArg Subtype.val hu))
      conv_lhs => rw [← hz]
      exact hga j z
    obtain ⟨τ, hτg, hτa, hτW⟩ :=
      exists_extSimplex_extension g a (boundaryFace_faceProj_eq W f) hg
    let σ : (extSub W).toSSet _⦋n + 1⦌ := ⟨τ, fun x => by
      rcases hτW x with ⟨y, hy⟩ | ⟨j, z, hz⟩
      · exact hy ▸ t.2 y
      · exact hz ▸ (SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)).2 z⟩
    refine CommSq.HasLift.mk'
      { l := SSet.yonedaEquiv.symm σ
        fac_left := SSet.boundary.hom_ext fun j => ?_
        fac_right := ?_ }
    · apply SSet.yonedaEquiv.injective
      rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply]
      exact Subtype.ext (ContinuousMap.ext fun z => hτa j z)
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      refine Subtype.ext (((TopCat.of X).toSSetObjEquiv (op ⦋n + 1⦌)).injective ?_)
      ext x
      exact (restrictSub_apply W (op ⦋n + 1⦌) σ x).trans (hτg x)

/-- **Restriction to standard simplices inside a subset is a weak equivalence.** -/
theorem isWeakEquivalence_restrictSub (W : Set X) :
    HigherCat.IsWeakEquivalence (restrictSub W) := by
  have h : (MorphismProperty.monomorphisms SSet.{0}).rlp (restrictSub W) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact hasLiftingProperty_restrictSub W n
  exact isWeakEquivalence_of_rlp fun i _ => h i (MorphismProperty.monomorphisms.infer_property i)

/-- **Restriction to the standard simplices is a weak equivalence.** -/
theorem isWeakEquivalence_toSing (X : Type) [TopologicalSpace X] :
    HigherCat.IsWeakEquivalence (extSing.toSing X) := by
  let i : extComplex X ⟶ (extSub (univ : Set X)).toSSet :=
    SSet.Subcomplex.lift (𝟙 _) (fun c x _ s => mem_univ _)
  let j : TopCat.toSSet.obj (TopCat.of X) ⟶ (topSub (univ : Set X)).toSSet :=
    SSet.Subcomplex.lift (𝟙 _) (fun c x _ s => mem_univ _)
  have h : extSing.toSing X = i ≫ restrictSub univ ≫ (topSub univ).ι := rfl
  have : IsIso i := ⟨⟨(extSub univ).ι, rfl, rfl⟩⟩
  have : IsIso (topSub (univ : Set X)).ι := ⟨⟨j, rfl, rfl⟩⟩
  rw [h]
  exact (isWeakEquivalence_of_isIso _).comp
    ((isWeakEquivalence_restrictSub univ).comp (isWeakEquivalence_of_isIso _))

/-- Pullback of singular simplices along a continuous map of standard simplices. -/
noncomputable def topPull {m n : ℕ} (u : C(Canon.TopologicalSimplex m, Canon.TopologicalSimplex n))
    (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌ :=
  ((TopCat.of X).toSSetObjEquiv (op ⦋m⦌)).symm
    (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) τ).comp u)

/-- The values of a pulled back simplex. -/
theorem topPull_apply {m n : ℕ} (u : C(Canon.TopologicalSimplex m, Canon.TopologicalSimplex n))
    (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (x : Canon.TopologicalSimplex m) :
    (TopCat.of X).toSSetObjEquiv (op ⦋m⦌) (topPull u τ) x =
      (TopCat.of X).toSSetObjEquiv (op ⦋n⦌) τ (u x) :=
  congrArg (fun q : C(Canon.TopologicalSimplex m, X) => q x)
    (Equiv.apply_symm_apply ((TopCat.of X).toSSetObjEquiv (op ⦋m⦌)) _)

/-- The singular simplices inside one of two open sets model all singular simplices. -/
theorem isWeakEquivalence_topSub_sup_ι (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) : Canon.IsWeakEquivalence (topSub U ⊔ topSub V).ι := by
  refine Canon.AffinePullback.isWeakEquivalence_of_openCover (fun u τ => topPull u τ)
    (fun α τ => ?_) (fun v u τ => ?_) (fun u τ hτ => ?_) fun n τ => ?_
  · refine ((TopCat.of X).toSSetObjEquiv _).injective (ContinuousMap.ext fun x => ?_)
    exact (topPull_apply _ τ x).trans (toSSet_map_apply (TopCat.of X) α.op τ x).symm
  · refine ((TopCat.of X).toSSetObjEquiv _).injective (ContinuousMap.ext fun x => ?_)
    exact (topPull_apply _ _ x).trans ((topPull_apply _ τ _).trans
        (topPull_apply (u.comp v) τ x).symm)
  · rcases hτ with h | h
    · exact Or.inl fun x => (topPull_apply u τ x).symm ▸ h (u x)
    · exact Or.inr fun x => (topPull_apply u τ x).symm ▸ h (u x)
  · let q := (TopCat.of X).toSSetObjEquiv (op ⦋n⦌) τ
    refine ⟨Bool, fun i => cond i (q ⁻¹' U) (q ⁻¹' V), fun i => ?_, fun x => ?_, fun m u i hu => ?_⟩
    · cases i
      · exact hV.preimage q.continuous
      · exact hU.preimage q.continuous
    · rcases (hUV ▸ mem_univ (q x) : q x ∈ U ∪ V) with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    · cases i
      · exact Or.inr fun x => (topPull_apply u τ x).symm ▸ hu ⟨x, rfl⟩
      · exact Or.inl fun x => (topPull_apply u τ x).symm ▸ hu ⟨x, rfl⟩

/-- **Small simplices.** For two open sets covering `X`, the simplices with image in one of them
include into all simplices by a weak homotopy equivalence. -/
theorem isWeakEquivalence_extSub_sup_ι (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) : HigherCat.IsWeakEquivalence (extSub U ⊔ extSub V).ι := by
  let p : (extSub U ⊔ extSub V).toSSet ⟶ (topSub U ⊔ topSub V).toSSet :=
    SSet.Subcomplex.lift ((extSub U ⊔ extSub V).ι ≫ extSing.toSing X) (by
      rintro c _ ⟨⟨σ, h | h⟩, rfl⟩
      · exact Or.inl ((restrictSub U).app c ⟨σ, h⟩).2
      · exact Or.inr ((restrictSub V).app c ⟨σ, h⟩).2)
  have hW : ∀ W : Set X, Canon.IsWeakEquivalence (restrictSub W) := fun W =>
    (HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_restrictSub W)
  let r : (extSub U ⊓ extSub V).toSSet ⟶ (topSub U ⊓ topSub V).toSSet :=
    SSet.Subcomplex.lift ((extSub U ⊓ extSub V).ι ≫ extSing.toSing X) (by
      rintro c _ ⟨⟨σ, h, h'⟩, rfl⟩
      exact ⟨((restrictSub U).app c ⟨σ, h⟩).2, ((restrictSub V).app c ⟨σ, h'⟩).2⟩)
  have hr : Canon.IsWeakEquivalence r := by
    have h : ∀ (A : (extComplex X).Subcomplex) (B : (TopCat.toSSet.obj (TopCat.of X)).Subcomplex)
        (hle : SSet.Subcomplex.range (A.ι ≫ extSing.toSing X) ≤ B), A = extSub (U ∩ V) →
          B = topSub (U ∩ V) → Canon.IsWeakEquivalence
            (SSet.Subcomplex.lift (A.ι ≫ extSing.toSing X) hle) := by
      rintro A B hle rfl rfl
      exact hW _
    exact h _ _ _ (extSub_inter U V).symm (topSub_inter U V).symm
  have hp : HigherCat.IsWeakEquivalence p := (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (Canon.IsWeakEquivalence.of_isPushout_map
      (SSet.Subcomplex.BicartSq.isPushout (A₁ := extSub U ⊓ extSub V) (A₂ := extSub U)
        (A₃ := extSub V) (A₄ := extSub U ⊔ extSub V) ⟨rfl, rfl⟩)
      (SSet.Subcomplex.BicartSq.isPushout (A₁ := topSub U ⊓ topSub V) (A₂ := topSub U)
        (A₃ := topSub V) (A₄ := topSub U ⊔ topSub V) ⟨rfl, rfl⟩)
      rfl rfl rfl rfl hr (hW U) (hW V))
  refine (isWeakEquivalence_toSing X).of_comp_right ?_
  exact hp.comp ((HigherCat.Bridge.isWeakEquivalence_iff _).1
    (isWeakEquivalence_topSub_sup_ι U V hU hV hUV))

end CobordismLow
