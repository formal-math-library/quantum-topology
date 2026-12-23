/-
Realisations of simplicial algebras on disks with a marked subspace that split on plain cubes
and marked slices.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.MarkedConservative
import Canon.ChainFactorization.DefectTriple.Proofs.SplitRealization
import Canon.ChainFactorization.DefectTriple.Proofs.SplitValues
import Canon.InfinityCat.PreservedRealization
import Canon.Lemmas.InfinityCat.ProductColimits

/-!
# Realisations of algebras that split on plain cubes and marked slices

A simplicial algebra on disks with a marked subspace whose restrictions to plain cubes and to
marked slices are split is split at every family of unions of pieces, so it has a realisation,
which both restrictions keep.

## Main results

* `FieldTheoryResults.DefectTriple.isColimitCocone_restriction_of_values`
* `FieldTheoryResults.DefectTriple.hasPreservedRealization_restrictionPair`
-/

open CategoryTheory Simplicial Opposite SSet InfinityCat FactorizationHomology ChainFactorization
  MonoidalCategory CartesianMonoidalCategory Limits

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- A cocone in a product of two simplicial sets is a colimit cocone when both components are. -/
theorem isColimitCocone_prod {K X Y : SSet.{1}} {h : K ⊗ Δ[1] ⟶ X ⊗ Y} {z : (X ⊗ Y) _⦋0⦌}
    (h₁ : IsColimitCocone (h ≫ fst X Y) z.1) (h₂ : IsColimitCocone (h ≫ snd X Y) z.2) :
    IsColimitCocone h z := by
  let Z : Bool → SSet.{1} := fun b => bif b then X else Y
  let π : ∀ b, (X ⊗ Y ⟶ Z b) := fun b => Bool.casesOn b (snd X Y) (fst X Y)
  let e : X ⊗ Y ≅ ∏ᶜ Z :=
    { hom := Pi.lift π
      inv := lift (Pi.π Z true) (Pi.π Z false)
      hom_inv_id := CartesianMonoidalCategory.hom_ext _ _
        (by rw [Category.assoc, lift_fst, Category.id_comp]; exact Pi.lift_π π true)
        (by rw [Category.assoc, lift_snd, Category.id_comp]; exact Pi.lift_π π false)
      inv_hom_id := Pi.hom_ext _ _ fun b => by
        rw [Category.assoc, Pi.lift_π, Category.id_comp]
        cases b
        · exact lift_snd _ _
        · exact lift_fst _ _ }
  have hπ : ∀ b, IsColimitCocone ((h ≫ e.hom) ≫ Pi.π Z b) ((Pi.π Z b).app _ (e.hom.app _ z)) :=
    fun b => by
      rw [Category.assoc, Pi.lift_π, show (Pi.π Z b).app _ (e.hom.app _ z) = (π b).app _ z from
        congrArg (fun φ : X ⊗ Y ⟶ Z b => φ.app _ z) (Pi.lift_π π b)]
      cases b
      · exact h₂
      · exact h₁
  have := (isColimitCocone_pi hπ).comp_iso e.symm
  rwa [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.hom_inv_id_app_apply] at this

section Restriction

variable {C D V : SSet.{1}} {p : C ⟶ NFin.{1}} {p' : D ⟶ NFin.{1}} {q : V ⟶ NFin.{1}}
  {f : C ⟶ D} {R : (FunTensor p' q : SSet.{1}) ⟶ (FunTensor p q : SSet.{1})}

/-- The value of a restriction is a value of the functor. -/
theorem restriction_valueAt_ι (hR : IsRestrictionAlong p p' q f R) (c : C _⦋0⦌) :
    R ≫ valueAt p q c ≫ (fibre q (p.app _ c)).ι =
      valueAt p' q (f.app _ c) ≫ (fibre q (p'.app _ (f.app _ c))).ι := by
  rw [valueAt_ι, valueAt_ι, ← const_comp c f]
  have h := congrArg (lift (SSet.const c) (𝟙 (FunTensor p' q : SSet.{1})) ≫ ·)
    (whiskerLeft_restriction_evalFun hR)
  simp only [lift_whiskerLeft_assoc, lift_whiskerRight_assoc, Category.id_comp] at h
  rw [comp_lift_assoc, comp_const, Category.comp_id]
  exact h

/-- Being split does not see which of two equal fibres a map lands in. -/
theorem isSplit_congr_fibre {s t : NFin.{1} _⦋0⦌} (hst : s = t)
    {A : NDelta.{1} 1 ⟶ (fibre q s : SSet.{1})} {B : NDelta.{1} 1 ⟶ (fibre q t : SSet.{1})}
    (h : A ≫ (fibre q s).ι = B ≫ (fibre q t).ι) (hA : IsSplitSimplicialObject A) :
    IsSplitSimplicialObject B := by
  subst hst
  exact (cancel_mono _).1 h ▸ hA

/-- Being a colimit cocone does not see which of two equal fibres a cocone lands in. -/
theorem isColimitCocone_congr_fibre {L : SSet.{1}} {s t : NFin.{1} _⦋0⦌} (hst : s = t)
    {A : L ⊗ Δ[1] ⟶ (fibre q s : SSet.{1})} {B : L ⊗ Δ[1] ⟶ (fibre q t : SSet.{1})}
    {a : (fibre q s : SSet.{1}) _⦋0⦌} {b : (fibre q t : SSet.{1}) _⦋0⦌}
    (h : A ≫ (fibre q s).ι = B ≫ (fibre q t).ι) (hab : a.1 = b.1) (hA : IsColimitCocone A a) :
    IsColimitCocone B b := by
  subst hst
  obtain rfl := Subtype.ext hab
  exact (cancel_mono _).1 h ▸ hA

/-- **A restriction keeps colimit cocones computed value by value on split values.** -/
theorem isColimitCocone_restriction_of_values (hq : IsCoCartesianFibration q)
    (hR : IsRestrictionAlong p p' q f R) (hf : f ≫ p' = p)
    {h : NDelta.{1} 1 ⊗ Δ[1] ⟶ (FunTensor p' q : SSet.{1})}
    {x : (FunTensor p' q : SSet.{1}) _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    (hsplit : ∀ c, IsSplitSimplicialObject (ι₀ ≫ h ≫ valueAt p' q c))
    (hcol : ∀ c, IsColimitCocone (h ≫ valueAt p' q c) ((valueAt p' q c).app _ x)) :
    IsColimitCocone (h ≫ R) (R.app _ x) := by
  have he : ∀ c : C _⦋0⦌, p'.app _ (f.app _ c) = p.app _ c := fun c =>
    congrArg (fun φ : C ⟶ NFin.{1} => φ.app _ c) hf
  refine isColimitCocone_fullSections_of_values hq (ι₁_comp_comp_eq_const R hx) (fun c => ?_)
    fun c => ?_
  · refine isSplit_congr_fibre (he c) ?_ (hsplit (f.app _ c))
    simp only [Category.assoc]
    exact (congrArg (ι₀ ≫ h ≫ ·) (restriction_valueAt_ι hR c)).symm
  · refine isColimitCocone_congr_fibre (he c) ?_ ?_ (hcol (f.app _ c))
    · simp only [Category.assoc]
      exact (congrArg (h ≫ ·) (restriction_valueAt_ι hR c)).symm
    · exact (congrArg (fun φ : (FunTensor p' q : SSet.{1}) ⟶ V => φ.app _ x)
        (restriction_valueAt_ι hR c)).symm

/-- A simplicial object whose restriction is split at a vertex is split at its image. -/
theorem isSplit_valueAt_of_restriction (hR : IsRestrictionAlong p p' q f R) (hf : f ≫ p' = p)
    {U : SimplicialObjectIn (FunTensor p' q : SSet.{1})} (hU : IsSplitSimplicialObject (U ≫ R))
    (c : C _⦋0⦌) : IsSplitSimplicialObject (U ≫ valueAt p' q (f.app _ c)) := by
  obtain ⟨W, hW⟩ := hU
  have e : IsSplitSimplicialObject ((U ≫ R) ≫ valueAt p q c) :=
    ⟨W ≫ valueAt p q c, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ valueAt p q c) hW)⟩
  have he : p.app _ c = p'.app _ (f.app _ c) :=
    (congrArg (fun φ : C ⟶ NFin.{1} => φ.app _ c) hf).symm
  refine isSplit_congr_fibre he ?_ e
  simp only [Category.assoc, restriction_valueAt_ι hR c]

end Restriction

variable {d n : ℕ} {V : SSet.{1}} {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q]

/-- **Simplicial algebras on disks with a marked subspace that split on plain cubes and marked
slices have realisations, which the restrictions keep.** -/
theorem hasPreservedRealization_restrictionPair (h : d ≤ n)
    {rn : (FunTensor (markedDiskOp.proj d n) q : SSet.{1}) ⟶
      (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1})}
    {rd : (FunTensor (markedDiskOp.proj d n) q : SSet.{1}) ⟶
      (FunTensor (cubeFamilies.proj.{1} d) q : SSet.{1})}
    (hn : IsRestrictionAlong (cubeFamilies.proj n) (markedDiskOp.proj d n) q (plainCubes d n) rn)
    (hd : IsRestrictionAlong (cubeFamilies.proj d) (markedDiskOp.proj d n) q (markedSlices h) rd)
    (U : SimplicialObjectIn (FunTensor (markedDiskOp.proj d n) q : SSet.{1}))
    (hU : IsGSplit (lift rn rd) U) : HasPreservedRealization (lift rn rd) U := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have hfn := (isSymMonFunctor_plainCubes (d := d) (n := n)).1
  have hfd := (isSymMonFunctor_markedSlices h).1
  obtain ⟨W, hW⟩ := hU
  have hUn : IsSplitSimplicialObject (U ≫ rn) := ⟨W ≫ fst _ _,
    (Category.assoc _ W _).symm.trans ((congrArg (· ≫ fst _ _) hW).trans
      ((Category.assoc _ _ _).trans (congrArg (U ≫ ·) (lift_fst rn rd))))⟩
  have hUd : IsSplitSimplicialObject (U ≫ rd) := ⟨W ≫ snd _ _,
    (Category.assoc _ W _).symm.trans ((congrArg (· ≫ snd _ _) hW).trans
      ((Category.assoc _ _ _).trans (congrArg (U ≫ ·) (lift_snd rn rd))))⟩
  have hall : ∀ v, IsSplitSimplicialObject (U ≫ valueAt (markedDiskOp.proj d n) q v) :=
    forall_markedDiskOp (fun b => by
      cases b
      · obtain ⟨w, hw⟩ := exists_plainCubes_app_eq (d := d) (n := n)
        exact hw ▸ isSplit_valueAt_of_restriction hn hfn hUn w
      · obtain ⟨w, hw⟩ := exists_markedSlices_app_eq h
        exact hw ▸ isSplit_valueAt_of_restriction hd hfd hUd w)
      (fun φ hφ => isSplit_sectionValue_target isCoCartesianEdge_funTensor hq φ hφ)
      fun hc _ φ hφ hρ => isSplit_sectionValue_of_segal isCoCartesianEdge_funTensor hc φ hφ hρ
  obtain ⟨g, x, hg₀, hg, hgv⟩ : ∃ g x, ι₀ ≫ g = U ∧ IsColimitCocone g x ∧
      ∀ v, IsColimitCocone (g ≫ valueAt (markedDiskOp.proj d n) q v)
        ((valueAt (markedDiskOp.proj d n) q v).app _ x) := exists_isColimitCocone_fullSections_of_split_values hq
    (p := markedDiskOp.proj d n) (E := {e | IsCoCartesianEdge (markedDiskOp.proj d n) e})
    (P := {y | IsSymMonFunctor (markedDiskOp.proj d n) q ((homVertexEquiv _ V).symm y)})
    (fun v hv => ⟨fun h e he => h.2 e he, fun h => ⟨by
      rw [← homVertexEquiv_symm_map_app, (vertex_mem_fibre_iff _ _ _).1 hv,
        Equiv.symm_apply_apply], h⟩⟩) U hall
  have hs : ∀ v, IsSplitSimplicialObject (ι₀ ≫ g ≫ valueAt (markedDiskOp.proj d n) q v) :=
    fun v => by rw [← Category.assoc, hg₀]; exact hall v
  refine ⟨g, x, hg₀, hg, isColimitCocone_prod ?_ ?_⟩
  · rw [Category.assoc, lift_fst]
    exact isColimitCocone_restriction_of_values hq hn hfn hg.1 hs hgv
  · rw [Category.assoc, lift_snd]
    exact isColimitCocone_restriction_of_values hq hd hfd hg.1 hs hgv

end FieldTheoryResults.DefectTriple
