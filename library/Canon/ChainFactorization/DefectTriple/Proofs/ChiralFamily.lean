/-
Chiral homology functors with a parameter, on families of framed manifolds.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.CollageWithParameter

/-!
# The chiral homology family on families of pieces

A family of algebras over the little cubes has a family of symmetric monoidal functors on
families of pieces that restricts to it, consists of topological chiral homology functors and
maps to every family with the same restriction, invertibly on unions of cubes and invertibly
everywhere at the parameters where that family is itself extended by colimits.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Theorem 2.15.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.IsExtendedFromCubes`: a functor on families of pieces is extended by
  colimits from numbers of cubes.
* `FieldTheoryResults.DefectTriple.exists_chiralFamily`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification HomologyTheories
open FactorizationHomology FactorizationHomology.CubeCollage

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {n : ℕ} {C V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- A map on families of pieces is extended by colimits from the numbers of cubes. -/
def IsExtendedFromCubes (q : V ⟶ NFin.{u + 1}) (F : FrOp.{u + 1} n ⟶ V) : Prop :=
  IsExtendedFrom (collageBase n) IsCubesPoint q (upToFrOp n ≫ F)

/-- A map on families of pieces whose restriction to unions of cubes is equivalent over finite
pointed sets to a family of algebras has algebras as the members of that restriction. -/
theorem isSymMonFunctor_member [Quasicategory V] [InnerFibration q]
    {ev : (cubeFamilies.{u + 1} n : SSet.{u + 1}) ⊗ C ⟶ V}
    (hsm : ∀ c, IsSymMonFunctor (cubeFamilies.proj n) q (atVertex c ≫ ev))
    {G : FrOp.{u + 1} n ⊗ C ⟶ V}
    (hG : G ≫ q = fst _ C ≫ FrOp.proj n)
    (α : AreNaturallyEquivalentOver q ((cubeFamilies n).ι ▷ C ≫ G) ev) (c : C _⦋0⦌) :
    IsSymMonFunctor (cubeFamilies.proj n) q (atVertex c ≫ (cubeFamilies n).ι ▷ C ≫ G) := by
  have : InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := ‹InnerFibration q›
  refine ⟨?_, fun e he ↦ ?_⟩
  · rw [Category.assoc, Category.assoc, hG, whiskerRight_fst_assoc]
    exact atVertex_fst_comp c
  · exact AreNaturallyEquivalentOver.isCoCartesianEdge inferInstance
      ((α.precomp_of_quasicategory (atVertex c)).symm_of_nerve) ((hsm c).2 e he)

/-- A member of the restriction to unions of cubes is the restriction of the member. -/
theorem atVertex_cubeFamilies_ι (G : FrOp.{u + 1} n ⊗ C ⟶ V) (c : C _⦋0⦌) :
    atVertex c ≫ (cubeFamilies n).ι ▷ C ≫ G = (cubeFamilies n).ι ≫ atVertex c ≫ G :=
  rfl

/-- A transformation between families on the collage, one of which forgets sides, is invertible at
the families of single cubes if it is invertible at their numbers of cubes. -/
theorem isEquivalenceEdge_track_forget (hq : InfinityCat.IsSymmetricMonoidal q)
    {h : (collage.{u} n ⊗ C) ⊗ Δ[1] ⟶ V} (hh : h ≫ q = fst _ _ ≫ fst _ C ≫ collageBase n)
    (c : C _⦋0⦌)
    (h₀ : ∀ v, IsCubesVertex v →
      IsCoCartesianEdge q ((atVertex c ≫ ι₀ ≫ h).app _ (upSimplex (forgetEdge v))))
    (h₁ : ∃ G' : FrOp.{u + 1} n ⊗ C ⟶ V, ι₁ ≫ h = upToFrOp n ▷ C ≫ G')
    (w : (collageCubes.{u} n) _⦋0⦌)
    (ht : IsEquivalenceEdge_o (Edge.mk'
      (track h (((collageCubesι n).app _ w, c) : (collage.{u} n ⊗ C) _⦋0⦌)))) :
    IsEquivalenceEdge_o (Edge.mk' (track h (((upOfFrOp n).app _ ((cubesToFamilies n).app _ w).1, c) :
      (collage.{u} n ⊗ C) _⦋0⦌))) := by
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hin
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  obtain ⟨G', hG'⟩ := h₁
  let v := (collageCubesι.{u} n).app _ w
  have hv : IsCubesVertex v.down := w.down.2 0
  let e := cylinderEdge (withParameter (collagePrism.{u} n) C)
    ((v, c) : (collage.{u} n ⊗ C) _⦋0⦌)
  have hsrc : (ι₀ ≫ withParameter (collagePrism.{u} n) C).app _
      ((v, c) : (collage.{u} n ⊗ C) _⦋0⦌) = ((v, c) : (collage.{u} n ⊗ C) _⦋0⦌) := by
    rw [ι₀_withParameter, ι₀_collagePrism]; rfl
  have htgt : (ι₁ ≫ withParameter (collagePrism.{u} n) C).app _
      ((v, c) : (collage.{u} n ⊗ C) _⦋0⦌) =
      (((upOfFrOp n).app _ ((cubesToFamilies n).app _ w).1, c) : (collage.{u} n ⊗ C) _⦋0⦌) := by
    rw [ι₁_withParameter, ι₁_collagePrism]; rfl
  rw [← hsrc] at ht
  have := isEquivalenceEdge_track_of_isCoCartesianEdge hh e
    ((congrArg (IsCoCartesianEdge q)
      (app_cylinderEdge_withParameter (collagePrism n) (ι₀ ≫ h) v c)).mpr (h₀ v.down hv))
    (by
      rw [hG']
      refine (congrArg (IsCoCartesianEdge q) ((app_cylinderEdge_withParameter (collagePrism n)
        (upToFrOp n ▷ C ≫ G') v c).trans ((congrArg ((atVertex c ≫ G').app _)
          (upToFrOp_forgetEdge v.down)).trans (σ_naturality_apply _ 0 _)))).mpr ?_
      exact isCoCartesianEdge_σ_zero hin _)
    ht
  rwa [htgt] at this

/-- A transformation between families on families of pieces whose restrictions to unions of cubes
are families of algebras is invertible on the unions if it is so on the families of single
cubes. -/
theorem isEquivalenceEdge_track_of_singleCubes [Quasicategory V]
    {T : (FrOp.{u + 1} n ⊗ C) ⊗ Δ[1] ⟶ V}
    (hT : T ≫ q = fst _ _ ≫ fst _ C ≫ FrOp.proj n)
    (h₀ : ∀ c, IsSymMonFunctor (cubeFamilies.proj n) q
      (atVertex c ≫ (cubeFamilies n).ι ▷ C ≫ ι₀ ≫ T))
    (h₁ : ∀ c, IsSymMonFunctor (cubeFamilies.proj n) q
      (atVertex c ≫ (cubeFamilies n).ι ▷ C ≫ ι₁ ≫ T))
    (c : C _⦋0⦌)
    (ht : ∀ w : (collageCubes.{u} n) _⦋0⦌, IsEquivalenceEdge_o (Edge.mk'
      (track T ((((cubesToFamilies n).app _ w).1, c) : (FrOp.{u + 1} n ⊗ C) _⦋0⦌))))
    (x : (FrOp.{u + 1} n) _⦋0⦌) (hx : x ∈ (cubeFamilies.{u + 1} n).obj _) :
    IsEquivalenceEdge_o (Edge.mk' (track T ((x, c) : (FrOp.{u + 1} n ⊗ C) _⦋0⦌))) := by
  obtain ⟨H, hH₁, hs, hH⟩ := exists_split.{u + 1} n
  have := isIso_toSingleCubes.{u + 1} (n := n)
  obtain ⟨w, hw⟩ : ∃ w : (collageCubes.{u} n) _⦋0⦌,
      (cubesToFamilies n).app _ w = (ι₀ ≫ H).app _ ⟨x, hx⟩ := by
    obtain ⟨w, hw⟩ := ((isIso_iff_bijective ((toSingleCubes.{u + 1} n).app (op ⦋0⦌))).1
      inferInstance).2 ⟨(ι₀ ≫ H).app _ ⟨x, hx⟩, (range_le_fullSubcomplex (ι₀ ≫ H)
        (fun v ↦ hs v) : Subcomplex.range (ι₀ ≫ H) ≤ singleCubes.{u + 1} n) _ ⟨⟨x, hx⟩, rfl⟩⟩
    exact ⟨w, congrArg Subtype.val hw⟩
  let j := (cubeFamilies.{u + 1} n).ι ▷ C
  let e := cylinderEdge (withParameter H C) ((⟨x, hx⟩, c) :
    ((cubeFamilies.{u + 1} n : SSet.{u + 1}) ⊗ C) _⦋0⦌)
  have htj : ∀ z, track (j ▷ Δ[1] ≫ T) z = track T (j.app _ z) := fun z ↦
    congrArg (T.app _) (Prod.ext (σ_naturality_apply j 0 z) rfl)
  have hm : ∀ {F : FrOp.{u + 1} n ⊗ C ⟶ V},
      IsSymMonFunctor (cubeFamilies.proj n) q (atVertex c ≫ j ≫ F) →
      IsCoCartesianEdge q ((j ≫ F).app _ e.edge) := fun {F} hF ↦
    (congrArg (IsCoCartesianEdge q) (app_cylinderEdge_withParameter H (j ≫ F) ⟨x, hx⟩ c)).mpr
      (hF.2 _ (hH ⟨x, hx⟩))
  have ht₂ := isEquivalenceEdge_track_of_isCoCartesianEdge (h := j ▷ Δ[1] ≫ T) (q := q)
    (π := fst _ C ≫ cubeFamilies.proj n)
    ((Category.assoc _ _ _).trans ((congrArg (j ▷ Δ[1] ≫ ·) hT).trans (by
      rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc]
      rfl))) e
    (by rw [ι₀_comp_assoc]; exact hm (h₀ c))
    (by rw [ι₁_comp_assoc]; exact hm (h₁ c)) ?_
  · have hz : (ι₁ ≫ withParameter H C).app _ ((⟨x, hx⟩, c) :
        ((cubeFamilies.{u + 1} n : SSet.{u + 1}) ⊗ C) _⦋0⦌) =
        ((⟨x, hx⟩, c) : ((cubeFamilies.{u + 1} n : SSet.{u + 1}) ⊗ C) _⦋0⦌) := by
      rw [ι₁_withParameter, hH₁]; rfl
    rw [hz] at ht₂
    exact (congrArg (fun y ↦ IsEquivalenceEdge_o (Edge.mk' y))
      (htj ((⟨x, hx⟩, c) : ((cubeFamilies.{u + 1} n : SSet.{u + 1}) ⊗ C) _⦋0⦌))).mp ht₂
  · refine (congrArg (fun y ↦ IsEquivalenceEdge_o (Edge.mk' y)) (htj _)).mpr ?_
    rw [ι₀_withParameter]
    refine (congrArg (fun y : (cubeFamilies.{u + 1} n : SSet.{u + 1}) _⦋0⦌ ↦
      IsEquivalenceEdge_o (Edge.mk'
        (track T ((y.1, c) : (FrOp.{u + 1} n ⊗ C) _⦋0⦌)))) hw).mp (ht w)

/-- **The family of chiral homology functors on families of pieces.** -/
theorem exists_chiralFamily [Quasicategory C] (hq : InfinityCat.IsSymmetricMonoidal q)
    (hS : (symmetricMonoidal hq).IsGood)
    (ev : (cubeFamilies.{u + 1} n : SSet.{u + 1}) ⊗ C ⟶ V)
    (hev : ev ≫ q = fst _ C ≫ cubeFamilies.proj n)
    (hsm : ∀ c, IsSymMonFunctor (cubeFamilies.proj n) q (atVertex c ≫ ev)) :
    ∃ G : FrOp.{u + 1} n ⊗ C ⟶ V, G ≫ q = fst _ C ≫ FrOp.proj n ∧
      AreNaturallyEquivalentOver q ((cubeFamilies n).ι ▷ C ≫ G) ev ∧
      (∀ c : C _⦋0⦌,
        IsSymMonFunctor (FrOp.proj n) q (atVertex c ≫ G) ∧
        (∃ F₁ : (underlying (FrOp.proj.{u + 1} n) : SSet.{u + 1}) ⟶
            (underlying q : SSet.{u + 1}),
          F₁ ≫ (underlying q).ι = (underlying (FrOp.proj n)).ι ≫ atVertex c ≫ G ∧
            IsChiralHomologyFunctor q ((cubeFamilies n).ι ≫ atVertex c ≫ G) F₁) ∧
        IsExtendedFromCubes q (atVertex c ≫ G)) ∧
      ∀ G' : FrOp.{u + 1} n ⊗ C ⟶ V, G' ≫ q = fst _ C ≫ FrOp.proj n →
        AreNaturallyEquivalentOver q ((cubeFamilies n).ι ▷ C ≫ G') ev →
        ∃ h : (FrOp.{u + 1} n ⊗ C) ⊗ Δ[1] ⟶ V, ι₀ ≫ h = G ∧ ι₁ ≫ h = G' ∧
          h ≫ q = fst _ _ ≫ fst _ C ≫ FrOp.proj n ∧
          ∀ (x : (FrOp.{u + 1} n) _⦋0⦌) (c : C _⦋0⦌),
            (x ∈ (cubeFamilies.{u + 1} n).obj _ ∨ IsExtendedFromCubes q (atVertex c ≫ G')) →
              IsEquivalenceEdge_o
                (Edge.mk' (track h ((x, c) : (FrOp.{u + 1} n ⊗ C) _⦋0⦌))) := by
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hin
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  obtain ⟨K, hK, hpart, hmem, huniv⟩ := exists_kanFamily hq hS ev hev hsm
  obtain ⟨G, hGdef⟩ : ∃ G, G = upOfFrOp n ▷ C ≫ K := ⟨_, rfl⟩
  have hbase : upOfFrOp.{u + 1} n ≫ collageBase.{u} n = FrOp.proj n := by
    rw [← upToFrOp_proj_collageBase, ← Category.assoc, upOfFrOp_upToFrOp, Category.id_comp]
  have hG : G ≫ q = fst _ C ≫ FrOp.proj n := by
    rw [hGdef, Category.assoc, hK, whiskerRight_fst_assoc, hbase]
  have hc : ∀ c : C _⦋0⦌, atVertex c ≫ G = upOfFrOp n ≫ atVertex c ≫ K := fun c ↦ by
    subst hGdef; rfl
  have hforget := areNaturallyEquivalentOver_upToFrOp_parameter hq hK fun c ↦ (hmem c).2.2.2.1
  have hα : AreNaturallyEquivalentOver q ((cubeFamilies n).ι ▷ C ≫ G) ev := by
    refine areNaturallyEquivalentOver_cubeFamilies_parameter hq.isCoCartesianFibration
      (by rw [Category.assoc, hG, whiskerRight_fst_assoc]) hev
      (fun c ↦ (congrArg (IsSymMonFunctor (cubeFamilies.proj n) q)
        ((atVertex_cubeFamilies_ι G c).trans (congrArg (_ ≫ ·) (hc c)))).mpr (hmem c).2.1) hsm ?_
    subst hGdef
    exact (hforget.precomp_of_quasicategory (collageCubesι n ▷ C)).symm_of_nerve.trans_of_nerve
      hpart
  refine ⟨G, hG, hα, fun c ↦ ?_, fun G' hG' α ↦ ?_⟩
  · obtain ⟨h₁, -, h₃, -, h₅⟩ := hmem c
    have e : upToFrOp n ≫ atVertex c ≫ G =
        atVertex c ≫ (upToFrOp n ≫ upOfFrOp n) ▷ C ≫ K := by
      subst hGdef; rfl
    obtain ⟨b, hb, hbK, hcol⟩ := h₅
    refine ⟨(hc c).symm ▸ h₁, (hc c).symm ▸ h₃, b, hb, ?_, hcol⟩
    rw [e]
    exact hbK.trans_of_nerve (hforget.precomp_of_quasicategory (atVertex c))
  · have hK' : (upToFrOp n ▷ C ≫ G') ≫ q = fst _ C ≫ collageBase n := by
      rw [Category.assoc, hG', whiskerRight_fst_assoc, upToFrOp_proj_collageBase]
    obtain ⟨h, h₀, h₁, hh, hi⟩ := huniv (upToFrOp n ▷ C ≫ G') hK'
      (α.precomp_of_quasicategory (cubesToFamilies n ▷ C))
    let T := upOfFrOp.{u + 1} n ▷ C ▷ Δ[1] ≫ h
    have T₀ : ι₀ ≫ T = G := by
      rw [ι₀_comp_assoc, h₀, hGdef]
    have T₁ : ι₁ ≫ T = G' := by
      rw [ι₁_comp_assoc, h₁, ← comp_whiskerRight_assoc, upOfFrOp_upToFrOp, id_whiskerRight,
        Category.id_comp]
    have hT : T ≫ q = fst _ _ ≫ fst _ C ≫ FrOp.proj n := by
      rw [Category.assoc, hh, whiskerRight_fst_assoc, whiskerRight_fst_assoc, hbase]
    have htr : ∀ (x : (FrOp.{u + 1} n) _⦋0⦌) (c : C _⦋0⦌),
        track T ((x, c) : (FrOp.{u + 1} n ⊗ C) _⦋0⦌) =
          track h (((upOfFrOp n).app _ x, c) : (collage.{u} n ⊗ C) _⦋0⦌) := fun x c ↦
      congrArg (h.app _) (Prod.ext (Prod.ext (σ_naturality_apply (upOfFrOp n) 0 x) rfl) rfl)
    refine ⟨T, T₀, T₁, hT, fun x c hx ↦ ?_⟩
    rcases hx with hx | hext
    swap
    · rw [htr]
      exact hi _ c (Or.inr hext)
    refine isEquivalenceEdge_track_of_singleCubes (T := T) hT
      (by rw [T₀]; exact isSymMonFunctor_member hsm hG hα)
      (by rw [T₁]; exact isSymMonFunctor_member hsm hG' α) c (fun w ↦ ?_) x hx
    rw [htr]
    exact isEquivalenceEdge_track_forget hq hh c
      (by rw [h₀]; exact (hmem c).2.2.2.1)
      ⟨_, h₁⟩ w (hi _ c (Or.inl (w.down.2 0)))

end FieldTheoryResults.DefectTriple
