import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj
import Canon.HigherCat.GammaComplete
import Canon.CobordismProgram.InvertibleTheories.Witnesses.PicardBasic
import Canon.Lemmas.CobordismProgram.Invertible.CoherentValues
import Canon.Lemmas.HigherCat.GammaMonoidFunctor
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.ParallelPairsDiagonal

/-!
# Invertible theories are functors to the maximal Picard subgroupoid

For a symmetric monoidal `(∞, n)`-category `C`, invertibility of objects and of morphisms
depends only on path components, so the maximal Picard subgroupoid is at every level a union of
components. A homotopy coherent functor with invertible values at the objects and at the
morphisms therefore takes all its values there: composition with the inclusion identifies the
space of symmetric monoidal functors to the maximal Picard subgroupoid with the full simplicial
subset of invertible theories.

## Main statements

* `CobordismProgram.isInvertibleObj_congr_of_π₀_mk_eq`,
  `CobordismProgram.isInvertible_cellLine_congr_of_π₀_mk_eq`: invariance under paths.
* `CobordismProgram.mem_range_postcomp_inclusion_iff`: the image of composition with the
  inclusion.
* `CobordismProgram.exists_iso_invertibleTheories`: the identification.
-/

open CategoryTheory Simplicial MonoidalCategory Opposite HigherCat
open HigherCat.NUpleSimplicialSpace

universe u

namespace CobordismProgram

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- In a symmetric monoidal n-fold Segal space equivalent objects are invertible together. -/
theorem isInvertibleObj_congr (hC : IsNFoldSegal (C.obj (1 : ℕ))) {x x' : (C.obj (1 : ℕ)).Obj}
    (h : IsEquivalentObj (C.obj (1 : ℕ)) x x') : IsInvertibleObj C x ↔ IsInvertibleObj C x' := by
  constructor
  · rintro ⟨y, p, e, h₁, h₂, h₃⟩
    exact ⟨y, p, e, h₁.trans_of_isNFoldSegal hC h, h₂, h₃⟩
  · rintro ⟨y, p, e, h₁, h₂, h₃⟩
    exact ⟨y, p, e, h₁.trans_of_isNFoldSegal hC h.symm, h₂, h₃⟩

/-- Objects in one path component of the space of objects are invertible together. -/
theorem isInvertibleObj_congr_of_π₀_mk_eq (hC : IsNFoldSegal (C.obj (1 : ℕ)))
    {x x' : (C.obj (1 : ℕ)).Obj} (h : SSet.π₀.mk x = SSet.π₀.mk x') :
    IsInvertibleObj C x ↔ IsInvertibleObj C x' := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel a b hab => exact isInvertibleObj_congr hC (isEquivalentObj_of_edge _ hab.some)
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Morphisms in one path component of their space are invertible together. -/
theorem isInvertible_cellLine_congr_of_π₀_mk_eq (hC : IsCompleteNFoldSegal (C.obj (1 : ℕ)))
    (j : ℕ) {e e' : (((C.obj (1 : ℕ)).cellLine j) _⦋1⦌) _⦋0⦌}
    (h : SSet.π₀.mk e = SSet.π₀.mk e') :
    IsInvertible ((C.obj (1 : ℕ)).cellLine j) e ↔
      IsInvertible ((C.obj (1 : ℕ)).cellLine j) e' :=
  isInvertible_congr_of_π₀_mk_eq (fun _ => hC.2.1 _) h

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The value of a theory at every vertex of every level is kept in the maximal Picard
subgroupoid when the theory is invertible. -/
theorem evalAt_mem_range_inclusion (hC : IsSymmetricMonoidalComplete C)
    {Z : (symmMonoidalFun A C).Obj} (hZ : symmMonoidalFun.IsInvertibleTheory Z)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (a : ((Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))).obj d) _⦋0⦌) :
    (coherentNat.evalAt (G := Functor.uncurry.obj C) d a).app (op ⦋0⦌) Z ∈
      Set.range (((Functor.uncurry.map (picardSubgroupoid.inclusion C)).app d).app (op ⦋0⦌)) := by
  obtain ⟨k, m⟩ := d
  refine (Picard.mem_range_inclusion_iff C k m _ _).2 fun φ v => ?_
  obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
  have key : ∀ {i : Fin n → SimplexCategory} (g : i ⟶ m.unop),
      ∃ p : ((A.obj (1 : ℕ)).obj (op i)) _⦋0⦌,
        SSet.π₀.mk ((symmMonoidalFun.evalAt C (op i) p).app (op ⦋0⦌) Z) =
          SSet.π₀.mk (picardSubgroupoid.part C φ g (𝟙 ⦋0⦌)
            ((coherentNat.evalAt (G := Functor.uncurry.obj C) (k, m) a).app (op ⦋0⦌) Z)) := by
    intro i g
    let f : ((k, m) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶ ((1 : ℕ), op i) := (φ, g.op)
    let b := ((Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))).map f).app (op ⦋0⦌) a
    have hb : b = (b.1, ULift.up (Quot.mk _ (toZero i))) :=
      Prod.ext rfl (ULift.ext _ _
        ((subsingleton_cellSet_zeroIndex n (op i)).elim _ _))
    refine ⟨b.1, ?_⟩
    have h := coherentNat.π₀_mk_evalAt_map Z f a
    have h' := (congrArg (fun c => SSet.π₀.mk
      ((coherentNat.evalAt (G := Functor.uncurry.obj C) _ c).app (op ⦋0⦌) Z)) hb).symm.trans h
    refine h'.trans (congrArg SSet.π₀.mk ?_)
    unfold picardSubgroupoid.part
    rw [op_id, CategoryTheory.Functor.map_id]
    rfl
  refine ⟨fun g => ?_, fun j hj hjn g => ?_⟩
  · obtain ⟨p, hp⟩ := key g
    exact (isInvertibleObj_congr_of_π₀_mk_eq (hC.1.1 _) hp).1 (hZ.1 p)
  · obtain ⟨p, hp⟩ := key g
    exact (isInvertible_cellLine_congr_of_π₀_mk_eq (hC.2 _) j hp).1 (hZ.2 j hj hjn p)

/-- Composition with the inclusion of the maximal Picard subgroupoid, on the spaces of symmetric
monoidal functors, is injective. -/
theorem postcomp_inclusion_app_injective (Δ : SimplexCategoryᵒᵖ) :
    Function.Injective (((coherentNat.postcomp _
      (Functor.uncurry.map (picardSubgroupoid.inclusion C)) :
        (symmMonoidalFun A (picardSubgroupoid C)).core ⟶ (symmMonoidalFun A C).core)).app Δ) :=
  coherentNat_postcomp_app_injective _
    (fun d => (inferInstanceAs (Mono (picardSubgroupoid.level C d.1 d.2).ι))) Δ

/-- **Invertible theories are the functors to the maximal Picard subgroupoid**: a simplex of the
space of symmetric monoidal functors to `C` comes from the maximal Picard subgroupoid exactly
when all its vertices are invertible theories. -/
theorem mem_range_postcomp_inclusion_iff (hC : IsSymmetricMonoidalComplete C)
    {q : SimplexCategory} (Z : (symmMonoidalFun A C).core.obj (op q)) :
    Z ∈ Set.range (((coherentNat.postcomp _
        (Functor.uncurry.map (picardSubgroupoid.inclusion C)) :
          (symmMonoidalFun A (picardSubgroupoid C)).core ⟶ (symmMonoidalFun A C).core)).app
        (op q)) ↔
      ∀ v : ⦋0⦌ ⟶ q,
        symmMonoidalFun.IsInvertibleTheory ((symmMonoidalFun A C).core.map v.op Z) := by
  constructor
  · rintro ⟨W, rfl⟩ v
    refine (congrArg symmMonoidalFun.IsInvertibleTheory ?_).mp
      (Picard.isInvertibleTheory_postcomp_inclusion C
        ((symmMonoidalFun A (picardSubgroupoid C)).core.map v.op W))
    exact NatTrans.naturality_apply (coherentNat.postcomp _
      (Functor.uncurry.map (picardSubgroupoid.inclusion C)) :
        (symmMonoidalFun A (picardSubgroupoid C)).core ⟶ (symmMonoidalFun A C).core) v.op W
  · intro h
    exact (mem_range_coherentNat_postcomp_iff _
      (fun d => (inferInstanceAs (Mono (picardSubgroupoid.level C d.1 d.2).ι)))
      (fun d q s hs => (Picard.mem_range_inclusion_iff_forall_vertex C d.1 d.2
        s).2 hs) Z).2 fun v d a => evalAt_mem_range_inclusion hC (h v) d a

/-- Composition with the inclusion is an isomorphism from the space of symmetric monoidal
functors to the maximal Picard subgroupoid onto the simplicial subset `S` of those simplices
whose vertices are invertible theories. -/
theorem exists_iso_invertibleTheories (hC : IsSymmetricMonoidalComplete C)
    (S : (symmMonoidalFun A C).core.Subcomplex)
    (hS : ∀ (q : SimplexCategory) (Z : (symmMonoidalFun A C).core.obj (op q)),
      Z ∈ S.obj (op q) ↔ ∀ v : ⦋0⦌ ⟶ q,
        symmMonoidalFun.IsInvertibleTheory ((symmMonoidalFun A C).core.map v.op Z)) :
    ∃ e : (symmMonoidalFun A (picardSubgroupoid C)).core ≅ (S : SSet.{u}),
      e.hom ≫ S.ι = coherentNat.postcomp _
        (Functor.uncurry.map (picardSubgroupoid.inclusion C)) := by
  let π : (symmMonoidalFun A (picardSubgroupoid C)).core ⟶ (symmMonoidalFun A C).core :=
    coherentNat.postcomp _ (Functor.uncurry.map (picardSubgroupoid.inclusion C))
  have hle : SSet.Subcomplex.range π ≤ S := by
    rintro ⟨q⟩ _ ⟨W, rfl⟩
    exact (hS q _).2 ((mem_range_postcomp_inclusion_iff hC _).1 ⟨W, rfl⟩)
  have : ∀ q, IsIso ((SSet.Subcomplex.lift π hle).app q) := by
    rintro ⟨q⟩
    rw [isIso_iff_bijective]
    refine ⟨fun a b h => postcomp_inclusion_app_injective _ (congrArg Subtype.val h), ?_⟩
    rintro ⟨Z, hZ⟩
    obtain ⟨W, hW⟩ := (mem_range_postcomp_inclusion_iff hC Z).2 ((hS q Z).1 hZ)
    exact ⟨W, Subtype.ext hW⟩
  have : IsIso (SSet.Subcomplex.lift π hle) := NatIso.isIso_of_isIso_app _
  exact ⟨asIso (SSet.Subcomplex.lift π hle), SSet.Subcomplex.lift_ι π hle⟩

end CobordismProgram
