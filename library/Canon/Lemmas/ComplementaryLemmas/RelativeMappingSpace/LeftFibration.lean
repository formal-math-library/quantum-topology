import Canon.Lemmas.ComplementaryLemmas.RelativeMappingSpace.Contraction
import Canon.Lemmas.ComplementaryLemmas.RelativeMappingSpace.FixedEnds
import Canon.Lemmas.ComplementaryLemmas.RelativeMappingSpace.Lifting
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration

/-!
# The relative mapping space is a left fibration

For functors `X`, `Y : C ⟶ M` of quasi-categories the relative mapping space is a left fibration
over `C`, so it is the unstraightening of a functor to spaces.

## Main result

* `ComplementaryLemmas.RelativeMappingSpace.leftFibrations_proj`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat

namespace ComplementaryLemmas.RelativeMappingSpace

variable {C M : SSet.{u}}

/-- The horn of the interval at `0` consists of the simplices with all vertices `0`. -/
theorem mem_horn_one_zero_iff {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj d) :
    t ∈ (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj d ↔
      ∀ k, (stdSimplex.asOrderHom t k : Fin 2) = 0 := by
  rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
  simp only [Set.mem_union, Set.mem_singleton_iff, not_or, Set.mem_range, not_exists]
  constructor
  · rintro ⟨j, hj, hj₀⟩ k
    have key : ∀ j i : Fin 2, j ≠ 0 → i ≠ j → i = 0 := by decide
    exact key j _ hj₀ (hj k)
  · exact fun h ↦ ⟨1, fun k hk ↦ absurd ((h k).symm.trans hk) (by decide), by decide⟩

/-- **The relative mapping space of two functors is a left fibration over the source.** -/
theorem leftFibrations_proj [Quasicategory C] [Quasicategory M] (X Y : C ⟶ M) :
    leftFibrations (relativeMappingSpace.proj X Y) := by
  refine leftFibrations_of_homotopy_lift _ fun n A g w v hg hw hgw ↦ ?_
  obtain ⟨u, hu₁, hu₂, hup⟩ := exists_desc_unionProd A 0 horn_one_zero_ι g w v hgw hg hw
  let S : (Δ[1] ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
    (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).unionProd A
  obtain ⟨H, hH₁, hHs, hHt⟩ := exists_contraction v
  obtain ⟨l, hl, hlp⟩ := exists_lift (S := S) (l := u) (f := v) hup fun G h₀ h₁ ↦ by
    let S' := arrowsFromPart S v
    have hstart (d : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj d) (z : (arrowsFrom v).obj d)
        (h : (∀ k, (stdSimplex.asOrderHom s k : Fin 2) = 0) ∨ z ∈ S'.obj d) :
        H.app d (s, z) ∈ S'.obj d := by
      have e : (arrowsFrom.start v).app d (H.app d (s, z)) =
          (contract _).app d (s, (arrowsFrom.start v).app d z) :=
        congrArg (fun φ : Δ[1] ⊗ arrowsFrom v ⟶ _ ↦ φ.app d (s, z)) hHs
      change (arrowsFrom.start v).app d (H.app d (s, z)) ∈ S.obj d
      rw [e]
      refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
      rcases h with h | h
      · exact Or.inr ((mem_horn_one_zero_iff _).2 fun k ↦ if_pos (h k))
      · rcases (Subcomplex.mem_unionProd_iff _ _ _).1 h with h | h
        · exact Or.inl h
        · refine Or.inr ((mem_horn_one_zero_iff _).2 fun k ↦ ?_)
          exact (asOrderHom_pullToZero 1 _ k).trans
            (ite_eq_left_iff.2 fun _ ↦ (mem_horn_one_zero_iff _).1 h k)
    have hmem : Subcomplex.range ((Δ[1] : SSet.{u}) ◁ S'.ι ≫ H) ≤ S' := by
      rintro d _ ⟨⟨s, z⟩, rfl⟩
      exact hstart d s z.1 (Or.inr z.2)
    have hmem₀ : Subcomplex.range (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H) ≤
        S' := by
      rintro d _ ⟨z, rfl⟩
      exact hstart d _ z (Or.inl fun _ ↦ rfl)
    let r : arrowsFrom v ⟶ (S' : SSet.{u}) := Subcomplex.lift _ hmem₀
    let HS : Δ[1] ⊗ (S' : SSet.{u}) ⟶ (S' : SSet.{u}) := Subcomplex.lift _ hmem
    obtain ⟨F, hF₀, hF₁, hF⟩ := exists_transformation_extension S' (x := arrowsFrom.target v ≫ X)
      (y := arrowsFrom.target v ≫ Y) (r ▷ Δ[1] ≫ G)
      (by
        rw [ι₀_comp_assoc, h₀]
        exact (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫= hHt) =≫ X)
      (by
        rw [ι₁_comp_assoc, h₁]
        exact (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫= hHt) =≫ Y)
      (lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ HS) (snd _ _ ≫ snd _ _) ≫ G)
      (by
        ext d ⟨s, z⟩
        exact (congrArg (fun φ : (S' : SSet.{u}) ⟶ M ↦ φ.app d (HS.app d (s, z))) h₀).trans
          (congrArg (fun φ : Δ[1] ⊗ arrowsFrom v ⟶ C ↦ X.app d (φ.app d (s, z.1))) hHt))
      (by
        ext d ⟨s, z⟩
        exact (congrArg (fun φ : (S' : SSet.{u}) ⟶ M ↦ φ.app d (HS.app d (s, z))) h₁).trans
          (congrArg (fun φ : Δ[1] ⊗ arrowsFrom v ⟶ C ↦ Y.app d (φ.app d (s, z.1))) hHt))
      rfl
    refine ⟨F, hF₀, hF₁, hF.trans ?_⟩
    ext d ⟨z, t⟩
    refine congrArg (fun a ↦ G.app d (a, t)) (Subtype.ext ?_)
    exact congrArg (fun φ : arrowsFrom v ⟶ arrowsFrom v ↦ φ.app d z.1) hH₁
  refine ⟨l, ?_, ?_, hlp⟩
  · rw [← Subcomplex.unionProd.ι₁_ι_assoc, hl, hu₁]
  · have e := lift (SSet.const hornZeroVertex) (𝟙 _) ≫= hu₂
    rw [lift_snd_assoc, Category.id_comp, ← hl] at e
    exact Eq.trans (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ rfl) e

end ComplementaryLemmas.RelativeMappingSpace
