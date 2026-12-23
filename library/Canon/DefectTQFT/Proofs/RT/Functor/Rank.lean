/-
Spanning fillings bound the dimension of a space of a universal construction.
-/
import Canon.DGGPR.CobordismFunctor
import Canon.DGGPR.Proofs.Universal.Theory

/-!
# The dimension of a space with spanning fillings

In a universal construction the vectors of the fillings of a family that spans beside every
surface span the space of their surface.

## Main results

* `DGGPR.Universal.span_vector_of_spansBeside`.
* `DefectTQFT.finrank_le_of_spansBeside`.
-/

open CategoryTheory MonoidalCategory Canon.SpinTQFT Canon.SpinTQFT.Space

noncomputable section

universe w v u

namespace DGGPR.Universal

section

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] {k : Type w} [Field k]
  {τ : (𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) → k}

/-- The vectors of a family from the unit that spans beside every object span. -/
theorem span_vector_of_spansBeside (hmul : ∀ f g : 𝟙_ 𝒞 ⟶ 𝟙_ 𝒞, τ (f ≫ g) = τ f * τ g)
    {S : 𝒞} {ι : Type*} {g : ι → (𝟙_ 𝒞 ⟶ S)} (hg : SpansBeside τ g) :
    Submodule.span k (Set.range fun a => vector τ (g a)) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  have hv : map (ρ_ S).inv v ∈ ⨆ a, LinearMap.range (map (τ := τ) (g a ▷ 𝟙_ 𝒞)) :=
    (hg (𝟙_ 𝒞)).symm ▸ Submodule.mem_top
  have hid : map (τ := τ) (ρ_ S).hom (map (ρ_ S).inv v) = v := by
    rw [map_map, Iso.inv_hom_id, Space.map_id, LinearMap.id_apply]
  rw [← hid]
  refine Submodule.mem_comap.1 (SetLike.le_def.1 ?_ hv)
  refine iSup_le fun a => ?_
  rintro _ ⟨z, rfl⟩
  rw [Submodule.mem_comap, map_map, MonoidalCategory.rightUnitor_naturality, ← map_map]
  have h : ∀ x : 𝟙_ 𝒞 ⟶ 𝟙_ 𝒞, vector τ (x ≫ g a) = τ x • vector τ (g a) := fun x =>
    ext_evaluate fun y => by simp [hmul, Category.assoc]
  have hmap : LinearMap.range (map (τ := τ) (g a)) ≤
      Submodule.span k (Set.range fun b => vector τ (g b)) := by
    rintro _ ⟨z, rfl⟩
    refine (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun
      (hom_ext (f := (Submodule.span k (Set.range fun b => vector τ (g b))).mkQ ∘ₗ map (g a))
        (g := 0) fun x => ?_) z)
    rw [LinearMap.zero_apply, LinearMap.comp_apply, map_vector, h, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  exact hmap ⟨_, rfl⟩

end

end DGGPR.Universal

namespace DefectTQFT

open DGGPR DGGPR.Universal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {k : Type w} [Field k] {L : CobordismLaws C}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}
  {obj : DecoratedSurface C → ModuleCat.{w} k}
  {mapA : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
    M.IsAdmissible → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}

/-- **Spanning fillings bound the dimension.** -/
theorem finrank_le_of_spansBeside (hA : IsAdmissibleTQFT obj mapA μ u)
    (hspan : ∀ S : DecoratedSurface C,
      Submodule.span k {x : obj S | ∃ (M : DecoratedCobordism DecoratedSurface.empty S)
        (hM : M.IsAdmissible), x = (u.hom ≫ mapA M hM).hom (1 : k)} = ⊤)
    (hsep : ∀ (S : DecoratedSurface C) (x : obj S),
      (∀ (N : DecoratedCobordism S DecoratedSurface.empty) (hN : N.IsAdmissible),
        (mapA N hN).hom x = 0) → x = 0)
    (hcongr : ∀ X X' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, X.IsAdmissible → X'.IsAdmissible → X.IsDiffeomorphic X' → Z X = Z X')
    (hmul : ∀ f g : 𝟙_ (Cob L) ⟶ 𝟙_ (Cob L),
      value hcongr (f ≫ g) = value hcongr f * value hcongr g)
    (hval : ∀ (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty) (hX : X.IsAdmissible),
        u.hom ≫ mapA X hX ≫ u.inv = Z X • 𝟙 (𝟙_ (ModuleCat.{w} k)))
    {S : DecoratedSurface C} {n : ℕ} {g : Fin n → (𝟙_ (Cob L) ⟶ ⟨S⟩)}
    (hg : SpansBeside (value hcongr) g) : Module.finrank k (obj S) ≤ n := by
  choose G hG hgG using fun a => Cob.exists_homMk (g a)
  let vec : Fin n → obj S := fun a => (u.hom ≫ mapA (G a) (hG a)).hom (1 : k)
  have hpair : ∀ (M : DecoratedCobordism DecoratedSurface.empty S) (hM : M.IsAdmissible)
      (N : DecoratedCobordism S DecoratedSurface.empty) (hN : N.IsAdmissible),
      (mapA N hN).hom ((u.hom ≫ mapA M hM).hom (1 : k)) =
        value hcongr (Cob.homMk (L := L) (S := 𝟙_ (Cob L)) (T := ⟨S⟩) M hM ≫
          Cob.homMk (S := ⟨S⟩) (T := 𝟙_ (Cob L)) N hN) • u.hom.hom (1 : k) := fun M hM N hN => by
    let X := Cob.glue ⟨M, hM⟩ ⟨N, hN⟩
    have hX : M.IsGluing N X.1 := Cob.isGluing_glue ⟨M, hM⟩ ⟨N, hN⟩
    show _ = Z X.1 • u.hom.hom (1 : k)
    have h := congrArg (fun r => (r ≫ u.hom).hom (1 : k)) (hval X.1 X.2)
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Linear.smul_comp,
      Category.id_comp, hA.map_comp M N X.1 hM hN X.2 hX] at h
    exact h
  have hv : Submodule.span k (Set.range vec) = ⊤ := by
    refine eq_top_iff.2 ((hspan S).ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨M, hM, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun k |>.1
      ((span_vector_of_spansBeside hmul hg).ge
        (Submodule.mem_top (x := vector (value hcongr)
          (Cob.homMk (L := L) (S := 𝟙_ (Cob L)) (T := ⟨S⟩) M hM))))
    suffices h : ∑ a, c a • vec a = (u.hom ≫ mapA M hM).hom (1 : k) from
      h ▸ Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    refine sub_eq_zero.1 (hsep S _ fun N hN => ?_)
    have he := congrArg (evaluate (Cob.homMk (S := ⟨S⟩) (T := 𝟙_ (Cob L)) N hN)) hc
    simp only [map_sum, map_smul, evaluate_vector, smul_eq_mul] at he
    simp only [vec, map_sub, map_sum, map_smul, hpair, smul_smul, hgG]
    rw [← Finset.sum_smul, he, sub_self]
  exact (finrank_range_le_card (R := k) vec).trans' (by rw [Set.finrank, hv, finrank_top]) |>.trans
    (Fintype.card_fin n).le

end DefectTQFT

end
