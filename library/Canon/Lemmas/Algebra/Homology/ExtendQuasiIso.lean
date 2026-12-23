import Canon.Lemmas.Algebra.Homology.MapExtend
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Maps from an abelian group to a complex concentrated in degrees `[-n, 0]`

Let `L` be a complex vanishing above degree `n` and `G` an additive functor to abelian groups.
Shifted to end in degree `0`, the complex `G L` is resolved by an abelian group `A` as soon as it
is exact below degree `n` and `A` maps bijectively onto the cokernel of its last differential.

## Main results

* `CategoryTheory.ShortComplex.quasiIso_of_isIso_comp_cokernel`
* `CochainComplex.quasiIso_single_map_extend`
-/

universe w v u

open CategoryTheory Limits ComplexShape

noncomputable section

namespace CategoryTheory.ShortComplex

variable {C : Type*} [Category C] [Abelian C] {S₁ S₂ : ShortComplex C}

/-- Between complexes whose maps vanish, except possibly the first map of the target, a map is a
quasi-isomorphism if it identifies the middle object with the cokernel of that map. -/
theorem quasiIso_of_isIso_comp_cokernel (φ : S₁ ⟶ S₂) (hf₁ : S₁.f = 0) (hg₁ : S₁.g = 0)
    (hg₂ : S₂.g = 0) {c : CokernelCofork S₂.f} (hc : IsColimit c) (h : IsIso (φ.τ₂ ≫ c.π)) :
    QuasiIso φ :=
  let γ : RightHomologyMapData φ (RightHomologyData.ofZeros S₁ hf₁ hg₁)
      (RightHomologyData.ofIsColimitCokernelCofork S₂ hg₂ c hc) :=
    { φQ := φ.τ₂ ≫ c.π
      φH := φ.τ₂ ≫ c.π
      commp := Category.id_comp _
      commg' := by
        rw [RightHomologyData.ofIsColimitCokernelCofork_g', RightHomologyData.ofZeros_g',
          comp_zero, zero_comp]
      commι := (Category.comp_id _).trans (Category.id_comp _).symm }
  γ.quasiIso_iff.2 h

end CategoryTheory.ShortComplex

namespace CochainComplex

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasZeroObject V] (G : V ⥤ Ab.{w})
  [G.Additive]

/-- A map into the last degree of a complex shifted to end in degree `0` is a quasi-isomorphism if
the complex is exact below that degree and the map is bijective onto the cokernel there. -/
theorem quasiIso_single_map_extend (L : CochainComplex V ℕ) {n : ℕ}
    (hL : ∀ i, n < i → IsZero (L.X i)) {A : AddCommGrpCat.{w}}
    (φ : (HomologicalComplex.single Ab.{w} (up ℤ) 0).obj A ⟶
      (G.mapHomologicalComplex (up ℤ)).obj (L.extend (embeddingUpIntGE (-(n : ℤ)))))
    (ψ : A → G.obj (L.X n))
    (hφ : ∀ a, G.map (L.extendXIso (embeddingUpIntGE (-(n : ℤ))) (i := n) (i' := 0) (by simp)).hom
      (φ.f 0 ((HomologicalComplex.singleObjXSelf (up ℤ) 0 A).inv a)) = ψ a)
    (hex : ∀ i < n, ∀ x, G.map (L.d i (i + 1)) x = 0 →
      ∃ y, G.map (L.d ((up ℕ).prev i) i) y = x)
    (hinj : ∀ a y, G.map (L.d ((up ℕ).prev n) n) y = ψ a → a = 0)
    (hsurj : ∀ x, ∃ a y, ψ a = x + G.map (L.d ((up ℕ).prev n) n) y) : QuasiIso φ := by
  let e := embeddingUpIntGE (-(n : ℤ))
  let M := (G.mapHomologicalComplex (up ℕ)).obj L
  have hn : e.f n = 0 := by simp [e]
  let χ := φ ≫ (HomologicalComplex.mapExtendIso G L e).hom
  suffices QuasiIso χ from quasiIso_of_comp_right φ (HomologicalComplex.mapExtendIso G L e).hom
  have hM : ∀ i, n < i → IsZero (M.X i) := fun i hi => G.map_isZero (hL i hi)
  refine ⟨fun m => ?_⟩
  by_cases hm : m = 0
  · subst hm
    have h1 : IsZero ((M.extend e).X 1) :=
      (hM (n + 1) n.lt_succ_self).of_iso (M.extendXIso e (by simp [e]))
    rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp)]
    refine ShortComplex.quasiIso_of_isIso_comp_cokernel _
      (HomologicalComplex.single_obj_d (c := up ℤ) ..)
      (HomologicalComplex.single_obj_d (c := up ℤ) ..) (h1.eq_of_tgt _ _)
      (HomologicalComplex.extend.rightHomologyData.isColimitCokernelCofork M e hn
        (i := (up ℕ).prev n) (i' := -1) rfl (by simp) _ (cokernelIsCokernel _)) ?_
    change IsIso (χ.f 0 ≫ (M.extendXIso e hn).hom ≫ cokernel.π (M.d ((up ℕ).prev n) n))
    have hχ : χ.f 0 ≫ (M.extendXIso e hn).hom =
        φ.f 0 ≫ G.map (L.extendXIso e hn).hom := by
      change (φ.f 0 ≫ (HomologicalComplex.mapExtendXIso G L e 0).hom) ≫ _ = _
      rw [HomologicalComplex.mapExtendXIso_eq G L e hn, Category.assoc]
      refine congrArg (φ.f 0 ≫ ·) ?_
      exact (Category.assoc _ _ _).trans
        ((congrArg (G.map (L.extendXIso e hn).hom ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))
    have hψ : ∀ z, G.map (L.extendXIso e hn).hom (φ.f 0 z) =
        ψ ((HomologicalComplex.singleObjXSelf (up ℤ) 0 A).hom z) := fun z =>
      Eq.trans (congrArg (fun w => G.map (L.extendXIso e hn).hom (φ.f 0 w))
        (ConcreteCategory.congr_hom
          (HomologicalComplex.singleObjXSelf (up ℤ) 0 A).hom_inv_id z).symm) (hφ _)
    rw [← Category.assoc, hχ]
    let π := cokernel.π (M.d ((up ℕ).prev n) n)
    have hker : ∀ x, π x = 0 → ∃ y, M.d ((up ℕ).prev n) n y = x :=
      (ShortComplex.ab_exact_iff _).1
        ((ShortComplex.mk _ π (cokernel.condition _)).exact_of_g_is_cokernel
          (cokernelIsCokernel _))
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, fun c => ?_⟩
    · refine (injective_iff_map_eq_zero _).2 fun z (hz : π _ = 0) => ?_
      obtain ⟨y, hy⟩ := hker _ hz
      exact (ConcreteCategory.bijective_of_isIso
        (HomologicalComplex.singleObjXSelf (up ℤ) 0 A).hom).1
          ((hinj _ y (hy.trans (hψ z))).trans (map_zero _).symm)
    · obtain ⟨x, rfl⟩ := (AddCommGrpCat.epi_iff_surjective π).1 inferInstance c
      obtain ⟨a, y, hay⟩ := hsurj x
      refine ⟨(HomologicalComplex.singleObjXSelf (up ℤ) 0 A).inv a, ?_⟩
      change π (G.map (L.extendXIso e hn).hom (φ.f 0 _)) = π x
      rw [hφ, hay]
      refine (map_add π.hom x _).trans ?_
      exact (congrArg (π x + ·) (ConcreteCategory.congr_hom
        (cokernel.condition (M.d ((up ℕ).prev n) n)) y)).trans (add_zero _)
  · refine (quasiIsoAt_iff_exactAt _ _
      (HomologicalComplex.exactAt_single_obj (up ℤ) 0 _ m hm)).2 ?_
    by_cases hi : ∃ i, e.f i = m
    · obtain ⟨i, hi⟩ := hi
      refine (HomologicalComplex.extend_exactAt_iff M e hi).2 ?_
      by_cases hin : i < n
      · rw [M.exactAt_iff' ((up ℕ).prev i) i (i + 1) rfl (by simp), ShortComplex.ab_exact_iff]
        exact hex i hin
      · exact ShortComplex.exact_of_isZero_X₂ _
          (hM i (by simp only [e, embeddingUpIntGE_f] at hi; omega))
    · exact HomologicalComplex.extend_exactAt M e m fun i hi' => hi ⟨i, hi'⟩

end CochainComplex
