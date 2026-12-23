/-
Products of the inclusion of a part with families that extend from it.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ExtendedFamilies

/-!
# Families extend along products

If families of maps on a part `U ⊆ X` extend to `X`, then so do families on
`(W ⊗ U) ∪ (W' ⊗ X)` to `W ⊗ X`, with the property at every vertex of `W`.

## Main results

* `FieldTheoryResults.DefectTriple.ExtendsFamilies.unionProd`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {X W E : SSet.{u}} {U : X.Subcomplex} {K : (X ⟶ E) → Prop}
  {K₁ : ((U : SSet.{u}) ⟶ E) → Prop}

/-- **Extension along a product with the inclusion of a part.**  Maps on `(W' ⊗ X) ∪ (W ⊗ U)`
with the properties at every vertex extend to maps on `W ⊗ X` with the property at every
vertex. -/
theorem ExtendsFamilies.unionProd (h : ExtendsFamilies U.ι K K₁) (W' : W.Subcomplex) :
    ExtendsFamilies (W'.unionProd U).ι
      (fun f : W ⊗ X ⟶ E => ∀ w, K (lift (SSet.const w) (𝟙 X) ≫ f))
      (fun f => (∀ w, K₁ (lift (SSet.const w) (𝟙 _) ≫ Subcomplex.unionProd.ι₁ W' U ≫ f)) ∧
        ∀ w, K (lift (SSet.const w) (𝟙 X) ≫ Subcomplex.unionProd.ι₂ W' U ≫ f)) :=
  fun T₀ T i _ f₀ f₁ hc h₀ h₁ => by
    classical
    let P := (W'.unionProd (Subcomplex.range i) : (W ⊗ T).Subcomplex)
    let val : ∀ d, (X ⊗ (P : SSet.{u})).obj d → E.obj d := fun d z =>
      if hw : z.2.1.1 ∈ W'.obj d then
        f₁.app d (⟨(z.2.1.1, z.1), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hw)⟩, z.2.1.2)
      else f₀.app d ((z.2.1.1, z.1), ((Subcomplex.mem_unionProd_iff _ _ _).1 z.2.2
        |>.resolve_right hw).choose)
    have hc' : ∀ d (w : W.obj d) (x : X.obj d) hm (t₀ : T₀.obj d),
        f₁.app d (⟨(w, x), hm⟩, i.app d t₀) = f₀.app d ((w, x), t₀) := fun d w x hm t₀ =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app hc d)
        ((⟨(w, x), hm⟩, t₀) : ((W'.unionProd U : SSet.{u}) ⊗ T₀).obj d)).symm
    have hinj : ∀ d, Function.Injective (i.app d) := fun d =>
      (mono_iff_injective _).1 inferInstance
    have hv₂ : ∀ d (x : X.obj d) (z : (P : SSet.{u}).obj d) (hw : z.1.1 ∈ W'.obj d),
        val d (x, z) = f₁.app d
          (⟨(z.1.1, x), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hw)⟩, z.1.2) :=
      fun d x z hw => dif_pos hw
    have hv₁ : ∀ d (x : X.obj d) (z : (P : SSet.{u}).obj d) (t₀ : T₀.obj d),
        i.app d t₀ = z.1.2 → val d (x, z) = f₀.app d ((z.1.1, x), t₀) := fun d x z t₀ ht => by
      by_cases hw : z.1.1 ∈ W'.obj d
      · rw [hv₂ d x z hw, ← hc' d z.1.1 x _ t₀, ht]
      · refine (dif_neg hw).trans (congrArg (fun a => f₀.app d ((z.1.1, x), a)) (hinj d ?_))
        exact (((Subcomplex.mem_unionProd_iff _ _ _).1 z.2).resolve_right hw).choose_spec.trans
          ht.symm
    let g₀ : X ⊗ (P : SSet.{u}) ⟶ E :=
      { app := fun d => ↾(val d)
        naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun ⟨x, z⟩ => by
          change val d' (X.map θ x, (P : SSet.{u}).map θ z) = E.map θ (val d (x, z))
          rcases (Subcomplex.mem_unionProd_iff _ _ _).1 z.2 with ⟨t₀, ht⟩ | hw
          · rw [hv₁ d x z t₀ ht, hv₁ d' _ _ (T₀.map θ t₀)
              ((NatTrans.naturality_apply i θ t₀).trans (congrArg (T.map θ) ht))]
            exact NatTrans.naturality_apply f₀ θ (((z.1.1, x), t₀) : ((W ⊗ X) ⊗ T₀).obj d)
          · rw [hv₂ d x z hw]
            refine (hv₂ d' _ _ ?_).trans (NatTrans.naturality_apply f₁ θ
              ((⟨(z.1.1, x), _⟩, z.1.2) : ((W'.unionProd U : SSet.{u}) ⊗ T).obj d))
            exact W'.map θ hw }
    obtain ⟨g, hgU, hgP, hgK⟩ := h (T₀ := (P : SSet.{u})) (T := W ⊗ T) P.ι g₀
      (lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _) ≫
        Subcomplex.unionProd.ι₁ W' U ▷ T ≫ f₁)
      (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, hx⟩, z⟩ => by
        change val d (x, z) = f₁.app d (⟨(z.1.1, x), _⟩, z.1.2)
        rcases (Subcomplex.mem_unionProd_iff _ _ _).1 z.2 with ⟨t₀, ht⟩ | hw
        · exact ((hv₁ d x z t₀ ht).trans (hc' d z.1.1 x _ t₀).symm).trans
            (congrArg (fun b => f₁.app d (_, b)) ht)
        · exact hv₂ d x z hw)
      (fun z => by
        rcases (Subcomplex.mem_unionProd_iff _ _ _).1 z.2 with ⟨t₀, ht⟩ | hw
        · refine (congrArg K ?_).mpr (h₀ t₀ z.1.1)
          refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
          exact hv₁ d x _ (T₀.map (SimplexCategory.const d.unop ⦋0⦌ 0).op t₀)
            ((NatTrans.naturality_apply i _ t₀).trans (congrArg (T.map _) ht))
        · refine (congrArg K ?_).mpr ((h₁ z.1.2).2 ⟨z.1.1, hw⟩)
          refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
          refine hv₂ d x _ ?_
          exact W'.map (SimplexCategory.const d.unop ⦋0⦌ 0).op hw)
      fun z => (congrArg K₁ (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => rfl)).mpr
        ((h₁ z.2).1 z.1)
    refine ⟨lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _)) ≫ g,
      ?_, ?_, fun t w => ?_⟩
    · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨w, x⟩, hm⟩, t⟩ => ?_
      rcases id ((Subcomplex.mem_unionProd_iff _ _ _).1 hm) with hx | hw
      · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hgU d)
          ((⟨x, hx⟩, (w, t)) : ((U : SSet.{u}) ⊗ (W ⊗ T)).obj d) :)
      · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hgP d) ((x, ⟨(w, t),
          (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hw)⟩) :
            (X ⊗ (P : SSet.{u})).obj d) :).trans ?_
        exact hv₂ d x _ hw
    · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨w, x⟩, t₀⟩ => ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hgP d) ((x, ⟨(w, i.app d t₀),
        (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ⟨t₀, rfl⟩)⟩) :
          (X ⊗ (P : SSet.{u})).obj d) :).trans ?_
      exact hv₁ d x _ t₀ rfl
    · refine (congrArg K ?_).mpr (hgK ((w, t) : (W ⊗ T) _⦋0⦌))
      exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl
end FieldTheoryResults.DefectTriple

end
