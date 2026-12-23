import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct

/-!
# Thickening a quasicategory by a codiscrete category

For a quasicategory `C` and a point `t` of a type `T` the inclusion `C ⟶ C ⊗ N(T̃)` at `t` into
the product with the nerve of the codiscrete category on `T` is an equivalence.

## Main results

* `InfinityCat.ProductLocalization.isEquivalence_lift_id_const`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.ProductLocalization

variable {X C : SSet.{u}} {T : Type u}

/-- The map to the nerve of a codiscrete category with given values at the vertices. -/
def toCodiscrete (f : X _⦋0⦌ → T) : X ⟶ nerve (Codiscrete T) where
  app m := ↾fun x => Codiscrete.equivFun.symm fun k =>
    f (X.map (SimplexCategory.const ⦋0⦌ m.unop k).op x)
  naturality m m' φ := by
    refine ConcreteCategory.hom_ext _ _ fun x => Codiscrete.equivFun.injective (funext fun k => ?_)
    refine congrArg f ?_
    exact ((Functor.map_comp_apply X φ (SimplexCategory.const ⦋0⦌ m'.unop k).op x).symm.trans
      (congrArg (fun g => X.map g x) (Quiver.Hom.unop_inj
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)))))

/-- The map with given values at the vertices has these values. -/
theorem toCodiscrete_app_vertex (f : X _⦋0⦌ → T) (x : X _⦋0⦌) :
    ((toCodiscrete f).app _ x).obj 0 = Codiscrete.mk (f x) := by
  refine Codiscrete.ext (congrArg f ?_)
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id]
  exact X.map_id_apply _ x

/-- An edge of a product with a degenerate first component and second component in the nerve of
a codiscrete category is invertible. -/
theorem isInvertibleEdge_of_fst_eq {x y : (C ⊗ nerve (Codiscrete T) : SSet.{u}) _⦋0⦌}
    (e : Edge x y) (c : C _⦋0⦌) (hc : e.edge.1 = C.σ 0 c) : IsInvertibleEdge e := by
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  obtain rfl : x₁ = c :=
    ((congrArg Prod.fst e.src_eq).symm.trans (congrArg (C.δ 1) hc)).trans
      (SSet.δ_comp_σ_succ_apply (i := 0) c)
  obtain rfl : y₁ = x₁ :=
    ((congrArg Prod.fst e.tgt_eq).symm.trans (congrArg (C.δ 0) hc)).trans
      (SSet.δ_comp_σ_self_apply (i := 0) x₁)
  have ext₁ : ∀ {a b : (nerve (Codiscrete T)) _⦋1⦌}, (a.obj 0).as = (b.obj 0).as →
      (a.obj 1).as = (b.obj 1).as → a = b := fun h₀ h₁ =>
    Codiscrete.equivFun.injective (funext fun k => by fin_cases k <;> assumption)
  have vext : ∀ {a b : (nerve (Codiscrete T)) _⦋0⦌}, (a.obj 0).as = (b.obj 0).as → a = b :=
    fun h => Codiscrete.equivFun.injective (funext fun k => by
      obtain rfl : k = 0 := Fin.fin_one_eq_zero k
      exact h)
  let back : (nerve (Codiscrete T)) _⦋1⦌ :=
    Codiscrete.equivFun.symm ![(y₂.obj 0).as, (x₂.obj 0).as]
  have hb₁ : (nerve (Codiscrete T)).δ 1 back = y₂ := vext rfl
  have hb₀ : (nerve (Codiscrete T)).δ 0 back = x₂ := vext rfl
  let g : Edge (X := (C ⊗ nerve (Codiscrete T) : SSet.{u})) (y₁, y₂) (y₁, x₂) :=
    Edge.mk (C.σ 0 y₁, back) (Prod.ext (SSet.δ_comp_σ_succ_apply (i := 0) y₁) hb₁)
      (Prod.ext (SSet.δ_comp_σ_self_apply (i := 0) y₁) hb₀)
  let t := Edge.CompStruct.idCompId y₁
  have hx : (e.edge.2.obj 0).as = (x₂.obj 0).as :=
    congrArg (fun v => (v.2.obj 0).as) e.src_eq
  have hy : (e.edge.2.obj 1).as = (y₂.obj 0).as :=
    congrArg (fun v => (v.2.obj 0).as) e.tgt_eq
  refine ⟨g, g, ⟨Edge.CompStruct.mk
      (t.simplex, Codiscrete.equivFun.symm ![(x₂.obj 0).as, (y₂.obj 0).as, (x₂.obj 0).as])
      ?_ ?_ ?_⟩, ⟨Edge.CompStruct.mk
      (t.simplex, Codiscrete.equivFun.symm ![(y₂.obj 0).as, (x₂.obj 0).as, (y₂.obj 0).as])
      ?_ ?_ ?_⟩⟩
  · exact Prod.ext (t.d₂.trans hc.symm)
      (ext₁ hx.symm hy.symm)
  · exact Prod.ext t.d₀ (ext₁ rfl rfl)
  · exact Prod.ext t.d₁ (ext₁ rfl rfl)
  · exact Prod.ext t.d₂ (ext₁ rfl rfl)
  · exact Prod.ext (t.d₀.trans hc.symm)
      (ext₁ hx.symm hy.symm)
  · exact Prod.ext t.d₁ (ext₁ rfl rfl)

/-- The inclusion at a point into a product with the nerve of a codiscrete category is an
equivalence. -/
theorem isEquivalence_lift_id_const [Quasicategory C] (t : (nerve (Codiscrete T)) _⦋0⦌) :
    IsEquivalence (lift (𝟙 C) (SSet.const t)) := by
  refine ⟨inferInstance, quasicategory_prod_nerve_codiscrete C, fst _ _, ?_, ?_⟩
  · rw [lift_fst]
    exact areNaturallyEquivalent_refl _
  let K := (C ⊗ nerve (Codiscrete T) : SSet.{u})
  let h₂ : K ⊗ Δ[1] ⟶ nerve (Codiscrete T) := toCodiscrete fun p =>
    if stdSimplex.obj₀Equiv p.2 = 0 then (t.obj 0).as else (p.1.2.obj 0).as
  refine ⟨lift (fst _ _ ≫ fst _ _) h₂, ?_, ?_, fun k => ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ (by simp) (hom_ext_nerve_codiscrete fun p => ?_)
    refine Codiscrete.equivFun.injective (funext fun j => ?_)
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    change ((h₂.app (op ⦋0⦌) ((ι₀ : K ⟶ _).app (op ⦋0⦌) p)).obj 0).as =
      (((SSet.const t : K ⟶ nerve (Codiscrete T)).app (op ⦋0⦌) p).obj 0).as
    rw [toCodiscrete_app_vertex, if_pos]
    · exact congrArg (fun v : (nerve (Codiscrete T)) _⦋0⦌ => (v.obj 0).as)
        (const_app_vertex t p).symm
    · exact (congrArg _ (congrArg (fun φ => φ.app (op ⦋0⦌) p) (ι₀_snd K))).trans
        ((congrArg _ (const_app_vertex _ p)).trans (Equiv.apply_symm_apply _ _))
  · refine CartesianMonoidalCategory.hom_ext _ _ (by simp) (hom_ext_nerve_codiscrete fun p => ?_)
    refine Codiscrete.equivFun.injective (funext fun j => ?_)
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    change ((h₂.app (op ⦋0⦌) ((ι₁ : K ⟶ _).app (op ⦋0⦌) p)).obj 0).as = (p.2.obj 0).as
    rw [toCodiscrete_app_vertex, if_neg]
    · exact congrArg (fun q : K _⦋0⦌ => (q.2.obj 0).as)
        (congrArg (fun φ => φ.app (op ⦋0⦌) p) (ι₁_fst K))
    · refine fun h => absurd (h.symm.trans ((congrArg _ (congrArg (fun φ => φ.app (op ⦋0⦌) p)
        (ι₁_snd K))).trans ((congrArg _ (const_app_vertex _ p)).trans
          (Equiv.apply_symm_apply _ _)))) (by decide)
  · exact isInvertibleEdge_of_fst_eq _ _ (component_fst_comp (fst C (nerve (Codiscrete T))) k)

end InfinityCat.ProductLocalization

end
