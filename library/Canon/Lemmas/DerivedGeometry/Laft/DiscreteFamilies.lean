import Canon.DerivedGeometry.Descent
import Canon.Lemmas.InfinityCat.UniqueLiftsFromStart

/-!
# Families of points of a strictly discrete left fibration

Over a degenerate edge a strictly discrete left fibration has degenerate lifts only, so the
families of points over a fixed diagram form a space without edges between different families;
hence a restriction of families that is an equivalence is injective on families.

## Main results

* `InfinityCat.IsDiscreteLeftFibration.overSHom_edge_eq`: the ends of an edge agree.
* `InfinityCat.IsDiscreteLeftFibration.eq_of_isLocalAlong`: families with one restriction.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet

noncomputable section

namespace InfinityCat.IsDiscreteLeftFibration

variable {B : SSet.{u}} {W T : Over B} (hp : IsDiscreteLeftFibration W.hom)

include hp

omit hp in
/-- The naturality of a family at a simplex. -/
theorem overSHom_naturality {n m m' : SimplexCategoryᵒᵖ} (σ : (overSHom T W).obj n) (f : n ⟶ m)
    (ψ : m ⟶ m') (x : T.left.obj m) :
    σ.1.app m' (f ≫ ψ) (T.left.map ψ x) = W.left.map ψ (σ.1.app m f x) :=
  (ConcreteCategory.congr_hom (σ.1.naturality ψ f) x :)

/-- A family is determined by its values at the vertices of the diagram. -/
theorem overSHom_ext (σ σ' : (overSHom T W) _⦋0⦌)
    (h : ∀ v : T.left _⦋0⦌, σ.1.app (op ⦋0⦌) (𝟙 _) v = σ'.1.app (op ⦋0⦌) (𝟙 _) v) : σ = σ' := by
  refine Subtype.ext (Functor.HomObj.ext (funext fun m => funext fun f =>
    ConcreteCategory.hom_ext _ _ fun x => ?_))
  refine hp.simplex_ext (ConcreteCategory.congr_hom ((σ.2 m f).trans (σ'.2 m f).symm) x :) ?_
  let ψ : m ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ m.unop 0).op
  have hψ : f ≫ ψ = 𝟙 (op ⦋0⦌) := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  change W.left.map ψ _ = W.left.map ψ _
  rw [← overSHom_naturality σ f ψ x, ← overSHom_naturality σ' f ψ x, hψ]
  exact h _

/-- The ends of an edge of families agree. -/
theorem overSHom_edge_eq (E : (overSHom T W) _⦋1⦌) :
    (overSHom T W).δ 1 E = (overSHom T W).δ 0 E := by
  refine hp.overSHom_ext _ _ fun v => ?_
  let a := E.1.app (op ⦋1⦌) (𝟙 _) (T.left.σ 0 v)
  have ha : W.hom.app _ a = T.hom.app _ (T.left.σ 0 v) :=
    ConcreteCategory.congr_hom (E.2 (op ⦋1⦌) (𝟙 _)) _
  have end_eq : ∀ i : Fin 2, W.left.δ i a = E.1.app (op ⦋0⦌) (SimplexCategory.δ i).op v := fun i => by
    have hd : T.left.map (SimplexCategory.δ i).op (T.left.σ 0 v) = v := by
      change T.left.map _ (T.left.map _ v) = v
      rw [← Functor.map_comp_apply, ← op_comp,
        Subsingleton.elim (SimplexCategory.δ i ≫ SimplexCategory.σ 0) (𝟙 ⦋0⦌), op_id,
        Functor.map_id_apply]
    refine (overSHom_naturality E (𝟙 (op ⦋1⦌)) (SimplexCategory.δ i).op (T.left.σ 0 v)).symm.trans ?_
    exact congrArg₂ (fun g x => E.1.app (op ⦋0⦌) g x) (Category.id_comp _) hd
  have hdeg : a = W.left.σ 0 (W.left.δ 1 a) := by
    refine hp.simplex_ext ?_ ?_
    · calc W.hom.app _ a = T.hom.app _ (T.left.σ 0 v) := ha
        _ = B.σ 0 (T.hom.app _ (T.left.δ 1 (T.left.σ 0 v))) := by
          rw [SSet.σ_naturality_apply]
          exact congrArg (fun z => B.σ 0 (T.hom.app _ z))
            (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) v).symm
        _ = B.σ 0 (B.δ 1 (W.hom.app _ a)) := by
          rw [ha, SSet.δ_naturality_apply]
        _ = W.hom.app _ (W.left.σ 0 (W.left.δ 1 a)) := by
          rw [SSet.σ_naturality_apply, SSet.δ_naturality_apply]
    · rw [vertexOf_zero_one, vertexOf_zero_one]
      exact (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _).symm
  change E.1.app (op ⦋0⦌) ((SimplexCategory.δ 1).op ≫ 𝟙 _) v =
    E.1.app (op ⦋0⦌) ((SimplexCategory.δ 0).op ≫ 𝟙 _) v
  rw [Category.comp_id, Category.comp_id, ← end_eq 1, ← end_eq 0]
  conv_rhs => rw [hdeg]
  exact (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _).symm

/-- When restriction along `g` is an equivalence, families with one restriction are equal. -/
theorem eq_of_isLocalAlong {T' : Over B} {g : T ⟶ T'} (h : SSet.IsLocalAlong g W)
    (σ σ' : (overSHom T' W) _⦋0⦌)
    (e : (overSHomPrecomp g W).app _ σ = (overSHomPrecomp g W).app _ σ') : σ = σ' := by
  obtain ⟨-, -, G, ⟨H, h₀, h₁, -⟩, -⟩ := h
  have key : ∀ τ : (overSHom T' W) _⦋0⦌, τ = G.app _ ((overSHomPrecomp g W).app _ τ) := fun τ => by
    let E := H.app (op ⦋1⦌) ((overSHom T' W).σ 0 τ, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    have hd : ∀ i : Fin 2, (overSHom T' W).δ i E = H.app (op ⦋0⦌)
        (τ, stdSimplex.objEquiv.symm (SimplexCategory.δ i)) := fun i => by
      refine (SSet.δ_naturality_apply H i _).symm.trans (congrArg (H.app _) (Prod.ext ?_ ?_))
      · change (overSHom T' W).map _ ((overSHom T' W).map _ τ) = τ
        rw [← Functor.map_comp_apply, ← op_comp,
          Subsingleton.elim (SimplexCategory.δ i ≫ SimplexCategory.σ 0) (𝟙 ⦋0⦌), op_id,
          Functor.map_id_apply]
      · exact stdSimplex.objEquiv.injective (Category.comp_id (SimplexCategory.δ i))
    have e₀ : (overSHom T' W).δ 1 E = τ := by
      refine (hd 1).trans ?_
      refine Eq.trans ?_ (congrArg (fun φ => φ.app (op ⦋0⦌) τ) h₀)
      exact congrArg (H.app _) (Prod.ext rfl (stdSimplex.obj₀Equiv.injective rfl))
    have e₁ : (overSHom T' W).δ 0 E = G.app _ ((overSHomPrecomp g W).app _ τ) := by
      refine (hd 0).trans ?_
      refine Eq.trans ?_ (congrArg (fun φ => φ.app (op ⦋0⦌) τ) h₁)
      exact congrArg (H.app _) (Prod.ext rfl (stdSimplex.obj₀Equiv.injective rfl))
    exact e₀.symm.trans ((hp.overSHom_edge_eq E).trans e₁)
  rw [key σ, key σ', e]

end InfinityCat.IsDiscreteLeftFibration

end
