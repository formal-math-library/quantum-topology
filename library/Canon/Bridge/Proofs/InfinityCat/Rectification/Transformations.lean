/-
Transformations over changes of the base in the nerve of a category.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.LiftsOverNerve

/-!
# Invertible transformations over the nerve of a category

Invertible transformations into a quasicategory over the nerve of a category need not lie over
constant ones; they move the base along isomorphisms, their tracks at the vertices.  A natural
equivalence over the base can be composed with one, and two with one start and the same tracks
differ by a natural equivalence over the base.

## Main results

* `InfinityCat.AreNaturallyEquivalentOver.exists_transformation`
* `InfinityCat.areNaturallyEquivalentOver_of_transformations`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

noncomputable section

variable {B X : SSet.{u}} [Quasicategory X] {C : Type u} [Category.{0} C] {π : X ⟶ nerve C}

/-- The track of a transformation at a vertex. -/
abbrev track (H : B ⊗ Δ[1] ⟶ X) (v : B _⦋0⦌) : X _⦋1⦌ :=
  H.app (op ⦋1⦌) (B.σ 0 v, stdSimplex.objMk₁ (n := 1) 1)

omit [Quasicategory X] in
/-- The arrow under an invertible edge of a nerve is invertible. -/
theorem isIso_hom_of_isEquivalenceEdge {x₀ x₁ : C} {φ : x₀ ⟶ x₁} {e : (nerve C) _⦋1⦌}
    (he : IsEquivalenceEdge_o (Edge.mk' e)) (h : e = ComposableArrows.mk₁ φ) : IsIso φ := by
  have key : ∀ {x y : ComposableArrows C 0} (d : (nerve C).Edge x y),
      IsEquivalenceEdge_o d → IsIso (ComposableArrows.hom d.edge) := fun {x y} d ⟨I⟩ => by
    have : IsIso (nerve.homEquiv d) :=
      ⟨nerve.homEquiv I.inv, (nerve.homEquiv_comp I.homInvId).trans (nerve.homEquiv_id _),
        (nerve.homEquiv_comp I.invHomId).trans (nerve.homEquiv_id _)⟩
    rw [nerve.homEquiv_apply] at this
    simpa using this
  have := key _ he
  subst h
  exact this

omit [Quasicategory X] in
/-- The edges over a vertex of a map of `B ⊗ Δ[2]` are the tracks of its sides. -/
theorem δ_triangle (G : B ⊗ Δ[2] ⟶ X) (v : B _⦋0⦌) (a : Fin 3) :
    X.δ a (G.app (op ⦋2⦌) (B.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op v,
        stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))) =
      track (B ◁ SSet.stdSimplex.map (SimplexCategory.δ a) ≫ G) v := by
  refine (NatTrans.naturality_apply G (SimplexCategory.δ a).op _).symm.trans ?_
  refine congrArg (G.app (op ⦋1⦌)) (Prod.ext ?_ (stdSimplex.ext _ _ fun m => by
    fin_cases m <;> rfl))
  refine (B.map_comp_apply _ _ v).symm.trans ?_
  exact congrArg (fun g => B.map g v)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- A natural equivalence over the base followed by an invertible transformation is one with the
same tracks in the base. -/
theorem AreNaturallyEquivalentOver.exists_transformation {e f : B ⟶ X}
    (h : AreNaturallyEquivalentOver π e f) (H : B ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ H = f)
    (hH : IsInvertibleTransformation H) :
    ∃ K : B ⊗ Δ[1] ⟶ X, ι₀ ≫ K = e ∧ ι₁ ≫ K = ι₁ ≫ H ∧ IsInvertibleTransformation K ∧
      ∀ v, π.app _ (track K v) = π.app _ (track H v) := by
  obtain ⟨L, k₀, k₁, hLπ, hL⟩ := h.exists_invertibleTransformation
  obtain ⟨G, hG₀, hG₂, hG⟩ := exists_triangle (i := 1) (r := 0) (c := 2) (k := 0) (j := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) hH hL (fun Δ x =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ Δ) x).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app k₁ Δ) x).symm)
  refine ⟨_, ?_, ?_, hG, fun v => ?_⟩
  · rw [← k₀, ← hG₂]
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact congrArg (G.app Δ) (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl))
  · rw [← hG₀]
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact congrArg (G.app Δ) (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl))
  let t : (nerve C) _⦋2⦌ := π.app _ (G.app (op ⦋2⦌)
    (B.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op v, stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)))
  have ht : ∀ a, (nerve C).δ a t =
      π.app _ (track (B ◁ SSet.stdSimplex.map (SimplexCategory.δ a) ≫ G) v) := fun a => by
    rw [← δ_naturality_apply, δ_triangle]
  let c := π.app _ (e.app _ v)
  have hdeg : (nerve C).δ 2 t = (nerve C).σ 0 c := by
    rw [ht, hG₂]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hLπ (op ⦋1⦌)) _).trans ?_
    exact σ_naturality_apply (e ≫ π) 0 v
  rw [← ht 1, nerve_two_eq_σ_zero hdeg]
  refine (δ_comp_σ_succ_apply (i := (0 : Fin 2)) _).trans ?_
  refine (((congrArg ((nerve C).δ 0) (nerve_two_eq_σ_zero hdeg)).trans
    (δ_comp_σ_self_apply (i := (0 : Fin 2)) _)).symm).trans ?_
  rw [ht, hG₀]

/-- Invertible transformations with one start and the same tracks in the base have naturally
equivalent ends over it. -/
theorem areNaturallyEquivalentOver_of_transformations {g g' : B ⟶ X} (H H' : B ⊗ Δ[1] ⟶ X)
    (h₁ : ι₁ ≫ H = g) (h₁' : ι₁ ≫ H' = g') (h₀ : ι₀ ≫ H = ι₀ ≫ H')
    (hH : IsInvertibleTransformation H) (hH' : IsInvertibleTransformation H')
    (hb : g ≫ π = g' ≫ π) (hv : ∀ v, π.app _ (track H v) = π.app _ (track H' v)) :
    AreNaturallyEquivalentOver π g g' := by
  obtain ⟨G, hG₂, hG₁, hG⟩ := exists_triangle (i := 0) (r := 2) (c := 1) (k := 1) (j := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) hH hH' (fun Δ x =>
      ConcreteCategory.congr_hom (NatTrans.congr_app h₀ Δ) x)
  let K := B ◁ SSet.stdSimplex.map (SimplexCategory.δ 0) ≫ G
  have e₁ : ι₁ ≫ K = g' := by
    rw [← h₁', ← hG₁, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ G) (cylinderEnd_comp_whiskerLeft_δ rfl)
  have := innerFibration_of_quasicategory_nerve π
  refine areNaturallyEquivalentOver_of_transformation K ?_ e₁ ?_ hG
  · rw [← h₁, ← hG₂, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ G) (cylinderEnd_comp_whiskerLeft_δ rfl)
  rw [hb]
  refine nerve_cylinder_ext _ _ (by rw [← Category.assoc, e₁]) fun v => ?_
  let t : (nerve C) _⦋2⦌ := π.app _ (G.app (op ⦋2⦌)
    (B.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op v, stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)))
  have ht : ∀ a, (nerve C).δ a t =
      π.app _ (track (B ◁ SSet.stdSimplex.map (SimplexCategory.δ a) ≫ G) v) := fun a => by
    rw [← δ_naturality_apply, δ_triangle]
  obtain ⟨x₀, x₁, x₂, φ, ψ, hm⟩ := ComposableArrows.mk₂_surjective t
  have hiso : IsIso φ := isIso_hom_of_isEquivalenceEdge
    (isEquivalenceEdge_mk'_app ((isInvertibleTransformation_iff_edges H).1 hH v) π)
    (show π.app _ (track H v) = _ by rw [← hG₂, ← ht, hm, nerve.δ₂_mk₂_eq])
  have e₂ : (nerve C).δ 2 t = (nerve C).δ 1 t := by
    rw [ht, hG₂, ht, hG₁]
    exact hv v
  rw [hm, nerve.δ₂_mk₂_eq, nerve.δ₁_mk₂_eq] at e₂
  obtain ⟨_, rfl, hφ⟩ := (mk₁_eq_mk₁_iff φ (φ ≫ ψ)).1 e₂
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hφ
  have hψ : ψ = 𝟙 x₁ := (cancel_epi φ).1 (hφ.symm.trans (Category.comp_id φ).symm)
  have h0 : π.app _ (track K v) = (nerve C).σ 0 (ComposableArrows.mk₀ x₁) := by
    refine (ht 0).symm.trans ?_
    rw [hm, nerve.δ₀_mk₂_eq, hψ, nerve.σ₀_mk₀_eq]
  refine h0.trans (congrArg ((nerve C).σ 0) ?_)
  have hK₁ : K.app _ (v, stdSimplex.const 1 1 _) = g'.app (op ⦋0⦌) v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e₁ _) v
  refine Eq.trans ?_ (congrArg (π.app _) hK₁)
  refine Eq.trans (δ_comp_σ_self_apply (S := nerve C) (i := (0 : Fin 1))
    (ComposableArrows.mk₀ x₁)).symm ?_
  refine (congrArg ((nerve C).δ 0) h0.symm).trans ?_
  refine ((δ_naturality_apply π 0 _).symm.trans (congrArg (π.app _) ?_))
  refine (δ_naturality_apply K 0 _).symm.trans (congrArg (K.app _) (Prod.ext ?_ ?_))
  · exact δ_comp_σ_self_apply (i := (0 : Fin 1)) v
  · exact stdSimplex.ext _ _ fun m => by fin_cases m; rfl

end

end InfinityCat
