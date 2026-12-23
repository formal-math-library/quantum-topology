import Canon.FactorizationHomology.Models.ComponentsKan
import Canon.FactorizationHomology.Models.ComponentsProduct

/-!
# The algebra of a commutative monoid on embeddings

For a commutative monoid `A`, the map `M ↦ (π₀ M →₀ A)` from `MfldOp n` to sets with the
cartesian product sends every morphism from a family of `k` Euclidean spaces to one Euclidean
space, over the map that folds `⟨k⟩` onto `⟨1⟩`, to the `k`-fold sum of `A`: the multiplication
of the algebra is the addition of `A` and its unit is the zero of `A`.  It sends an embedding
of one manifold in another to the pushforward of finitely supported functions along the map
of connected components.

## Main results

* `FactorizationHomology.freeMap_eq_sum_of_subsingleton`: the map between products of finitely
  supported functions on subsingletons over the fold map is the sum.
* `FactorizationHomology.components_comp_nerveMap_free_app_edge_fold`: the value of
  `M ↦ (π₀ M →₀ A)` on the edge of a morphism from `k` Euclidean spaces to one.
* `FactorizationHomology.components_comp_nerveMap_free_app_ofNerve_app_mk₁`: the value of
  `M ↦ (π₀ M →₀ A)` on the edge of an embedding.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Topology
  InfinityCat

namespace FactorizationHomology

variable (n : ℕ) (A : Type) [AddCommMonoid A]

/-- The pushforward of a finitely supported function on a disjoint union of subsingletons
along a constant map, read at the value of the map, is the sum of the members of the
corresponding family of finitely supported functions. -/
theorem mapDomain_const_sigma_apply {k : ℕ} {S : Fin k → Type} [∀ i, Subsingleton (S i)]
    {T : Type} (b : T) (z : (Σ i, S i) →₀ A) (y : ∀ i, S i) :
    Finsupp.mapDomain (fun _ : Σ i, S i => b) z b =
      ∑ i, Finsupp.sigmaFinsuppEquivPiFinsupp z i (y i) := by
  classical
  induction z using Finsupp.induction_linear with
  | zero =>
    rw [Finsupp.mapDomain_zero]
    exact (Finset.sum_eq_zero fun i _ => Finsupp.sigmaFinsuppEquivPiFinsupp_apply _ _ _).symm
  | add z z' hz hz' =>
    rw [Finsupp.mapDomain_add, Finsupp.add_apply, hz, hz', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      ((Finsupp.sigmaFinsuppEquivPiFinsupp_apply (z + z') i (y i)).trans
        (congrArg₂ (· + ·) (Finsupp.sigmaFinsuppEquivPiFinsupp_apply z i (y i)).symm
          (Finsupp.sigmaFinsuppEquivPiFinsupp_apply z' i (y i)).symm)).symm
  | single p m =>
    obtain ⟨i, a⟩ := p
    rw [Finsupp.mapDomain_single, Finsupp.single_eq_same, Finset.sum_eq_single i]
    · rw [Finsupp.sigmaFinsuppEquivPiFinsupp_apply, Subsingleton.elim (y i) a,
        Finsupp.single_eq_same]
    · intro i' _ hi'
      rw [Finsupp.sigmaFinsuppEquivPiFinsupp_apply, Finsupp.single_apply,
        if_neg fun h => hi' (Sigma.mk.inj h).1.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

/-- On a morphism from a family of `k` copies of a subsingleton to the one-member family of
this subsingleton, over the map that folds `⟨k⟩` onto `⟨1⟩`, the map between the products of
the families of finitely supported functions is the `k`-fold sum. -/
theorem freeMap_eq_sum_of_subsingleton {k : ℕ} {S : Type} [Subsingleton S]
    (g : (⟨k, fun _ => S⟩ : TypeFam) ⟶ ⟨1, fun _ => S⟩) (hg : g.1.1 = fun _ => some 0) :
    TypeProd.freeMap A g = fun (x : Fin k → (S →₀ A)) (_ : Fin 1) => ∑ i, x i := by
  funext (x : Fin k → (S →₀ A)) (j : Fin 1)
  obtain ⟨z, rfl⟩ := (Finsupp.sigmaFinsuppEquivPiFinsupp
    (ιs := fun _ : Fin k => S) (α := A)).surjective x
  refine Finsupp.ext fun (y : S) => ?_
  have e : ((Finsupp.sigmaFinsuppEquivPiFinsupp (ιs := fun _ : Fin k => S) (α := A)).symm
      (Finsupp.sigmaFinsuppEquivPiFinsupp z) : (Σ _ : Fin k, S) →₀ A) = z :=
    Equiv.symm_apply_apply _ z
  have hconst : g.1.2 = fun _ => some (⟨j, y⟩ : Σ _ : Fin 1, S) := by
    funext p
    have hp := g.2 p
    rw [hg] at hp
    obtain ⟨t, ht, -⟩ := Option.map_eq_some_iff.1 hp
    obtain ⟨j', y'⟩ := t
    rw [ht]
    exact congrArg some (Sigma.ext (Subsingleton.elim (α := Fin 1) _ _)
      (heq_of_eq (Subsingleton.elim (α := S) _ _)))
  refine (TypeProd.freeMap_apply g _ j y).trans ?_
  refine (congrArg (fun w : (Σ _ : Fin k, S) →₀ A =>
    Finsupp.mapPartial g.1.2 w (⟨j, y⟩ : Σ _ : Fin 1, S)) e).trans ?_
  rw [hconst, Finsupp.mapPartial_some_comp]
  refine (mapDomain_const_sigma_apply A (S := fun _ : Fin k => S)
    (⟨j, y⟩ : Σ _ : Fin 1, S) z fun _ => y).trans ?_
  exact (Finsupp.finsetSum_apply _ _ _).symm

/-- The multiplication of the algebra `M ↦ (π₀ M →₀ A)` is the addition of `A`: the edge of
every morphism from a family of `k` Euclidean spaces to the one-member family of a Euclidean
space, over the map that folds `⟨k⟩` onto `⟨1⟩`, is sent to the edge of the morphism of
families of types for the cartesian product given by the `k`-fold sum of finitely supported
functions on the one-point set of components of a Euclidean space.  For `k = 0` this is the
zero function, the unit; for `k = 2` it is the addition. -/
theorem components_comp_nerveMap_free_app_edge_fold (k : ℕ)
    (f : @Quiver.Hom (MfldOp.Fam.{0} n) _ ⟨k, fun _ => Mfld.euclidean n⟩
      (MfldOp.Fam.singleObj (Mfld.euclidean n)))
    (hf : MfldOp.Fam.Hom.index f = fun _ => some 0) :
    (MfldOp.components n ≫ nerveMap (TypeProd.free A)).app (op ⦋1⦌)
        ((CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ (TypeProd.ofTotal
        (X := fun _ : Fin k => ConnectedComponents (Mfld.euclidean.{0} n) →₀ A)
        (Y := fun _ : Fin 1 => ConnectedComponents (Mfld.euclidean.{0} n) →₀ A)
        (fun _ => some 0) fun x _ => ∑ i, x i) := by
  have hsub : Subsingleton (ConnectedComponents (Mfld.euclidean.{0} n)) :=
    ⟨fun c c' => by
      obtain ⟨v, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c'
      exact Mfld.connectedComponents_mk_euclidean n v w⟩
  let g : (⟨k, fun _ => ConnectedComponents (Mfld.euclidean.{0} n)⟩ : TypeFam) ⟶
      ⟨1, fun _ => ConnectedComponents (Mfld.euclidean.{0} n)⟩ :=
    (MfldOp.Fam.componentsFunctor n).map f
  have h1 : (MfldOp.components n ≫ nerveMap (TypeProd.free A)).app (op ⦋1⦌)
      ((CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ ((TypeProd.free A).map g) :=
    (congrArg (fun e => (nerveMap (TypeProd.free A)).app (op ⦋1⦌) e)
      (MfldOp.components_app_edge f)).trans (nerveMap_app_mk₁ _ _)
  have hidx : g.1.1 = fun _ => some 0 := hf
  have h2 : (TypeProd.free A).map g = TypeProd.ofTotal
      (X := fun _ : Fin k => ConnectedComponents (Mfld.euclidean.{0} n) →₀ A)
      (Y := fun _ : Fin 1 => ConnectedComponents (Mfld.euclidean.{0} n) →₀ A)
      (fun _ => some 0) fun x _ => ∑ i, x i :=
    congrArg₂ (fun α M => TypeProd.ofTotal
      (X := fun _ : Fin k => ConnectedComponents (Mfld.euclidean.{0} n) →₀ A)
      (Y := fun _ : Fin 1 => ConnectedComponents (Mfld.euclidean.{0} n) →₀ A) α M) hidx
      (freeMap_eq_sum_of_subsingleton A g hidx)
  exact h1.trans (congrArg ComposableArrows.mk₁ h2)

/-- The map `M ↦ (π₀ M →₀ A)` sends the edge of an embedding `g` of `N` in `M` to the edge of
the pushforward of finitely supported functions along the map of connected components that
`g` induces, a morphism between one-member families. -/
theorem components_comp_nerveMap_free_app_ofNerve_app_mk₁ {N M : Mfld.{0} n} (g : N ⟶ M) :
    (MfldOp.components n ≫ nerveMap (TypeProd.free A)).app (op ⦋1⦌)
        ((MfldOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) =
      ComposableArrows.mk₁ (TypeProd.single.map
        (↾(Finsupp.mapDomain (M := A) ((Mfld.components n).map g)))) := by
  have h1 : MfldOp.ofNerve n ≫ MfldOp.components n ≫ nerveMap (TypeProd.free A) =
      nerveMap ((Mfld.components n ⋙ finsuppFunctor A) ⋙ TypeProd.single) := by
    rw [← Category.assoc, MfldOp.ofNerve_comp_components]
    change nerveMap ((Mfld.components n ⋙ TypeFam.single) ⋙ TypeProd.free A) = _
    rw [Functor.assoc, single_comp_free A]
    rfl
  exact (congrArg (fun ψ : nerve (Mfld.{0} n) ⟶ nerve TypeProd =>
    ψ.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) h1).trans (nerveMap_app_mk₁ _ g)

end FactorizationHomology
