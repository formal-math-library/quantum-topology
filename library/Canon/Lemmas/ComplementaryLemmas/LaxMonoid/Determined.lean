import Canon.Lemmas.ComplementaryLemmas.LaxToMonoid

/-!
# Lax functors to the 2-category of a preordered monoid are determined by their values

A map into the relative nerve of a diagram of preorders is determined by its values at the vertices.
Hence a lax functor from an (∞,2)-category `S` to the 2-category of a preordered monoid is
determined by the chains to which it sends the strings of 1-morphisms of `S`. If the monoid is
partially ordered and the functor preserves the coCartesian edges over the inert maps, it is
determined by its values at the 1-morphisms.

## Main results

* `ComplementaryLemmas.laxMap_ext`: lax functors with the same values at all strings are equal.
* `ComplementaryLemmas.laxMap_ext_one`: lax functors with the same values at the 1-morphisms are equal.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet HigherCat
open Export (relativeNerve)
open InfinityCat.Monadicity

namespace ComplementaryLemmas

noncomputable section

section Preorders

variable {I : Type u} [SmallCategory I] {Q : I ⥤ Preord.{u}} {K : SSet.{u}} {b : K ⟶ nerve I}

/-- A map into the relative nerve of a diagram of preorders is determined by its values at the
vertices. -/
theorem hom_ext_preordNerve {σ τ : K ⟶ relativeNerve (preordNerve Q)}
    (hσ : σ ≫ Export.relativeNerve.proj _ = b) (hτ : τ ≫ Export.relativeNerve.proj _ = b)
    (h : ∀ x : K _⦋0⦌, σ.app _ x = τ.app _ x) : σ = τ := by
  refine hom_ext hσ hτ fun k a => nerve.ext_of_isThin (C := Q.obj (lastObj b a))
    (funext fun i => ?_)
  have e : (Family.ofHom σ hσ).val ⦋0⦌ (K.map (SimplexCategory.const ⦋0⦌ k i).op a) =
      (Family.ofHom τ hτ).val ⦋0⦌ (K.map (SimplexCategory.const ⦋0⦌ k i).op a) :=
    lastValue_congr (h _) _ _
  have key := ((Family.ofHom σ hσ).compat (SimplexCategory.const ⦋0⦌ k i) a).symm.trans
    ((congrArg _ e).trans ((Family.ofHom τ hτ).compat (SimplexCategory.const ⦋0⦌ k i) a))
  exact congrArg (nerveEquiv (C := Q.obj (lastObj b a))) key

end Preorders

variable {W : ∀ ⦃m n : SimplexCategory⦄, (m ⟶ n) → Prop} {S T : SimplicialObject SSet.{u}}

/-- A lax functor moves the vertices over `[n]` by its functor `F_n`. -/
theorem hom_valueIncl (F : SimplicialObject.DeltaMap W S T) (i : AsSmall.{u} SimplexCategoryᵒᵖ)
    (x : (S.obj (AsSmall.down.obj i)) _⦋0⦌) :
    F.hom.app _ ((valueIncl (AsSmall.down ⋙ S) i).app _ x) =
      (valueIncl (AsSmall.down ⋙ T) i).app _ ((F.app (AsSmall.down.obj i)).app _ x) := by
  rw [F.app_eq]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (AdditionalLemmas.RelativeNerve.valueMap_valueIncl F.hom F.hom_proj i) (op ⦋0⦌)) x).symm

variable {N : Type u} [Monoid N]

/-- Lax functors to the 2-category of a preordered monoid are equal if they have the same values at
all strings of 1-morphisms. -/
theorem laxMap_ext [Preorder N] {F G : SimplicialObject.DeltaMap W S (monoidChainNerve N)}
    (h : ∀ (n : ℕ) (x : (S _⦋n⦌) _⦋0⦌), chainOf F (n := ⦋n⦌) x = chainOf G x) : F = G := by
  refine Subtype.ext (hom_ext_preordNerve (Q := chainPreord N) F.hom_proj G.hom_proj
    fun a => ?_)
  obtain ⟨i, x, rfl⟩ : ∃ (i : AsSmall.{u} SimplexCategoryᵒᵖ)
      (x : (S.obj (AsSmall.down.obj i)) _⦋0⦌), (valueIncl (AsSmall.down ⋙ S) i).app _ x = a :=
    ⟨_, _, (eq_valueIncl rfl).symm⟩
  refine (hom_valueIncl F i x).trans (Eq.trans ?_ (hom_valueIncl G i x).symm)
  exact congrArg ((valueIncl (AsSmall.down ⋙ monoidChainNerve N) i).app _)
    (nerveEquiv.injective (h _ x))

variable [PartialOrder N] {F G : SimplicialObject.DeltaMap W S (monoidChainNerve N)}

/-- The map that picks one step is inert. -/
theorem isInert_mkOfSucc {n : ℕ} (k : Fin n) :
    SimplexCategory.IsInert (SimplexCategory.mkOfSucc k) :=
  ⟨k, k.2, by
    ext i
    fin_cases i
    · exact (Nat.zero_add (k : ℕ)).symm
    · exact Nat.add_comm (k : ℕ) 1⟩

/-- The steps of the chain to which a lax functor sends a string are its values at the steps of the
string. -/
theorem chainOf_step (hS : ∀ n, SSet.Quasicategory (S.obj n))
    (hW : ∀ ⦃m n : SimplexCategory⦄ (θ : m ⟶ n), SimplexCategory.IsInert θ → W θ) {n : ℕ}
    (x : (S _⦋n⦌) _⦋0⦌) (k : Fin n) :
    (chainOf F (n := ⦋n⦌) x).1 k.castSucc k.succ =
      (chainOf F (n := ⦋1⦌) ((S.map (SimplexCategory.mkOfSucc k).op).app _ x)).1 0 1 :=
  le_antisymm (reindex_chainOf_le F (SimplexCategory.mkOfSucc k) x 0 1)
    (chainOf_le_reindex F hS (SimplexCategory.mkOfSucc k) (hW _ (isInert_mkOfSucc k)) x 0 1)

/-- Lax functors to the 2-category of a partially ordered monoid that preserve the coCartesian edges
over the inert maps are equal if they have the same values at the 1-morphisms. -/
theorem laxMap_ext_one (hS : ∀ n, SSet.Quasicategory (S.obj n))
    (hW : ∀ ⦃m n : SimplexCategory⦄ (θ : m ⟶ n), SimplexCategory.IsInert θ → W θ)
    (h : ∀ x : (S _⦋1⦌) _⦋0⦌, (chainOf F (n := ⦋1⦌) x).1 0 1 = (chainOf G (n := ⦋1⦌) x).1 0 1) :
    F = G :=
  laxMap_ext fun _ x => monoidChain_eq_of_steps fun k =>
    (chainOf_step hS hW x k).trans ((h _).trans (chainOf_step hS hW x k).symm)

end

end ComplementaryLemmas
