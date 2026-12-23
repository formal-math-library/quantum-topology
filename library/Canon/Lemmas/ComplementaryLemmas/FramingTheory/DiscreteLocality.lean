import Canon.DerivedGeometry.Descent
import Canon.Lemmas.FoundationalLemmas.Cofinal.Basic
import Canon.Lemmas.InfinityCat.UniversalMapRestriction

/-!
# Locality of right fibrations with discrete fibres

Over a fixed diagram the families of points of a right fibration with discrete fibres form a
discrete space.  So it is local along a map of diagrams as soon as every family over the source
comes from exactly one family over the target.

## Main definitions and results

* `ComplementaryLemmas.HasDiscreteFibres q`: maps to the source of `q` are determined by their vertices and
  their composite with `q`, and edges over degenerate edges have equal ends.
* `ComplementaryLemmas.HasDiscreteFibres.isLocalAlong`: the criterion for locality.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

noncomputable section

namespace ComplementaryLemmas

variable {S B X : SSet.{u}}

/-- The map `q` *has discrete fibres*: maps to its source are determined by their composite with `q`
and their values at vertices, and an edge over a degenerate edge has equal ends. -/
structure HasDiscreteFibres (q : X ⟶ B) : Prop where
  hom_ext : ∀ ⦃S : SSet.{u}⦄ ⦃f f' : S ⟶ X⦄, f ≫ q = f' ≫ q →
    (∀ s : S _⦋0⦌, f.app _ s = f'.app _ s) → f = f'
  δ_one_eq_δ_zero : ∀ (e : X _⦋1⦌) (b : B _⦋0⦌), q.app _ e = B.σ 0 b → X.δ 1 e = X.δ 0 e

namespace HasDiscreteFibres

variable {q : X ⟶ B} (hq : HasDiscreteFibres q)

include hq

/-- A family of maps over the base that is parametrised by a simplex is constant. -/
theorem eq_fst_comp {m : ℕ} {p : S ⟶ B} (h : S ⊗ Δ[m] ⟶ X) (hh : h ≫ q = fst _ _ ≫ p) :
    h = fst S Δ[m] ≫ lift (𝟙 S) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ h := by
  refine hq.hom_ext ?_ fun s => ?_
  · rw [Category.assoc, Category.assoc, hh, lift_fst_assoc, Category.id_comp]
  · obtain ⟨s, v⟩ := s
    obtain ⟨v, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    let a : (Δ[m] : SSet.{u}) _⦋1⦌ := stdSimplex.edge m 0 v (Fin.zero_le v)
    let e := h.app (op ⦋1⦌) (S.σ 0 s, a)
    have he : q.app _ e = B.σ 0 (p.app _ s) :=
      (congrArg (fun φ : S ⊗ Δ[m] ⟶ B => φ.app (op ⦋1⦌) (S.σ 0 s, a)) hh).trans
        (NatTrans.naturality_apply p _ s)
    have hd (i : Fin 2) : X.δ i e = h.app (op ⦋0⦌) (S.δ i (S.σ 0 s), (Δ[m] : SSet.{u}).δ i a) :=
      (SSet.δ_naturality_apply h i ((S.σ 0 s, a) : (S ⊗ Δ[m] : SSet.{u}) _⦋1⦌)).symm
    have h₁ : S.δ 1 (S.σ 0 s) = s := SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) s
    have h₀ : S.δ 0 (S.σ 0 s) = s := SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) s
    have ha₁ : (Δ[m] : SSet.{u}).δ 1 a = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective rfl
    have ha₀ : (Δ[m] : SSet.{u}).δ 0 a = stdSimplex.obj₀Equiv.symm v :=
      stdSimplex.obj₀Equiv.injective rfl
    have key := hq.δ_one_eq_δ_zero e _ he
    rw [hd, hd, h₁, h₀, ha₁, ha₀] at key
    exact key.symm

/-- A right fibration with discrete fibres is local along a map as soon as every family over the
source of the map comes from exactly one family over its target. -/
theorem isLocalAlong (hr : InfinityCat.IsRightFibration q) {T T' : Over B} (g : T ⟶ T')
    (hinj : ∀ f f' : T'.left ⟶ X, f ≫ q = T'.hom → f' ≫ q = T'.hom →
      g.left ≫ f = g.left ≫ f' → f = f')
    (hsurj : ∀ f : T.left ⟶ X, f ≫ q = T.hom → ∃ f' : T'.left ⟶ X, f' ≫ q = T'.hom ∧
      g.left ≫ f' = f) :
    SSet.IsLocalAlong g (Over.mk q) := by
  rw [SSet.isLocalAlong_iff_isEquivalence_precomp]
  have := FoundationalLemmas.Cofinal.kanComplex_mapOver hr T'.hom
  have (n : SimplexCategoryᵒᵖ) : IsIso ((mapOver.precomp g.left (Over.w g) q).app n) := by
    induction n using Opposite.rec with | _ n => ?_
    induction n using SimplexCategory.rec with | _ m => ?_
    refine (isIso_iff_bijective _).2 ⟨fun h h' e => Subtype.ext ?_, fun k => ?_⟩
    · have hc : g.left ≫ lift (𝟙 T'.left) (const (stdSimplex.obj₀Equiv.symm (0 : Fin (m + 1)))) =
          lift (𝟙 T.left) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ (g.left ▷ Δ[m]) := by
        rw [lift_whiskerRight, Category.id_comp, comp_lift, Category.comp_id, comp_const]
      have key : (g.left ▷ Δ[m]) ≫ h.1 = (g.left ▷ Δ[m]) ≫ h'.1 := congrArg Subtype.val e
      refine (hq.eq_fst_comp h.1 h.2).trans (Eq.trans (congrArg (fst _ _ ≫ ·) (hinj _ _ ?_ ?_ ?_))
        (hq.eq_fst_comp h'.1 h'.2).symm)
      · rw [Category.assoc, h.2, lift_fst_assoc, Category.id_comp]
      · rw [Category.assoc, h'.2, lift_fst_assoc, Category.id_comp]
      · rw [reassoc_of% hc, reassoc_of% hc, key]
    · obtain ⟨f', hf', hg⟩ := hsurj (lift (𝟙 T.left) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ k.1)
        (by rw [Category.assoc, k.2, lift_fst_assoc, Category.id_comp])
      refine ⟨⟨fst _ _ ≫ f', by rw [Category.assoc, hf']⟩, Subtype.ext ?_⟩
      refine Eq.trans ?_ (hq.eq_fst_comp k.1 k.2).symm
      change (g.left ▷ Δ[m]) ≫ fst _ _ ≫ f' = _
      rw [whiskerRight_fst_assoc, hg]
  have : IsIso (mapOver.precomp g.left (Over.w g) q) := NatIso.isIso_of_isIso_app _
  exact InfinityCat.isEquivalence_of_isIso (mapOver.precomp g.left (Over.w g) q)

end HasDiscreteFibres

end ComplementaryLemmas
