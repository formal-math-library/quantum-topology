import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLane.Cocycles
import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLane.TorusCycle

/-!
# The cup product of Eilenberg–MacLane spaces

The simplicial set of an abelian group `A` in cohomological degree `-d` is an Eilenberg–MacLane
space `K(A, d)`: maps to it are `d`-cocycles with values in `A`.  A pairing `A × B → D` gives a map
`K(A, d) × K(B, e) → K(D, d + e)`, the cup product of the two universal cocycles.  It is natural in
`A`, `B` and `D`, and its homotopy class determines the pairing.

## Main definitions and results

* `ComplementaryLemmas.EilenbergMacLane.universalCocycle`: the universal cocycle.
* `ComplementaryLemmas.EilenbergMacLane.cupMap`: the cup product.
* `ComplementaryLemmas.EilenbergMacLane.eq_of_homotopy_cupMap`: it determines the pairing.
-/

open CategoryTheory Limits Simplicial MonoidalCategory AlgebraicTopology

noncomputable section

namespace ComplementaryLemmas.EilenbergMacLane

variable {A A' B B' D D' : AddCommGrpCat.{0}} {X Y : SSet.{0}} {d e : ℕ}

/-- The Eilenberg–MacLane space `K(A, d)` as a simplicial set. -/
abbrev shiftedSpace (A : AddCommGrpCat.{0}) (d : ℕ) : SSet.{0} :=
  space.obj (shifted A d)

/-- The map of complexes of a map of abelian groups. -/
abbrev shiftedMap (a : A ⟶ A') (d : ℕ) : shifted A d ⟶ shifted A' d :=
  (HomologicalComplex.single AddCommGrpCat.{0} (.up ℤ) (-(d : ℤ))).map a

/-- The universal `d`-cocycle, with values in `A`, of the Eilenberg–MacLane space. -/
def universalCocycle (A : AddCommGrpCat.{0}) (d : ℕ) : (shiftedSpace A d) _⦋d⦌ → A :=
  cocycle (adj.counit.app (shifted A d))

/-- The cocycle of a map to an Eilenberg–MacLane space is the image of the universal one. -/
theorem cocycle_homEquiv_symm (f : X ⟶ shiftedSpace A d) (x : X _⦋d⦌) :
    cocycle ((adj.homEquiv X _).symm f) x = universalCocycle A d (f.app _ x) := by
  rw [Adjunction.homEquiv_counit, cocycle_comp_left, universalCocycle]

/-- The universal cocycle is natural in the abelian group. -/
theorem universalCocycle_map (a : A ⟶ A') (z : (shiftedSpace A d) _⦋d⦌) :
    universalCocycle A' d ((space.map (shiftedMap a d)).app _ z) = a (universalCocycle A d z) := by
  rw [universalCocycle, universalCocycle, ← cocycle_comp_left, ← cocycle_comp_right]
  exact congrArg (fun f => cocycle f z) (adj.counit.naturality (shiftedMap a d))

/-- Maps to an Eilenberg–MacLane space are equal when they pull the universal cocycle back to the
same cocycle. -/
theorem hom_ext_universalCocycle {f g : X ⟶ shiftedSpace A d}
    (h : ∀ x : X _⦋d⦌, universalCocycle A d (f.app _ x) = universalCocycle A d (g.app _ x)) :
    f = g :=
  (adj.homEquiv X _).symm.injective (cocycle_injective (funext fun x =>
    (cocycle_homEquiv_symm f x).trans ((h x).trans (cocycle_homEquiv_symm g x).symm)))

/-- Every cocycle is the image of the universal one. -/
theorem exists_universalCocycle_eq (u : X _⦋d⦌ → A)
    (hu : ∀ x : X _⦋d + 1⦌, ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) • u (X.δ i x) = 0) :
    ∃ f : X ⟶ shiftedSpace A d, ∀ x, universalCocycle A d (f.app _ x) = u x := by
  obtain ⟨f, hf⟩ := exists_cocycle_eq u hu
  refine ⟨adj.homEquiv X _ f, fun x => ?_⟩
  rw [← cocycle_homEquiv_symm, Equiv.symm_apply_apply, hf]

/-- The universal cocycle is a cocycle. -/
theorem sum_universalCocycle (z : (shiftedSpace A d) _⦋d + 1⦌) :
    ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) •
      universalCocycle A d ((shiftedSpace A d).δ i z) = 0 :=
  sum_cocycle _ z

/-! ### The cup product -/

/-- A pairing of abelian groups as a bilinear map over the integers. -/
def bilinear (β : A →+ B →+ D) : A →ₗ[ℤ] B →ₗ[ℤ] D :=
  LinearMap.mk₂ ℤ (fun a b => β a b) (by simp) (by simp) (by simp) (by simp)

/-- The cup product of the two universal cocycles. -/
def cupCochain (β : A →+ B →+ D) (d e : ℕ) :
    (shiftedSpace A d ⊗ shiftedSpace B e) _⦋d + e⦌ → D :=
  cochainCup (S := shiftedSpace A d ⊗ shiftedSpace B e) (bilinear β) d e
    (fun z => universalCocycle A d z.1) (fun z => universalCocycle B e z.2)

/-- The cup product of the two universal cocycles is a cocycle. -/
theorem sum_cupCochain (β : A →+ B →+ D) (d e : ℕ)
    (z : (shiftedSpace A d ⊗ shiftedSpace B e) _⦋d + e + 1⦌) :
    ∑ i : Fin (d + e + 2), (-1 : ℤ) ^ (i : ℕ) •
      cupCochain β d e ((shiftedSpace A d ⊗ shiftedSpace B e).δ i z) = 0 := by
  refine (cochainCupAux_leibniz (bilinear β) d e _ _ z).trans ?_
  have hA : (fun t : (shiftedSpace A d ⊗ shiftedSpace B e) _⦋d + 1⦌ =>
      ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) • universalCocycle A d
        ((shiftedSpace A d ⊗ shiftedSpace B e).δ i t).1) = 0 :=
    funext fun t => sum_universalCocycle t.1
  have hB : (fun t : (shiftedSpace A d ⊗ shiftedSpace B e) _⦋e + 1⦌ =>
      ∑ i : Fin (e + 2), (-1 : ℤ) ^ (i : ℕ) • universalCocycle B e
        ((shiftedSpace A d ⊗ shiftedSpace B e).δ i t).2) = 0 :=
    funext fun t => sum_universalCocycle t.2
  rw [hA, hB]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero 0)
  · show bilinear β 0 _ = 0
    rw [map_zero, LinearMap.zero_apply]
  · refine (congrArg (_ • ·) ?_).trans (smul_zero ((-1 : ℤ) ^ d))
    exact map_zero (bilinear β _)

/-- The cup product `K(A, d) × K(B, e) → K(D, d + e)` of a pairing. -/
def cupMap (β : A →+ B →+ D) (d e : ℕ) :
    shiftedSpace A d ⊗ shiftedSpace B e ⟶ shiftedSpace D (d + e) :=
  (exists_universalCocycle_eq (cupCochain β d e) (sum_cupCochain β d e)).choose

/-- The cup product pulls the universal cocycle back to the cup product of the universal
cocycles. -/
theorem universalCocycle_cupMap (β : A →+ B →+ D) (d e : ℕ)
    (z : (shiftedSpace A d ⊗ shiftedSpace B e) _⦋d + e⦌) :
    universalCocycle D (d + e) ((cupMap β d e).app _ z) = cupCochain β d e z :=
  (exists_universalCocycle_eq (cupCochain β d e) (sum_cupCochain β d e)).choose_spec z

/-- The cup product is natural in the target of the pairing. -/
theorem cupMap_compr₂ (β : A →+ B →+ D) (g : D ⟶ D') (d e : ℕ) :
    cupMap (β.compr₂ g.hom) d e = cupMap β d e ≫ space.map (shiftedMap g (d + e)) := by
  refine hom_ext_universalCocycle fun z => ?_
  exact (universalCocycle_cupMap _ d e z).trans
    ((congrArg g (universalCocycle_cupMap β d e z)).symm.trans (universalCocycle_map g _).symm)

/-- The cup product is natural in the two factors. -/
theorem cupMap_compl₂ (β : A →+ B →+ D) (a : A' ⟶ A) (b : B' ⟶ B) (d e : ℕ) :
    cupMap ((β.comp a.hom).compl₂ b.hom) d e =
      (space.map (shiftedMap a d) ⊗ₘ space.map (shiftedMap b e)) ≫ cupMap β d e := by
  refine hom_ext_universalCocycle fun z => ?_
  refine (universalCocycle_cupMap _ d e z).trans
    (Eq.trans ?_ (universalCocycle_cupMap β d e _).symm)
  refine congrArg₂ (fun x y => β x y) ?_ ?_
  · refine (universalCocycle_map a _).symm.trans (congrArg (universalCocycle A d) ?_)
    exact NatTrans.naturality_apply (space.map (shiftedMap a d)) (frontFace d (d + e)).op z.1
  · refine (universalCocycle_map b _).symm.trans (congrArg (universalCocycle B e) ?_)
    exact NatTrans.naturality_apply (space.map (shiftedMap b e)) (backFace e (d + e)).op z.2

/-- Homotopic maps of complexes have the same value on the fundamental cycle of the torus. -/
theorem sum_sign_smul_cocycle_eq {n : ℕ} {f g : chains.obj (torus (Fin n)) ⟶ shifted D n}
    (h : Homotopy f g) :
    ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • cocycle f (permSimplex σ) =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • cocycle g (permSimplex σ) := by
  cases n with
  | zero => rw [cocycle_eq_of_homotopy h]
  | succ n =>
    obtain ⟨t, ht⟩ := exists_cocycle_eq_add h
    simp only [ht, smul_add, Finset.sum_add_distrib]
    rw [sum_sign_smul_sum, zero_add]

/-- The homotopy class of the cup product determines the pairing. -/
theorem eq_of_homotopy_cupMap {β β' : A →+ B →+ D}
    (h : SSet.Homotopy (cupMap β d e) (cupMap β' d e)) : β = β' := by
  have h' := (nonempty_homotopy_iff ((adj.homEquiv _ _).symm (cupMap β d e))
    ((adj.homEquiv _ _).symm (cupMap β' d e))).1
      ⟨by rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩
  obtain ⟨H⟩ := h'
  ext a b
  obtain ⟨f, hf⟩ := exists_universalCocycle_eq (A := A)
    (fun c => monomial (Fin.castAdd (n := d) e) c • a) (sum_monomial_smul _ a)
  obtain ⟨g, hg⟩ := exists_universalCocycle_eq (A := B)
    (fun c => monomial (Fin.natAdd (m := e) d) c • b) (sum_monomial_smul _ b)
  let T : torus (Fin (d + e)) ⟶ shiftedSpace A d ⊗ shiftedSpace B e :=
    CartesianMonoidalCategory.lift f g
  have key : ∀ (γ : A →+ B →+ D), ∑ σ : Equiv.Perm (Fin (d + e)), (Equiv.Perm.sign σ : ℤ) •
      cocycle (chains.map T ≫ (adj.homEquiv _ _).symm (cupMap γ d e)) (permSimplex σ) =
      γ a b := fun γ => by
    refine Eq.trans (Finset.sum_congr rfl fun σ _ => congrArg (_ • ·) ?_)
      (sum_sign_smul_cochainCup (bilinear γ) a b)
    refine (cocycle_comp_left _ _ _).trans ((cocycle_homEquiv_symm _ _).trans
      ((universalCocycle_cupMap γ d e _).trans ?_))
    refine congrArg₂ (fun x y => γ x y) (Eq.trans (congrArg (universalCocycle A d) ?_) (hf _))
      (Eq.trans (congrArg (universalCocycle B e) ?_) (hg _))
    · exact (NatTrans.naturality_apply f (frontFace d (d + e)).op (permSimplex σ)).symm
    · exact (NatTrans.naturality_apply g (backFace e (d + e)).op (permSimplex σ)).symm
  exact (key β).symm.trans ((sum_sign_smul_cocycle_eq (H.compLeft (chains.map T))).trans (key β'))

end ComplementaryLemmas.EilenbergMacLane
