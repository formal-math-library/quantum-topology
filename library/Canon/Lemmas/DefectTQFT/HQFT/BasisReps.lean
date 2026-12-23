/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Reps
import Canon.Lemmas.SimplicialComplex.OrientedFaces
import Canon.Lemmas.StateSum.Graded.Positional
import Canon.Lemmas.StateSum.Bridge

/-!
# Representatives with the standard bases

Barrett and Westbury read the partition function of a tetrahedron in bases of the state spaces.
Given representatives of the simple objects, `HQFT.StateSum.Reps.ofFamily` takes the bases
`Module.finBasis` and their duals for the trace pairing, and for these the coefficients of
`StateSum.categoryModel` are the scalar weights of the representatives
(`HQFT.StateSum.Reps.tetrahedronWeight_eq_tetScalar`).  A positional sum of these weights is
hence a sum over the labels where the edge weights do not vanish and the bases
(`HQFT.StateSum.Reps.positionalSum_ofFamily_allowed`), over a trivial group over the simple
objects and the bases (`HQFT.StateSum.Reps.positionalSum_ofFamily`).
-/

open CategoryTheory MonoidalCategory TensorCat TensorNetwork PreAbstractSimplicialComplex
open scoped TensorProduct

universe u w w' v₁ u₁

noncomputable section

namespace HQFT.StateSum.Reps

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}

/-- A finite space of morphisms has, for the trace pairing of a fusion graded category, a family
dual to its standard basis. -/
theorem exists_dual_finBasis (hγ : γ.IsGFusion k) (X Y : C) :
    haveI := IsAdditiveSpherical.finite_hom (k := k) X Y
    ∃ b' : Fin (Module.finrank k (X ⟶ Y)) → (Y ⟶ X),
      IsDualPair (_root_.StateSum.tracePairing (_root_.StateSum.sphericalTrace k) X Y)
          (Module.finBasis k (X ⟶ Y)) b' ∧
        ∀ f j, _root_.StateSum.tracePairing (_root_.StateSum.sphericalTrace k) X Y f (b' j) =
          (Module.finBasis k (X ⟶ Y)).repr f j := by
  have := IsAdditiveSpherical.finite_hom (k := k) X Y
  obtain ⟨b, b', hb, -, -⟩ := exists_isDualPair_nat hγ X Y
  exact hb.exists_dual_of_basis _

open Classical in
/-- The representatives `S` with the standard bases of the spaces of states and their duals. -/
def ofFamily (hγ : γ.IsGFusion k) (n : G → ℕ) (S : ∀ a, Fin (n a) → C)
    (hS : ∀ a, γ.IsRepresentativeSimples k a (S a)) : Reps k γ :=
  haveI := fun X Y : C => IsAdditiveSpherical.finite_hom (k := k) X Y
  { n := n
    S := S
    isRepresentative := hS
    B := fun a b c i => if h : i < Module.finrank k (S b.1 b.2 ⟶ S a.1 a.2 ⊗ S c.1 c.2)
      then Module.finBasis k _ ⟨i, h⟩ else 0
    B' := fun a b c i => if h : i < Module.finrank k (S b.1 b.2 ⟶ S a.1 a.2 ⊗ S c.1 c.2)
      then (exists_dual_finBasis hγ (S b.1 b.2) (S a.1 a.2 ⊗ S c.1 c.2)).choose ⟨i, h⟩ else 0
    isDualPair := fun a b c => by
      simpa using (exists_dual_finBasis hγ (S b.1 b.2) (S a.1 a.2 ⊗ S c.1 c.2)).choose_spec.1
    B_eq_zero := fun _ _ _ _ hi => dif_neg hi.not_gt
    B'_eq_zero := fun _ _ _ _ hi => dif_neg hi.not_gt }

variable (hγ : γ.IsGFusion k) {n : G → ℕ} {S : ∀ a, Fin (n a) → C}
  (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))

/-- Pairing with the dual family reads the coordinates in the standard basis. -/
theorem tracePairing_ofFamily_B' (a b c : (ofFamily hγ n S hS).Label)
    (f : S b.1 b.2 ⟶ S a.1 a.2 ⊗ S c.1 c.2)
    (i : Fin (Module.finrank k (S b.1 b.2 ⟶ S a.1 a.2 ⊗ S c.1 c.2))) :
    haveI := IsAdditiveSpherical.finite_hom (k := k) (S b.1 b.2) (S a.1 a.2 ⊗ S c.1 c.2)
    _root_.StateSum.tracePairing (_root_.StateSum.sphericalTrace k) _ _ f
        ((ofFamily hγ n S hS).B' a b c i) =
      (Module.finBasis k (S b.1 b.2 ⟶ S a.1 a.2 ⊗ S c.1 c.2)).repr f i := by
  simpa [ofFamily] using
    (exists_dual_finBasis hγ (S b.1 b.2) (S a.1 a.2 ⊗ S c.1 c.2)).choose_spec.2 f i

/-- The standard basis is the family of the representatives. -/
theorem ofFamily_B (a b c : (ofFamily hγ n S hS).Label)
    (i : Fin (Module.finrank k (S b.1 b.2 ⟶ S a.1 a.2 ⊗ S c.1 c.2))) :
    haveI := IsAdditiveSpherical.finite_hom (k := k) (S b.1 b.2) (S a.1 a.2 ⊗ S c.1 c.2)
    (ofFamily hγ n S hS).B a b c i =
      Module.finBasis k (S b.1 b.2 ⟶ S a.1 a.2 ⊗ S c.1 c.2) i := by
  simp [ofFamily]

variable {V : Type*} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered]

open Classical in
/-- **The coefficients of the category model are the weights of the representatives**, in the
standard bases of the state spaces. -/
theorem tetrahedronWeight_eq_tetScalar (P : Set (Fin 4 → V))
    (ℓ : K.OrdEdge → (ofFamily hγ n S hS).Label)
    (Z : K.OrdEdge → {Y : C // IsSimpleObject k Y})
    (hZ : Z = fun e => ⟨S (ℓ e).1 (ℓ e).2, (hS (ℓ e).1).end_scalar (ℓ e).2⟩)
    (s : ∀ t : K.OrdTriangle, Fin (Module.finrank k
      ((_root_.StateSum.categoryModel k C).H (Z t.edge0) (Z t.edge1) (Z t.edge2))))
    (σ : K.OrdTetrahedron) :
    (_root_.StateSum.categoryModel k C).tetrahedronWeight
        (fun a b c => Module.finBasis k ((_root_.StateSum.categoryModel k C).H a b c)) P Z s σ =
      _root_.StateSum.tetScalar (ofFamily hγ n S hS).gp (ofFamily hγ n S hS).gn P ℓ
        (fun t => (s t : ℕ)) σ := by
  subst hZ
  have := fun X Y : C => IsAdditiveSpherical.finite_hom (k := k) X Y
  have hd' : ∀ a b c : (ofFamily hγ n S hS).Label, IsDualPair
      (_root_.StateSum.tracePairing (_root_.StateSum.sphericalTrace k) (S b.1 b.2)
        (S a.1 a.2 ⊗ S c.1 c.2))
      (Module.finBasis k (S b.1 b.2 ⟶ S a.1 a.2 ⊗ S c.1 c.2))
      (fun i => (ofFamily hγ n S hS).B' a b c i) := fun a b c => by
    have h := (ofFamily hγ n S hS).isDualPair a b c
    exact Eq.subst (motive := fun f : Fin (Module.finrank k
      (S b.1 b.2 ⟶ S a.1 a.2 ⊗ S c.1 c.2)) → (S b.1 b.2 ⟶ S a.1 a.2 ⊗ S c.1 c.2) => IsDualPair
      (_root_.StateSum.tracePairing (_root_.StateSum.sphericalTrace k) (S b.1 b.2)
        (S a.1 a.2 ⊗ S c.1 c.2)) f (fun i => (ofFamily hγ n S hS).B' a b c i))
      (funext (ofFamily_B hγ hS a b c)) h
  unfold _root_.StateSum.Model.tetrahedronWeight _root_.StateSum.tetScalar
  by_cases h : σ.toFun ∈ P
  · rw [if_pos h, if_pos h]
    refine ((_root_.StateSum.repr_inverseOrZero_tracePairing₂ (_root_.StateSum.sphericalTrace k)
      _ _ _ _ (hd' _ _ _) (hd' _ _ _) (tracePairing_ofFamily_B' hγ hS _ _ _)
      (tracePairing_ofFamily_B' hγ hS _ _ _) _ _ _).trans
      (_root_.StateSum.posForm_tmul _ _ _ _ _ _ _ _ _ _ _)).trans ?_
    simp only [Reps.gp]
    exact congrArg₂ (fun x y => _root_.StateSum.posWeight _ _ _ _ _ _ _ x y _ _)
      (ofFamily_B hγ hS _ _ _ _).symm (ofFamily_B hγ hS _ _ _ _).symm
  · rw [if_neg h, if_neg h]
    refine ((_root_.StateSum.repr_inverseOrZero_tracePairing₂ (_root_.StateSum.sphericalTrace k)
      _ _ _ _ (hd' _ _ _) (hd' _ _ _) (tracePairing_ofFamily_B' hγ hS _ _ _)
      (tracePairing_ofFamily_B' hγ hS _ _ _) _ _ _).trans
      (_root_.StateSum.negForm_tmul _ _ _ _ _ _ _ _ _ _ _)).trans ?_
    simp only [Reps.gn]
    exact congrArg₂ (fun x y => _root_.StateSum.negWeight _ _ _ _ _ _ _ x y _ _)
      (ofFamily_B hγ hS _ _ _ _).symm (ofFamily_B hγ hS _ _ _ _).symm

/-- The weight of a tetrahedron vanishes off the states of each of its faces. -/
theorem tetScalar_eq_zero_of_rank_le (R : Reps k γ) (P : Set (Fin 4 → V)) (ℓ : K.OrdEdge → R.Label)
    (s : K.OrdTriangle → ℕ) {t : K.OrdTriangle} {σ : K.OrdTetrahedron}
    (hσ : PreAbstractSimplicialComplex.IsFaceOf t σ)
    (h : R.rank (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2) ≤ s t) :
    _root_.StateSum.tetScalar R.gp R.gn P ℓ s σ = 0 := by
  unfold _root_.StateSum.tetScalar
  have h' : R.rank (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face3.edge0) ≤ s σ.face0 ∨
      R.rank (ℓ σ.face0.edge0) (ℓ σ.face1.edge1) (ℓ σ.face3.edge1) ≤ s σ.face1 ∨
      R.rank (ℓ σ.face0.edge1) (ℓ σ.face1.edge1) (ℓ σ.face3.edge2) ≤ s σ.face2 ∨
      R.rank (ℓ σ.face3.edge0) (ℓ σ.face3.edge1) (ℓ σ.face3.edge2) ≤ s σ.face3 := by
    rcases hσ with rfl | rfl | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  split_ifs
  · exact R.gp_eq_zero_of_rank_le h'
  · exact R.gn_eq_zero_of_rank_le h'

open Classical in
/-- **A positional sum of the representatives whose edge weights vanish outside given sets of
labels runs over these labels and the bases of the state spaces**, with the coefficients of the
category model. -/
theorem positionalSum_ofFamily_allowed [Finite V]
    (hK : ∀ t : K.OrdTriangle, ∃ σ : K.OrdTetrahedron, PreAbstractSimplicialComplex.IsFaceOf t σ)
    (A : K.OrdEdge → Finset (ofFamily hγ n S hS).Label) (P : Set (Fin 4 → V))
    (de : V → V → (ofFamily hγ n S hS).Label → k)
    (hde : ∀ e j, j ∉ A e → de e.1.1 e.1.2 j = 0) (wt : V → V → V → ℕ → k) :
    _root_.StateSum.positionalSum (ofFamily hγ n S hS).gp (ofFamily hγ n S hS).gn ∅ de wt K P =
      ∑ᶠ ℓ : ∀ e, {j // j ∈ A e},
        (∑ᶠ s : ∀ t : K.OrdTriangle, Fin (Module.finrank k
            (S (ℓ t.edge1).1.1 (ℓ t.edge1).1.2 ⟶
              S (ℓ t.edge0).1.1 (ℓ t.edge0).1.2 ⊗ S (ℓ t.edge2).1.1 (ℓ t.edge2).1.2)),
          (∏ᶠ σ : K.OrdTetrahedron,
            (_root_.StateSum.categoryModel k C).tetrahedronWeight
              (fun a b c => Module.finBasis k ((_root_.StateSum.categoryModel k C).H a b c)) P
              (fun e => ⟨S (ℓ e).1.1 (ℓ e).1.2, (hS (ℓ e).1.1).end_scalar (ℓ e).1.2⟩) s σ) *
            ∏ᶠ t : K.OrdTriangle, wt t.1.1 t.1.2.1 t.1.2.2 (s t)) *
          ∏ᶠ e : K.OrdEdge, de e.1.1 e.1.2 (ℓ e).1 := by
  have : Finite K.OrdTetrahedron := Subtype.finite
  have : Finite K.OrdEdge := Subtype.finite
  let := Fintype.ofFinite K.OrdTetrahedron
  let := Fintype.ofFinite K.OrdEdge
  let i : (∀ e, {j // j ∈ A e}) → K.OrdEdge → (ofFamily hγ n S hS).Label := fun ℓ e => (ℓ e).1
  have hi : Function.Injective i := fun ℓ ℓ' h => funext fun e => Subtype.ext (congrFun h e)
  unfold _root_.StateSum.positionalSum
  refine (finsum_mem_univ _).symm.trans ((finsum_mem_inter_support_eq' _ Set.univ (Set.range i)
    fun L hL => iff_of_true trivial ?_).trans ((finsum_mem_range hi).trans
      (finsum_congr fun ℓ => ?_)))
  · by_contra hmem
    obtain ⟨e, he⟩ : ∃ e, L e ∉ A e := by
      by_contra hall
      push Not at hall
      exact hmem ⟨fun e => ⟨L e, hall e⟩, rfl⟩
    exact hL (mul_eq_zero_of_right _ ((finprod_eq_prod_of_fintype _).trans
      (Finset.prod_eq_zero (Finset.mem_univ e) (hde e _ he))))
  refine congrArg (· * _) ?_
  let j : (∀ t : K.OrdTriangle, Fin (Module.finrank k
      (S (ℓ t.edge1).1.1 (ℓ t.edge1).1.2 ⟶
        S (ℓ t.edge0).1.1 (ℓ t.edge0).1.2 ⊗ S (ℓ t.edge2).1.1 (ℓ t.edge2).1.2))) →
      K.OrdTriangle → ℕ := fun s t => s t
  have hj : Function.Injective j := fun s s' h => funext fun t => Fin.ext (congrFun h t)
  refine (finsum_mem_univ _).symm.trans ((finsum_mem_inter_support_eq' _ Set.univ (Set.range j)
    fun s hs => iff_of_true trivial ?_).trans ((finsum_mem_range hj).trans ?_))
  · by_contra hmem
    obtain ⟨t, ht⟩ : ∃ t, (ofFamily hγ n S hS).rank (i ℓ t.edge0) (i ℓ t.edge1) (i ℓ t.edge2) ≤
        s t := by
      by_contra hlt
      push Not at hlt
      exact hmem ⟨fun t => ⟨s t, hlt t⟩, rfl⟩
    obtain ⟨σ, hσ⟩ := hK t
    refine hs (mul_eq_zero_of_left ((finprod_eq_prod_of_fintype _).trans
      (Finset.prod_eq_zero (Finset.mem_univ σ) ?_)) _)
    simpa using tetScalar_eq_zero_of_rank_le _ P (i ℓ) s hσ ht
  · refine finsum_congr fun s => congrArg (· * _) (finprod_congr fun σ => ?_)
    simp only [Set.mem_empty_iff_false, exists_false, if_false]
    exact (tetrahedronWeight_eq_tetScalar hγ hS P (i ℓ) _ rfl s σ).symm

open Classical in
/-- **Over a trivial group a positional sum of the representatives runs over the simple objects
and the bases of the state spaces**, with the coefficients of the category model. -/
theorem positionalSum_ofFamily [Subsingleton G] [Finite V]
    (hK : ∀ t : K.OrdTriangle, ∃ σ : K.OrdTetrahedron, PreAbstractSimplicialComplex.IsFaceOf t σ)
    (P : Set (Fin 4 → V)) (de : V → V → (ofFamily hγ n S hS).Label → k)
    (wt : V → V → V → ℕ → k) :
    _root_.StateSum.positionalSum (ofFamily hγ n S hS).gp (ofFamily hγ n S hS).gn ∅ de wt K P =
      ∑ᶠ ℓ : K.OrdEdge → Fin (n 1),
        (∑ᶠ s : ∀ t : K.OrdTriangle, Fin (Module.finrank k
            (S 1 (ℓ t.edge1) ⟶ S 1 (ℓ t.edge0) ⊗ S 1 (ℓ t.edge2))),
          (∏ᶠ σ : K.OrdTetrahedron,
            (_root_.StateSum.categoryModel k C).tetrahedronWeight
              (fun a b c => Module.finBasis k ((_root_.StateSum.categoryModel k C).H a b c)) P
              (fun e => ⟨S 1 (ℓ e), (hS 1).end_scalar (ℓ e)⟩) s σ) *
            ∏ᶠ t : K.OrdTriangle, wt t.1.1 t.1.2.1 t.1.2.2 (s t)) *
          ∏ᶠ e : K.OrdEdge, de e.1.1 e.1.2 ⟨1, ℓ e⟩ := by
  have hmem : ∀ j : (ofFamily hγ n S hS).Label,
      j ∈ (Finset.univ : Finset (Fin (n 1))).map ⟨Sigma.mk 1, sigma_mk_injective⟩ := fun j => by
    obtain ⟨a, i⟩ := j
    obtain rfl := Subsingleton.elim a 1
    exact Finset.mem_map_of_mem _ (Finset.mem_univ i)
  rw [positionalSum_ofFamily_allowed hγ hS hK
    (fun _ => (Finset.univ : Finset (Fin (n 1))).map ⟨Sigma.mk 1, sigma_mk_injective⟩) P de
    (fun _ j hj => absurd (hmem j) hj) wt]
  let i : (K.OrdEdge → Fin (n 1)) → K.OrdEdge → {j : (ofFamily hγ n S hS).Label // j ∈
      (Finset.univ : Finset (Fin (n 1))).map ⟨Sigma.mk 1, sigma_mk_injective⟩} :=
    fun ℓ e => ⟨⟨1, ℓ e⟩, hmem ⟨1, ℓ e⟩⟩
  have hi : Function.Bijective i := ⟨fun ℓ ℓ' h => funext fun e =>
    eq_of_heq (Sigma.mk.inj_iff.1 (congrArg Subtype.val (congrFun h e))).2, fun L => by
      refine ⟨fun e => Fin.cast (congrArg n (Subsingleton.elim _ 1)) (L e).1.2, funext fun e => ?_⟩
      exact Subtype.ext (Sigma.ext (Subsingleton.elim _ _)
        ((Fin.heq_ext_iff (congrArg n (Subsingleton.elim _ _))).2 rfl))⟩
  exact (finsum_eq_of_bijective i hi fun _ => rfl).symm

end HQFT.StateSum.Reps

end
