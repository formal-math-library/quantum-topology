import Mathlib.AlgebraicTopology.MooreComplex
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Canon.Algebra.Homology.TensorProduct

universe v u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

namespace ComplexShape

/-- The total shape of a double complex with a simplicial (`down ℕ`) first index and a `ℤ`-graded
chain (`down ℤ`) second index: `π (p, q) = p + q`, `ε₁ = 1`, `ε₂ (p, q) = (-1)^p`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, proof of
Theorem 4.3.2, p. 24, unnumbered.
Catalogue: qt-con-normalized-chains-functor-on-a-simplicial-object. -/
instance totalComplexShapeDownNatDownInt : TotalComplexShape (down ℕ) (down ℤ) (down ℤ) where
  π := fun ⟨p, q⟩ => (p : ℤ) + q
  ε₁ := fun _ => 1
  ε₂ := fun ⟨p, _⟩ => (-1 : ℤˣ) ^ p
  rel₁ := by
    rintro _ p rfl q
    change (p : ℤ) + q + 1 = ((p + 1 : ℕ) : ℤ) + q
    push_cast
    exact add_right_comm _ _ _
  rel₂ := by
    rintro p _ q rfl
    change (p : ℤ) + q + 1 = p + (q + 1)
    exact add_assoc _ _ _
  ε₂_ε₁ := by
    rintro _ p _ q rfl rfl
    change (-1 : ℤˣ) ^ (p + 1) * 1 = -1 * (-1 : ℤˣ) ^ p
    rw [pow_succ, mul_one, mul_neg_one, neg_one_mul]

end ComplexShape

namespace AlgebraicTopology

variable (C : Type u) [Category.{v} C] [Abelian C] {ι : Type*} (c : ComplexShape ι)
  [TotalComplexShape (ComplexShape.down ℕ) c c] [DecidableEq ι]
  [∀ K : HomologicalComplex₂ C (ComplexShape.down ℕ) c, K.HasTotal c]

/-- The normalized chains `|X| = ⊕ₙ Nₙ(X)[n]` of a simplicial chain complex: the total complex of
its normalized Moore complex (internal differential plus alternating faces, total-shape signs).
See more: Costello, Topological conformal field theories and Calabi–Yau categories, proof of
Theorem 4.3.2, p. 24, unnumbered.
Catalogue: qt-con-normalized-chains-functor-on-a-simplicial-object. -/
noncomputable abbrev normalizedChains :
    SimplicialObject (HomologicalComplex C c) ⥤ HomologicalComplex C c :=
  normalizedMooreComplex (HomologicalComplex C c) ⋙
    HomologicalComplex₂.totalFunctor (C := C) (c₁ := ComplexShape.down ℕ) (c₂ := c) (c₁₂ := c)

end AlgebraicTopology

namespace AlgebraicTopology

/-- The degeneracy operator `⦋n⦌ ⟶ ⦋m⦌` of a lattice path: for `T ⊆ {0, …, n - 1}` (the steps
taken in the first direction), vertex `k` goes to `#{t ∈ T | t < k}`. For a `(p, q)`-shuffle
`T` (`#T = p`) the pair `(shuffleDegeneracy T, shuffleDegeneracy Tᶜ)` is the pair of iterated
degeneracies `(s_ν, s_μ)` of the Eilenberg–Zilber map.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, proof of
Theorem 4.3.2, p. 24, unnumbered.
Catalogue: qt-con-normalized-chains-functor-on-a-simplicial-object. -/
noncomputable def shuffleDegeneracy {n m : ℕ} (T : Finset (Fin n)) (hT : T.card ≤ m) :
    ⦋n⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.mkHom
    { toFun := fun k => ⟨(T.filter (·.castSucc < k)).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans hT)⟩
      monotone' := fun _ _ hkl => Fin.mk_le_mk.2 (Finset.card_le_card fun t ht => by
        simp only [Finset.mem_filter] at ht ⊢
        exact ⟨ht.1, ht.2.trans_le hkl⟩) }

section Shuffle

variable (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [(curriedTensor C).Additive] [∀ X₁ : C, ((curriedTensor C).obj X₁).Additive]
  {ι : Type*} [AddMonoid ι] [DecidableEq ι] (c : ComplexShape ι) [c.TensorSigns]
  [∀ K₁ K₂ : HomologicalComplex C c, HomologicalComplex.HasTensor K₁ K₂]

/-- The Eilenberg–Zilber shuffle map of simplicial chain complexes in simplicial bidegree
`(p, q)`, natural in `(X, Y)`: `X_p ⊗ Y_q ⟶ X_{p+q} ⊗ Y_{p+q} = (X ⊗ Y)_{p+q}`,
`x ⊗ y ↦ Σ_{(μ, ν)} sgn(μ, ν) s_ν x ⊗ s_μ y` over the `(p, q)`-shuffles, a shuffle being the set
`S` of the `p` positions of `x`-steps and its sign `(-1)^{#{(t, s) | t ∉ S, s ∈ S, t < s}}`. Here
`⊗` is `HomologicalComplex.tensorObj` (written through the bifunctor
`(curriedTensor C).map₂HomologicalComplex c c c`), with Mathlib's signs for `c = down ℕ` and
`ComplexShape.tensorSignsDownInt` for `c = down ℤ`. Assembled into `|X| ⊗ |Y| ⟶ |X ⊗ Y|`, the
component on `N_p X_a ⊗ N_q Y_b` is this map times `(-1)^{a·q}`, the Koszul sign of
`Tot(N X) ⊗ Tot(N Y) ≅ Tot(N X ⊠ N Y)` for `ε₁ = 1`, `ε₂ (p, q) = (-1)^p` and the Koszul tensor
signs.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, proof of
Theorem 4.3.2, p. 24, unnumbered.
Catalogue: qt-con-normalized-chains-functor-on-a-simplicial-object. -/
noncomputable def shuffleMap (p q : ℕ) :
    ((evaluation _ _).obj (op ⦋p⦌)).prod ((evaluation _ _).obj (op ⦋q⦌)) ⋙
        Functor.uncurry.obj ((curriedTensor C).map₂HomologicalComplex c c c) ⟶
      ((evaluation _ _).obj (op ⦋p + q⦌)).prod ((evaluation _ _).obj (op ⦋p + q⦌)) ⋙
        Functor.uncurry.obj ((curriedTensor C).map₂HomologicalComplex c c c) where
  app XY := ∑ S : {S : Finset (Fin (p + q)) // S.card = p},
    ((∑ s ∈ S.1, (S.1ᶜ.filter (· < s)).card : ℕ) : ℤ).negOnePow •
      ((((curriedTensor C).map₂HomologicalComplex c c c).map
          (XY.1.map (shuffleDegeneracy S.1 S.2.le).op)).app _ ≫
        (((curriedTensor C).map₂HomologicalComplex c c c).obj _).map
          (XY.2.map (shuffleDegeneracy S.1ᶜ (by simp only [Finset.card_compl, Fintype.card_fin, S.2,
            Nat.add_sub_cancel_left, le_refl])).op))
  naturality := by
    rintro ⟨X, Y⟩ ⟨X', Y'⟩ ⟨α, β⟩
    dsimp only [Functor.comp_obj, Functor.prod_obj, evaluation_obj_obj, Functor.uncurry_obj_obj,
      Functor.comp_map, Functor.prod_map, evaluation_obj_map, Functor.uncurry_obj_map]
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_units_smul,
      Linear.units_smul_comp, Category.assoc]
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    rw [NatTrans.naturality_assoc, NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc,
      ← NatTrans.comp_app_assoc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_comp, α.naturality, β.naturality]

end Shuffle

end AlgebraicTopology
